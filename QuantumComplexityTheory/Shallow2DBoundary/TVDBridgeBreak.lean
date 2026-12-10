/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ConnectedCorrelationZero
import QuantumComplexityTheory.Shallow2DBoundary.ParityCosetNoGap
import QuantumComplexityTheory.Shallow2DBoundary.BackwardConeIndependence

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P40-B, the quantitative break of the bridge to the TVD

Source: `DELTA2D5-P40.md` §5.3–§5.4 (inventory `P40-B`). The block spectral gap gives the
*unconditional* identity `I(A : C) = 0` across a gap of three columns. The chain bound for the TVD
needs a *conditional* mutual information `I(A : C | B)`. The source measures the two on six
instances: the unconditional one is `0` up to rounding, the conditional one is `5.3e-4 … 1.64e-2`.
It concludes: `I(A : C | B) ≥ I(A : C) = 0` is all that follows, and there is no inference
"factorisation ⇒ conditional factorisation".

**What is formalised.** An explicit instance of the depth-3 class on the `2 × 5` strip for which the
break is exact:

* circuit (applied in this order): a Hadamard on every site; the four controlled-`Z` gates of the path
  `0–1–2–3–4` on row 0 (the path graph state); a Hadamard on the three middle sites of row 0. The
  controlled-`Z` gates of the two parities commute, so this is the gate list `oddBlock ++ [] ++
  evenBlock` of the class (`instanceGates`), where `oddBlock` holds the Hadamards and the gates
  between odd columns, and `evenBlock` the gates between even columns and the first Hadamards;
  `instanceGates_isP40` proves `IsP40Gates`. The Hadamard on every site is a one-qubit gate, allowed
  in any block.
* the outcome distribution in the computational basis (`instanceProb_apply`): uniform on the strings
  whose row-0 bits in columns `0, 1, 3, 4` have even parity, zero elsewhere — a weighted parity
  coset with `512 = 2 ^ 9` strings;
* the unconditional mutual information of the two end sites is `0` (`instanceGates_cmi_endpoints`),
  and the conditional one given all eight other sites is `log 2`, one bit
  (`instanceGates_cmi_endpoints_given_rest`).

So factorisation across the gap holds and conditioning on the rest re-creates a dependence: inside
the class, `I(A : C) = 0` implies nothing about `I(A : C | B)`.

The amplitude of the instance is computed in `applyGates_instanceGates` (through `pathGates`, the same
gates in one list; `hswap` moves the two odd controlled-`Z` gates in front of the even ones). The
marginals use the sign sums of `ParityCosetNoGap.lean`: on a region whose complement contains one of
the four weighted sites the marginal is uniform (`marginal_instanceProb`), so the entropy of such a
region is `card * log 2` (`regionEntropy_instanceProb`), and the entropy of the whole system is
`9 * log 2` (`regionEntropy_instanceProb_univ`).

**Not formalised.** The numeric table of §5.3 (six instances, the range `5.3e-4 … 1.64e-2`), the
numbers `1.356e-5` and `1.2e3` of §5.5 (arithmetic on the threshold `1/384`), and the claim of §5.6
(no useful bound depending on the block rank alone): a probe script recomputes the instance, rechecks
the table of §5.3 from the archived data, and checks the two numbers of §5.5 by arithmetic. The chain
bound `TVD ≤ m₊ √(I / 2)` itself is other items' content. The source measures on the random instances
of its family; the formal statement is about one explicit instance, which is enough to refute the
inference, and says nothing about how large the conditional mutual information is on the random
instances. The entropy of the repository is in nats; `log 2` nats is one bit, the unit of the source.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.TVDBridgeBreak

open scoped BigOperators _root_.Matrix
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.ConeSeparation

noncomputable section

/-! ### Signs -/

/-- The sign of a Boolean: `1` for `false`, `-1` for `true`. -/
def sgn (b : Bool) : ℂ := if b then -1 else 1

@[simp] lemma sgn_false : sgn false = 1 := rfl
@[simp] lemma sgn_true : sgn true = -1 := rfl

lemma sgn_xor (a b : Bool) : sgn (a ^^ b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

/-! ### The sites of row 0 -/

lemma site0_inj {a b : Fin 5} (h : site 5 a 0 = site 5 b 0) : a = b :=
  congrArg Prod.fst (finProdFinEquiv.injective h)

lemma site0_ne {a b : Fin 5} (h : a ≠ b) : site 5 a 0 ≠ site 5 b 0 :=
  fun he => h (site0_inj he)

/-- The five row-0 sites, by column. -/
def col0 : Fin (5 * 2) := site 5 ⟨0, by omega⟩ 0
def col1 : Fin (5 * 2) := site 5 ⟨1, by omega⟩ 0
def col2 : Fin (5 * 2) := site 5 ⟨2, by omega⟩ 0
def col3 : Fin (5 * 2) := site 5 ⟨3, by omega⟩ 0
def col4 : Fin (5 * 2) := site 5 ⟨4, by omega⟩ 0

lemma col_ne : col0 ≠ col1 ∧ col0 ≠ col2 ∧ col0 ≠ col3 ∧ col0 ≠ col4 ∧ col1 ≠ col2 ∧ col1 ≠ col3 ∧
    col1 ≠ col4 ∧ col2 ≠ col3 ∧ col2 ≠ col4 ∧ col3 ≠ col4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact site0_ne (by decide)

/-! ### Hadamard gates on the all-zero state -/

/-- Hadamards on a list of distinct sites applied to the all-zero state: amplitude `h ^ length` on
the strings whose `true` bits all lie in the list, `0` elsewhere. -/
lemma applyH_allZero {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) (z : BitString n) :
    applyGates (l.map (Gate.H)) (allZeroState n) z
      = if ∀ i, z i = true → i ∈ l then hadamardScale ^ l.length else 0 := by
  induction l generalizing z with
  | nil =>
    have e : (∀ i, z i = true → i ∈ ([] : List (Fin n))) ↔ ∀ q, z q = false := by
      constructor
      · intro h q
        cases hq : z q with
        | true => exact absurd (h q hq) (by simp)
        | false => rfl
      · intro h i hi
        rw [h i] at hi
        exact absurd hi (by simp)
    show allZeroState n z = _
    unfold allZeroState
    by_cases h : ∀ q, z q = false
    · rw [ite_eq_left h, ite_eq_left (e.mpr h), List.length_nil, pow_zero]
    · rw [ite_eq_right h, ite_eq_right (fun hc => h (e.mp hc))]
  | cons i l ihl =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.mp hl
    have step (x : BitString n) :
        applyGate (Gate.H i) (applyGates (l.map (Gate.H)) (allZeroState n)) x
          = hadamardScale * ((applyGates (l.map (Gate.H)) (allZeroState n)) (Function.update x i false)
              + sgn (x i) *
                (applyGates (l.map (Gate.H)) (allZeroState n)) (Function.update x i true)) := by
      show apply1q hadamard i _ x = _
      cases hxi : x i with
      | false =>
        have hux : Function.update x i false = x := Function.update_eq_self_iff.mpr hxi.symm
        rw [apply1q_hadamard_of_false i _ hxi, hux, sgn_false]
        ring
      | true =>
        have hux : Function.update x i true = x := Function.update_eq_self_iff.mpr hxi.symm
        rw [apply1q_hadamard_of_true i _ hxi, hux, sgn_true]
        ring
    rw [List.map_cons, applyGates_cons, List.length_cons, step z, ihl hl', ihl hl']
    have eUp : ¬ (∀ j, Function.update z i true j = true → j ∈ l) := by
      intro hc
      exact hi (hc i (Function.update_self i true z))
    rw [ite_eq_right eUp, mul_zero, add_zero]
    cases hzi : z i with
    | true =>
      have eD : (∀ j, Function.update z i false j = true → j ∈ l) ↔
          ∀ j, z j = true → j ∈ i :: l := by
        constructor
        · intro hc j hj
          by_cases hij : j = i
          · exact List.mem_cons.mpr (Or.inl hij)
          · refine List.mem_cons.mpr (Or.inr (hc j ?_))
            rw [Function.update_of_ne hij]
            exact hj
        · intro hc j hj
          have hji : j ≠ i := by
            intro h
            rw [h, Function.update_self] at hj
            exact absurd hj (by simp)
          rw [Function.update_of_ne hji] at hj
          rcases List.mem_cons.mp (hc j hj) with h | h
          · exact absurd h hji
          · exact h
      by_cases hc : ∀ j, z j = true → j ∈ i :: l
      · rw [ite_eq_left (eD.mpr hc), ite_eq_left hc, pow_succ]
        ring
      · rw [ite_eq_right (fun h => hc (eD.mp h)), ite_eq_right hc, mul_zero]
    | false =>
      have huz : Function.update z i false = z := Function.update_eq_self_iff.mpr hzi.symm
      rw [huz]
      by_cases hc : ∀ j, z j = true → j ∈ i :: l
      · have hmem : ∀ j, z j = true → j ∈ l := by
          intro j hj
          rcases List.mem_cons.mp (hc j hj) with h | h
          · rw [h] at hj
            rw [hzi] at hj
            exact absurd hj (by simp)
          · exact h
        rw [ite_eq_left hmem, ite_eq_left hc, pow_succ]
        ring
      · have hnl : ¬ (∀ j, z j = true → j ∈ l) := fun h' =>
          hc (fun j hj => List.mem_cons.mpr (Or.inr (h' j hj)))
        rw [ite_eq_right hnl, ite_eq_right hc, mul_zero]

/-- A Hadamard on one site, as a signed sum over the two values of the bit. -/
lemma applyH_sgn {n : ℕ} (i : Fin n) (ψ : State n) (z : BitString n) :
    applyGate (Gate.H i) ψ z
      = hadamardScale * ∑ b : Bool, sgn (b && z i) * ψ (Function.update z i b) := by
  show apply1q hadamard i ψ z = _
  cases hzi : z i with
  | false =>
    have hux : Function.update z i false = z := Function.update_eq_self_iff.mpr hzi.symm
    rw [apply1q_hadamard_of_false i ψ hzi, Fintype.sum_bool, hux, Bool.true_and, Bool.false_and,
      sgn_false]
    ring
  | true =>
    have hux : Function.update z i true = z := Function.update_eq_self_iff.mpr hzi.symm
    rw [apply1q_hadamard_of_true i ψ hzi, Fintype.sum_bool, hux, Bool.true_and, Bool.false_and,
      sgn_true, sgn_false]
    ring

/-- A controlled `Z` gate multiplies the amplitude by the sign of `z i && z j`. -/
lemma applyCZ_sgn {n : ℕ} (i j : Fin n) (ψ : State n) (z : BitString n) :
    applyGate (Gate.CZ i j) ψ z = sgn (z i && z j) * ψ z := by
  show applyCZ i j ψ z = _
  unfold applyCZ
  cases hzi : z i <;> cases hzj : z j <;> simp [sgn]

/-! ### The instance -/

/-- The phase of the path graph state: the parity of the number of adjacent pairs of ones on row 0. -/
def pathQ (z : BitString (5 * 2)) : Bool :=
  ((z col0 && z col1) ^^ (z col1 && z col2)) ^^ ((z col2 && z col3) ^^ (z col3 && z col4))

/-- The block applied first: Hadamards on every site, then the controlled-`Z` gates of the path on
row 0 (the head of the list is applied last). -/
def firstBlock : List (Gate (5 * 2)) :=
  [Gate.CZ col0 col1, Gate.CZ col2 col3, Gate.CZ col1 col2, Gate.CZ col3 col4] ++
    (Finset.univ : Finset (Fin (5 * 2))).toList.map (Gate.H)

/-- The block applied last: Hadamards on the three middle sites of row 0. -/
def lastBlock : List (Gate (5 * 2)) := [Gate.H col1, Gate.H col2, Gate.H col3]

/-- The same circuit written as one list: the Hadamards of the last block, then the first block.
The controlled-`Z` gates of the two parities are not split into the two blocks of the class, see
`instanceGates` below. -/
def pathGates : List (Gate (5 * 2)) := lastBlock ++ firstBlock

/-- The path graph state: amplitude `h ^ 10` up to the sign of `pathQ`. -/
lemma applyGates_firstBlock (z : BitString (5 * 2)) :
    applyGates firstBlock (allZeroState (5 * 2)) z = hadamardScale ^ 10 * sgn (pathQ z) := by
  have e0 : applyGates ((Finset.univ : Finset (Fin (5 * 2))).toList.map (Gate.H))
        (allZeroState (5 * 2)) z = hadamardScale ^ 10 := by
    rw [applyH_allZero _ (Finset.nodup_toList _) _]
    have hc : ∀ i, z i = true → i ∈ (Finset.univ : Finset (Fin (5 * 2))).toList := by
      intro i _
      exact Finset.mem_toList.mpr (Finset.mem_univ i)
    rw [ite_eq_left hc]
    congr 1
    simp
  show applyGate (Gate.CZ col0 col1) (applyGate (Gate.CZ col2 col3)
      (applyGate (Gate.CZ col1 col2) (applyGate (Gate.CZ col3 col4)
        (applyGates ((Finset.univ : Finset (Fin (5 * 2))).toList.map (Gate.H))
          (allZeroState (5 * 2)))))) z = _
  rw [applyCZ_sgn, applyCZ_sgn, applyCZ_sgn, applyCZ_sgn, e0]
  show sgn (z col0 && z col1) * (sgn (z col2 && z col3) * (sgn (z col1 && z col2) *
      (sgn (z col3 && z col4) * hadamardScale ^ 10))) = hadamardScale ^ 10 *
        sgn (((z col0 && z col1) ^^ (z col1 && z col2)) ^^ ((z col2 && z col3) ^^ (z col3 && z col4)))
  rw [sgn_xor, sgn_xor, sgn_xor]
  ring

/-! ### The three Hadamards of the last block -/

lemma xor_ne {a b : Bool} (h : (a ^^ b) = true) : a ≠ b := by
  cases a <;> cases b <;> simp_all

lemma xor_eq {a b : Bool} (h : ¬ ((a ^^ b) = true)) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Summing the sign of `b && x` over `b`. -/
lemma sum_sgn_and (x : Bool) : ∑ b : Bool, sgn (b && x) = 1 + sgn x := by
  rw [Fintype.sum_bool]
  cases x <;> simp [sgn]

/-- Summing the sign of `b && x` over `b`, with a constant factor. -/
lemma mul_sum_sgn_and (F : ℂ) (x : Bool) : (∑ b : Bool, F * sgn (b && x)) = F * (1 + sgn x) := by
  rw [show (∑ b : Bool, F * sgn (b && x)) = F * ∑ b : Bool, sgn (b && x)
      from (Finset.mul_sum (ι := Bool) (R := ℂ) Finset.univ (fun b => sgn (b && x)) F).symm,
    sum_sgn_and]

/-- The last sum. -/
lemma last_sum (a c z2 : Bool) :
    (∑ b : Bool, (1 + sgn (a ^^ b)) * (sgn (b && z2) * (1 + sgn (c ^^ b))))
      = if a = c then 4 * sgn (a && z2) else 0 := by
  rw [Fintype.sum_bool]
  cases a <;> cases c <;> cases z2 <;> simp [sgn] <;> ring

/-- The signed sum of the last block, as a flat triple sum: it vanishes unless the bits in columns
`0, 1, 3, 4` have even parity, and then it is `4` up to a sign. -/
lemma triple_sum_flat (z0 z1 z2 z3 z4 : Bool) :
    (∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
        sgn (b1 && z1) * (sgn (b2 && z2) * (sgn (b3 && z3) *
          sgn (((z0 && b1) ^^ (b1 && b2)) ^^ ((b2 && b3) ^^ (b3 && z4))))))
      = if (z0 ^^ z1) ^^ (z3 ^^ z4) then 0 else 4 * sgn ((z0 ^^ z1) && z2) := by
  have e : ∀ b1 b2 b3 : Bool,
      (((((z0 && b1) ^^ (b1 && b2)) ^^ ((b2 && b3) ^^ (b3 && z4))) ^^ (b1 && z1)) ^^
        (b3 && z3)) = ((b1 && (z0 ^^ z1 ^^ b2)) ^^ (b3 && (z3 ^^ z4 ^^ b2))) := by
    intro b1 b2 b3
    revert b1 b2 b3 z0 z1 z2 z3 z4
    decide
  have e' : ∀ b1 b2 b3 : Bool,
      sgn (((z0 && b1) ^^ (b1 && b2)) ^^ ((b2 && b3) ^^ (b3 && z4))) * sgn (b1 && z1) * sgn (b3 && z3)
        = sgn ((b1 && (z0 ^^ z1 ^^ b2)) ^^ (b3 && (z3 ^^ z4 ^^ b2))) := by
    intro b1 b2 b3
    rw [← sgn_xor, ← sgn_xor, e b1 b2 b3]
  have term : ∀ b1 b2 b3 : Bool,
      sgn (b1 && z1) * (sgn (b2 && z2) * (sgn (b3 && z3) *
          sgn (((z0 && b1) ^^ (b1 && b2)) ^^ ((b2 && b3) ^^ (b3 && z4)))))
      = sgn (b2 && z2) * (sgn (b1 && (z0 ^^ z1 ^^ b2)) * sgn (b3 && (z3 ^^ z4 ^^ b2))) := by
    intro b1 b2 b3
    have h1 : sgn (b1 && z1) * (sgn (b2 && z2) * (sgn (b3 && z3) *
          sgn (((z0 && b1) ^^ (b1 && b2)) ^^ ((b2 && b3) ^^ (b3 && z4)))))
        = sgn (b2 && z2) * (sgn (((z0 && b1) ^^ (b1 && b2)) ^^ ((b2 && b3) ^^ (b3 && z4))) *
          sgn (b1 && z1) * sgn (b3 && z3)) := by ring
    rw [h1, e' b1 b2 b3, sgn_xor]
  simp only [term]
  rw [Finset.sum_comm]
  have s3 (b1 b2 : Bool) : (∑ b3 : Bool, sgn (b2 && z2) * (sgn (b1 && (z0 ^^ z1 ^^ b2)) *
        sgn (b3 && (z3 ^^ z4 ^^ b2))))
      = sgn (b2 && z2) * sgn (b1 && (z0 ^^ z1 ^^ b2)) * (1 + sgn (z3 ^^ z4 ^^ b2)) := by
    rw [show (∑ b3 : Bool, sgn (b2 && z2) * (sgn (b1 && (z0 ^^ z1 ^^ b2)) *
        sgn (b3 && (z3 ^^ z4 ^^ b2))))
      = ∑ b3 : Bool, (sgn (b2 && z2) * sgn (b1 && (z0 ^^ z1 ^^ b2))) * sgn (b3 && (z3 ^^ z4 ^^ b2))
      from Finset.sum_congr rfl fun b3 _ => by ring]
    exact mul_sum_sgn_and _ _
  simp only [s3]
  have s1 (b2 : Bool) : (∑ b1 : Bool, sgn (b2 && z2) * sgn (b1 && (z0 ^^ z1 ^^ b2)) *
        (1 + sgn (z3 ^^ z4 ^^ b2)))
      = sgn (b2 && z2) * (1 + sgn (z3 ^^ z4 ^^ b2)) * (1 + sgn (z0 ^^ z1 ^^ b2)) := by
    rw [show (∑ b1 : Bool, sgn (b2 && z2) * sgn (b1 && (z0 ^^ z1 ^^ b2)) * (1 + sgn (z3 ^^ z4 ^^ b2)))
      = ∑ b1 : Bool, (sgn (b2 && z2) * (1 + sgn (z3 ^^ z4 ^^ b2))) * sgn (b1 && (z0 ^^ z1 ^^ b2))
      from Finset.sum_congr rfl fun b1 _ => by ring]
    exact mul_sum_sgn_and _ _
  simp only [s1]
  have s2 : (∑ b2 : Bool, sgn (b2 && z2) * (1 + sgn (z3 ^^ z4 ^^ b2)) * (1 + sgn (z0 ^^ z1 ^^ b2)))
      = ∑ b2 : Bool, (1 + sgn (z0 ^^ z1 ^^ b2)) * (sgn (b2 && z2) * (1 + sgn (z3 ^^ z4 ^^ b2))) :=
    Finset.sum_congr rfl fun b2 _ => by ring
  rw [s2, last_sum]
  by_cases hp : ((z0 ^^ z1) ^^ (z3 ^^ z4)) = true
  · rw [ite_eq_right (xor_ne hp), ite_eq_left hp]
  · rw [ite_eq_left (xor_eq hp), ite_eq_right hp]

/-- Pulling a constant factor out of a two-term sum. -/
lemma pull_const (c : ℂ) (f g : Bool → ℂ) : (∑ b : Bool, f b * (c * g b)) = c * ∑ b : Bool, f b * g b := by
  rw [show c * ∑ b : Bool, f b * g b = ∑ b : Bool, c * (f b * g b)
      from Finset.mul_sum (ι := Bool) (R := ℂ) Finset.univ (fun b => f b * g b) c]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- A nested triple sum with constant factors in front is the flat triple sum. -/
lemma flatten (c : ℂ) (F1 F2 F3 : Bool → ℂ) (G : Bool → Bool → Bool → ℂ) :
    (c * ∑ b1 : Bool, F1 b1 * ∑ b2 : Bool, F2 b2 * ∑ b3 : Bool, F3 b3 * G b1 b2 b3)
      = c * ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, F1 b1 * (F2 b2 * (F3 b3 * G b1 b2 b3)) := by
  congr 1
  refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [Finset.mul_sum (ι := Bool) (R := ℂ) Finset.univ
    (fun b2 => F2 b2 * ∑ b3 : Bool, F3 b3 * G b1 b2 b3) (F1 b1)]
  refine Finset.sum_congr rfl fun b2 _ => ?_
  rw [Finset.mul_sum (ι := Bool) (R := ℂ) Finset.univ (fun b3 => F3 b3 * G b1 b2 b3) (F2 b2),
    Finset.mul_sum (ι := Bool) (R := ℂ) Finset.univ
      (fun b3 => F2 b2 * (F3 b3 * G b1 b2 b3)) (F1 b1)]

/-- The weighted parity of the instance: the xor of the row-0 bits in columns `0, 1, 3, 4`. -/
def wpar (z : BitString (5 * 2)) : Bool := (z col0 ^^ z col1) ^^ (z col3 ^^ z col4)

/-- **The amplitude of the instance.** It is `0` on the odd coset and, up to a sign,
`h ^ 13 * 4 = 1 / 16` on the even one. -/
theorem applyGates_pathGates (z : BitString (5 * 2)) :
    applyGates pathGates (allZeroState (5 * 2)) z
      = if wpar z = true then 0 else hadamardScale ^ 13 * 4 * sgn ((z col0 ^^ z col1) && z col2) := by
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := col_ne
  show applyGate (Gate.H col1) (applyGate (Gate.H col2) (applyGate (Gate.H col3)
      (applyGates firstBlock (allZeroState (5 * 2))))) z = _
  simp only [applyH_sgn]
  have eU1 : ∀ b : Bool, Function.update z col1 b col2 = z col2 := by
    intro b
    simp [Function.update, Ne.symm h12]
  have eU2 : ∀ b b1 : Bool,
      Function.update (Function.update z col1 b) col2 b1 col3 = z col3 := by
    intro b b1
    simp [Function.update, Ne.symm h23, Ne.symm h13]
  have eU3 : ∀ b b1 b2 : Bool,
      applyGates firstBlock (allZeroState (5 * 2))
          (Function.update (Function.update (Function.update z col1 b) col2 b1) col3 b2)
        = hadamardScale ^ 10 * sgn (((z col0 && b) ^^ (b && b1)) ^^ ((b1 && b2) ^^ (b2 && z col4))) := by
    intro b b1 b2
    exact applyGates_firstBlock _
  simp only [eU1, eU2, eU3, pull_const]
  have hc : ∀ S : ℂ, hadamardScale * (hadamardScale * (hadamardScale * (hadamardScale ^ 10 * S)))
      = hadamardScale ^ 13 * S := fun S => by ring
  rw [hc, flatten, triple_sum_flat]
  by_cases hp : wpar z = true
  · have hp' : ((z col0 ^^ z col1) ^^ (z col3 ^^ z col4)) = true := hp
    rw [ite_eq_left hp', ite_eq_left hp, mul_zero]
  · have hp' : ¬ (((z col0 ^^ z col1) ^^ (z col3 ^^ z col4)) = true) := hp
    rw [ite_eq_right hp', ite_eq_right hp]
    ring
/-! ### The instance as a gate list of the class -/

/-- Two controlled-`Z` gates commute: both only change signs. -/
lemma cz_comm {n : ℕ} (i j k l : Fin n) (ψ : State n) :
    applyGate (Gate.CZ i j) (applyGate (Gate.CZ k l) ψ)
      = applyGate (Gate.CZ k l) (applyGate (Gate.CZ i j) ψ) := by
  funext x
  simp only [applyCZ_sgn]
  ring

/-- The block applied last: Hadamards on the three middle sites of row 0, then the two
controlled-`Z` gates between odd columns. -/
def oddBlock : List (Gate (5 * 2)) :=
  [Gate.H col1, Gate.H col2, Gate.H col3, Gate.CZ col1 col2, Gate.CZ col3 col4]

/-- The block applied first: the two controlled-`Z` gates between even columns, then Hadamards on
every site. -/
def evenBlock : List (Gate (5 * 2)) :=
  [Gate.CZ col0 col1, Gate.CZ col2 col3] ++ (Finset.univ : Finset (Fin (5 * 2))).toList.map (Gate.H)

/-- **The instance of the depth-3 class**: the odd block, an empty vertical block, the even block. -/
def instanceGates : List (Gate (5 * 2)) := oddBlock ++ [] ++ evenBlock

/-- Moving the two odd controlled-`Z` gates in front of the even ones does not change the circuit. -/
lemma hswap : ∀ ψ : State (5 * 2),
    applyGates (Gate.CZ col1 col2 :: Gate.CZ col3 col4 ::
      (Gate.CZ col0 col1 :: Gate.CZ col2 col3 ::
        (Finset.univ : Finset (Fin (5 * 2))).toList.map (Gate.H))) ψ = applyGates firstBlock ψ := by
  intro ψ
  show applyGate (Gate.CZ col1 col2) (applyGate (Gate.CZ col3 col4) (applyGate (Gate.CZ col0 col1)
      (applyGate (Gate.CZ col2 col3) (applyGates ((Finset.univ : Finset (Fin (5 * 2))).toList.map (Gate.H)) ψ))))
      = applyGate (Gate.CZ col0 col1) (applyGate (Gate.CZ col2 col3) (applyGate (Gate.CZ col1 col2)
        (applyGate (Gate.CZ col3 col4) (applyGates ((Finset.univ : Finset (Fin (5 * 2))).toList.map (Gate.H)) ψ))))
  conv_lhs =>
    rw [cz_comm col1 col2 col3 col4, cz_comm col1 col2 col0 col1, cz_comm col1 col2 col2 col3,
      cz_comm col3 col4 col0 col1, cz_comm col3 col4 col2 col3, cz_comm col3 col4 col1 col2]

/-- **The amplitude of the instance.** It is `0` on the odd coset and, up to a sign,
`h ^ 13 * 4 = 1 / 16` on the even one. -/
theorem applyGates_instanceGates (z : BitString (5 * 2)) :
    applyGates instanceGates (allZeroState (5 * 2)) z
      = if wpar z = true then 0 else hadamardScale ^ 13 * 4 * sgn ((z col0 ^^ z col1) && z col2) := by
  have h1 : applyGates instanceGates (allZeroState (5 * 2))
      = applyGates pathGates (allZeroState (5 * 2)) := by
    show applyGate (Gate.H col1) (applyGate (Gate.H col2) (applyGate (Gate.H col3)
        (applyGates (Gate.CZ col1 col2 :: Gate.CZ col3 col4 ::
          (Gate.CZ col0 col1 :: Gate.CZ col2 col3 ::
            (Finset.univ : Finset (Fin (5 * 2))).toList.map (Gate.H))) (allZeroState (5 * 2)))))
      = _
    rw [hswap]
    rfl
  rw [h1, applyGates_pathGates]

/-! ### The outcome distribution of the instance -/

/-- The sites that carry the parity: row 0 in the columns `0, 1, 3, 4`. -/
def V : Finset (Fin (5 * 2)) := {col0, col1, col3, col4}

/-- The weight of a site: `1` on `V`, `0` elsewhere. -/
def wt (k : Fin (5 * 2)) : ℕ := if k ∈ V then 1 else 0

/-- The weighted weight of a string. -/
def WN (z : BitString (5 * 2)) : ℕ := ∑ k ∈ V, (z k).toNat

/-- The sites outside a region. -/
abbrev complSites (T : Finset (Fin (5 * 2))) : Type :=
  ↥(Finset.univ.filter (fun q : Fin (5 * 2) => q ∉ T))

lemma WN_eq (z : BitString (5 * 2)) :
    WN z = (z col0).toNat + (z col1).toNat + (z col3).toNat + (z col4).toNat := by
  obtain ⟨c01, c02, c03, c04, c12, c13, c14, c23, c24, c34⟩ := col_ne
  have h01 : col0 ∉ ({col1, col3, col4} : Finset (Fin (5 * 2))) := by simp [c01, c03, c04]
  have h13 : col1 ∉ ({col3, col4} : Finset (Fin (5 * 2))) := by simp [c13, c14]
  have h34 : col3 ∉ ({col4} : Finset (Fin (5 * 2))) := by simp [c34]
  unfold WN V
  rw [Finset.sum_insert h01, Finset.sum_insert h13, Finset.sum_insert h34, Finset.sum_singleton]
  omega

/-- Parity of four bits: the sum of their values is even iff their xor is false. -/
lemma mod_two_iff (b0 b1 b3 b4 : Bool) :
    (b0.toNat + b1.toNat + b3.toNat + b4.toNat) % 2 = 0 ↔ ((b0 ^^ b1) ^^ (b3 ^^ b4)) = false := by
  revert b0 b1 b3 b4
  decide

/-- The weighted weight is even exactly off the odd coset. -/
lemma WN_mod_two (z : BitString (5 * 2)) : WN z % 2 = 0 ↔ wpar z = false := by
  rw [WN_eq]
  unfold wpar
  exact mod_two_iff _ _ _ _

/-- The weighted weight as a sum over all sites. -/
lemma WN_eq_sum (z : BitString (5 * 2)) : WN z = ∑ k, wt k * (z k).toNat := by
  have e1 : (∑ k, wt k * (z k).toNat) = ∑ k, if k ∈ V then (z k).toNat else 0 :=
    Finset.sum_congr rfl (fun k _ => by by_cases hk : k ∈ V <;> simp [wt, hk])
  have hV : V = Finset.univ.filter (fun k : Fin (5 * 2) => k ∈ V) := by
    ext k
    simp
  unfold WN
  rw [hV, Finset.sum_filter]
  exact e1.symm

/-- The squared modulus of a power. -/
lemma normSq_pow (x : ℂ) (n : ℕ) : Complex.normSq (x ^ n) = Complex.normSq x ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Complex.normSq_mul, ih, pow_succ]

lemma normSq_hadamardScale : Complex.normSq hadamardScale = 1 / 2 := by
  have hh : hadamardScale = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := rfl
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [hh, Complex.normSq_ofReal, ← mul_inv, hs]
  norm_num

/-- The squared modulus of the amplitude on the even coset. -/
lemma normSq_instance (b : Bool) :
    Complex.normSq (hadamardScale ^ 13 * 4 * sgn b) = 1 / 512 := by
  rw [Complex.normSq_mul, Complex.normSq_mul, normSq_pow, normSq_hadamardScale,
    show (4 : ℂ) = ((4 : ℝ) : ℂ) from rfl, Complex.normSq_ofReal]
  cases b <;> simp [sgn] <;> norm_num

/-- The outcome distribution of the instance in the computational basis. -/
noncomputable def instanceProb : Prob (5 * 2) :=
  genProb (applyGates instanceGates (allZeroState (5 * 2)))

/-- **The outcome distribution of the instance**: uniform on the even coset, which has `512` strings,
and `0` on the odd one. -/
lemma instanceProb_apply (z : BitString (5 * 2)) :
    instanceProb z = if wpar z = true then 0 else 1 / 512 := by
  unfold instanceProb genProb
  rw [applyGates_instanceGates]
  split_ifs with hp
  · simp
  · exact normSq_instance _

/-- Splitting the weighted weight of a glued string into the part fixed by `a` and the part carried by
the completion `c`. -/
lemma WN_glueBits (T : Finset (Fin (5 * 2))) (a : ↥T → Bool) (c : ComplAssign T) :
    WN (glueBits T a c)
      = (∑ k ∈ V, if k ∈ T then (glueBits T a (fun _ => false) k).toNat else 0) +
        ∑ q : complSites T, wt q.val * (c q).toNat := by
  unfold WN
  have hA : ∀ k ∈ V,
      (glueBits T a c k).toNat
        = (if k ∈ T then (glueBits T a (fun _ => false) k).toNat else 0) +
          (if k ∈ T then 0 else (glueBits T (fun _ => false) c k).toNat) := by
    intro k hk
    by_cases hkT : k ∈ T
    · simp [hkT, glueBits]
    · simp [hkT, glueBits]
  rw [Finset.sum_congr rfl hA, Finset.sum_add_distrib]
  have e3 : ∀ k ∈ V, (if k ∈ T then (0 : ℕ) else (glueBits T (fun _ => false) c k).toNat)
      = if (¬ k ∈ T) then (glueBits T (fun _ => false) c k).toNat else 0 := by
    intro k hk
    by_cases hkT : k ∈ T <;> simp [hkT]
  rw [Finset.sum_congr rfl e3, ← Finset.sum_filter, ← Finset.sum_filter]
  have e4 : (∑ q : complSites T, wt q.val * (c q).toNat)
      = ∑ k ∈ Finset.univ.filter (fun q : Fin (5 * 2) => q ∉ T),
          wt k * (glueBits T (fun _ => false) c k).toNat := by
    have e4a : ∀ q : complSites T, wt q.val * (c q).toNat
        = wt q.val * (glueBits T (fun _ => false) c q.val).toNat := by
      intro q
      rw [glueBits, dite_eq_right (mem_complFilter.mp q.2)]
    have e4b : (∑ q : complSites T, wt q.val * (glueBits T (fun _ => false) c q.val).toNat)
        = ∑ k ∈ Finset.univ.filter (fun q : Fin (5 * 2) => q ∉ T),
            wt k * (glueBits T (fun _ => false) c k).toNat :=
      Finset.sum_coe_sort _ (fun k => wt k * (glueBits T (fun _ => false) c k).toNat)
    rw [Finset.sum_congr rfl (fun q _ => e4a q)]
    exact e4b
  rw [e4]
  have e5 : ∀ k ∈ Finset.univ.filter (fun q : Fin (5 * 2) => q ∉ T),
      wt k * (glueBits T (fun _ => false) c k).toNat
        = if k ∈ V then (glueBits T (fun _ => false) c k).toNat else 0 := by
    intro k hk
    unfold wt
    by_cases hkV : k ∈ V <;> simp [hkV]
  rw [Finset.sum_congr rfl e5, ← Finset.sum_filter]
  have hf : V.filter (fun k => k ∉ T)
      = (Finset.univ.filter (fun q : Fin (5 * 2) => q ∉ T)).filter (fun k => k ∈ V) := by
    ext k
    simp [Finset.filter_filter, and_comm]
  rw [hf]

/-- The number of completions of a region. -/
lemma card_compl (T : Finset (Fin (5 * 2))) :
    ((Finset.univ.filter (fun q : Fin (5 * 2) => q ∉ T)).card) = 10 - T.card := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (5 * 2)))) (p := fun i => i ∈ T)
  have hf1 : ((Finset.univ : Finset (Fin (5 * 2))).filter (fun i => i ∈ T)) = T := by
    ext i
    simp
  rw [hf1] at h1
  rw [Finset.card_univ, Fintype.card_fin] at h1
  norm_num at h1
  omega

/-- **Marginals of the instance on a region whose complement meets `V` are uniform.** -/
lemma marginal_instanceProb (T : Finset (Fin (5 * 2))) (hq : ∃ q ∈ V, q ∉ T) (a : ↥T → Bool) :
    marginal instanceProb T a = ((2 ^ T.card : ℕ) : ℝ)⁻¹ := by
  obtain ⟨q, hqV, hqT⟩ := hq
  have hmem : q ∈ Finset.univ.filter (fun r : Fin (5 * 2) => r ∉ T) := mem_complFilter.mpr hqT
  have hne : Nonempty (complSites T) := ⟨⟨q, hmem⟩⟩
  have hodd : ∃ r : complSites T, wt r.val * (true : Bool).toNat % 2 = 1 :=
    ⟨⟨q, hmem⟩, by simp [wt, hqV]⟩
  unfold marginal
  have hterm : ∀ c : ComplAssign T,
      instanceProb (glueBits T a c)
        = (1 / 512) * (if ((∑ k ∈ V, if k ∈ T then (glueBits T a (fun _ => false) k).toNat else 0) +
            (∑ q : complSites T, wt q.val * (c q).toNat)) % 2 = 0 then 1 else 0) := by
    intro c
    rw [instanceProb_apply]
    by_cases hp : ((∑ k ∈ V, if k ∈ T then (glueBits T a (fun _ => false) k).toNat else 0) +
        (∑ q : complSites T, wt q.val * (c q).toNat)) % 2 = 0
    · have hpar : wpar (glueBits T a c) = false := by
        refine (WN_mod_two _).mp ?_
        rw [WN_glueBits]
        exact hp
      have h2 : ¬ (wpar (glueBits T a c) = true) := by
        rw [hpar]
        simp
      rw [ite_eq_right h2, ite_eq_left hp, mul_one]
    · have hpar : ¬ (wpar (glueBits T a c) = false) := by
        intro h
        rw [← WN_mod_two, WN_glueBits] at h
        exact hp h
      have h2 : wpar (glueBits T a c) = true := by
        cases hw : wpar (glueBits T a c) with
        | true => rfl
        | false => exact absurd hw hpar
      rw [ite_eq_left h2, ite_eq_right hp]
      ring
  calc (∑ c : ComplAssign T, instanceProb (glueBits T a c))
      = (1 / 512) * (∑ c : ComplAssign T,
          (if ((∑ k ∈ V, if k ∈ T then (glueBits T a (fun _ => false) k).toNat else 0) +
            (∑ q : complSites T, wt q.val * (c q).toNat)) % 2 = 0 then 1 else 0)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun c _ => hterm c)
    _ = (1 / 512) * ((2 ^ (Fintype.card (complSites T) - 1) : ℕ) : ℝ) := by
      have e6 := sum_indicator_even (ι := complSites T) hne (fun r b => wt r.val * b.toNat)
        (fun r => by simp [wt])
        (∑ k ∈ V, if k ∈ T then (glueBits T a (fun _ => false) k).toNat else 0) hodd
      show (1 / 512) * (∑ c : complSites T → Bool, _) = _
      rw [e6]
    _ = ((2 ^ T.card : ℕ) : ℝ)⁻¹ := by
      have hc : Fintype.card (complSites T) = 10 - T.card :=
        (Fintype.card_coe (Finset.univ.filter (fun q : Fin (5 * 2) => q ∉ T))).trans (card_compl T)
      rw [hc]
      have hle : T.card ≤ 9 := by
        have h1 : T.card ≤ (Finset.univ.erase q).card :=
          Finset.card_le_card (fun k hk => by
            rw [Finset.mem_erase]
            exact ⟨fun h => hqT (h ▸ hk), Finset.mem_univ k⟩)
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
        norm_num at h1
        exact h1
      have h1 : (2 ^ (10 - T.card - 1) : ℕ) * 2 ^ T.card = 2 ^ 9 := by
        rw [← pow_add]
        congr 1
        omega
      push_cast
      have h2 : (2 : ℝ) ^ (10 - T.card - 1) * 2 ^ T.card = 2 ^ 9 := by
        exact_mod_cast h1
      refine eq_inv_of_mul_eq_one_right ?_
      have h3 : (2 : ℝ) ^ T.card * ((1 / 512) * 2 ^ (10 - T.card - 1))
          = (1 / 512) * (2 ^ (10 - T.card - 1) * 2 ^ T.card) := by ring
      rw [h3, h2]
      norm_num
/-! ### The entropies -/

/-- **The entropy of a region whose complement meets `V`**: `card * log 2`, the entropy of the uniform
distribution on its `2 ^ card` assignments. -/
lemma regionEntropy_instanceProb (T : Finset (Fin (5 * 2))) (hq : ∃ q ∈ V, q ∉ T) :
    regionEntropy instanceProb T = (T.card : ℝ) * Real.log 2 := by
  unfold regionEntropy
  have hm : marginal instanceProb T = fun _ => ((2 ^ T.card : ℕ) : ℝ)⁻¹ :=
    funext (marginal_instanceProb T hq)
  rw [hm]
  have h := shannonEntropy_uniform (α := ↥T → Bool) (card_bool_fun T)
  simpa using h

/-- The even coset has `512` strings. -/
lemma sum_instanceProb_indicator :
    (∑ z : BitString (5 * 2), (if wpar z = true then (0 : ℝ) else 1)) = 512 := by
  have e : ∀ z : BitString (5 * 2), (if wpar z = true then (0 : ℝ) else 1)
      = (if (∑ r, wt r * (z r).toNat) % 2 = 0 then 1 else 0) := by
    intro z
    rw [← WN_eq_sum]
    by_cases h1 : wpar z = true <;> by_cases h2 : WN z % 2 = 0
    · have h3 := (WN_mod_two z).mp h2
      rw [h1] at h3
      exact absurd h3 (by simp)
    · rw [ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right h1, ite_eq_left h2]
    · exfalso
      cases hw : wpar z with
      | true => exact h1 hw
      | false => exact h2 ((WN_mod_two z).mpr hw)
  rw [Finset.sum_congr rfl (fun z _ => e z)]
  have hne : Nonempty (Fin (5 * 2)) := ⟨⟨0, by omega⟩⟩
  have h := sum_indicator_even_zero (ι := Fin (5 * 2)) hne
    (fun r b => wt r * (b : Bool).toNat) (fun r => by simp [wt]) ⟨col0, by simp [wt, V]⟩
  rw [h]
  simp only [Fintype.card_fin]
  norm_num

/-- **The entropy of the whole system is `9 * log 2`**: the distribution is uniform on `512` strings. -/
lemma regionEntropy_instanceProb_univ :
    regionEntropy instanceProb (Finset.univ : Finset (Fin (5 * 2))) = 9 * Real.log 2 := by
  rw [regionEntropy_univ]
  unfold shannonEntropy
  have hterm : ∀ z : BitString (5 * 2), instanceProb z * Real.log (instanceProb z)
      = (1 / 512) * Real.log (1 / 512) * (if wpar z = true then 0 else 1) := by
    intro z
    rw [instanceProb_apply]
    split_ifs with hp <;> simp
  rw [Finset.sum_congr rfl (fun z _ => hterm z), ← Finset.mul_sum, sum_instanceProb_indicator]
  have hlog : Real.log (1 / 512) = -(9 * Real.log 2) := by
    rw [one_div, Real.log_inv]
    congr 1
    have h512 : (512 : ℝ) = (2 : ℝ) ^ 9 := by norm_num
    rw [h512, Real.log_pow]
    norm_num
  rw [hlog]
  ring

/-! ### The two mutual informations -/

/-- The left end site: row 0, column 0. -/
def endL : Finset (Fin (5 * 2)) := {col0}

/-- The right end site: row 0, column 4. -/
def endR : Finset (Fin (5 * 2)) := {col4}

/-- The eight other sites. -/
def middle : Finset (Fin (5 * 2)) := (Finset.univ.erase col0).erase col4

lemma col1_mem_V : col1 ∈ V :=
  Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))

lemma col0_mem_V : col0 ∈ V := Finset.mem_insert.mpr (Or.inl rfl)

lemma ne_symm_mem {a b : Fin (5 * 2)} (h : a ≠ b) : b ≠ a := fun hb => h hb.symm

lemma c14 : col1 ≠ col4 := col_ne.2.2.2.2.2.2.1

lemma col1_not_mem_endL : col1 ∉ endL := by
  rw [endL, Finset.mem_singleton]
  exact ne_symm_mem col_ne.1

lemma col1_not_mem_endR : col1 ∉ endR := by
  rw [endR, Finset.mem_singleton]
  exact c14

lemma col1_not_mem_endL_endR : col1 ∉ endL ∪ endR := by
  rw [Finset.mem_union]
  exact fun h => h.elim col1_not_mem_endL col1_not_mem_endR

lemma col4_mem_V : col4 ∈ V := by
  simp [V]

lemma col0_not_mem_middle : col0 ∉ middle := by
  rw [middle, Finset.mem_erase, Finset.mem_erase]
  exact fun h => h.2.1 rfl

lemma endL_union_middle : endL ∪ middle = Finset.univ.erase col4 := by
  have hc : (Finset.univ.erase col0).erase col4 = (Finset.univ.erase col4).erase col0 := by
    ext k
    simp [and_comm]
  rw [endL, middle, Finset.singleton_union, hc,
    Finset.insert_erase (Finset.mem_erase.mpr ⟨col_ne.2.2.2.1, Finset.mem_univ _⟩)]

lemma middle_union_endR : middle ∪ endR = Finset.univ.erase col0 := by
  rw [endR, middle, Finset.union_singleton,
    Finset.insert_erase (Finset.mem_erase.mpr ⟨ne_symm_mem col_ne.2.2.2.1, Finset.mem_univ _⟩)]

lemma endL_union_middle_union_endR : endL ∪ middle ∪ endR = Finset.univ := by
  rw [endL_union_middle, endR, Finset.union_singleton, Finset.insert_erase (Finset.mem_univ _)]

lemma card_middle : middle.card = 8 := by
  rw [middle,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne_symm_mem col_ne.2.2.2.1, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- **The unconditional mutual information of the two end sites is `0`.** -/
theorem instanceGates_cmi_endpoints :
    classicalCMI instanceProb endL ∅ endR = 0 := by
  unfold classicalCMI
  simp only [Finset.union_empty, Finset.empty_union]
  rw [regionEntropy_instanceProb endL ⟨col1, col1_mem_V, col1_not_mem_endL⟩,
    regionEntropy_instanceProb endR ⟨col1, col1_mem_V, col1_not_mem_endR⟩,
    regionEntropy_instanceProb (∅ : Finset (Fin (5 * 2))) ⟨col0, col0_mem_V, by simp⟩,
    regionEntropy_instanceProb (endL ∪ endR) ⟨col1, col1_mem_V, col1_not_mem_endL_endR⟩]
  have hc : (endL ∪ endR).card = 2 := by
    have hne : col0 ∉ ({col4} : Finset (Fin (5 * 2))) := by
      simp only [Finset.mem_singleton]
      exact col_ne.2.2.2.1
    rw [endL, endR, Finset.singleton_union, Finset.card_insert_of_notMem hne]
    simp
  rw [hc]
  simp only [endL, endR, Finset.card_singleton, Finset.card_empty]
  ring

/-- **The conditional mutual information of the two end sites given all other sites is `log 2`**, one
bit: factorisation holds unconditionally and fails after conditioning. -/
theorem instanceGates_cmi_endpoints_given_rest :
    classicalCMI instanceProb endL middle endR = Real.log 2 := by
  unfold classicalCMI
  rw [endL_union_middle_union_endR, endL_union_middle, middle_union_endR,
    regionEntropy_instanceProb (Finset.univ.erase col4) ⟨col4, col4_mem_V, by simp⟩,
    regionEntropy_instanceProb (Finset.univ.erase col0) ⟨col0, col0_mem_V, by simp⟩,
    regionEntropy_instanceProb middle ⟨col0, col0_mem_V, col0_not_mem_middle⟩,
    regionEntropy_instanceProb_univ]
  simp only [card_middle, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]
  norm_num
  ring

/-! ### The instance belongs to the depth-3 class -/

/-- **The instance is a gate list of the depth-3 class** on the `2 × 5` strip. -/
theorem instanceGates_isP40 : IsP40Gates (W := 5) instanceGates := by
  refine ⟨oddBlock, [], evenBlock, ?_, ?_, ?_, ?_⟩
  · simp [instanceGates]
  · intro g hg
    have h5 : g = Gate.H col1 ∨ g = Gate.H col2 ∨ g = Gate.H col3 ∨ g = Gate.CZ col1 col2 ∨
        g = Gate.CZ col3 col4 := by
      simpa [oddBlock] using hg
    rcases h5 with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr trivial
    · exact Or.inr trivial
    · exact Or.inr trivial
    · exact Or.inl ⟨1, by omega, by omega, 0, 0, by decide, rfl⟩
    · exact Or.inl ⟨3, by omega, by omega, 0, 0, by decide, rfl⟩
  · intro g hg
    simp at hg
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · have h3 : g = Gate.CZ col0 col1 ∨ g = Gate.CZ col2 col3 := by
        simpa using h
      rcases h3 with rfl | rfl
      · exact Or.inl ⟨0, by omega, by omega, 0, 0, by decide, rfl⟩
      · exact Or.inl ⟨2, by omega, by omega, 0, 0, by decide, rfl⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact Or.inr trivial

end
