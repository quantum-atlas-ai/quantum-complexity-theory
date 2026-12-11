/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.LightconeSingleSite
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.122: the literal distance-3 statement is false (an exact counterexample)

The source states that single-site correlations of the depth-3 `H, V, H` strip circuit factorise at column
distance `≥ 3`, and corrects itself: the distance-3 `ZZ` term is measured at `2.61 × 10^-2`, so exact
factorisation only holds from distance `≥ 4` (formalised in `LightconeSingleSite.lean`).  The measured value
was the only evidence.  This module gives an **exact, formal** counterexample.

Why distance 3 fails.  The backward cone of a site in an even column `c` stays in `{c-2, …, c+1}`, but for an
odd column it stays in `{c-1, …, c+2}`.  So the cones of a site in column `1` and a site in column `4` meet in
columns `2` and `3`, and nothing forces factorisation.

The example, on the `5 × 2` strip, with every `CZ` edge of the three layers present and only Hadamard gates:

* initial state `|0⟩`;
* `L₀`: Hadamard on `(2,0)` and on `(3,0)`;  `L₁`: Hadamard on `(3,0)`;
* `L₂`, `L₃`: Hadamard on `(1,0)` and on `(4,0)`.

So the `H₀` edge `(2,0)(3,0)` turns the two sites into the Bell pair `(|00⟩ + |11⟩)/√2`; the last `H₁` layer
and the two final Hadamard layers transfer it onto `(1,0)` and `(4,0)`.  The output is the four-qubit GHZ
state `(|0000⟩ + |1111⟩)/√2` on the sites `(1,0), (2,0), (3,0), (4,0)`, every other site being `|0⟩`.
Hence `⟨Z_(1,0) Z_(4,0)⟩ = 1` while `⟨Z_(1,0)⟩ = ⟨Z_(4,0)⟩ = 0`: the connected `ZZ` correlation at column
distance 3 equals 1.

**How it is proved.**  Only four sites are ever touched.  `embed φ` extends a state `φ` of these four sites by
`|0⟩` on the other six; a gate on one of the four sites commutes with `embed` (`embed_apply1q`,
`embed_applyCZ`), and a `CZ` with an endpoint outside the four acts trivially (`embed_applyCZ_inactive`).  So
the ten-qubit output is `embed` of the output of a four-qubit circuit, which is computed exactly, stage by
stage, on its sixteen basis strings (`state1` to `state5`, then `smallFinal`); the only arithmetic fact
needed is
`hadamardScale ^ 2 = 1/2`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.LightconeDistanceThree

open scoped BigOperators _root_.Matrix
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.ConeSeparation
open QuantumComplexityTheory.Shallow2DBoundary.LightconeSingleSite

noncomputable section

/-! ### The four active sites -/

/-- The sites `(1,0), (2,0), (3,0), (4,0)` of the `5 × 2` strip, as the qubits `0, 1, 2, 3`. -/
def idx : Fin 4 → Fin (5 * 2) := ![2, 4, 6, 8]

/-- A site that the example never touches: row `1`, or column `0`. -/
def Inactive (q : Fin (5 * 2)) : Prop := q.val % 2 = 1 ∨ q.val = 0

instance : DecidablePred Inactive := fun q => by unfold Inactive; infer_instance

@[simp] lemma idx_zero : idx 0 = 2 := rfl
@[simp] lemma idx_one : idx 1 = 4 := rfl
@[simp] lemma idx_two : idx 2 = 6 := rfl
@[simp] lemma idx_three : idx 3 = 8 := rfl

lemma inactive_iff (q : Fin (5 * 2)) : (∀ k, idx k ≠ q) ↔ Inactive q := by
  fin_cases q <;> decide

lemma injective_idx : Function.Injective idx := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [idx]

/-- A state of the four active sites, extended by `|0⟩` on the other six sites. -/
def embed (φ : State 4) : State (5 * 2) :=
  fun x => if ∀ q, Inactive q → x q = false then φ (fun k => x (idx k)) else 0

lemma embed_update_pos (φ : State 4) {x : BitString (5 * 2)} (k : Fin 4) (b : Bool)
    (h : ∀ q, Inactive q → x q = false) :
    embed φ (Function.update x (idx k) b) = φ (Function.update (fun k => x (idx k)) k b) := by
  unfold embed
  rw [ite_eq_left (fun q hq => by
    rw [Function.update_of_ne (fun hcon => (inactive_iff q).mpr hq k hcon.symm)]
    exact h q hq)]
  congr 1
  funext k'
  by_cases hk' : k' = k
  · subst hk'
    simp
  · have hne : idx k' ≠ idx k := fun hcon => hk' (injective_idx hcon)
    rw [Function.update_of_ne hne, Function.update_of_ne hk']

lemma embed_update_neg (φ : State 4) {x : BitString (5 * 2)} (k : Fin 4) (b : Bool)
    (h : ¬ ∀ q, Inactive q → x q = false) : embed φ (Function.update x (idx k) b) = 0 := by
  unfold embed
  rw [ite_eq_right (fun hall => h (fun q hq => by
    have hq' := hall q hq
    rw [Function.update_of_ne (fun hcon => (inactive_iff q).mpr hq k hcon.symm)] at hq'
    exact hq'))]

/-! ### Gates commute with the embedding -/

lemma embed_apply1q (U : Matrix2) (k : Fin 4) (φ : State 4) :
    apply1q U (idx k) (embed φ) = embed (apply1q U k φ) := by
  funext x
  by_cases h : ∀ q, Inactive q → x q = false
  · unfold apply1q
    simp only [embed_update_pos φ k _ h]
    unfold embed
    rw [ite_eq_left h]
  · unfold apply1q
    simp only [embed_update_neg φ k _ h, mul_zero, Finset.sum_const_zero]
    unfold embed
    rw [ite_eq_right h]

lemma embed_applyCZ (k l : Fin 4) (φ : State 4) :
    applyCZ (idx k) (idx l) (embed φ) = embed (applyCZ k l φ) := by
  funext x
  by_cases h : ∀ q, Inactive q → x q = false
  · simp only [applyCZ, embed, ite_eq_left h]
  · simp only [applyCZ, embed, ite_eq_right h, neg_zero, ite_self]

lemma embed_applyCZ_inactive (i j : Fin (5 * 2)) (φ : State 4) (h : Inactive i ∨ Inactive j) :
    applyCZ i j (embed φ) = embed φ := by
  funext x
  by_cases hx : ∀ q, Inactive q → x q = false
  · by_cases hc : x i = true ∧ x j = true
    · rcases h with h | h
      · rw [hx i h] at hc
        exact Bool.noConfusion hc.1
      · rw [hx j h] at hc
        exact Bool.noConfusion hc.2
    · simp only [applyCZ, embed, ite_eq_right hc, ite_eq_left hx]
  · simp only [applyCZ, embed, ite_eq_right hx, neg_zero, ite_self]

@[simp] lemma embed_applyGate_H (k : Fin 4) (φ : State 4) :
    applyGate (Gate.H (idx k)) (embed φ) = embed (applyGate (Gate.H k) φ) :=
  embed_apply1q hadamard k φ

@[simp] lemma embed_applyGate_CZ (k l : Fin 4) (φ : State 4) :
    applyGate (Gate.CZ (idx k) (idx l)) (embed φ) = embed (applyGate (Gate.CZ k l) φ) :=
  embed_applyCZ k l φ

lemma embed_applyGate_CZ_inactive (i j : Fin (5 * 2)) (φ : State 4) (h : Inactive i ∨ Inactive j) :
    applyGate (Gate.CZ i j) (embed φ) = embed φ :=
  embed_applyCZ_inactive i j φ h

/-! ### The circuits -/

/-- The four-qubit circuit on the active sites (the head is the last gate applied). -/
def smallCircuit : List (Gate 4) :=
  [Gate.H 0, Gate.H 3, Gate.CZ 0 1, Gate.CZ 2 3, Gate.H 0, Gate.H 3, Gate.H 2, Gate.CZ 1 2,
    Gate.H 1, Gate.H 2]

/-- The example: the depth-3 circuit of the `5 × 2` strip with all its `CZ` edges and Hadamard gates on
`(2,0)`, `(3,0)`, `(1,0)`, `(4,0)`.  The order of application is from the end of the list:
`L₀`, `H₀`, `V`, `L₁`, `L₂`, `H₁`, `L₃`. -/
def exampleGates : List (Gate (5 * 2)) :=
  [Gate.H (idx 0), Gate.H (idx 3), Gate.CZ (idx 0) (idx 1), Gate.CZ 3 5, Gate.CZ (idx 2) (idx 3),
    Gate.CZ 7 9, Gate.H (idx 0), Gate.H (idx 3),
    Gate.H (idx 2), Gate.CZ 0 1, Gate.CZ 2 3, Gate.CZ 4 5, Gate.CZ 6 7, Gate.CZ 8 9,
    Gate.CZ 0 2, Gate.CZ 1 3, Gate.CZ (idx 1) (idx 2), Gate.CZ 5 7, Gate.H (idx 1), Gate.H (idx 2)]

/-- The three blocks of the example: `H₁`-block, `V`-block, `H₀`-block, with the one-qubit gates. -/
lemma exampleGates_blocks :
    exampleGates =
      [Gate.H (idx 0), Gate.H (idx 3), Gate.CZ (idx 0) (idx 1), Gate.CZ 3 5, Gate.CZ (idx 2) (idx 3),
        Gate.CZ 7 9, Gate.H (idx 0), Gate.H (idx 3)] ++
      [Gate.H (idx 2), Gate.CZ 0 1, Gate.CZ 2 3, Gate.CZ 4 5, Gate.CZ 6 7, Gate.CZ 8 9] ++
      [Gate.CZ 0 2, Gate.CZ 1 3, Gate.CZ (idx 1) (idx 2), Gate.CZ 5 7, Gate.H (idx 1), Gate.H (idx 2)] := rfl

/-- The value of a site of the `5 × 2` strip. -/
lemma site_val (c : Fin 5) (h : Fin 2) : (site 5 c h : Fin (5 * 2)) = ⟨h.val + 2 * c.val, by omega⟩ := rfl

/-- A horizontal gate, given by the values of its endpoints. -/
lemma isHGate_of_val {p w : ℕ} (hp : w % 2 = p) (hw : w < 5) (hw1 : w + 1 < 5) (h1 h2 : Fin 2)
    (i j : Fin (5 * 2)) (hi : i = site 5 ⟨w, hw⟩ h1) (hj : j = site 5 ⟨w + 1, hw1⟩ h2) :
    IsHGate (W := 5) p (Gate.CZ i j) := ⟨w, hw, hw1, h1, h2, hp, by rw [hi, hj]⟩

/-- A vertical gate, given by the values of its endpoints. -/
lemma isVGate_of_val {w : ℕ} (hw : w < 5) (h1 h2 : Fin 2) (i j : Fin (5 * 2))
    (hi : i = site 5 ⟨w, hw⟩ h1) (hj : j = site 5 ⟨w, hw⟩ h2) :
    IsVGate (W := 5) (Gate.CZ i j) := ⟨w, hw, h1, h2, by rw [hi, hj]⟩

/-- The example belongs to the family: `IsP40Gates`. -/
theorem exampleGates_isP40 : IsP40Gates exampleGates := by
  refine ⟨_, _, _, exampleGates_blocks, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr trivial
    · exact Or.inr trivial
    · exact Or.inl (isHGate_of_val (p := 1) (w := 1) rfl (by omega) (by omega) 0 0 _ _
        (by simp [site_val]) (by simp [site_val]))
    · exact Or.inl (isHGate_of_val (p := 1) (w := 1) rfl (by omega) (by omega) 1 1 _ _
        (by simp [site_val]) (by simp [site_val]))
    · exact Or.inl (isHGate_of_val (p := 1) (w := 3) rfl (by omega) (by omega) 0 0 _ _
        (by simp [site_val]) (by simp [site_val]))
    · exact Or.inl (isHGate_of_val (p := 1) (w := 3) rfl (by omega) (by omega) 1 1 _ _
        (by simp [site_val]) (by simp [site_val]))
    · exact Or.inr trivial
    · exact Or.inr trivial
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr trivial
    · exact Or.inl (isVGate_of_val (w := 0) (by omega) 0 1 _ _ (by simp [site_val]) (by simp [site_val]))
    · exact Or.inl (isVGate_of_val (w := 1) (by omega) 0 1 _ _ (by simp [site_val]) (by simp [site_val]))
    · exact Or.inl (isVGate_of_val (w := 2) (by omega) 0 1 _ _ (by simp [site_val]) (by simp [site_val]))
    · exact Or.inl (isVGate_of_val (w := 3) (by omega) 0 1 _ _ (by simp [site_val]) (by simp [site_val]))
    · exact Or.inl (isVGate_of_val (w := 4) (by omega) 0 1 _ _ (by simp [site_val]) (by simp [site_val]))
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (isHGate_of_val (p := 0) (w := 0) rfl (by omega) (by omega) 0 0 _ _
        (by simp [site_val]) (by simp [site_val]))
    · exact Or.inl (isHGate_of_val (p := 0) (w := 0) rfl (by omega) (by omega) 1 1 _ _
        (by simp [site_val]) (by simp [site_val]))
    · exact Or.inl (isHGate_of_val (p := 0) (w := 2) rfl (by omega) (by omega) 0 0 _ _
        (by simp [site_val]) (by simp [site_val]))
    · exact Or.inl (isHGate_of_val (p := 0) (w := 2) rfl (by omega) (by omega) 1 1 _ _
        (by simp [site_val]) (by simp [site_val]))
    · exact Or.inr trivial
    · exact Or.inr trivial

/-- The example, cut into chunks: active gates (acting on the four sites) and trivial `CZ` gates. -/
lemma exampleGates_split :
    exampleGates =
      [Gate.H (idx 0), Gate.H (idx 3), Gate.CZ (idx 0) (idx 1)] ++ [Gate.CZ 3 5] ++
      [Gate.CZ (idx 2) (idx 3)] ++ [Gate.CZ 7 9] ++
      [Gate.H (idx 0), Gate.H (idx 3)] ++
      [Gate.H (idx 2)] ++
      [Gate.CZ 0 1, Gate.CZ 2 3, Gate.CZ 4 5, Gate.CZ 6 7, Gate.CZ 8 9] ++
      [Gate.CZ 0 2, Gate.CZ 1 3] ++
      [Gate.CZ (idx 1) (idx 2)] ++
      [Gate.CZ 5 7] ++
      [Gate.H (idx 1), Gate.H (idx 2)] := rfl

/-- **The ten-qubit circuit is the four-qubit one, embedded.** -/
lemma applyGates_example (φ : State 4) :
    applyGates exampleGates (embed φ) = embed (applyGates smallCircuit φ) := by
  rw [exampleGates_split]
  simp only [applyGates, List.foldr_append, List.foldr_cons, List.foldr_nil,
    embed_applyGate_H,
    embed_applyGate_CZ, smallCircuit,
    embed_applyGate_CZ_inactive 3 5 _ (Or.inl (by decide)),
    embed_applyGate_CZ_inactive 7 9 _ (Or.inl (by decide)),
    embed_applyGate_CZ_inactive 0 1 _ (Or.inr (by decide)),
    embed_applyGate_CZ_inactive 2 3 _ (Or.inr (by decide)),
    embed_applyGate_CZ_inactive 4 5 _ (Or.inr (by decide)),
    embed_applyGate_CZ_inactive 6 7 _ (Or.inr (by decide)),
    embed_applyGate_CZ_inactive 8 9 _ (Or.inr (by decide)),
    embed_applyGate_CZ_inactive 0 2 _ (Or.inl (by decide)),
    embed_applyGate_CZ_inactive 1 3 _ (Or.inl (by decide)),
    embed_applyGate_CZ_inactive 5 7 _ (Or.inl (by decide))]

/-! ### The four-qubit computation, stage by stage -/

lemma hadamardScale_sq : hadamardScale ^ 2 = (1 / 2 : ℂ) := by
  unfold hadamardScale
  push_cast
  rw [pow_two, ← one_div, one_div_mul_one_div, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

@[simp] lemma hs_mul_self : hadamardScale * hadamardScale = (1 / 2 : ℂ) := by
  rw [← pow_two, hadamardScale_sq]

/-- Every power of the Hadamard scale is a power of `1/2`, times at most one `hadamardScale`. -/
@[simp] lemma hs_pow_succ (n : ℕ) : hadamardScale ^ (n + 2) = (1 / 2 : ℂ) * hadamardScale ^ n := by
  rw [pow_succ, pow_succ, mul_assoc, hs_mul_self, mul_comm]

/-- The Hadamard scale is real. -/
lemma star_hadamardScale : star hadamardScale = hadamardScale := by
  unfold hadamardScale
  simp

/-- `hadamardScale ^ 3 = hadamardScale / 2`. -/
lemma hs_pow_three : hadamardScale ^ 3 = hadamardScale / 2 := by
  rw [pow_succ, pow_succ, pow_one, hs_mul_self]
  ring

/-- `hadamardScale ^ 5 = hadamardScale / 4`. -/
lemma hs_pow_five : hadamardScale ^ 5 = hadamardScale / 4 := by
  have h : hadamardScale ^ 5 = (1 / 2 : ℂ) * hadamardScale ^ 3 := hs_pow_succ 3
  rw [h, hs_pow_three]
  ring

/-- After `L₀`: Hadamard on the qubits `1` and `2`. -/
def state1 : State 4 := fun a => if a 0 = true then 0 else if a 3 = true then 0 else hadamardScale * hadamardScale

/-- After `H₀`: the `CZ` on `1` and `2`. -/
def state2 : State 4 :=
  fun a => if a 0 = true then 0 else if a 3 = true then 0 else
    hadamardScale * hadamardScale * (if a 1 = true ∧ a 2 = true then -1 else 1)

/-- After `L₁`: the Bell pair `(|00⟩ + |11⟩)/√2` on `1, 2`. -/
def state3 : State 4 :=
  fun a => if a 0 = true then 0 else if a 3 = true then 0 else hadamardScale * (if a 1 = a 2 then 1 else 0)

/-- After `L₂`: the Bell pair times `|++⟩` on `0, 3`. -/
def state4 : State 4 := fun a => hadamardScale * hadamardScale * hadamardScale * (if a 1 = a 2 then 1 else 0)

/-- After `H₁`. -/
def state5 : State 4 :=
  fun a => if a 1 = a 2 then
    (if a 1 = true then (if a 0 = a 3 then hadamardScale * hadamardScale * hadamardScale
      else -(hadamardScale * hadamardScale * hadamardScale))
    else hadamardScale * hadamardScale * hadamardScale)
  else 0

/-- After `L₃`: the GHZ state `(|0000⟩ + |1111⟩)/√2`. -/
def smallFinal : State 4 :=
  fun a => hadamardScale * (if a 0 = a 1 ∧ a 1 = a 2 ∧ a 2 = a 3 then 1 else 0)

/-- The Hadamard gate on one qubit, as a formula valid for every basis string. -/
lemma hadamard_apply {n : ℕ} (i : Fin n) (ψ : State n) (x : BitString n) :
    apply1q hadamard i ψ x =
      hadamardScale * (ψ (Function.update x i false) + (if x i then -1 else 1) * ψ (Function.update x i true)) := by
  by_cases h : x i = true
  · have hu : Function.update x i true = x := Function.update_eq_self_iff.mpr h.symm
    rw [apply1q_hadamard_of_true i ψ h]
    simp only [h, ite_true]
    rw [hu]
    ring
  · have h' : x i = false := by
      cases hx : x i with
      | false => rfl
      | true => exact absurd hx h
    have hu : Function.update x i false = x := Function.update_eq_self_iff.mpr h'.symm
    rw [apply1q_hadamard_of_false i ψ h']
    simp only [h', Bool.false_eq_true, ite_false]
    rw [hu]
    ring

/-- The `CZ` gate, as a formula valid for every basis string. -/
lemma cz_apply {n : ℕ} (i j : Fin n) (ψ : State n) (x : BitString n) :
    applyCZ i j ψ x = (if x i = true ∧ x j = true then -1 else 1) * ψ x := by
  unfold applyCZ
  split_ifs with h
  · ring
  · ring

lemma allZero_iff (a : BitString 4) :
    (∀ q : Fin 4, a q = false) ↔ a 0 = false ∧ a 1 = false ∧ a 2 = false ∧ a 3 = false := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ q
    fin_cases q <;> assumption

/-- The all-zero state, as a formula. -/
lemma allZero_apply (a : BitString 4) :
    allZeroState 4 a = if a 0 = false ∧ a 1 = false ∧ a 2 = false ∧ a 3 = false then 1 else 0 := by
  unfold allZeroState
  simp only [allZero_iff]

/-- The twelve update lemmas for `Fin 4`: a bit other than the updated one is unchanged. -/
lemma upd_ne_01 (v : Bool) (f : Fin 4 → Bool) : Function.update f 0 v 1 = f 1 :=
  Function.update_of_ne (a := (1 : Fin 4)) (a' := (0 : Fin 4)) (by decide) v f
lemma upd_ne_02 (v : Bool) (f : Fin 4 → Bool) : Function.update f 0 v 2 = f 2 :=
  Function.update_of_ne (a := (2 : Fin 4)) (a' := (0 : Fin 4)) (by decide) v f
lemma upd_ne_03 (v : Bool) (f : Fin 4 → Bool) : Function.update f 0 v 3 = f 3 :=
  Function.update_of_ne (a := (3 : Fin 4)) (a' := (0 : Fin 4)) (by decide) v f
lemma upd_ne_10 (v : Bool) (f : Fin 4 → Bool) : Function.update f 1 v 0 = f 0 :=
  Function.update_of_ne (a := (0 : Fin 4)) (a' := (1 : Fin 4)) (by decide) v f
lemma upd_ne_12 (v : Bool) (f : Fin 4 → Bool) : Function.update f 1 v 2 = f 2 :=
  Function.update_of_ne (a := (2 : Fin 4)) (a' := (1 : Fin 4)) (by decide) v f
lemma upd_ne_13 (v : Bool) (f : Fin 4 → Bool) : Function.update f 1 v 3 = f 3 :=
  Function.update_of_ne (a := (3 : Fin 4)) (a' := (1 : Fin 4)) (by decide) v f
lemma upd_ne_20 (v : Bool) (f : Fin 4 → Bool) : Function.update f 2 v 0 = f 0 :=
  Function.update_of_ne (a := (0 : Fin 4)) (a' := (2 : Fin 4)) (by decide) v f
lemma upd_ne_21 (v : Bool) (f : Fin 4 → Bool) : Function.update f 2 v 1 = f 1 :=
  Function.update_of_ne (a := (1 : Fin 4)) (a' := (2 : Fin 4)) (by decide) v f
lemma upd_ne_23 (v : Bool) (f : Fin 4 → Bool) : Function.update f 2 v 3 = f 3 :=
  Function.update_of_ne (a := (3 : Fin 4)) (a' := (2 : Fin 4)) (by decide) v f
lemma upd_ne_30 (v : Bool) (f : Fin 4 → Bool) : Function.update f 3 v 0 = f 0 :=
  Function.update_of_ne (a := (0 : Fin 4)) (a' := (3 : Fin 4)) (by decide) v f
lemma upd_ne_31 (v : Bool) (f : Fin 4 → Bool) : Function.update f 3 v 1 = f 1 :=
  Function.update_of_ne (a := (1 : Fin 4)) (a' := (3 : Fin 4)) (by decide) v f
lemma upd_ne_32 (v : Bool) (f : Fin 4 → Bool) : Function.update f 3 v 2 = f 2 :=
  Function.update_of_ne (a := (2 : Fin 4)) (a' := (3 : Fin 4)) (by decide) v f

lemma stage1 : applyGate (Gate.H 1) (applyGate (Gate.H 2) (allZeroState 4)) = state1 := by
  funext a
  rcases h0 : a 0 with _ | _ <;> rcases h1 : a 1 with _ | _ <;> rcases h2 : a 2 with _ | _ <;>
    rcases h3 : a 3 with _ | _ <;>
    simp only [
      applyGate, hadamard_apply, allZero_apply, state1, upd_ne_10, upd_ne_12, upd_ne_13,
      upd_ne_20, upd_ne_21, upd_ne_23, Function.update_self, h0, h1, h2, h3, ite_true, ite_false,
      Bool.false_eq_true, Bool.true_eq_false, and_true, one_mul, and_false]
  all_goals ring_nf

lemma stage2 : applyGate (Gate.CZ 1 2) state1 = state2 := by
  funext a
  rcases h0 : a 0 with _ | _ <;> rcases h1 : a 1 with _ | _ <;> rcases h2 : a 2 with _ | _ <;>
    rcases h3 : a 3 with _ | _ <;>
    simp only [
      applyGate, cz_apply, state1, state2, h0, h1, h2, h3, ite_true, ite_false,
      Bool.false_eq_true, and_true, mul_one, one_mul, and_false]
  all_goals ring_nf

lemma stage3 : applyGate (Gate.H 2) state2 = state3 := by
  funext a
  rcases h0 : a 0 with _ | _ <;> rcases h1 : a 1 with _ | _ <;> rcases h2 : a 2 with _ | _ <;>
    rcases h3 : a 3 with _ | _ <;>
    simp only [
      applyGate, hadamard_apply, state2, state3, upd_ne_20, upd_ne_21, upd_ne_23,
      Function.update_self, h0, h1, h2, h3, ite_true, ite_false, Bool.false_eq_true,
      Bool.true_eq_false, and_true, mul_one, one_mul, and_false]
  all_goals (try ring_nf)
  all_goals (rw [hs_pow_three]; ring)

lemma stage4 : applyGate (Gate.H 0) (applyGate (Gate.H 3) state3) = state4 := by
  funext a
  rcases h0 : a 0 with _ | _ <;> rcases h1 : a 1 with _ | _ <;> rcases h2 : a 2 with _ | _ <;>
    rcases h3 : a 3 with _ | _ <;>
    simp only [
      applyGate, hadamard_apply, state3, state4, upd_ne_01, upd_ne_02, upd_ne_03, upd_ne_30,
      upd_ne_31, upd_ne_32, Function.update_self, h0, h1, h2, h3, ite_true, ite_false,
      Bool.false_eq_true, Bool.true_eq_false, mul_one, one_mul]
  all_goals ring_nf

lemma stage5 : applyGate (Gate.CZ 0 1) (applyGate (Gate.CZ 2 3) state4) = state5 := by
  funext a
  rcases h0 : a 0 with _ | _ <;> rcases h1 : a 1 with _ | _ <;> rcases h2 : a 2 with _ | _ <;>
    rcases h3 : a 3 with _ | _ <;>
    simp only [
      applyGate, cz_apply, state4, state5, h0, h1, h2, h3, ite_true, ite_false,
      Bool.false_eq_true, Bool.true_eq_false, and_true, mul_one, one_mul, and_false]
  all_goals ring_nf

lemma stage6 : applyGate (Gate.H 0) (applyGate (Gate.H 3) state5) = smallFinal := by
  funext a
  rcases h0 : a 0 with _ | _ <;> rcases h1 : a 1 with _ | _ <;> rcases h2 : a 2 with _ | _ <;>
    rcases h3 : a 3 with _ | _ <;>
    simp only [
      applyGate, hadamard_apply, state5, smallFinal, upd_ne_01, upd_ne_02, upd_ne_03, upd_ne_30,
      upd_ne_31, upd_ne_32, Function.update_self, h0, h1, h2, h3, ite_true, ite_false,
      Bool.false_eq_true, Bool.true_eq_false, and_true, mul_one, one_mul, and_false]
  all_goals (try ring_nf)
  all_goals (rw [hs_pow_five]; ring)

/-- **The four-qubit circuit outputs the GHZ state** `(|0000⟩ + |1111⟩)/√2`. -/
lemma applyGates_smallCircuit : applyGates smallCircuit (allZeroState 4) = smallFinal := by
  unfold smallCircuit applyGates
  simp only [List.foldr_cons, List.foldr_nil]
  rw [stage1, stage2, stage3, stage4, stage5, stage6]

/-! ### The ten-qubit output -/

lemma embed_allZero : embed (allZeroState 4) = allZeroState (5 * 2) := by
  funext x
  unfold embed allZeroState
  by_cases hcond : ∀ q, Inactive q → x q = false
  · rw [ite_eq_left hcond]
    by_cases hidx : ∀ q : Fin 4, x (idx q) = false
    · have hall : ∀ q : Fin (5 * 2), x q = false := by
        intro q
        by_cases hq : Inactive q
        · exact hcond q hq
        · obtain ⟨k, hk⟩ : ∃ k, idx k = q := by
            by_contra hcon
            exact hq ((inactive_iff q).mp (fun k hk => hcon ⟨k, hk⟩))
          rw [← hk]
          exact hidx k
      have h1 : ∀ q : Fin 4, (fun k => x (idx k)) q = false := fun q => hidx q
      rw [ite_eq_left h1, ite_eq_left hall]
    · push Not at hidx
      obtain ⟨q, hq⟩ := hidx
      have hqt : x (idx q) = true := (Bool.not_eq_false _).mp hq
      have h1 : ¬ ∀ q' : Fin 4, (fun k => x (idx k)) q' = false := fun hall => absurd (hall q) hq
      have h2 : ¬ ∀ q' : Fin (5 * 2), x q' = false := fun hall => absurd (hall (idx q)) hq
      rw [ite_eq_right h1, ite_eq_right h2]
  · push Not at hcond
    obtain ⟨q, hq, hxq⟩ := hcond
    have hqt : x q = true := (Bool.not_eq_false _).mp hxq
    have h1 : ¬ ∀ q', Inactive q' → x q' = false := fun h => hxq (h q hq)
    have h2 : ¬ ∀ q' : Fin (5 * 2), x q' = false := fun hall => absurd (hall q) (by rw [hqt]; decide)
    rw [ite_eq_right h1, ite_eq_right h2]

/-- The output state of the example: the embedded GHZ state on the four active sites. -/
theorem exampleGates_state : applyGates exampleGates (allZeroState (5 * 2)) = embed smallFinal := by
  rw [← embed_allZero, applyGates_example, applyGates_smallCircuit]

/-! ### The correlations -/

/-- The two basis strings of the support of the output. -/
def s0000 : BitString (5 * 2) := fun _ => false
def s1111 : BitString (5 * 2) := fun q => q == 2 || q == 4 || q == 6 || q == 8

/-- Outside these two strings the output vanishes. -/
lemma support_of_embed_smallFinal (x : BitString (5 * 2)) (hx : embed smallFinal x ≠ 0) :
    x = s0000 ∨ x = s1111 := by
  unfold embed at hx
  by_cases hin : ∀ q, Inactive q → x q = false
  · rw [ite_eq_left hin] at hx
    have heq : (fun k => x (idx k)) 0 = (fun k => x (idx k)) 1 ∧ (fun k => x (idx k)) 1 = (fun k => x (idx k)) 2 ∧
        (fun k => x (idx k)) 2 = (fun k => x (idx k)) 3 := by
      by_contra hcon
      rw [smallFinal, ite_eq_right hcon] at hx
      exact absurd hx (by simp)
    have h24 : x 2 = x 4 := by simpa [idx] using heq.1
    have h46 : x 4 = x 6 := by simpa [idx] using heq.2.1
    have h68 : x 6 = x 8 := by simpa [idx] using heq.2.2
    have hx0 : x 0 = false := hin 0 (by decide)
    have hx1 : x 1 = false := hin 1 (by decide)
    have hx3 : x 3 = false := hin 3 (by decide)
    have hx5 : x 5 = false := hin 5 (by decide)
    have hx7 : x 7 = false := hin 7 (by decide)
    have hx9 : x 9 = false := hin 9 (by decide)
    by_cases h0 : x 2 = true
    · refine Or.inr ?_
      have h4 : x 4 = true := h24.symm.trans h0
      have h6 : x 6 = true := h46.symm.trans h4
      have h8 : x 8 = true := h68.symm.trans h6
      funext q
      fin_cases q <;> simp [s1111, h0, h4, h6, h8, hx0, hx1, hx3, hx5, hx7, hx9]
    · have h0' : x 2 = false := by
        cases hx2 : x 2 with
        | false => rfl
        | true => exact absurd hx2 h0
      have h4 : x 4 = false := h24.symm.trans h0'
      have h6 : x 6 = false := h46.symm.trans h4
      have h8 : x 8 = false := h68.symm.trans h6
      refine Or.inl ?_
      funext q
      fin_cases q <;> simp [s0000, h0', h4, h6, h8, hx0, hx1, hx3, hx5, hx7, hx9]
  · rw [ite_eq_right hin] at hx
    exact absurd hx (by simp)

/-- The values of the output on its support. -/
@[simp] lemma embed_smallFinal_s0000 : embed smallFinal s0000 = hadamardScale := by
  unfold embed smallFinal
  rw [ite_eq_left (by decide), ite_eq_left (by decide), mul_one]

@[simp] lemma embed_smallFinal_s1111 : embed smallFinal s1111 = hadamardScale := by
  unfold embed smallFinal
  rw [ite_eq_left (by decide), ite_eq_left (by decide), mul_one]

lemma pauliFlip_of_xset_empty {n : ℕ} (P : PauliString n) (hP : P.xset = ∅) (x : BitString n) :
    pauliFlip P x = x := by
  funext i
  simp [pauliFlip, hP]

/-- **The expectation of a diagonal Pauli string in the output is a sum over two basis strings.** -/
lemma pauliExpectation_embed_smallFinal (P : PauliString (5 * 2)) (hP : P.xset = ∅) :
    pauliExpectation (embed smallFinal) P =
      ∑ x ∈ ({s0000, s1111} : Finset (BitString (5 * 2))),
        star (embed smallFinal x) * ((-1 : ℂ) ^ (P.zset.filter (fun i => x i = true)).card * embed smallFinal x) := by
  unfold pauliExpectation
  have hzero : ∀ x : BitString (5 * 2), x ∉ ({s0000, s1111} : Finset (BitString (5 * 2))) →
      star (embed smallFinal x) * pauliApply P (embed smallFinal) x = 0 := by
    intro x hx
    by_contra hne
    have hx' : embed smallFinal x ≠ 0 := by
      intro h0
      rw [h0] at hne
      simp at hne
    rcases support_of_embed_smallFinal x hx' with rfl | rfl <;> simp at hx
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => by rw [hzero x hx])]
  exact Finset.sum_congr rfl (fun x _ => by rw [pauliApply, pauliFlip_of_xset_empty P hP])

/-- The sites of the example. -/
lemma qsite_one_zero (c : Fin 5) (hc : c.val = 1) (h : Fin 2) (hh : h.val = 0) : qsite 5 c h = idx 0 := by
  have : qsite 5 c h = (2 : Fin (5 * 2)) := by simp [qsite, site_val, hc, hh]
  rw [this, idx_zero]
lemma qsite_four_zero (c : Fin 5) (hc : c.val = 4) (h : Fin 2) (hh : h.val = 0) : qsite 5 c h = idx 3 := by
  have : qsite 5 c h = (8 : Fin (5 * 2)) := by simp [qsite, site_val, hc, hh]
  rw [this, idx_three]

lemma pauliMul_ZString_uv_xset : (pauliMul (ZString (idx 0)) (ZString (idx 3))).xset = ∅ := by decide
lemma pauliMul_ZString_uv_zset : (pauliMul (ZString (idx 0)) (ZString (idx 3))).zset = {2, 8} := by
  rw [pauliMul, ZString]
  decide
lemma ZString_u_xset : (ZString (idx 0)).xset = ∅ := by decide
lemma ZString_u_zset : (ZString (idx 0)).zset = {2} := by rw [ZString]; decide
lemma ZString_v_zset : (ZString (idx 3)).zset = {8} := by rw [ZString]; decide

lemma s1111_ne_s0000 : s1111 ≠ s0000 := by
  intro h
  have := congrFun h 2
  simp [s1111, s0000] at this

/-- The filtered sets that occur in the expectations. -/
lemma filter_s0000_28 : ({2, 8} : Finset (Fin (5 * 2))).filter (fun i => s0000 i = true) = ∅ := by decide
lemma filter_s1111_28 : ({2, 8} : Finset (Fin (5 * 2))).filter (fun i => s1111 i = true) = {2, 8} := by decide
lemma filter_s0000_2 : ({2} : Finset (Fin (5 * 2))).filter (fun i => s0000 i = true) = ∅ := by decide
lemma filter_s1111_2 : ({2} : Finset (Fin (5 * 2))).filter (fun i => s1111 i = true) = {2} := by decide
lemma filter_s0000_8 : ({8} : Finset (Fin (5 * 2))).filter (fun i => s0000 i = true) = ∅ := by decide
lemma filter_s1111_8 : ({8} : Finset (Fin (5 * 2))).filter (fun i => s1111 i = true) = {8} := by decide

/-- **`⟨Z_(1,0) Z_(4,0)⟩ = 1` in the output of the example.** -/
lemma zz_expectation :
    pauliExpectation (embed smallFinal) (pauliMul (ZString (idx 0)) (ZString (idx 3))) = 1 := by
  rw [pauliExpectation_embed_smallFinal _ pauliMul_ZString_uv_xset, pauliMul_ZString_uv_zset,
    Finset.sum_insert (by simp [Finset.mem_singleton]; exact s1111_ne_s0000.symm), Finset.sum_singleton,
    filter_s0000_28, filter_s1111_28]
  simp [star_hadamardScale]
  norm_num

/-- **`⟨Z_(1,0)⟩ = 0` in the output of the example.** -/
lemma z_expectation_u : pauliExpectation (embed smallFinal) (ZString (idx 0)) = 0 := by
  rw [pauliExpectation_embed_smallFinal _ ZString_u_xset, ZString_u_zset,
    Finset.sum_insert (by simp [Finset.mem_singleton]; exact s1111_ne_s0000.symm), Finset.sum_singleton,
    filter_s0000_2, filter_s1111_2]
  simp [star_hadamardScale]

/-- **`⟨Z_(4,0)⟩ = 0` in the output of the example.** -/
lemma z_expectation_v : pauliExpectation (embed smallFinal) (ZString (idx 3)) = 0 := by
  rw [pauliExpectation_embed_smallFinal _ (by decide), ZString_v_zset,
    Finset.sum_insert (by simp [Finset.mem_singleton]; exact s1111_ne_s0000.symm), Finset.sum_singleton,
    filter_s0000_8, filter_s1111_8]
  simp [star_hadamardScale]

/-- **The literal distance-3 statement is false.**  For an explicit circuit of the family — every `CZ`
edge of the depth-3 `H, V, H` strip circuit and Hadamard gates only — the connected `ZZ` correlation of the
sites `(1,0)` and `(4,0)`, at column distance 3, equals 1. -/
theorem distance_three_correlations :
    IsP40Gates exampleGates ∧
    col (qsite 5 ⟨1, by omega⟩ ⟨0, by omega⟩) = 1 ∧ col (qsite 5 ⟨4, by omega⟩ ⟨0, by omega⟩) = 4 ∧
    col (qsite 5 ⟨4, by omega⟩ ⟨0, by omega⟩) = col (qsite 5 ⟨1, by omega⟩ ⟨0, by omega⟩) + 3 ∧
    pauliExpectation (applyGates exampleGates (allZeroState (5 * 2)))
        (pauliMul (ZString (qsite 5 ⟨1, by omega⟩ ⟨0, by omega⟩)) (ZString (qsite 5 ⟨4, by omega⟩ ⟨0, by omega⟩))) = 1 ∧
    pauliExpectation (applyGates exampleGates (allZeroState (5 * 2)))
        (ZString (qsite 5 ⟨1, by omega⟩ ⟨0, by omega⟩)) = 0 ∧
    pauliExpectation (applyGates exampleGates (allZeroState (5 * 2)))
        (ZString (qsite 5 ⟨4, by omega⟩ ⟨0, by omega⟩)) = 0 := by
  refine ⟨exampleGates_isP40, by simp [col_qsite], by simp [col_qsite], by simp [col_qsite], ?_, ?_, ?_⟩
  · rw [exampleGates_state, qsite_one_zero _ rfl _ rfl, qsite_four_zero _ rfl _ rfl, zz_expectation]
  · rw [exampleGates_state, qsite_one_zero _ rfl _ rfl, z_expectation_u]
  · rw [exampleGates_state, qsite_four_zero _ rfl _ rfl, z_expectation_v]

/-- **The connected `ZZ` correlation at column distance 3 equals 1**: the joint expectation minus the
product of the single-site expectations. -/
theorem connected_correlation_distance_three :
    pauliExpectation (applyGates exampleGates (allZeroState (5 * 2)))
        (pauliMul (ZString (qsite 5 ⟨1, by omega⟩ ⟨0, by omega⟩)) (ZString (qsite 5 ⟨4, by omega⟩ ⟨0, by omega⟩))) -
      pauliExpectation (applyGates exampleGates (allZeroState (5 * 2)))
        (ZString (qsite 5 ⟨1, by omega⟩ ⟨0, by omega⟩)) *
      pauliExpectation (applyGates exampleGates (allZeroState (5 * 2)))
        (ZString (qsite 5 ⟨4, by omega⟩ ⟨0, by omega⟩)) = 1 := by
  rw [exampleGates_state, qsite_one_zero _ rfl _ rfl, qsite_four_zero _ rfl _ rfl, zz_expectation,
    z_expectation_u, z_expectation_v]
  ring

/-- **The correlation does not factorise at distance 3**: the product of the single-site expectations is 0,
the joint expectation is 1. -/
theorem zz_correlation_not_factorised_distance_three :
    pauliExpectation (applyGates exampleGates (allZeroState (5 * 2)))
        (pauliMul (ZString (qsite 5 ⟨1, by omega⟩ ⟨0, by omega⟩)) (ZString (qsite 5 ⟨4, by omega⟩ ⟨0, by omega⟩))) ≠
      pauliExpectation (applyGates exampleGates (allZeroState (5 * 2)))
        (ZString (qsite 5 ⟨1, by omega⟩ ⟨0, by omega⟩)) *
      pauliExpectation (applyGates exampleGates (allZeroState (5 * 2)))
        (ZString (qsite 5 ⟨4, by omega⟩ ⟨0, by omega⟩)) := by
  rw [exampleGates_state, qsite_one_zero _ rfl _ rfl, qsite_four_zero _ rfl _ rfl, zz_expectation,
    z_expectation_u, z_expectation_v]
  norm_num

end

end QuantumComplexityTheory.Shallow2DBoundary.LightconeDistanceThree
