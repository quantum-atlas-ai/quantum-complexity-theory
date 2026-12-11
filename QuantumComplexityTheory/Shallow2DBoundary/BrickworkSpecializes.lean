/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.BrickworkFactorization
import QuantumComplexityTheory.Shallow2DBoundary.GenericPointDecision
import QuantumComplexityTheory.Shallow2DBoundary.I4FamilyLayers
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The brickwork circuit as a polynomial family: the two standing hypotheses

`GenericPointDecision.lean` proves the decision at a generic point for a polynomial cut-matrix family `B`
under two hypotheses: `SpecializesTo B p₀ ψ` (at one parameter point the family has the cut ranks of the
state `ψ`) and `hloc` (rank at most one on every cut that no edge crosses).  This module constructs the
family of the brickwork circuit and establishes both:

* the one-qubit gates are parametrised by four real numbers as `[[a + ib, c + id], [-c + id, a - ib]]`
  (`su2Poly`, `16 * n` parameters), which makes the cut matrix of the output a matrix of polynomials
  (`CircuitOverRing.cutFamily`);
* `hloc` follows from `BrickworkFactorization.rank_polyMat_cutFamily_le_one_of_not_crosses`;
* `SpecializesTo` holds at the point `p₀` where layer 0 is `i * Hadamard` and the other layers are the
  identity: a Hadamard on every qubit maps the zero state to the uniform superposition
  (`applyAllOnes_hadamard_initStateR_finRange`), the identity layers do nothing, and three pairwise
  disjoint `CZ` layers are the `CZ` layer of their union, so the circuit state is `i ^ n • graphState Γ`
  and has the cut ranks of the graph state (`SpecializesTo_cutFamily`).

`generic_point_decision_brickwork` is the decision theorem of `GenericPointDecision.lean` for this
family, without the two hypotheses.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.BrickworkSpecializes

open scoped BigOperators
open MvPolynomial
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.CutMatrixEmbedding
open QuantumComplexityTheory.Shallow2DBoundary.CircuitOverRing
open QuantumComplexityTheory.Shallow2DBoundary.RankOneMeasureZero
open QuantumComplexityTheory.Shallow2DBoundary.GenericPromiseAlgorithm
open QuantumComplexityTheory.Shallow2DBoundary.GenericPointDecision

noncomputable section

/-! ### Scalars and the identity -/

section Scalars

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Scaling the gate scales the output. -/
lemma applyOne_smul_gate (i : Fin n) (c : R) (U : Matrix (Fin 2) (Fin 2) R) (ψ : BitString n → R) :
    applyOne i (c • U) ψ = c • applyOne i U ψ := by
  funext x
  simp only [applyOne, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Scaling the state scales the output. -/
lemma applyOne_smul_state (i : Fin n) (U : Matrix (Fin 2) (Fin 2) R) (c : R) (ψ : BitString n → R) :
    applyOne i U (c • ψ) = c • applyOne i U ψ := by
  funext x
  simp only [applyOne, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Updating a bit to the value it already has changes nothing. -/
lemma update_eq_self_of_eq {x : BitString n} {i : Fin n} {b : Bool} (h : x i = b) :
    Function.update x i b = x := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [h]
  · simp [Function.update_of_ne hji]

/-- The identity gate does nothing. -/
lemma applyOne_one (i : Fin n) (ψ : BitString n → R) : applyOne i 1 ψ = ψ := by
  funext x
  simp only [applyOne, Matrix.one_apply, Fintype.sum_bool]
  cases hx : x i
  · rw [show Function.update x i false = x from update_eq_self_of_eq hx]
    simp [bitIdx]
  · rw [show Function.update x i true = x from update_eq_self_of_eq hx]
    simp [bitIdx]

/-- A layer of identity gates does nothing. -/
lemma applyAllOnes_one (l : List (Fin n)) (ψ : BitString n → R) :
    applyAllOnes l (fun _ => (1 : Matrix (Fin 2) (Fin 2) R)) ψ = ψ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    show applyOne i 1 (applyAllOnes l (fun _ => 1) ψ) = ψ
    rw [ih]
    exact applyOne_one i ψ

/-- A layer of scaled gates scales the output. -/
lemma applyAllOnes_smul (l : List (Fin n)) (c : R) (U : Matrix (Fin 2) (Fin 2) R) (ψ : BitString n → R) :
    applyAllOnes l (fun _ => c • U) ψ = c ^ l.length • applyAllOnes l (fun _ => U) ψ := by
  induction l with
  | nil => simp [applyAllOnes]
  | cons i l ih =>
    show applyOne i (c • U) (applyAllOnes l (fun _ => c • U) ψ)
      = c ^ (List.length (i :: l)) • applyOne i U (applyAllOnes l (fun _ => U) ψ)
    rw [ih, applyOne_smul_gate, applyOne_smul_state, List.length_cons, pow_succ]
    simp only [smul_smul, mul_comm c (c ^ List.length l)]

/-- Scaling the state scales the output of a `CZ` layer. -/
lemma applyCZLayerR_smul (E : Finset (Fin n × Fin n)) (c : R) (ψ : BitString n → R) :
    applyCZLayerR E (c • ψ) = c • applyCZLayerR E ψ := by
  funext x
  simp only [applyCZLayerR, Pi.smul_apply, smul_eq_mul]
  ring

end Scalars

/-! ### A Hadamard on every qubit maps the zero state to the uniform superposition -/

section Hadamard

variable {n : ℕ}

/-- Membership in a list with a head. -/
lemma not_mem_cons_iff {α : Type*} [DecidableEq α] {a b : α} {l : List α} :
    a ∉ b :: l ↔ (a ≠ b ∧ a ∉ l) := by
  simp

/-- The bit string is `false` outside a list of qubits. -/
def FalseOutside (l : List (Fin n)) (x : BitString n) : Prop := ∀ j, j ∉ l → x j = false

lemma falseOutside_update_true {l : List (Fin n)} {i : Fin n} (hi : i ∉ l) (x : BitString n) :
    ¬ FalseOutside l (Function.update x i true) := by
  intro h
  have hbit := h i hi
  simp only [Function.update_self] at hbit
  exact Bool.noConfusion hbit

lemma falseOutside_update_false_iff {l : List (Fin n)} {i : Fin n} (_hi : i ∉ l) (x : BitString n) :
    FalseOutside l (Function.update x i false) ↔ FalseOutside (i :: l) x := by
  constructor
  · intro h j hj
    have hne : j ≠ i := fun hcon => (not_mem_cons_iff.mp hj).1 hcon
    have hval := h j (not_mem_cons_iff.mp hj).2
    rw [Function.update_of_ne hne] at hval
    exact hval
  · intro h j hj
    by_cases hji : j = i
    · rw [hji]
      exact Function.update_self i false x
    · rw [Function.update_of_ne hji]
      exact h j (not_mem_cons_iff.mpr ⟨hji, hj⟩)

lemma falseOutside_cons_iff {l : List (Fin n)} {i : Fin n} (hi : i ∉ l) (x : BitString n) :
    FalseOutside l x ↔ (x i = false ∧ FalseOutside (i :: l) x) := by
  constructor
  · intro h
    exact ⟨h i hi, fun j hj => h j (not_mem_cons_iff.mp hj).2⟩
  · rintro ⟨hx, h⟩ j hj
    by_cases hji : j = i
    · rw [hji]
      exact hx
    · exact h j (not_mem_cons_iff.mpr ⟨hji, hj⟩)

open Classical in
/-- After a Hadamard on each qubit of a list without repetitions, applied to the zero state, the
amplitude of `x` is `hadamardScale ^ #l` if `x` is `false` outside the list and `0` otherwise. -/
lemma applyAllOnes_hadamard_initStateR (l : List (Fin n)) (hl : l.Nodup) :
    ∀ x : BitString n, applyAllOnes l (fun _ => hadamard) (initStateR n ℂ) x
      = if FalseOutside l x then hadamardScale ^ l.length else 0 := by
  induction l with
  | nil =>
    intro x
    simp [applyAllOnes, initStateR, FalseOutside]
  | cons i l ih =>
    have hnil : i ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    intro x
    show applyOne i hadamard (applyAllOnes l (fun _ => hadamard) (initStateR n ℂ)) x = _
    rw [applyOne_eq_apply1q]
    by_cases hxi : x i = false
    · rw [apply1q_hadamard_of_false i _ hxi, ih hl' x, ih hl' (Function.update x i true),
        ite_eq_right (falseOutside_update_true hnil x), add_zero, falseOutside_cons_iff hnil x]
      by_cases hc : FalseOutside (i :: l) x
      · rw [ite_eq_left (show x i = false ∧ FalseOutside (i :: l) x from ⟨hxi, hc⟩), ite_eq_left hc,
          List.length_cons, pow_succ, mul_comm]
      · rw [ite_eq_right (fun hcon => hc hcon.2), ite_eq_right hc, mul_zero]
    · have hxi' : x i = true := by
        cases hx : x i with
        | false => exact absurd hx hxi
        | true => rfl
      rw [apply1q_hadamard_of_true i _ hxi', ih hl' x,
        ite_eq_right (fun hcon => hxi ((falseOutside_cons_iff hnil x).mp hcon).1), sub_zero,
        ih hl' (Function.update x i false), falseOutside_update_false_iff hnil x]
      by_cases hc : FalseOutside (i :: l) x
      · rw [ite_eq_left hc, ite_eq_left hc, List.length_cons, pow_succ, mul_comm]
      · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]

lemma hadamardScale_pow (n : ℕ) :
    hadamardScale ^ n = (((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹) := by
  have hreal : ((Real.sqrt 2)⁻¹ : ℝ) ^ n = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, ← one_div, ← one_div, one_div_mul_one_div,
        ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n), ← pow_succ, one_div]
  rw [show hadamardScale = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) from rfl, ← Complex.ofReal_pow, hreal,
    Complex.ofReal_inv]

/-- **A Hadamard on every qubit maps the zero state to the uniform superposition.** -/
theorem applyAllOnes_hadamard_initStateR_finRange :
    applyAllOnes (List.finRange n) (fun _ => hadamard) (initStateR n ℂ) = plusState n := by
  funext x
  have hout : FalseOutside (List.finRange n) x := fun j hj => absurd (List.mem_finRange j) hj
  rw [applyAllOnes_hadamard_initStateR (List.finRange n) (List.nodup_finRange n) x, ite_eq_left hout,
    hadamardScale_pow, List.length_finRange]
  rfl

/-- With the gate scaled by `c`, the layer maps the zero state to `c ^ n` times the uniform superposition. -/
theorem applyAllOnes_smul_hadamard_initStateR_finRange (c : ℂ) :
    applyAllOnes (List.finRange n) (fun _ => c • hadamard) (initStateR n ℂ) = c ^ n • plusState n := by
  rw [applyAllOnes_smul, applyAllOnes_hadamard_initStateR_finRange, List.length_finRange]

end Hadamard

/-! ### The circuit at the point `(c • Hadamard, identity, identity, identity)` -/

section Point

variable {n : ℕ}

/-- The gates at the point `p₀`: layer `0` is the scaled Hadamard `c • Hadamard`, the other layers are
the identity. -/
def gatesAtPoint (c : ℂ) (n : ℕ) : Fin 4 → Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
  fun k => if k = 0 then fun _ => c • hadamard else fun _ => 1

lemma gatesAtPoint_zero (c : ℂ) (n : ℕ) : gatesAtPoint c n 0 = fun _ => c • hadamard := by
  simp [gatesAtPoint]

lemma gatesAtPoint_one (c : ℂ) (n : ℕ) : gatesAtPoint c n 1 = fun _ => 1 := by
  simp [gatesAtPoint]

lemma gatesAtPoint_two (c : ℂ) (n : ℕ) : gatesAtPoint c n 2 = fun _ => 1 := by
  simp [gatesAtPoint]

lemma gatesAtPoint_three (c : ℂ) (n : ℕ) : gatesAtPoint c n 3 = fun _ => 1 := by
  simp [gatesAtPoint]

/-- The three `CZ` layers of the circuit are the `CZ` layer of the union, in the order of the circuit. -/
lemma applyCZLayerR_three (E : Fin 3 → Finset (Fin n × Fin n)) (ψ : BitString n → ℂ)
    (h01 : Disjoint (E 0) (E 1)) (h02 : Disjoint (E 0) (E 2)) (h12 : Disjoint (E 1) (E 2)) :
    applyCZLayerR (E 2) (applyCZLayerR (E 1) (applyCZLayerR (E 0) ψ))
      = applyCZLayer (E 0 ∪ E 1 ∪ E 2) ψ := by
  have h021 : Disjoint (E 2 ∪ E 1) (E 0) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_comm.mp h02, disjoint_comm.mp h01⟩
  rw [applyCZLayerR_eq, applyCZLayerR_eq, applyCZLayerR_eq,
    show E 0 ∪ E 1 ∪ E 2 = E 2 ∪ E 1 ∪ E 0 by simp only [Finset.union_comm, Finset.union_left_comm],
    applyCZLayer_union_of_disjoint _ _ h021, applyCZLayer_union_of_disjoint _ _ (disjoint_comm.mp h12)]

/-- **At the point `(c • Hadamard, identity, identity, identity)` the circuit is `c ^ n` times the `CZ`
layer of the union of the three edge sets**, provided the three edge sets are pairwise disjoint. -/
theorem brickworkR_gatesAtPoint (c : ℂ) (E : Fin 3 → Finset (Fin n × Fin n))
    (h01 : Disjoint (E 0) (E 1)) (h02 : Disjoint (E 0) (E 2)) (h12 : Disjoint (E 1) (E 2)) :
    brickworkR (gatesAtPoint c n) E (initStateR n ℂ)
      = c ^ n • applyCZLayer (E 0 ∪ E 1 ∪ E 2) (plusState n) := by
  simp only [brickworkR, gatesAtPoint_zero, gatesAtPoint_one, gatesAtPoint_two, gatesAtPoint_three]
  have hlayer0 : applyAllOnes (List.finRange n) (fun _ => c • hadamard) (initStateR n ℂ)
      = c ^ n • plusState n := applyAllOnes_smul_hadamard_initStateR_finRange c
  rw [hlayer0]
  simp only [applyAllOnes_one, applyCZLayerR_smul]
  rw [applyCZLayerR_three E (plusState n) h01 h02 h12]

end Point

/-! ### The polynomial family with `SU(2)`-parametrised gates -/

section Family

variable {n : ℕ}

/-- Index of the parameter `(k, q, t)`: the `t`-th real parameter of gate `q` in layer `k`. -/
def parIdx (k : Fin 4) (q : Fin n) (t : Fin 4) : Fin (16 * n) :=
  ⟨(k.val * n + q.val) * 4 + t.val, by
    have h1 := q.isLt
    have h2 := t.isLt
    have h3 : k.val * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
    omega⟩

/-- The one-qubit gates as polynomials in `16 * n` real parameters:
`[[a + ib, c + id], [-c + id, a - ib]]`. -/
def su2Poly (k : Fin 4) (q : Fin n) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (16 * n)) ℂ) :=
  Matrix.of fun a b =>
    if a = 0 ∧ b = 0 then X (parIdx k q 0) + C (Complex.I) * X (parIdx k q 1)
    else if a = 0 ∧ b = 1 then X (parIdx k q 2) + C (Complex.I) * X (parIdx k q 3)
    else if a = 1 ∧ b = 0 then -X (parIdx k q 2) + C (Complex.I) * X (parIdx k q 3)
    else X (parIdx k q 0) - C (Complex.I) * X (parIdx k q 1)

/-- The parameter point `p₀`: layer `0` is `i * Hadamard`, the other layers are the identity. -/
def p₀ : Fin (16 * n) → ℝ := fun i =>
  if i.val / 4 < n then (if i.val % 4 = 1 ∨ i.val % 4 = 3 then (Real.sqrt 2)⁻¹ else 0)
  else (if i.val % 4 = 0 then 1 else 0)

lemma p₀_apply (k : Fin 4) (q : Fin n) (t : Fin 4) :
    p₀ (parIdx k q t) = if k = 0 then (if t = 1 ∨ t = 3 then (Real.sqrt 2)⁻¹ else 0)
      else (if t = 0 then 1 else 0) := by
  have hval : (parIdx k q t).val = (k.val * n + q.val) * 4 + t.val := rfl
  have hdiv : ((k.val * n + q.val) * 4 + t.val) / 4 = k.val * n + q.val := by omega
  have hmod : ((k.val * n + q.val) * 4 + t.val) % 4 = t.val := by omega
  simp only [p₀, hval, hdiv, hmod]
  by_cases hk : k = 0
  · subst hk
    simp [Fin.ext_iff, q.isLt]
  · have hkval : k.val ≠ 0 := fun h => hk (Fin.ext h)
    have hlt : n ≤ k.val * n + q.val := by
      have h1 : 0 < k.val := by omega
      calc n = n * 1 := by ring
        _ ≤ n * k.val := Nat.mul_le_mul_left n h1
        _ = k.val * n := Nat.mul_comm n k.val
        _ ≤ k.val * n + q.val := Nat.le_add_right _ _
    rw [ite_eq_right (Nat.not_lt.mpr hlt)]
    by_cases ht : t = 0
    · subst ht
      simp [hk]
    · have htval : t.val ≠ 0 := fun h => ht (Fin.ext h)
      rw [ite_eq_right (fun hcon => htval (by omega))]
      simp [hk, ht]

set_option linter.unusedSimpArgs false in
/-- The gates of the family at `p₀` are the gates `gatesAtPoint Complex.I n`.  (The eight sibling goals
share one simp list; the linter for unused simp arguments is switched off for this lemma only.) -/
lemma circuitAt_p₀ (E : Fin 3 → Finset (Fin n × Fin n)) :
    circuitAt (p₀ (n := n)) (su2Poly (n := n)) E = gatesAtPoint (Complex.I) n := by
  funext k q a b
  by_cases hk : k = 0
  · subst hk
    fin_cases a <;> fin_cases b
    all_goals simp [circuitAt, Matrix.map_apply, su2Poly, Matrix.of_apply, evalAt, map_add, map_mul,
      map_neg, map_sub, eval_X, eval_C, p₀_apply, gatesAtPoint, Matrix.smul_apply, smul_eq_mul, hadamard,
      hadamardScale, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
  · fin_cases a <;> fin_cases b
    all_goals simp [circuitAt, Matrix.map_apply, su2Poly, Matrix.of_apply, evalAt, map_add, map_mul,
      map_neg, map_sub, eval_X, eval_C, p₀_apply, gatesAtPoint, Matrix.one_apply, hk, hadamardScale,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]

/-- The cut matrix of a scaled state is the scaled cut matrix. -/
lemma cutMatrix_smul (c : ℂ) (ψ : State n) (S : Finset (Fin n)) :
    cutMatrix (c • ψ) S = c • cutMatrix ψ S := by
  funext a b
  simp only [cutMatrix, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]

/-- Scaling a state does not change its cut rank. -/
lemma cutRank_smul {c : ℂ} (hc : c ≠ 0) (ψ : State n) (S : Finset (Fin n)) :
    cutRank (c • ψ) S = cutRank ψ S := by
  unfold cutRank
  rw [cutMatrix_smul,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr hc)]

/-- **The hypothesis `SpecializesTo` holds for the brickwork family at `p₀`**: there the family has the
cut ranks of the graph state of the union of the three (pairwise disjoint) edge sets. -/
theorem SpecializesTo_cutFamily (E : Fin 3 → Finset (Fin n × Fin n))
    (h01 : Disjoint (E 0) (E 1)) (h02 : Disjoint (E 0) (E 2)) (h12 : Disjoint (E 1) (E 2)) :
    SpecializesTo (CircuitOverRing.cutFamily (su2Poly (n := n)) E) (p₀ (n := n)) (graphState (E 0 ∪ E 1 ∪ E 2)) := by
  intro S
  rw [rank_polyMat_cutFamily, circuitAt_p₀, brickworkR_gatesAtPoint Complex.I E h01 h02 h12,
    cutRank_smul (pow_ne_zero n Complex.I_ne_zero)]
  rfl

/-- **The decision at a generic point for the brickwork circuit, without the two standing hypotheses.**
The edge sets of the three `CZ` layers are pairwise disjoint and their union is the edge set of `G_alt`. -/
theorem generic_point_decision_brickwork (W H : ℕ) (hW : 2 ≤ W) (hH : 2 ≤ H)
    (E : Fin 3 → Finset (Fin (W * H) × Fin (W * H)))
    (h01 : Disjoint (E 0) (E 1)) (h02 : Disjoint (E 0) (E 2)) (h12 : Disjoint (E 1) (E 2))
    (hΓ : E 0 ∪ E 1 ∪ E 2 = gAltEdgeFinset W H) :
    (∀ S ∈ nontrivialCuts (n := W * H),
        IsClosed (rankOneLocus (CircuitOverRing.cutFamily su2Poly E) S) ∧ interior (rankOneLocus (CircuitOverRing.cutFamily su2Poly E) S) = ∅ ∧
          rankOneLocus (CircuitOverRing.cutFamily su2Poly E) S ≠ Set.univ ∧ p₀ ∉ rankOneLocus (CircuitOverRing.cutFamily su2Poly E) S) ∧
    (IsClosed (core (CircuitOverRing.cutFamily su2Poly E) nontrivialCuts) ∧
        interior (core (CircuitOverRing.cutFamily su2Poly E) nontrivialCuts) = ∅ ∧
        core (CircuitOverRing.cutFamily su2Poly E) nontrivialCuts ≠ Set.univ ∧
        IsOpen (core (CircuitOverRing.cutFamily su2Poly E) nontrivialCuts)ᶜ ∧
        Dense (core (CircuitOverRing.cutFamily su2Poly E) nontrivialCuts)ᶜ ∧
        (∃ Q : MvPolynomial (Fin (16 * (W * H))) ℂ, Q ≠ 0 ∧
          core (CircuitOverRing.cutFamily su2Poly E) nontrivialCuts ⊆ {p : Fin (16 * (W * H)) → ℝ | evalAt p Q = 0})) ∧
    (∀ p ∉ core (CircuitOverRing.cutFamily su2Poly E) nontrivialCuts, ∀ S : Finset (Fin (W * H)),
        (polyMat (CircuitOverRing.cutFamily su2Poly E S) p).rank ≤ 1 ↔ ¬
          GenericPromiseAlgorithm.Crosses (gAltEdgeFinset W H) S) ∧
    (∀ S : Finset (Fin (W * H)), ¬ GenericPromiseAlgorithm.Crosses (gAltEdgeFinset W H) S ↔
        ∀ u v : Fin (W * H), (gAltGraphFin W H).Reachable u v → (u ∈ S ↔ v ∈ S)) ∧
    (gAltEdgeFinset W H).card ≤ 2 * (W * H) :=
  generic_point_decision W H hW hH (CircuitOverRing.cutFamily su2Poly E) p₀
    (by rw [← hΓ]; exact SpecializesTo_cutFamily E h01 h02 h12)
    (fun S hS p => by
      have hnot : ¬ GenericPromiseAlgorithm.Crosses (E 0 ∪ E 1 ∪ E 2) S := by
        rw [hΓ]
        by_cases hS0 : S = ∅
        · subst hS0
          rintro ⟨u, hu, -⟩
          exact absurd hu (Finset.notMem_empty u)
        · by_cases hS1 : S = Finset.univ
          · subst hS1
            rintro ⟨u, -, v, hv, -⟩
            exact hv (Finset.mem_univ v)
          · exact absurd ((mem_nontrivialCuts_iff S).mpr ⟨hS0, hS1⟩) hS
      exact BrickworkFactorization.rank_polyMat_cutFamily_le_one_of_not_crosses su2Poly E S hnot p)

end Family

end

end QuantumComplexityTheory.Shallow2DBoundary.BrickworkSpecializes
