/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.Rank
import QuantumComplexityTheory.Shallow2DBoundary.EvenBond
import QuantumComplexityTheory.Shallow2DBoundary.GraphState
import QuantumComplexityTheory.Shallow2DBoundary.GraphStateCutMatrix
import QuantumComplexityTheory.Shallow2DBoundary.GraphStateRank
import QuantumComplexityTheory.Shallow2DBoundary.CutRankBasic
import QuantumComplexityTheory.Shallow2DBoundary.CutRankGeneratorBound
import QuantumComplexityTheory.Shallow2DBoundary.IdentityMember

set_option autoImplicit false

/-!

# shallow-2d formalization: field-phase invariance of the cut rank (T9.64)

This file formalizes the **field-phase invariance** statement of Theorem A14
(technical note `T9.64`) of the research draft:
for a product input state whose amplitudes are **all nonzero**, a `CZ` layer on an
oriented simple graph and a subsequent product single-qubit layer, the cut rank of
the output across any cut `S` is `2 ^ f2Rank E S`, independent of every amplitude
of the input and of the single-qubit gates.

Main results:

* `productAmplitude_glue` — the product amplitude of a glued bit string factors as
  a product over `S` times a product over `Sᶜ`;
* `cutMatrix_czState_productAmplitude_eq` — the cut matrix of
  `czState E (∏ i, f i (x i))` is a nonzero row diagonal, the cut matrix of the graph
  state `graphState E`, and a nonzero column diagonal;
* `cutRank_czState_productAmplitude_eq_graphState` — deleting those nonzero
  diagonals does not change the rank (`rank_diag_scale`);
* `cutRank_fieldPhase_eq_two_pow_f2Rank` — the phase-decorated `CZ` state has the
  same cut rank as the graph state, hence `2 ^ f2Rank E S`;
* `apply1q_mul`, `cutRank_apply1q_eq`, `cutRank_apply1qList_eq` — an invertible
  single-qubit gate (equivalently, a `1q` gate with a unit determinant) preserves
  the cut rank, and so does a whole single-qubit layer;
* `cutRank_fieldPhase_invariant` — **T9.64**: the cut rank after the `CZ` layer and
  the single-qubit layer is `2 ^ f2Rank E S`;
* `cutRank_fieldPhase_eq_one_iff` — the `rank`-one criterion: the cut rank is one
  exactly when `S` is a union of connected components of `E`.

**Which hypotheses are used.**  The graph hypothesis `hE : ∀ i j, (i, j) ∈ E →
(j, i) ∉ E` (one stored orientation per undirected edge) is needed only when the
crossing kernel is identified with the `F₂` character matrix; it enters through
`cutRank_graphState_eq_two_pow_f2Rank`.  The all-amplitudes-nonzero hypothesis
`hf : ∀ i b, f i b ≠ 0` is what makes the row and column diagonals invertible.

**Boundary.**  This file proves the exact-rank statement with the right-hand side
written as `2 ^ f2Rank E S` (equivalently `2 ^ graphCutRank E S` via
`f2Rank_eq_graphCutRank`).  It does **not** formalize the necessity example of
`PAPER-ISSUES-R403.md` item M3 (`|00⟩`, one `CZ` edge, `S = {0}`), where dropping
`hf` makes the formula fail because the diagonal scaling is not invertible; that
example is only recorded in the source note.  No existing module is modified.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped Matrix BigOperators

variable {n : ℕ}

/-! ## 1. The product amplitude and its behaviour on a glued bit string -/

/-- The product amplitude `x ↦ ∏ i, f i (x i)` of a fully separable state. -/
def productAmplitude (f : Fin n → Bool → ℂ) : State n :=
  fun x => ∏ i, f i (x i)

@[simp] lemma productAmplitude_apply (f : Fin n → Bool → ℂ) (x : BitString n) :
    productAmplitude f x = ∏ i, f i (x i) := rfl

/-- `czState` only multiplies by the `CZ` phase. -/
lemma czState_productAmplitude_apply (E : Finset (Fin n × Fin n))
    (f : Fin n → Bool → ℂ) (x : BitString n) :
    czState E (productAmplitude f) x = (∏ i, f i (x i)) * czPhase E x := rfl

/-- The `S`-side amplitude of an assignment `a`. -/
def rowAmplitude (S : Finset (Fin n)) (f : Fin n → Bool → ℂ)
    (a : ↥S → Bool) : ℂ :=
  ∏ q : ↥S, f q (a q)

/-- The `Sᶜ`-side amplitude of an assignment `b`. -/
def colAmplitude (S : Finset (Fin n)) (f : Fin n → Bool → ℂ)
    (b : ComplIndex S → Bool) : ℂ :=
  ∏ q : ComplIndex S, f q (b q)

/-- **The product amplitude splits over the cut.** -/
lemma productAmplitude_glue (S : Finset (Fin n)) (f : Fin n → Bool → ℂ)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    (∏ i, f i (glueBits S a b i)) = rowAmplitude S f a * colAmplitude S f b := by
  classical
  unfold rowAmplitude colAmplitude
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n))
    (fun q => q ∈ S) (fun q => f q (glueBits S a b q))]
  congr 1
  · rw [Finset.prod_subtype (s := Finset.univ.filter (fun q : Fin n => q ∈ S))
      (p := fun x => x ∈ S) (h := fun x => by simp)]
    refine Finset.prod_congr rfl (fun q _ => ?_)
    have hq : (q : Fin n) ∈ S := q.2
    simp [glueBits, hq]
  · rw [Finset.prod_subtype (s := Finset.univ.filter (fun q : Fin n => q ∉ S))
      (p := fun x => x ∈ Finset.univ.filter (fun q : Fin n => q ∉ S))
      (h := fun x => Iff.rfl)]
    refine Finset.prod_congr rfl (fun q _ => ?_)
    have hq : (q : Fin n) ∉ S := mem_complFilter.mp q.2
    simp [glueBits, hq]

/-! ## 2. The cut matrix of the phase-decorated `CZ` state -/

/-- The uniform amplitude, as a constant. -/
private def uniformAmp (n : ℕ) : ℂ := ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹

private lemma uniformAmp_ne_zero : uniformAmp n ≠ 0 :=
  sqrt_inv_ne_zero (n := n)

private lemma plusState_eq_uniformAmp (x : BitString n) : plusState n x = uniformAmp n := rfl

/-- **The cut matrix of the phase-decorated `CZ` state**, pointwise: a row
amplitude, the graph-state cut matrix and a column amplitude times the inverse
uniform amplitude. -/
lemma cutMatrix_czState_productAmplitude_apply (E : Finset (Fin n × Fin n))
    (f : Fin n → Bool → ℂ) (S : Finset (Fin n))
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    cutMatrix (czState E (productAmplitude f)) S a b =
      rowAmplitude S f a * cutMatrix (graphState E) S a b *
        (colAmplitude S f b * (uniformAmp n)⁻¹) := by
  classical
  rw [cutMatrix_apply_eq, cutMatrix_apply_eq, czState_productAmplitude_apply,
    graphState_apply, plusState_eq_uniformAmp, productAmplitude_glue]
  have hc : uniformAmp n ≠ 0 := uniformAmp_ne_zero
  field_simp

/-- **The cut matrix of the phase-decorated `CZ` state is a row diagonal times the
graph-state cut matrix times a column diagonal.** -/
theorem cutMatrix_czState_productAmplitude_eq (E : Finset (Fin n × Fin n))
    (f : Fin n → Bool → ℂ) (S : Finset (Fin n)) :
    cutMatrix (czState E (productAmplitude f)) S =
      Matrix.diagonal (rowAmplitude S f) * cutMatrix (graphState E) S *
        Matrix.diagonal (fun b : ComplIndex S → Bool =>
        colAmplitude S f b * (uniformAmp n)⁻¹) := by
  ext a b
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  exact cutMatrix_czState_productAmplitude_apply E f S a b

/-- The row amplitude is nonzero when every single-site amplitude is nonzero. -/
lemma rowAmplitude_ne_zero (S : Finset (Fin n)) (f : Fin n → Bool → ℂ)
    (hf : ∀ i b, f i b ≠ 0) (a : ↥S → Bool) : rowAmplitude S f a ≠ 0 := by
  unfold rowAmplitude
  exact Finset.prod_ne_zero_iff.mpr (fun q _ => hf q.1 (a q))

/-- The column amplitude is nonzero when every single-site amplitude is nonzero. -/
lemma colAmplitude_ne_zero (S : Finset (Fin n)) (f : Fin n → Bool → ℂ)
    (hf : ∀ i b, f i b ≠ 0) (b : ComplIndex S → Bool) : colAmplitude S f b ≠ 0 := by
  unfold colAmplitude
  exact Finset.prod_ne_zero_iff.mpr (fun q _ => hf q.1 (b q))

/-- **Deleting the two nonzero diagonals preserves the cut rank.** -/
theorem cutRank_czState_productAmplitude_eq_graphState (E : Finset (Fin n × Fin n))
    (f : Fin n → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0) (S : Finset (Fin n)) :
    cutRank (czState E (productAmplitude f)) S = cutRank (graphState E) S := by
  classical
  unfold cutRank
  rw [cutMatrix_czState_productAmplitude_eq]
  have hEq : Matrix.diagonal (rowAmplitude S f) * cutMatrix (graphState E) S *
        Matrix.diagonal (fun b : ComplIndex S → Bool =>
          colAmplitude S f b * (uniformAmp n)⁻¹) =
      ((fun a b => rowAmplitude S f a * cutMatrix (graphState E) S a b *
          (colAmplitude S f b * (uniformAmp n)⁻¹)) :
        Matrix (↥S → Bool) (ComplIndex S → Bool) ℂ) := by
    ext a b
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hEq]
  exact rank_diag_scale (cutMatrix (graphState E) S) (rowAmplitude S f)
    (fun b => colAmplitude S f b * (uniformAmp n)⁻¹)
    (rowAmplitude_ne_zero S f hf)
    (fun b => mul_ne_zero (colAmplitude_ne_zero S f hf b) (inv_ne_zero uniformAmp_ne_zero))

/-- **The phase-decorated `CZ` state has cut rank `2 ^ f2Rank`.** -/
theorem cutRank_fieldPhase_eq_two_pow_f2Rank (E : Finset (Fin n × Fin n))
    (hE : ∀ i j, (i, j) ∈ E → (j, i) ∉ E)
    (f : Fin n → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0) (S : Finset (Fin n)) :
    cutRank (czState E (productAmplitude f)) S = 2 ^ f2Rank E S := by
  rw [cutRank_czState_productAmplitude_eq_graphState E f hf S,
    cutRank_graphState_eq_two_pow_f2Rank E S hE]

/-! ## 3. Single-qubit layers with unit determinant are cut-rank preserving -/

/-- **Composition of equal-site single-qubit gates.** -/
lemma apply1q_mul (U V : Matrix2) (i : Fin n) (ψ : State n) :
    apply1q U i (apply1q V i ψ) = apply1q (U * V) i ψ := by
  funext x
  simp only [apply1q, Function.update_self, Function.update_idem]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_bool]
  simp only [bitIdx, Bool.false_eq_true, ite_true, ite_false]
  ring

/-- **A single-qubit gate with unit determinant preserves the cut rank.** -/
theorem cutRank_apply1q_eq (U : Matrix2) (i : Fin n) (ψ : State n)
    (S : Finset (Fin n)) (hU : IsUnit U.det) :
    cutRank (apply1q U i ψ) S = cutRank ψ S := by
  refine le_antisymm (cutRank_apply1q_le U i ψ S) ?_
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  have hcomp : apply1q U⁻¹ i (apply1q U i ψ) = ψ := by
    rw [apply1q_mul, hVU, apply1q_one]
  calc cutRank ψ S = cutRank (apply1q U⁻¹ i (apply1q U i ψ)) S := by rw [hcomp]
    _ ≤ cutRank (apply1q U i ψ) S := cutRank_apply1q_le U⁻¹ i _ S

/-- **A one-qubit layer all of whose determinants are units preserves the cut rank.** -/
theorem cutRank_apply1qList_eq (L : List (Fin n × Matrix2)) (ψ : State n)
    (S : Finset (Fin n)) (hL : ∀ p ∈ L, IsUnit p.2.det) :
    cutRank (apply1qList L ψ) S = cutRank ψ S := by
  induction L with
  | nil => rfl
  | cons p t ih =>
      have hp : IsUnit p.2.det := hL p (by simp)
      have ht : ∀ q ∈ t, IsUnit q.2.det := fun q hq => hL q (by simp [hq])
      show cutRank (apply1q p.2 p.1 (apply1qList t ψ)) S = cutRank ψ S
      rw [cutRank_apply1q_eq p.2 p.1 _ S hp, ih ht]

/-! ## 4. Field-phase invariance (T9.64) -/

/-- **T9.64, field-phase invariance of the cut rank.**  For a product input state
with all amplitudes nonzero, a `CZ` layer on an oriented simple graph and a product
single-qubit layer all of whose determinants are units, the cut rank across `S` is
`2 ^ f2Rank E S`, independent of the input amplitudes and of the gates. -/
theorem cutRank_fieldPhase_invariant (E : Finset (Fin n × Fin n))
    (hE : ∀ i j, (i, j) ∈ E → (j, i) ∉ E)
    (f : Fin n → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0)
    (L : List (Fin n × Matrix2)) (hL : ∀ p ∈ L, IsUnit p.2.det)
    (S : Finset (Fin n)) :
    cutRank (apply1qList L (czState E (productAmplitude f))) S = 2 ^ f2Rank E S := by
  rw [cutRank_apply1qList_eq L _ S hL,
    cutRank_fieldPhase_eq_two_pow_f2Rank E hE f hf S]

/-- **T9.64 in graph-cut-rank form.**  Since `f2Rank E S = graphCutRank E S`, the
same cut rank is `2 ^ graphCutRank E S`, the form displayed in the source theorem. -/
theorem cutRank_fieldPhase_invariant_graphCutRank (E : Finset (Fin n × Fin n))
    (hE : ∀ i j, (i, j) ∈ E → (j, i) ∉ E)
    (f : Fin n → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0)
    (L : List (Fin n × Matrix2)) (hL : ∀ p ∈ L, IsUnit p.2.det)
    (S : Finset (Fin n)) :
    cutRank (apply1qList L (czState E (productAmplitude f))) S = 2 ^ graphCutRank E S := by
  rw [cutRank_fieldPhase_invariant E hE f hf L hL S, f2Rank_eq_graphCutRank]

/-- `2 ^ m = 1` only for `m = 0`. -/
lemma two_pow_eq_one_iff {m : ℕ} : 2 ^ m = 1 ↔ m = 0 := by
  constructor
  · intro h
    by_contra hm
    have hpos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hle : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hpos
    rw [h] at hle
    norm_num at hle
  · rintro rfl
    exact pow_zero 2

/-- **The rank-one criterion of T9.64.**  Under the hypotheses of T9.64 the cut rank
is one exactly when `S` is a union of connected components of the graph `E`. -/
theorem cutRank_fieldPhase_eq_one_iff (E : Finset (Fin n × Fin n))
    (hE : ∀ i j, (i, j) ∈ E → (j, i) ∉ E)
    (f : Fin n → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0)
    (L : List (Fin n × Matrix2)) (hL : ∀ p ∈ L, IsUnit p.2.det)
    (S : Finset (Fin n)) :
    cutRank (apply1qList L (czState E (productAmplitude f))) S = 1 ↔
      ComponentsUnion E S := by
  rw [cutRank_fieldPhase_invariant E hE f hf L hL S, two_pow_eq_one_iff,
    f2Rank_eq_graphCutRank]
  exact (graphCutRank_eq_zero_iff E S).trans (noCrossing_iff_union_components E S)

end

end QuantumComplexityTheory.Shallow2DBoundary
