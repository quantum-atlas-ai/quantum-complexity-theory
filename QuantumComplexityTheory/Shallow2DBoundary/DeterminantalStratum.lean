/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.RankOneMeasureZero
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!

# P9.134, the determinantal stratum `Θ_r(S)` is a proper algebraic subset with empty interior

Source: `RANK1-COVER-P39.md` (proposition P34-3; inventory: P9.134). For a fixed cut `S` the set of
gate parameters on which the cut matrix has rank `> r` is detected by a nonvanishing `(r+1) × (r+1)`
minor. The determinantal stratum `Θ_r(S)` is the common zero set of all `(r+1) × (r+1)` minors of
the cut matrix: it is the **true determinantal subvariety** cut out by those minor polynomials.

**Minimal model.** Parameter space `ℝ^m`, cut-matrix entries multivariate polynomials
`M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ)` evaluated at a parameter point. Then:

* `minorDet` — the `(r+1) × (r+1)` minor polynomial `det (M.submatrix rows cols)`;
* `minorDet_eval` — evaluation commutes with the determinant: the evaluated minor polynomial is the
  determinant of the evaluated submatrix;
* `stratum` — the determinantal stratum `Θ_r`: the common zero set of all minor polynomials; it is
  algebraic by definition;
* `stratum_proper` — if some parameter point has a nonzero `(r+1)`-minor (the hypothesis that the
  stratum is a **proper** subvariety), then `Θ_r` is not the whole space;
* `stratum_interior_empty` — under the same hypothesis `Θ_r` has empty interior (a polynomial
  vanishing on an open ball vanishes everywhere, `poly_zero_on_ball`);
* `determinantal_stratum_summary` — the packaged statement.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.DeterminantalStratum

open scoped Matrix BigOperators
open MvPolynomial
open QuantumComplexityTheory.Shallow2DBoundary.RankOneMeasureZero

noncomputable section

variable {m a b : ℕ}

/-- The `(r+1) × (r+1)` minor polynomial of a polynomial matrix, on the selected rows and
columns. -/
def minorDet (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ)) {r : ℕ}
    (rows : Fin (r + 1) → Fin a) (cols : Fin (r + 1) → Fin b) : MvPolynomial (Fin m) ℂ :=
  Matrix.det (M.submatrix rows cols)

/-- **Evaluation commutes with the determinant**: the evaluated minor polynomial is the
determinant of the evaluated submatrix. -/
theorem minorDet_eval (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ)) {r : ℕ}
    (rows : Fin (r + 1) → Fin a) (cols : Fin (r + 1) → Fin b) (p : Fin m → ℝ) :
    evalAt p (minorDet M rows cols) =
      Matrix.det ((polyMat M p).submatrix rows cols) := by
  rw [minorDet, Matrix.det_apply', Matrix.det_apply']
  rw [evalAt, map_sum]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [map_mul, map_intCast, map_prod]
  simp only [evalAt, polyMat, Matrix.submatrix, Matrix.map_apply, Matrix.of_apply]

/-- The determinantal stratum `Θ_r`: the common zero set of all `(r+1) × (r+1)` minors. -/
def stratum (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ)) (r : ℕ) : Set (Fin m → ℝ) :=
  fun p => ∀ (rows : Fin (r + 1) → Fin a) (cols : Fin (r + 1) → Fin b),
    evalAt p (minorDet M rows cols) = 0

/-- **Properness**: if some parameter point has a nonzero `(r+1)`-minor, the determinantal stratum
is a proper subset. -/
theorem stratum_proper (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ)) {r : ℕ}
    (h : ∃ (p : Fin m → ℝ) (rows : Fin (r + 1) → Fin a) (cols : Fin (r + 1) → Fin b),
      evalAt p (minorDet M rows cols) ≠ 0) :
    stratum M r ≠ Set.univ := by
  obtain ⟨p₀, rows, cols, hp⟩ := h
  intro huniv
  have hmem : p₀ ∈ stratum M r := by rw [huniv]; exact Set.mem_univ p₀
  exact hp (hmem rows cols)

/-- **Low-rank points lie in the stratum**: if the evaluated matrix has rank at most `r`, then all
`(r+1) × (r+1)` minors vanish. (The converse — the general minor criterion — is not formalised
here.) -/
theorem lowRank_mem_stratum (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ)) {r : ℕ}
    {p : Fin m → ℝ} (h : (polyMat M p).rank ≤ r) : p ∈ stratum M r := by
  intro rows cols
  rw [minorDet_eval]
  by_contra hdet
  -- a nonzero determinant gives linearly independent columns of the submatrix
  set A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := (polyMat M p).submatrix rows cols with hA
  have hli : LinearIndependent ℂ A.col := Matrix.linearIndependent_cols_of_det_ne_zero hdet
  have hcard : Fintype.card (Fin (r + 1)) = r + 1 := Fintype.card_fin (r + 1)
  have hrank : A.rank = r + 1 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    rw [finrank_span_eq_card hli]
    simp
  have hle : A.rank ≤ (polyMat M p).rank := by
    rw [hA]
    exact Matrix.rank_submatrix_le _ _ _
  omega

/-- **Empty interior**: if some parameter point has a nonzero `(r+1)`-minor, the determinantal
stratum has empty interior. -/
theorem stratum_interior_empty (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ)) {r : ℕ}
    (h : ∃ (p : Fin m → ℝ) (rows : Fin (r + 1) → Fin a) (cols : Fin (r + 1) → Fin b),
      evalAt p (minorDet M rows cols) ≠ 0) :
    interior (stratum M r) = ∅ := by
  obtain ⟨p₀, rows₀, cols₀, hp₀⟩ := h
  ext u
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hu
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
  have hzero : ∀ p : Fin m → ℝ, p ∈ stratum M r := by
    intro p rows cols
    refine poly_zero_on_ball (u := u) (f := minorDet M rows cols) hε ?_ p
    intro q hq
    have hq' : q ∈ stratum M r := interior_subset (hball hq)
    exact hq' rows cols
  have hmem : p₀ ∈ stratum M r := hzero p₀
  exact hp₀ (hmem rows₀ cols₀)

/-- **P9.134**: the determinantal stratum `Θ_r(S)` is a proper algebraic subset with empty
interior, as soon as some parameter point has a nonzero `(r+1)`-minor. -/
theorem determinantal_stratum_summary (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    {r : ℕ}
    (h : ∃ (p : Fin m → ℝ) (rows : Fin (r + 1) → Fin a) (cols : Fin (r + 1) → Fin b),
      evalAt p (minorDet M rows cols) ≠ 0) :
    interior (stratum M r) = ∅ ∧ stratum M r ≠ Set.univ :=
  ⟨stratum_interior_empty M h, stratum_proper M h⟩

end

end QuantumComplexityTheory.Shallow2DBoundary.DeterminantalStratum
