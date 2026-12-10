import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!

# The `2 × 2` minor criterion for rank `≤ 1` (P9.60)

Source: the research draft
§9.29.2 (proposition P9.60, originally P23-1), inventory row `P9.60`.

The inventory row states “`rank M = 1 ⟺` all `2 × 2` minors vanish”. That
literal form is false: the zero matrix has all `2 × 2` minors equal to zero but
has rank `0`. The correct statements, both proved here for an arbitrary complex
matrix `M : Matrix m n ℂ` with finite `m`, `n`, are

* `rank_le_one_iff_minors`:
  `M.rank ≤ 1 ↔ AllTwoByTwoMinorsVanish M`;
* `rank_eq_one_iff_minors`:
  `M.rank = 1 ↔ AllTwoByTwoMinorsVanish M ∧ M ≠ 0`.

Here `AllTwoByTwoMinorsVanish M` is the entrywise statement
`∀ i j k l, M i j * M k l = M i l * M k j`, i.e. every `2 × 2` submatrix has
vanishing determinant. The `Fin 2` special case is recorded separately
(`allTwoByTwoMinorsVanish_fin2_iff`: only the single minor
`M 0 0 * M 1 1 - M 0 1 * M 1 0` has to be checked), and
`not_forall_rank_eq_one_iff_minors` formally records the failure of the naive
equality form.

The proof goes through the row span. `M.rank` is the dimension of the span of
the rows (`Matrix.rank_eq_finrank_span_row`). A space of dimension `≤ 1` has a
single vector of which every vector is a scalar multiple
(`finrank_le_one_iff`), which makes any two rows proportional and hence
all minors vanish. Conversely, if all minors vanish and some row `r` has a
nonzero entry `r j₀ ≠ 0`, then the minor relation
`M k j₀ * r l = M k l * r j₀` shows that row `k` equals
`(M k j₀ / r j₀) • r`; the zero case (all rows are zero) is the zero matrix.

Nothing here is specific to cut matrices `B_S`: this file does not define the
witness encoding (four basis-state indices, `2n` bits) or connect the criterion
to circuits, states or the verification-cost statements P9.61–P9.63.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open Module

/-- `AllTwoByTwoMinorsVanish M` says that every `2 × 2` submatrix of `M` has
vanishing determinant, written entrywise as
`M i j * M k l = M i l * M k j`. -/
def AllTwoByTwoMinorsVanish {m n : Type*} (M : Matrix m n ℂ) : Prop :=
  ∀ i j k l, M i j * M k l = M i l * M k j

/-- The zero matrix has all `2 × 2` minors equal to zero. -/
theorem allTwoByTwoMinorsVanish_zero {m n : Type*} :
    AllTwoByTwoMinorsVanish (0 : Matrix m n ℂ) := by
  intro i j k l
  simp

/-- For a `2 × 2` matrix only the single minor at `(0,0),(1,1)` has to be
checked. -/
theorem allTwoByTwoMinorsVanish_fin2_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    AllTwoByTwoMinorsVanish M ↔ M 0 0 * M 1 1 = M 0 1 * M 1 0 := by
  constructor
  · intro h
    exact h 0 0 1 1
  · intro h i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp_all [mul_comm]

/-- A matrix with a nonzero entry has positive rank. -/
theorem rank_pos_of_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℂ} (hne : M ≠ 0) : 0 < M.rank := by
  have hex : ∃ i j, M i j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hne (by ext i j; exact h i j)
  obtain ⟨i, j, hij⟩ := hex
  rw [Matrix.rank_eq_finrank_span_cols, Module.finrank_pos_iff_exists_ne_zero]
  refine ⟨⟨M.col j, Submodule.subset_span ⟨j, rfl⟩⟩, ?_⟩
  intro hzero
  apply hij
  have h0 : M.col j i = 0 := congrFun (congrArg Subtype.val hzero) i
  simpa [Matrix.col_apply] using h0

/-- **P9.60, inequality form.** A finite complex matrix has rank at most one
if and only if all its `2 × 2` minors vanish. -/
theorem rank_le_one_iff_minors {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) :
    M.rank ≤ 1 ↔ AllTwoByTwoMinorsVanish M := by
  constructor
  · intro h
    set W : Submodule ℂ (n → ℂ) := Submodule.span ℂ (Set.range M.row) with hW
    have hrank : M.rank = finrank ℂ W := by
      rw [hW, Matrix.rank_eq_finrank_span_row]
    have hle : finrank ℂ W ≤ 1 := by rwa [← hrank]
    obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hle
    intro i j k l
    obtain ⟨ci, hci⟩ := hv ⟨M.row i, Submodule.subset_span ⟨i, rfl⟩⟩
    obtain ⟨ck, hck⟩ := hv ⟨M.row k, Submodule.subset_span ⟨k, rfl⟩⟩
    have hci' : ∀ t, ci * (v : n → ℂ) t = M i t := by
      intro t
      have h := congrFun (congrArg Subtype.val hci) t
      simpa [Matrix.row] using h
    have hck' : ∀ t, ck * (v : n → ℂ) t = M k t := by
      intro t
      have h := congrFun (congrArg Subtype.val hck) t
      simpa [Matrix.row] using h
    calc M i j * M k l = (ci * (v : n → ℂ) j) * (ck * (v : n → ℂ) l) := by
          rw [hci' j, hck' l]
      _ = (ci * (v : n → ℂ) l) * (ck * (v : n → ℂ) j) := by ring
      _ = M i l * M k j := by rw [hci' l, hck' j]
  · intro h
    set W : Submodule ℂ (n → ℂ) := Submodule.span ℂ (Set.range M.row) with hW
    have hrank : M.rank = finrank ℂ W := by
      rw [hW, Matrix.rank_eq_finrank_span_row]
    rw [hrank, finrank_le_one_iff]
    by_cases hrow : ∃ i, M.row i ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hrow
      have hex : ∃ j₀, M i₀ j₀ ≠ 0 := by
        by_contra hcon
        simp only [not_exists, not_not] at hcon
        exact hi₀ (by ext j; exact hcon j)
      obtain ⟨j₀, hj₀⟩ := hex
      let v : W := ⟨M.row i₀, Submodule.subset_span ⟨i₀, rfl⟩⟩
      have hv_val : (v : n → ℂ) = M.row i₀ := rfl
      refine ⟨v, ?_⟩
      intro w
      have hexp : ∃ c : ℂ, c • (v : n → ℂ) = (w : n → ℂ) := by
        refine Submodule.span_induction
          (p := fun x _ => ∃ c : ℂ, c • (v : n → ℂ) = x) ?_ ?_ ?_ ?_ w.2
        · rintro x ⟨i, rfl⟩
          refine ⟨M i j₀ / M i₀ j₀, ?_⟩
          funext t
          have hmin : M i j₀ * M i₀ t = M i t * M i₀ j₀ := h i j₀ i₀ t
          simp only [Pi.smul_apply, smul_eq_mul, hv_val]
          change M i j₀ / M i₀ j₀ * M i₀ t = M i t
          rw [div_mul_eq_mul_div, div_eq_iff hj₀]
          exact hmin
        · exact ⟨0, by simp⟩
        · rintro x y _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
          exact ⟨c₁ + c₂, by rw [add_smul, h₁, h₂]⟩
        · rintro a x _ ⟨c, hc⟩
          exact ⟨a * c, by rw [mul_smul, hc]⟩
      obtain ⟨c, hc⟩ := hexp
      exact ⟨c, Subtype.ext hc⟩
    · have hrow' : ∀ i, M.row i = 0 := by
        intro i
        by_contra hi
        exact hrow ⟨i, hi⟩
      have hWbot : W = ⊥ := by
        rw [hW, Submodule.span_eq_bot]
        rintro x ⟨i, rfl⟩
        exact hrow' i
      refine ⟨0, ?_⟩
      intro w
      refine ⟨0, ?_⟩
      have hw : (w : n → ℂ) = 0 := by
        have hmem : (w : n → ℂ) ∈ (⊥ : Submodule ℂ (n → ℂ)) := by
          rw [← hWbot]
          exact w.2
        simpa using hmem
      apply Subtype.ext
      simp [hw]

/-- **P9.60, equality form.** A finite complex matrix has rank exactly one iff
all its `2 × 2` minors vanish and the matrix is nonzero. -/
theorem rank_eq_one_iff_minors {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) :
    M.rank = 1 ↔ AllTwoByTwoMinorsVanish M ∧ M ≠ 0 := by
  constructor
  · intro h
    refine ⟨(rank_le_one_iff_minors M).mp h.le, ?_⟩
    rintro rfl
    rw [Matrix.rank_zero] at h
    exact zero_ne_one h
  · rintro ⟨hmin, hne⟩
    have hle : M.rank ≤ 1 := (rank_le_one_iff_minors M).mpr hmin
    have hpos : 0 < M.rank := rank_pos_of_ne_zero hne
    omega

/-- The `Fin 2` special case of `rank_le_one_iff_minors`. -/
theorem rank_le_one_iff_minor_fin2 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.rank ≤ 1 ↔ M 0 0 * M 1 1 = M 0 1 * M 1 0 := by
  rw [rank_le_one_iff_minors, allTwoByTwoMinorsVanish_fin2_iff]

/-- The naive equality form of P9.60 is false: the zero `2 × 2` matrix has all
minors equal to zero but rank `0`, not `1`. -/
theorem not_forall_rank_eq_one_iff_minors :
    ¬ (∀ M : Matrix (Fin 2) (Fin 2) ℂ,
        (M.rank = 1 ↔ AllTwoByTwoMinorsVanish M)) := by
  intro h
  have hzero : (0 : Matrix (Fin 2) (Fin 2) ℂ).rank = 1 :=
    (h 0).mpr allTwoByTwoMinorsVanish_zero
  rw [Matrix.rank_zero] at hzero
  exact zero_ne_one hzero

end QuantumComplexityTheory.Shallow2DBoundary
