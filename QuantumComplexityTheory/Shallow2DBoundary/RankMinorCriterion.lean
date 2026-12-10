/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.DeterminantalStratum
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-!

# The rank–minor criterion, both directions (support for `P9.134`)

`DeterminantalStratum.lean` defines the determinantal stratum `Θ_r` of a polynomial matrix family as
the common zero set of all `(r + 1) × (r + 1)` minors and proves one direction of the minor
criterion (`lowRank_mem_stratum`: rank `≤ r` at a parameter point implies all minors vanish there).
The other direction was left open, which is why `P9.134` is recorded as partial.

This file proves the missing direction for an arbitrary matrix over `ℂ`:

* `exists_linearIndependent_cols_of_le_rank`: a matrix of rank at least `k` has `k` linearly
  independent columns (a basis subset of the column space, cut down to `k` vectors);
* `exists_submatrix_det_ne_zero_of_le_rank`: a matrix of rank at least `k` has a `k × k` submatrix
  with nonzero determinant (take the `k` independent columns, transpose, take `k` independent rows;
  a square matrix with independent rows is invertible);
* `mem_stratum_iff_rank_le`: in the polynomial model, `Θ_r` is *exactly* the set of parameter points
  where the evaluated matrix has rank at most `r`.

Consequences in the polynomial model:

* `stratum_proper_of_rank`, `stratum_interior_empty_of_rank`: the properness and the
  empty-interior statements of `P9.134` hold under the natural hypothesis "some parameter point has
  rank `> r`" (equivalently, by `rank_gt_iff_exists_minor_ne_zero`, some `(r + 1)`-minor does not
  vanish there);
* `stratum_on_subfamily_of_constant_rank`: on a subfamily on which the rank is a constant `ρ`, the
  stratum is either the whole subfamily or disjoint from it (item 3 of the source, conditional on
  the rank being constant there).

**Not formalised.** That the cut matrix of a concrete circuit is a polynomial function of the
single-qubit gates (the family is a hypothesis of the model, as in `RankOneMeasureZero.lean`), and
the rank-constancy of the diagonal subfamily for ranks other than `1`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.RankMinorCriterion

open scoped Matrix BigOperators
open QuantumComplexityTheory.Shallow2DBoundary.RankOneMeasureZero
open QuantumComplexityTheory.Shallow2DBoundary.DeterminantalStratum

noncomputable section

variable {m a b : ℕ}

/-! ### 1. From the rank to linearly independent columns -/

/-- **A matrix of rank at least `k` has `k` linearly independent columns.** -/
lemma exists_linearIndependent_cols_of_le_rank {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ) {k : ℕ}
    (hk : k ≤ A.rank) :
    ∃ cols : Fin k → Fin b, LinearIndependent ℂ (fun j => A.col (cols j)) := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols] at hk
  -- a basis subset of the column space
  obtain ⟨bs, hbs, hbspan, hbli⟩ := exists_linearIndependent ℂ (Set.range A.col)
  have hfin : bs.Finite := (Set.finite_range A.col).subset hbs
  letI : Fintype bs := hfin.fintype
  have hr : Set.range (Subtype.val : bs → Fin a → ℂ) = bs := by
    ext x
    simp
  -- the number of chosen columns is the dimension of the column space (no rewriting of spans here:
  -- the type-class instances depend on the set, so go through monotonicity of the dimension)
  have hcard : Fintype.card bs = Module.finrank ℂ ↥(Submodule.span ℂ bs) :=
    le_antisymm
      ((finrank_span_eq_card hbli).symm.le.trans (Submodule.finrank_mono (Submodule.span_mono hr.le)))
      ((Submodule.finrank_mono (Submodule.span_mono hr.ge)).trans (finrank_span_eq_card hbli).le)
  have hk' : k ≤ Fintype.card bs :=
    hk.trans ((Submodule.finrank_mono hbspan.ge).trans hcard.ge)
  -- cut it down to k columns
  obtain ⟨t, htb, htcard⟩ := Finset.exists_subset_card_eq (s := hfin.toFinset) (n := k)
    (by rw [Set.Finite.card_toFinset]; exact hk')
  have htcard' : Fintype.card ↥t = k := by rw [Fintype.card_coe, htcard]
  obtain ⟨e⟩ : Nonempty (Fin k ≃ ↥t) := ⟨(Fintype.equivFinOfCardEq htcard').symm⟩
  have hmembs : ∀ x : ↥t, (x : Fin a → ℂ) ∈ bs := fun x => (Set.Finite.mem_toFinset hfin).mp (htb x.2)
  have hrange : ∀ x : ↥t, ∃ j : Fin b, A.col j = (x : Fin a → ℂ) :=
    fun x => Set.mem_range.mp (hbs (hmembs x))
  choose idx hidx using hrange
  refine ⟨idx ∘ e, ?_⟩
  have hincl : Function.Injective (fun x : ↥t => (⟨x.1, hmembs x⟩ : bs)) :=
    fun x₁ x₂ h => Subtype.ext (congrArg (fun y : bs => (y : Fin a → ℂ)) h)
  have hli : LinearIndependent ℂ (fun i : Fin k => ((e i : ↥t) : Fin a → ℂ)) :=
    hbli.comp ((fun x : ↥t => (⟨x.1, hmembs x⟩ : bs)) ∘ e) (hincl.comp e.injective)
  have heq : (fun j : Fin k => A.col (idx (e j))) =
      fun i : Fin k => ((e i : ↥t) : Fin a → ℂ) := funext fun i => hidx _
  simp only [Function.comp_apply]
  rw [heq]
  exact hli

/-- A matrix with linearly independent columns has full column rank. -/
lemma rank_eq_card_of_linearIndependent_cols {a k : ℕ} (C : Matrix (Fin a) (Fin k) ℂ)
    (h : LinearIndependent ℂ C.col) : C.rank = k := by
  rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card h, Fintype.card_fin]

/-- **Rank at least `k` gives a nonzero `k × k` minor.** -/
theorem exists_submatrix_det_ne_zero_of_le_rank {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ) {k : ℕ}
    (hk : k ≤ A.rank) :
    ∃ (rows : Fin k → Fin a) (cols : Fin k → Fin b), (A.submatrix rows cols).det ≠ 0 := by
  classical
  obtain ⟨cols, hcols⟩ := exists_linearIndependent_cols_of_le_rank A hk
  have hcolC : LinearIndependent ℂ (A.submatrix id cols).col := hcols
  have hC : (A.submatrix id cols).rank = k := rank_eq_card_of_linearIndependent_cols _ hcolC
  have hCt : ((A.submatrix id cols))ᵀ.rank = k := by
    rw [Matrix.rank_transpose]
    exact hC
  obtain ⟨rows, hrows⟩ :=
    exists_linearIndependent_cols_of_le_rank (A.submatrix id cols)ᵀ (le_of_eq hCt.symm)
  have hrowB : LinearIndependent ℂ (A.submatrix rows cols).row := hrows
  have hu : IsUnit (A.submatrix rows cols) :=
    (Matrix.linearIndependent_row_iff_isUnit).mp hrowB
  exact ⟨rows, cols, ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero⟩

/-! ### 2. The complete minor criterion in the polynomial model -/

/-- **The determinantal stratum is exactly the low-rank locus**: `p ∈ Θ_r` iff the evaluated matrix
has rank at most `r`. -/
theorem mem_stratum_iff_rank_le (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ)) (r : ℕ)
    {p : Fin m → ℝ} : p ∈ stratum M r ↔ (polyMat M p).rank ≤ r := by
  constructor
  · intro hmem
    by_contra hcon
    have hk : r + 1 ≤ (polyMat M p).rank := by omega
    obtain ⟨rows, cols, hdet⟩ := exists_submatrix_det_ne_zero_of_le_rank _ hk
    have h1 : evalAt p (minorDet M rows cols) ≠ 0 := by
      rw [minorDet_eval]
      exact hdet
    exact h1 (hmem rows cols)
  · intro h
    exact lowRank_mem_stratum M h

/-- "Some parameter point has rank `> r`" is the same as "some `(r + 1)`-minor does not vanish at
some parameter point". -/
theorem rank_gt_iff_exists_minor_ne_zero (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (r : ℕ) :
    (∃ p : Fin m → ℝ, r < (polyMat M p).rank) ↔
      ∃ (p : Fin m → ℝ) (rows : Fin (r + 1) → Fin a) (cols : Fin (r + 1) → Fin b),
        evalAt p (minorDet M rows cols) ≠ 0 := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨rows, cols, hdet⟩ :=
      exists_submatrix_det_ne_zero_of_le_rank _ (show r + 1 ≤ (polyMat M p).rank by omega)
    exact ⟨p, rows, cols, by rw [minorDet_eval]; exact hdet⟩
  · rintro ⟨p, rows, cols, hne⟩
    refine ⟨p, ?_⟩
    rw [minorDet_eval] at hne
    have hle : r + 1 ≤ ((polyMat M p).submatrix rows cols).rank :=
      (rank_eq_card_of_linearIndependent_cols _
        (Matrix.linearIndependent_cols_of_det_ne_zero hne)).symm.le
    exact lt_of_lt_of_le (Nat.lt_succ_self r) (hle.trans (Matrix.rank_submatrix_le _ _ _))

/-- **Properness in rank form**: if some parameter point has rank `> r`, the stratum is proper. -/
theorem stratum_proper_of_rank (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ)) (r : ℕ)
    (h : ∃ p : Fin m → ℝ, r < (polyMat M p).rank) : stratum M r ≠ Set.univ :=
  stratum_proper (r := r) M (rank_gt_iff_exists_minor_ne_zero M r |>.mp h)

/-- **Empty interior in rank form**: if some parameter point has rank `> r`, the stratum has empty
interior. -/
theorem stratum_interior_empty_of_rank (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (r : ℕ) (h : ∃ p : Fin m → ℝ, r < (polyMat M p).rank) :
    interior (stratum M r) = ∅ :=
  stratum_interior_empty (r := r) M (rank_gt_iff_exists_minor_ne_zero M r |>.mp h)

/-- **Item 3 of the source, conditional form.** On a subfamily `D` on which the rank of the
evaluated matrix is a constant `ρ`, the stratum is either all of `D` (if `ρ ≤ r`) or disjoint from
`D` (if `r < ρ`). -/
theorem stratum_on_subfamily_of_constant_rank (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (r : ℕ) (D : Set (Fin m → ℝ)) (ρ : ℕ) (hρ : ∀ p ∈ D, (polyMat M p).rank = ρ) :
    (D ⊆ stratum M r ∧ ρ ≤ r) ∨ (D ∩ stratum M r = ∅ ∧ r < ρ) := by
  rcases lt_or_ge r ρ with h | h
  · refine Or.inr ⟨?_, h⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro p ⟨hp, hs⟩
    have hle := (mem_stratum_iff_rank_le M r).mp hs
    rw [hρ p hp] at hle
    exact absurd hle (not_le.mpr h)
  · exact Or.inl ⟨fun p hp => (mem_stratum_iff_rank_le M r).mpr ((le_of_eq (hρ p hp)).trans h), h⟩

/-- **`P9.134` with the complete minor criterion.** -/
theorem rank_minor_criterion_summary (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (r : ℕ) :
    (∀ p : Fin m → ℝ, p ∈ stratum M r ↔ (polyMat M p).rank ≤ r) ∧
      ((∃ p : Fin m → ℝ, r < (polyMat M p).rank) ↔
        ∃ (p : Fin m → ℝ) (rows : Fin (r + 1) → Fin a) (cols : Fin (r + 1) → Fin b),
          evalAt p (minorDet M rows cols) ≠ 0) ∧
      (∀ h : ∃ p : Fin m → ℝ, r < (polyMat M p).rank,
        interior (stratum M r) = ∅ ∧ stratum M r ≠ Set.univ) :=
  ⟨fun p => mem_stratum_iff_rank_le M r (p := p), rank_gt_iff_exists_minor_ne_zero M r,
    fun h => ⟨stratum_interior_empty_of_rank M r h, stratum_proper_of_rank M r h⟩⟩

end

end QuantumComplexityTheory.Shallow2DBoundary.RankMinorCriterion
