/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ColumnCutProfile
import QuantumComplexityTheory.Shallow2DBoundary.RowCutProfile
import QuantumComplexityTheory.Shallow2DBoundary.FixedCutLinearDecision

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# T9.11, the cut-induced decisions are special cases of the linear-time theorem

Source: `AFFINE-HULL-GENERAL-P9.md` §3, theorem 2 (inventory: T9.11). A *cut-induced* cut is a
straight column cut or a straight row cut. The two special cases have the profiles that the fixed-cut
theorem `T9.3` needs:

* **column cut** (`P9.9`): every horizontal-row-pair strip sees a profile `11…1 00…0` (all-one prefix,
  all-zero suffix), the strip column width is `w_col = 1` and only one of the three brickwork layers
  crosses the cut (`k_S = 1`);
* **row cut** (`P9.10`): every strip is complete, empty, or cut in exactly its first row; all strips
  are complete when the cut index is even, and exactly one strip is cut when it is odd; the cut strip
  is cut exactly in its first row (block alignment).

Consequently the per-strip block structure is constant size, so the `T9.3` accounting gives `O(n)`
arithmetic operations with `O(1)` extra space (block size `κ = 4`, hence `timeCost 4 n ≤ 16 n`).

**What is formalised.** The special-case profiles (`columnCut_special`, `rowCut_special`,
`rowCut_cutStrip_firstRow`), the `O(n)` cost statement (`cutInduced_timeCost_le`,
`cutInduced_extraSpace`), and the summary (`cut_induced_is_special_case`).

**Not formalised.** The replay algorithm itself is not implemented (exactly as in `T9.3`); the
per-block rank-1 criterion is `C9.2`/`T9.3` and is quoted.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.CutInducedSpecial

open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.FixedCutLinearDecision
  (timeCost extraSpace blockWork kappa timeCost_standard extraSpace_standard timeCost_le_of_bound)

/-- A cut is **cut-induced** if it is a straight column cut or a straight row cut of the square grid. -/
def IsCutInduced {s : ℕ} (S : Finset (GridVertex s)) : Prop :=
  (∃ c : ℕ, S = columnCut s s c) ∨ (∃ r : ℕ, S = rowCut s r)

/-- **Special case 1 (column cut)**: `w_col = 1` on every nonempty strip and `k_S = 1`. -/
theorem columnCut_special {s c : ℕ} (hc : c + 1 < s) (hs : 0 < s) :
    (∀ j, (rows s j).Nonempty → colWidth (columnCut s s c) j = 1) ∧
      crossLayerCount (columnCut s s c) = 1 :=
  ⟨fun _ hj => columnCut_colWidth hc hj, columnCut_crossLayerCount hc hs⟩

/-- **Special case 2 (row cut)**: at most one strip is cut, the others are complete; an even cut
leaves every strip complete, an odd cut has a unique cut strip; the cut strip is cut exactly in its
first row. -/
theorem rowCut_special (s r : ℕ) :
    (∀ j, StripComplete s j r ∨ rowStrip s j ∩ rowCut s r = stripFirstRow s j) ∧
      (r % 2 = 0 → ∀ j, StripComplete s j r) ∧
      (0 < r → r % 2 = 1 → r < s → ∃! j, StripCut s j r) :=
  ⟨fun j => rowCut_strip_complete_or_firstRow s j r,
    fun hr j => even_rowCut_strip_complete s r hr j,
    fun h0 hr hrs => odd_rowCut_existsUnique_cutStrip s r h0 hr hrs⟩

/-- **Block alignment**: a strip that is cut by a straight row cut is cut exactly in its first row. -/
theorem rowCut_cutStrip_firstRow {s j r : ℕ} (hj : StripCut s j r) :
    rowStrip s j ∩ rowCut s r = stripFirstRow s j := by
  have hr : r = 2 * j + 1 := (rowCut_stripCut_iff s j r).mp hj |>.1
  exact rowStrip_inter_rowCut_eq_stripFirstRow s j r hr

/-- **The `O(n)` cost for a cut-induced decision**: with constant block size `4`, the `T9.3`
arithmetic accounting gives `timeCost 4 n ≤ 16 n`, i.e. `O(n)` operations. -/
theorem cutInduced_timeCost_le (n : ℕ) : timeCost 4 n ≤ 16 * n :=
  timeCost_le_of_bound (by norm_num [blockWork])

/-- The extra space is the constant `16 = 4²`, independent of `n` (i.e. `O(1)` space). -/
theorem cutInduced_extraSpace : extraSpace 4 = 16 := by
  norm_num [extraSpace]

/-- **The standard cut keeps the `T9.3` constant**: `κ = 1` gives exactly `n` operations. -/
theorem cutInduced_standard_cost (n : ℕ) : timeCost kappa n = n := timeCost_standard n

/-- **T9.11, the summary**: column cuts and row cuts are cut-induced; column cuts have `w_col = 1`,
`k_S = 1`; row cuts have at most one cut strip, cut exactly in its first row; and under the `T9.3`
block accounting the cut-induced decision costs `O(n)` arithmetic operations with `O(1)` extra
space. -/
theorem cut_induced_is_special_case (s : ℕ) :
    (∀ c, c + 1 < s → 0 < s →
        (∀ j, (rows s j).Nonempty → colWidth (columnCut s s c) j = 1) ∧
          crossLayerCount (columnCut s s c) = 1) ∧
      (∀ r, (∀ j, StripComplete s j r ∨ rowStrip s j ∩ rowCut s r = stripFirstRow s j) ∧
        (r % 2 = 0 → ∀ j, StripComplete s j r) ∧
        (0 < r → r % 2 = 1 → r < s → ∃! j, StripCut s j r)) ∧
      (∀ n, timeCost 4 n ≤ 16 * n) ∧ extraSpace 4 = 16 ∧ (∀ n, timeCost kappa n = n) := by
  refine ⟨fun c hc hs => columnCut_special hc hs,
    fun r => rowCut_special s r,
    fun n => cutInduced_timeCost_le n, cutInduced_extraSpace,
    fun n => cutInduced_standard_cost n⟩

/-- Both kinds of cut are cut-induced. -/
theorem columnCut_isCutInduced (s c : ℕ) :
    IsCutInduced (columnCut s s c : Finset (GridVertex s)) :=
  Or.inl ⟨c, rfl⟩

theorem rowCut_isCutInduced (s r : ℕ) : IsCutInduced (rowCut s r) :=
  Or.inr ⟨r, rfl⟩

end QuantumComplexityTheory.Shallow2DBoundary.CutInducedSpecial
