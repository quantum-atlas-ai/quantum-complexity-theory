import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Frontier

/-!

# shallow-2d formalization: the straight row cut cuts at most one strip

Source: `PAPER-STRUCTURED-v18.md` §9.18.3, proposition P9.10 (inventory row
`P9.10`): a **straight row cut** `S_cut = {v | row v < r}` meets every horizontal
row-pair strip `R_j = {(w, h) | h / 2 = j}` either fully, not at all, or in a
prefix of the strip. If the cut index `r` is even, no strip is cut; if `r` is
odd, exactly the strip `(r - 1) / 2` is cut, and it contributes exactly its first
row to `S_cut`.

Objects:

* `stripOfRow h = h / 2` is the strip (row-pair) index of row `h`;
* `rowStrip s j = {v : GridVertex s | stripOfRow v.2 = j}` is the strip `R_j`,
  definitionally the `strip s j` of `Frontier.lean`;
* `rowCut s r = {v : GridVertex s | v.2.val < r}` is the straight row cut
  `S_cut` at position `r`;
* `stripFirstRow s j = {v | v.2.val = 2 * j}` is the first row of strip `j`.

Main results:

* `rowCut_strip_profile` : for every strip `j`, the intersection
  `R_j ∩ S_cut` is either empty, all of `R_j`, or exactly the first row of `R_j`
  (the "prefix within the strip" case);
* `even_rowCut_strip_complete` : when `r` is even every strip is complete, i.e.
  `R_j ⊆ S_cut ∨ R_j ∩ S_cut = ∅`;
* `rowCut_stripCut_iff` : a strip is cut (`¬ (R_j ⊆ S_cut ∨ R_j ∩ S_cut = ∅)`)
  iff `r = 2 * j + 1` and `r < s`;
* `odd_rowCut_existsUnique_cutStrip` : when `0 < r < s` is odd, exactly one strip
  is cut, namely `(r - 1) / 2`;
* `even_rowCut_eq_biUnion` / `odd_rowCut_eq_biUnion_union_firstRow` : `S_cut` is
  a union of complete strips, plus (odd case) the first row of the cut strip.

Scope. This file is purely combinatorial: it records the set-level profile of a
straight row cut on the row-pair strip partition. It does **not** formalize the
rank-one cut-matrix consequence (complete strips contribute rank `1`, only the
cut strip needs checking), the block structure or the `O(W)` decision procedure
of P9.10, and it does not claim inventory row `P9.10`, `T9.11`, P9 or the
shallow-2d question as complete. See `README.md`, phase 2an.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

/-! ### Rows, row-pair strips and the straight row cut -/

/-- The strip (row-pair) index of row `h`: rows `2j` and `2j + 1` belong to
strip `j`. -/
def stripOfRow {H : ℕ} (h : Fin H) : ℕ := h.val / 2

/-- The horizontal row-pair strip `R_j = {(w, h) | h / 2 = j}`. -/
def rowStrip (s j : ℕ) : Finset (GridVertex s) :=
  Finset.univ.filter (fun v : GridVertex s => stripOfRow v.2 = j)

/-- The straight row cut `S_cut = {v | row v < r}` at cut position `r`. -/
def rowCut (s r : ℕ) : Finset (GridVertex s) :=
  Finset.univ.filter (fun v : GridVertex s => v.2.val < r)

/-- The first row `{(w, 2j) | w < s}` of strip `j`. -/
def stripFirstRow (s j : ℕ) : Finset (GridVertex s) :=
  Finset.univ.filter (fun v : GridVertex s => v.2.val = 2 * j)

@[simp] lemma mem_rowStrip {s j : ℕ} {v : GridVertex s} :
    v ∈ rowStrip s j ↔ stripOfRow v.2 = j := by
  simp [rowStrip]

@[simp] lemma mem_rowCut {s r : ℕ} {v : GridVertex s} :
    v ∈ rowCut s r ↔ v.2.val < r := by
  simp [rowCut]

@[simp] lemma mem_stripFirstRow {s j : ℕ} {v : GridVertex s} :
    v ∈ stripFirstRow s j ↔ v.2.val = 2 * j := by
  simp [stripFirstRow]

/-- `rowStrip` is the `strip` of `Frontier.lean` (P9 Theorem 1). -/
lemma rowStrip_eq_strip (s j : ℕ) : rowStrip s j = strip s j := rfl

/-- The rows of strip `j` are exactly `2j` and `2j + 1`. -/
lemma stripOfRow_eq_iff {H : ℕ} (h : Fin H) (j : ℕ) :
    stripOfRow h = j ↔ h.val = 2 * j ∨ h.val = 2 * j + 1 := by
  unfold stripOfRow
  omega

/-- Every row of strip `j` is at least `2j`. -/
lemma le_of_stripOfRow_eq {H : ℕ} (h : Fin H) (j : ℕ) (hh : stripOfRow h = j) :
    2 * j ≤ h.val := by
  unfold stripOfRow at hh
  omega

/-- Every row of strip `j` is below `2j + 2`. -/
lemma lt_succ_of_stripOfRow_eq {H : ℕ} (h : Fin H) (j : ℕ) (hh : stripOfRow h = j) :
    h.val < 2 * j + 2 := by
  unfold stripOfRow at hh
  omega

/-! ### Profile of one strip -/

/-- The strip `R_j` is **complete** for `S_cut`: it lies entirely inside or
entirely outside the cut. -/
def StripComplete (s j r : ℕ) : Prop :=
  rowStrip s j ⊆ rowCut s r ∨ rowStrip s j ∩ rowCut s r = ∅

/-- The strip `R_j` is **cut** by `S_cut`: it is not complete. -/
def StripCut (s j r : ℕ) : Prop := ¬ StripComplete s j r

lemma stripComplete_of_not_stripCut (s j r : ℕ) (h : ¬ StripCut s j r) :
    StripComplete s j r := by
  by_contra hc
  exact h hc

/-- A strip entirely below the cut is complete. -/
lemma rowStrip_subset_rowCut_of_le (s j r : ℕ) (h : 2 * j + 2 ≤ r) :
    rowStrip s j ⊆ rowCut s r := by
  intro v hv
  rw [mem_rowStrip] at hv
  rw [mem_rowCut]
  have := lt_succ_of_stripOfRow_eq v.2 j hv
  omega

/-- A strip is disjoint from a cut that lies at or below its first row. -/
lemma rowStrip_inter_rowCut_eq_empty_of_le (s j r : ℕ) (h : r ≤ 2 * j) :
    rowStrip s j ∩ rowCut s r = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨v, hv⟩
  rw [Finset.mem_inter, mem_rowStrip, mem_rowCut] at hv
  have := le_of_stripOfRow_eq v.2 j hv.1
  omega

/-- A strip is inside a cut that lies at or beyond the last row of the grid. -/
lemma rowStrip_subset_rowCut_of_row_le (s j r : ℕ) (h : s ≤ r) :
    rowStrip s j ⊆ rowCut s r := by
  intro v _
  rw [mem_rowCut]
  have := v.2.isLt
  omega

/-- The strip crossed by the cut `r = 2j + 1` contributes exactly its first row. -/
lemma rowStrip_inter_rowCut_eq_stripFirstRow (s j r : ℕ) (h : r = 2 * j + 1) :
    rowStrip s j ∩ rowCut s r = stripFirstRow s j := by
  ext v
  rw [Finset.mem_inter, mem_rowStrip, mem_rowCut, mem_stripFirstRow]
  constructor
  · rintro ⟨hval, hlt⟩
    unfold stripOfRow at hval
    omega
  · intro hval
    have h2 : 2 * j / 2 = j := by omega
    exact ⟨by unfold stripOfRow; omega, by omega⟩

/-- **P9.10, strip profile**: the intersection of a strip with a straight row cut
is either empty, the whole strip, or exactly the first row of the strip. In
particular it is always a "prefix of the strip" in the row direction. -/
theorem rowCut_strip_profile (s j r : ℕ) :
    rowStrip s j ∩ rowCut s r = ∅ ∨ rowStrip s j ⊆ rowCut s r ∨
      rowStrip s j ∩ rowCut s r = stripFirstRow s j := by
  rcases lt_or_ge r (2 * j + 1) with h | h
  · exact Or.inl (rowStrip_inter_rowCut_eq_empty_of_le s j r (by omega))
  · rcases eq_or_lt_of_le h with heq | hlt
    · exact Or.inr (Or.inr (rowStrip_inter_rowCut_eq_stripFirstRow s j r heq.symm))
    · exact Or.inr (Or.inl (rowStrip_subset_rowCut_of_le s j r (by omega)))

/-- The same profile, phrased as complete-or-prefix (the `StripComplete`
dichotomy plus the cut case). -/
theorem rowCut_strip_complete_or_firstRow (s j r : ℕ) :
    StripComplete s j r ∨ rowStrip s j ∩ rowCut s r = stripFirstRow s j := by
  rcases rowCut_strip_profile s j r with h | h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr h

/-! ### Even cut: no strip is cut -/

/-- **P9.10, even case**: for even cut position `r` every strip is complete. -/
theorem even_rowCut_strip_complete (s r : ℕ) (hr : r % 2 = 0) (j : ℕ) :
    StripComplete s j r := by
  rcases lt_or_ge j (r / 2) with h | h
  · exact Or.inl (rowStrip_subset_rowCut_of_le s j r (by omega))
  · exact Or.inr (rowStrip_inter_rowCut_eq_empty_of_le s j r (by omega))

/-- **P9.10, even case**: no strip is cut. -/
theorem even_rowCut_not_stripCut (s r : ℕ) (hr : r % 2 = 0) (j : ℕ) :
    ¬ StripCut s j r := by
  intro h
  exact h (even_rowCut_strip_complete s r hr j)

/-- **P9.10, even case**: `S_cut` is the union of the complete strips below it. -/
theorem even_rowCut_eq_biUnion (s r : ℕ) (hr : r % 2 = 0) :
    rowCut s r = (Finset.range (r / 2)).biUnion (fun j => rowStrip s j) := by
  ext v
  simp only [mem_rowCut, Finset.mem_biUnion, Finset.mem_range, mem_rowStrip]
  constructor
  · intro hv
    exact ⟨v.2.val / 2, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    have h2 : stripOfRow v.2 = v.2.val / 2 := rfl
    have := lt_succ_of_stripOfRow_eq v.2 (v.2.val / 2) h2
    omega

/-! ### Odd cut: exactly one strip is cut -/

/-- A cut strip is necessarily the strip crossed by an odd cut position. -/
theorem eq_of_stripCut (s j r : ℕ) (hj : StripCut s j r) : r = 2 * j + 1 := by
  by_contra hne
  apply hj
  rcases lt_or_ge r (2 * j + 1) with h | h
  · exact Or.inr (rowStrip_inter_rowCut_eq_empty_of_le s j r (by omega))
  · exact Or.inl (rowStrip_subset_rowCut_of_le s j r (by omega))

/-- A strip is cut iff the cut position is `2j + 1` and that row exists. -/
theorem rowCut_stripCut_iff (s j r : ℕ) :
    StripCut s j r ↔ r = 2 * j + 1 ∧ r < s := by
  constructor
  · intro hj
    refine ⟨eq_of_stripCut s j r hj, ?_⟩
    by_contra hle
    apply hj
    left
    exact rowStrip_subset_rowCut_of_row_le s j r (by omega)
  · rintro ⟨heq, hrs⟩
    intro hcomplete
    rcases hcomplete with hsub | hdisj
    · have hmem : ((⟨0, by omega⟩ : Fin s), (⟨r, hrs⟩ : Fin s)) ∈ rowStrip s j := by
        simp only [mem_rowStrip, stripOfRow]
        omega
      have hlt : ((⟨0, by omega⟩ : Fin s), (⟨r, hrs⟩ : Fin s)) ∈ rowCut s r := hsub hmem
      simp [rowCut] at hlt
    · have hmem : ((⟨0, by omega⟩ : Fin s), (⟨r - 1, by omega⟩ : Fin s)) ∈
          rowStrip s j ∩ rowCut s r := by
        rw [Finset.mem_inter, mem_rowStrip, mem_rowCut]
        refine ⟨?_, ?_⟩
        · simp only [stripOfRow]
          omega
        · show r - 1 < r
          omega
      rw [hdisj] at hmem
      simp at hmem

/-- **P9.10, odd case**: every strip other than the cut strip is complete. -/
theorem odd_rowCut_strip_complete (s r j : ℕ) (hr : r % 2 = 1) (hj : j ≠ (r - 1) / 2) :
    StripComplete s j r := by
  rcases lt_or_gt_of_ne hj with h | h
  · exact Or.inl (rowStrip_subset_rowCut_of_le s j r (by omega))
  · exact Or.inr (rowStrip_inter_rowCut_eq_empty_of_le s j r (by omega))

/-- **P9.10, odd case**: when `0 < r < s`, the cut strip `(r - 1) / 2` is cut. -/
theorem odd_rowCut_cutStrip_cut (s r : ℕ) (h0 : 0 < r) (hr : r % 2 = 1) (hrs : r < s) :
    StripCut s ((r - 1) / 2) r := by
  rw [rowCut_stripCut_iff]
  refine ⟨by omega, hrs⟩

/-- **P9.10, odd case**: when `0 < r < s`, exactly one strip is cut, namely
`(r - 1) / 2`. -/
theorem odd_rowCut_existsUnique_cutStrip (s r : ℕ) (h0 : 0 < r) (hr : r % 2 = 1)
    (hrs : r < s) :
    ∃! j, StripCut s j r := by
  refine ⟨(r - 1) / 2, odd_rowCut_cutStrip_cut s r h0 hr hrs, ?_⟩
  intro j hj
  by_contra hne
  exact hj (odd_rowCut_strip_complete s r j hr hne)

/-- **P9.10, odd case**: `S_cut` is the union of the complete strips below the cut
plus the first row of the cut strip. -/
theorem odd_rowCut_eq_biUnion_union_firstRow (s r : ℕ) (hr : r % 2 = 1) :
    rowCut s r = (Finset.range ((r - 1) / 2)).biUnion (fun j => rowStrip s j) ∪
      stripFirstRow s ((r - 1) / 2) := by
  ext v
  simp only [mem_rowCut, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, mem_rowStrip,
    mem_stripFirstRow]
  constructor
  · intro hv
    by_cases hk : stripOfRow v.2 < (r - 1) / 2
    · exact Or.inl ⟨stripOfRow v.2, hk, rfl⟩
    · right
      unfold stripOfRow at hk
      omega
  · rintro (⟨j, hj, hjeq⟩ | hrow)
    · have := lt_succ_of_stripOfRow_eq v.2 j hjeq
      omega
    · omega

/-! ### Collected statement -/

/-- **P9.10 (set-level row-cut profile)**: for every strip `j`,
`R_j ∩ S_cut` is empty, all of `R_j`, or the first row of `R_j`; an even cut
leaves every strip complete, and an odd cut `0 < r < s` cuts exactly the strip
`(r - 1) / 2`, whose contribution is its first row. -/
theorem rowCut_profile (s r : ℕ) :
    (∀ j, rowStrip s j ∩ rowCut s r = ∅ ∨ rowStrip s j ⊆ rowCut s r ∨
      rowStrip s j ∩ rowCut s r = stripFirstRow s j) ∧
    (r % 2 = 0 → ∀ j, StripComplete s j r) ∧
    (0 < r → r % 2 = 1 → r < s →
      (∀ j, j ≠ (r - 1) / 2 → StripComplete s j r) ∧
      StripCut s ((r - 1) / 2) r ∧
      rowStrip s ((r - 1) / 2) ∩ rowCut s r = stripFirstRow s ((r - 1) / 2)) := by
  refine ⟨fun j => rowCut_strip_profile s j r, fun hr j => even_rowCut_strip_complete s r hr j, ?_⟩
  intro h0 hr hrs
  refine ⟨fun j hj => odd_rowCut_strip_complete s r j hr hj,
    odd_rowCut_cutStrip_cut s r h0 hr hrs, ?_⟩
  exact rowStrip_inter_rowCut_eq_stripFirstRow s ((r - 1) / 2) r (by omega)

end QuantumComplexityTheory.Shallow2DBoundary
