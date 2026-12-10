import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.DeltaStarGrid

/-!

# shallow-2d formalization: distance forces few `C`-gaps (lemma P25-3, two-row strip)

Source: the research draft §2.3 (lemma P25-3,
the `R404` corrected version). Inside a **two-row strip** the row coordinates of `A`
and `C` differ by at most `1`, so a Chebyshev distance `dist∞(A, C) ≥ l` forces the
**column** distance to be at least `l` as well. Sweeping the strip by columns, the
`C`-columns split into maximal contiguous segments, and the *gaps* between those
segments (the leading and the trailing gap included) are maximal runs of columns
outside `C`. The lemma counts the gaps that contain at least one `A` column
(`A`-gaps) and bounds them by `W / (2 * l) + 3`.

Main results:

* `colSet` — the columns of a set of cells, as a `Finset ℕ`;
* `gapStarts` — left endpoints of the maximal runs of columns outside `C`
  (equivalently, starts of the `C`-segment gaps, leading/trailing included);
* `gapCount` — **the number of `A`-gaps**;
* `gapStarts_separated` — two internal `A`-gap starts are at least `2 * l` apart,
  because each internal `A`-gap is at least `2 * l - 1` columns wide
  (`internal_gap_width`);
* `internalCount_le` — at most `W / (2 * l) + 1` internal `A`-gaps, by injecting
  `i ↦ i / (2 * l)` into `range (W / (2 * l) + 1)`;
* `gapCount_le_internalCount_add_two` — at most two `A`-gaps are not internal (the
  leading one and the trailing one);
* `gap_count_le` — **lemma P25-3 for a two-row strip, column form**:
  `gapCount A C ≤ W / (2 * l) + 3` for `l ≥ 2`;
* `gap_count_le_two_rows` — the same bound for `A, C : Finset (GridV 2 W)` under the
  Chebyshev hypothesis, i.e. the two-row strip statement of the source document.

The hypothesis `l ≤ Nat.dist a.val c.val` is exactly the column distance. In a
two-row strip the Chebyshev hypothesis implies it (`two_rows_col_dist`), which is
the reason the source document restricts lemma P25-3 to strips of height `2`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

variable {W : ℕ}

/-! ### 1. Columns as natural numbers -/

/-- The set of column numbers occupied by the cell set `C : Finset (Fin W)`. -/
def colSet (C : Finset (Fin W)) : Finset ℕ := C.image Fin.val

@[simp]
theorem mem_colSet {C : Finset (Fin W)} {i : ℕ} :
    i ∈ colSet C ↔ ∃ c ∈ C, c.val = i := by
  simp [colSet]

theorem colSet_subset_range (C : Finset (Fin W)) : colSet C ⊆ Finset.range W := by
  intro i hi
  obtain ⟨c, -, rfl⟩ := mem_colSet.1 hi
  exact Finset.mem_range.2 c.isLt

theorem lt_of_mem_colSet {C : Finset (Fin W)} {i : ℕ} (h : i ∈ colSet C) : i < W :=
  Finset.mem_range.1 (colSet_subset_range C h)

theorem mem_colSet_of_mem {C : Finset (Fin W)} {c : Fin W} (h : c ∈ C) : c.val ∈ colSet C :=
  mem_colSet.2 ⟨c, h, rfl⟩

/-- Column numbers are bounded by `W`, so a column set has no gaps of its own. -/
theorem colSet_eq_empty_of_W_zero (hW : W = 0) (C : Finset (Fin W)) : colSet C = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.2
  intro i hi
  exact absurd (lt_of_mem_colSet hi) (by omega)

/-! ### 2. Gap starts and `A`-gaps -/

/-- Left endpoints of the maximal runs of columns that are **not** in `C`: the starts of
the gaps between the `C`-segments, the leading and the trailing gap included. -/
def gapStarts (C : Finset (Fin W)) : Finset ℕ :=
  (Finset.range W).filter (fun i => i ∉ colSet C ∧ (i = 0 ∨ i - 1 ∈ colSet C))

@[simp]
theorem mem_gapStarts {C : Finset (Fin W)} {i : ℕ} :
    i ∈ gapStarts C ↔ i < W ∧ i ∉ colSet C ∧ (i = 0 ∨ i - 1 ∈ colSet C) := by
  simp [gapStarts]

theorem gapStarts_lt {C : Finset (Fin W)} {i : ℕ} (h : i ∈ gapStarts C) : i < W :=
  (mem_gapStarts.1 h).1

theorem gapStarts_notMem {C : Finset (Fin W)} {i : ℕ} (h : i ∈ gapStarts C) :
    i ∉ colSet C := (mem_gapStarts.1 h).2.1

theorem gapStarts_pred {C : Finset (Fin W)} {i : ℕ} (h : i ∈ gapStarts C) (hi : 0 < i) :
    i - 1 ∈ colSet C := by
  rcases (mem_gapStarts.1 h).2.2 with h0 | h
  · omega
  · exact h

/-- The columns of `A` that lie in the maximal run of columns outside `C` starting at
column `i`: `a ≥ i` and no `C`-column between `i` and `a`. -/
def gapWitnesses (A C : Finset (Fin W)) (i : ℕ) : Finset ℕ :=
  (colSet A).filter (fun a => i ≤ a ∧ ∀ k ∈ Finset.Ico i a, k ∉ colSet C)

/-- The gap starting at column `i` contains at least one `A`-column. -/
abbrev gapHolds (A C : Finset (Fin W)) (i : ℕ) : Prop := 0 < (gapWitnesses A C i).card

theorem gapHolds_iff {A C : Finset (Fin W)} {i : ℕ} :
    gapHolds A C i ↔ ∃ a ∈ colSet A, i ≤ a ∧ ∀ k ∈ Finset.Ico i a, k ∉ colSet C := by
  rw [gapHolds, Finset.card_pos]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2.1,
      (Finset.mem_filter.1 ha).2.2⟩
  · rintro ⟨a, ha, hia, hno⟩
    exact ⟨a, Finset.mem_filter.2 ⟨ha, hia, hno⟩⟩

/-- **The number of `A`-gaps**: maximal runs of columns outside `C` that contain at
least one `A`-column. The leading and the trailing gap are counted as well. -/
def gapCount (A C : Finset (Fin W)) : ℕ :=
  ((gapStarts C).filter (fun i => gapHolds A C i)).card

/-! ### 3. Internal gaps -/

/-- The right ends of an internal gap starting at column `i`: columns `e` of `C` to the
right of `i` with no `C`-column strictly between `i` and `e`. Such an `e` exists
exactly when the gap is *internal*, i.e. the run of columns outside `C` starting at `i`
is bounded on both sides by `C`-columns. -/
def internalEnds (C : Finset (Fin W)) (i : ℕ) : Finset ℕ :=
  (colSet C).filter (fun e => i < e ∧ ∀ k ∈ Finset.Ico i e, k ∉ colSet C)

/-- The gap starting at column `i` is **internal**: a proper gap (`0 < i`) that is
bounded on the right by a `C`-column. -/
abbrev isInternalGap (C : Finset (Fin W)) (i : ℕ) : Prop :=
  0 < i ∧ 0 < (internalEnds C i).card

/-- The internal `A`-gaps. -/
def internalGaps (A C : Finset (Fin W)) : Finset ℕ :=
  (gapStarts C).filter (fun i => gapHolds A C i ∧ isInternalGap C i)

/-- The number of internal `A`-gaps. -/
def internalCount (A C : Finset (Fin W)) : ℕ := (internalGaps A C).card

/-! ### 4. The first `C`-column to the right of a column -/

/-- The `C`-columns strictly to the right of column `i`. -/
def afterCols (C : Finset (Fin W)) (i : ℕ) : Finset (Fin W) :=
  C.filter (fun c => i < c.val)

/-- If there is a `C`-column to the right of a column `i` outside `C`, then the gap
starting at `i` is internal: the **first** such `C`-column bounds it. -/
theorem internalGaps_iff_exists_after {C : Finset (Fin W)} {i : ℕ}
    (hiC : i ∉ colSet C) :
    isInternalGap C i ↔ 0 < i ∧ ∃ c ∈ C, i < c.val := by
  constructor
  · rintro ⟨hpos, hcard⟩
    obtain ⟨e, he⟩ := Finset.card_pos.1 hcard
    obtain ⟨heC, hie, -⟩ := Finset.mem_filter.1 he
    obtain ⟨c, hc, hval⟩ := mem_colSet.1 heC
    exact ⟨hpos, c, hc, by omega⟩
  · rintro ⟨hpos, c, hc, hic⟩
    refine ⟨hpos, Finset.card_pos.2 ⟨(afterCols C i).min' ⟨c, ?_⟩, ?_⟩⟩
    · simp [afterCols, hc, hic]
    · obtain ⟨cc, hcc⟩ : (afterCols C i).Nonempty := ⟨c, by simp [afterCols, hc, hic]⟩
      set e := (afterCols C i).min' ⟨cc, hcc⟩ with he
      have heMem : e ∈ afterCols C i := Finset.min'_mem _ _
      have heC : e ∈ C := (Finset.mem_filter.1 heMem).1
      have hie : i < e.val := (Finset.mem_filter.1 heMem).2
      have hno : ∀ k ∈ Finset.Ico i e.val, k ∉ colSet C := by
        intro k hk hkC
        rw [Finset.mem_Ico] at hk
        obtain ⟨c', hc', hval⟩ := mem_colSet.1 hkC
        have hik : i < c'.val := by
          rcases lt_or_eq_of_le hk.1 with h | h
          · omega
          · exact absurd (h ▸ hkC) hiC
        have hmin : e ≤ c' := Finset.min'_le _ c' (by simp [afterCols, hc', hik])
        have : e.val ≤ c'.val := hmin
        omega
      exact Finset.mem_filter.2 ⟨mem_colSet_of_mem heC, hie, hno⟩

/-! ### 5. Width of an internal `A`-gap -/

/-- **Each internal `A`-gap is at least `2 * l - 1` columns wide.** The `A`-column `a`
is at column distance at least `l` from the last `C`-column `i - 1` to its left and
from the first `C`-column `e` to its right, hence `e ≥ i + 2 * l - 1`. -/
theorem internal_gap_width {A C : Finset (Fin W)} {l i e : ℕ}
    (hA : gapHolds A C i)
    (hdist : ∀ a ∈ A, ∀ c ∈ C, l ≤ Nat.dist a.val c.val)
    (hl : 0 < l) (hi : i ∈ gapStarts C) (hpos : 0 < i)
    (he : e ∈ colSet C) (hie : i < e) :
    i + 2 * l - 1 ≤ e := by
  obtain ⟨a, haA, hia, hnoA⟩ := gapHolds_iff.1 hA
  -- the `A`-column of the gap lies strictly before `e`
  have hlt : a < e := by
    rcases lt_trichotomy a e with h | h | h
    · exact h
    · -- `a = e` would put one column both in `A` and in `C`
      obtain ⟨a', ha', hval⟩ := mem_colSet.1 haA
      obtain ⟨c', hc', hval'⟩ := mem_colSet.1 he
      have h0 : Nat.dist a'.val c'.val = 0 := by simp [hval, hval', h]
      have := hdist a' ha' c' hc'
      omega
    · exact absurd he (hnoA e (Finset.mem_Ico.2 ⟨hie.le, h⟩))
  have hpred : i - 1 ∈ colSet C := gapStarts_pred hi hpos
  obtain ⟨a', ha', hval⟩ := mem_colSet.1 haA
  obtain ⟨c₁, hc₁, hval₁⟩ := mem_colSet.1 hpred
  obtain ⟨c₂, hc₂, hval₂⟩ := mem_colSet.1 he
  have h1 : l ≤ Nat.dist a (i - 1) := by
    simpa [hval, hval₁] using hdist a' ha' c₁ hc₁
  have h2 : l ≤ Nat.dist a e := by
    simpa [hval, hval₂] using hdist a' ha' c₂ hc₂
  have h1' : l ≤ a - (i - 1) := by
    rw [Nat.dist_eq_sub_of_le_right (by omega)] at h1
    exact h1
  have h2' : l ≤ e - a := by
    rw [Nat.dist_eq_sub_of_le (le_of_lt hlt)] at h2
    exact h2
  omega

/-! ### 6. Internal `A`-gaps are `2 * l` apart -/

/-- **Two internal `A`-gap starts are at least `2 * l` columns apart.** -/
theorem gapStarts_separated {A C : Finset (Fin W)} {l i i' : ℕ}
    (hdist : ∀ a ∈ A, ∀ c ∈ C, l ≤ Nat.dist a.val c.val)
    (hl : 0 < l)
    (hi : i ∈ gapStarts C) (hA : gapHolds A C i) (hint : isInternalGap C i)
    (hi' : i' ∈ gapStarts C) (hlt : i < i') :
    i + 2 * l ≤ i' := by
  obtain ⟨hpos, hcard⟩ := hint
  obtain ⟨e, he⟩ := Finset.card_pos.1 hcard
  obtain ⟨heC, hie, hno⟩ := Finset.mem_filter.1 he
  have hwidth : i + 2 * l - 1 ≤ e :=
    internal_gap_width hA hdist hl hi hpos heC hie
  -- `i' - 1` is a `C`-column strictly between `i` and `i'`
  have hi'pos : 0 < i' := by omega
  have hpred : i' - 1 ∈ colSet C := gapStarts_pred hi' hi'pos
  have hlt' : i < i' - 1 := by
    rcases lt_or_eq_of_le (by omega : i ≤ i' - 1) with h | h
    · exact h
    · exact absurd (h ▸ hpred) (gapStarts_notMem hi)
  -- the internal end `e` is the first `C`-column to the right of `i`
  have he' : e ≤ i' - 1 := by
    rcases lt_or_ge (i' - 1) e with h | h
    · exact absurd hpred (hno (i' - 1) (Finset.mem_Ico.2 ⟨by omega, h⟩))
    · exact h
  omega

/-! ### 7. Counting internal `A`-gaps -/

/-- **At most `W / (2 * l) + 1` internal `A`-gaps.** The map `i ↦ i / (2 * l)` is
injective on internal `A`-gap starts (`gapStarts_separated`) and takes values in
`range (W / (2 * l) + 1)`. -/
theorem internalCount_le (A C : Finset (Fin W)) {l : ℕ}
    (hdist : ∀ a ∈ A, ∀ c ∈ C, l ≤ Nat.dist a.val c.val) (hl : 0 < l) :
    internalCount A C ≤ W / (2 * l) + 1 := by
  classical
  have hd : 0 < 2 * l := by omega
  have hinj : Set.InjOn (fun i : ℕ => i / (2 * l)) ↑(internalGaps A C) := by
    intro i hiS i' hi'S heq
    by_contra hne
    have hiS : i ∈ internalGaps A C := Finset.mem_coe.1 hiS
    have hi'S : i' ∈ internalGaps A C := Finset.mem_coe.1 hi'S
    obtain ⟨hi, hA, hint⟩ := Finset.mem_filter.1 hiS
    obtain ⟨hi', hA', hint'⟩ := Finset.mem_filter.1 hi'S
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hsep := gapStarts_separated hdist hl hi hA hint hi' hlt
      have h1 : (i + 2 * l) / (2 * l) = i / (2 * l) + 1 := by
        simpa using Nat.add_mul_div_right i 1 hd
      have h2 : (i + 2 * l) / (2 * l) ≤ i' / (2 * l) := Nat.div_le_div_right hsep
      have h3 : i / (2 * l) + 1 ≤ i / (2 * l) := by
        calc i / (2 * l) + 1 = (i + 2 * l) / (2 * l) := h1.symm
          _ ≤ i' / (2 * l) := h2
          _ = i / (2 * l) := heq.symm
      omega
    · have hsep := gapStarts_separated hdist hl hi' hA' hint' hi hlt
      have h1 : (i' + 2 * l) / (2 * l) = i' / (2 * l) + 1 := by
        simpa using Nat.add_mul_div_right i' 1 hd
      have h2 : (i' + 2 * l) / (2 * l) ≤ i / (2 * l) := Nat.div_le_div_right hsep
      have h3 : i' / (2 * l) + 1 ≤ i' / (2 * l) := by
        calc i' / (2 * l) + 1 = (i' + 2 * l) / (2 * l) := h1.symm
          _ ≤ i / (2 * l) := h2
          _ = i' / (2 * l) := heq
      omega
  have hsub : Finset.image (fun i : ℕ => i / (2 * l)) (internalGaps A C) ⊆
      Finset.range (W / (2 * l) + 1) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    have hi : i ∈ internalGaps A C := Finset.mem_coe.1 hi
    have hiW : i < W := gapStarts_lt (Finset.mem_filter.1 hi).1
    rw [Finset.mem_range]
    have : i / (2 * l) ≤ W / (2 * l) := Nat.div_le_div_right (le_of_lt hiW)
    omega
  have himg : (Finset.image (fun i : ℕ => i / (2 * l)) (internalGaps A C)).card =
      (internalGaps A C).card := Finset.card_image_of_injOn hinj
  have := Finset.card_le_card hsub
  rw [himg, Finset.card_range] at this
  exact this

/-! ### 8. At most two non-internal `A`-gaps -/

/-- **At most two `A`-gaps fail to be internal.** A gap start `i ≠ 0` with a `C`-column
to its right is automatically internal (`internalGaps_iff_exists_after`), and two
distinct gap starts `i < i'` give `i' - 1` as a `C`-column to the right of `i`. Hence
the only possible non-internal `A`-gaps are the leading gap `i = 0` and the trailing
gap. -/
theorem gapCount_le_internalCount_add_two (A C : Finset (Fin W)) :
    gapCount A C ≤ internalCount A C + 2 := by
  classical
  set T := (gapStarts C).filter (fun i => gapHolds A C i) with hT
  have hTcard : gapCount A C = T.card := by rw [gapCount, ← hT]
  have hsplit : T.card =
      (T.filter (fun i => isInternalGap C i)).card +
        (T.filter (fun i => ¬ isInternalGap C i)).card :=
    (Finset.card_filter_add_card_filter_not (s := T) (p := fun i => isInternalGap C i)).symm
  have hU : internalCount A C = (T.filter (fun i => isInternalGap C i)).card := by
    rw [internalCount, internalGaps, hT, Finset.filter_filter]
  have hkey : ∀ i ∈ T.filter (fun i => ¬ isInternalGap C i), i ≠ 0 →
      ∀ i' ∈ T.filter (fun i => ¬ isInternalGap C i), i' ≠ 0 → i = i' := by
    intro i hiV hi0 i' hi'V hi'0
    have hi : i ∈ gapStarts C := (Finset.mem_filter.1 (Finset.mem_filter.1 hiV).1).1
    have hint : ¬ isInternalGap C i := (Finset.mem_filter.1 hiV).2
    have hi' : i' ∈ gapStarts C := (Finset.mem_filter.1 (Finset.mem_filter.1 hi'V).1).1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · -- `i' - 1` is a `C`-column to the right of `i`, so `i` is internal
      have hi'pos : 0 < i' := lt_trans hi0.bot_lt hlt
      have hpred : i' - 1 ∈ colSet C := gapStarts_pred hi' hi'pos
      have hgt : i < i' - 1 := by
        rcases lt_or_eq_of_le (by omega : i ≤ i' - 1) with h | h
        · exact h
        · exact absurd (h ▸ hpred) (gapStarts_notMem hi)
      obtain ⟨c, hc, hval⟩ := mem_colSet.1 hpred
      exact hint ((internalGaps_iff_exists_after (gapStarts_notMem hi)).2
        ⟨by omega, c, hc, by omega⟩)
    · have hint' : ¬ isInternalGap C i' := (Finset.mem_filter.1 hi'V).2
      have hipos : 0 < i := lt_trans hi'0.bot_lt hlt
      have hpred : i - 1 ∈ colSet C := gapStarts_pred hi hipos
      have hgt : i' < i - 1 := by
        rcases lt_or_eq_of_le (by omega : i' ≤ i - 1) with h | h
        · exact h
        · exact absurd (h ▸ hpred) (gapStarts_notMem hi')
      obtain ⟨c, hc, hval⟩ := mem_colSet.1 hpred
      exact hint' ((internalGaps_iff_exists_after (gapStarts_notMem hi')).2
        ⟨by omega, c, hc, by omega⟩)
  have hV : (T.filter (fun i => ¬ isInternalGap C i)).card ≤ 2 := by
    have herase : ((T.filter (fun i => ¬ isInternalGap C i)).erase 0).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      exact hkey a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)
        b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
    by_cases h0 : 0 ∈ T.filter (fun i => ¬ isInternalGap C i)
    · have := Finset.card_erase_add_one h0
      omega
    · rw [Finset.erase_eq_of_notMem h0] at herase
      omega
  omega

/-! ### 9. Lemma P25-3: the gap count bound -/

/-- **Lemma P25-3 (`R404` corrected version), column form.** In a strip of height two
the Chebyshev condition `dist∞(A, C) ≥ l` reduces to the column condition
`l ≤ |a - c|`; then the number of `C`-segment gaps containing an `A`-column is at most
`W / (2 * l) + 3`, for every `l ≥ 2`. -/
theorem gap_count_le (W l : ℕ) (A C : Finset (Fin W))
    (hl : 2 ≤ l) (hdist : ∀ a ∈ A, ∀ c ∈ C, l ≤ Nat.dist a.val c.val) :
    gapCount A C ≤ W / (2 * l) + 3 := by
  have h1 : gapCount A C ≤ internalCount A C + 2 := gapCount_le_internalCount_add_two A C
  have h2 : internalCount A C ≤ W / (2 * l) + 1 := internalCount_le A C hdist (by omega)
  omega

/-! ### 10. The two-row strip: Chebyshev distance forces column distance -/

/-- In a strip of height two the row coordinates differ by at most `1`, so a Chebyshev
distance of at least `l ≥ 2` forces the column distance to be at least `l`. This is the
step that fails for `H ≥ 3` (the `R404` counterexample) and the reason lemma P25-3 is
restricted to two-row strips. -/
theorem two_rows_col_dist {W l : ℕ} (u v : GridV 2 W) (hl : 2 ≤ l)
    (h : l ≤ cheb u v) : l ≤ Nat.dist u.2.val v.2.val := by
  have hrow : Nat.dist u.1.val v.1.val ≤ 1 := by
    have h1 := u.1.isLt
    have h2 := v.1.isLt
    unfold Nat.dist
    omega
  by_contra hcon
  have hcon' : Nat.dist u.2.val v.2.val < l := Nat.lt_of_not_le hcon
  have hm : max (Nat.dist u.1.val v.1.val) (Nat.dist u.2.val v.2.val) < l :=
    max_lt (by omega) hcon'
  rw [cheb] at h
  omega

/-- **Lemma P25-3 for a two-row strip.** For cell sets `A`, `C` of `GridV 2 W` at
Chebyshev distance at least `l ≥ 2`, the number of column gaps between `C`-segments
containing an `A`-column is at most `W / (2 * l) + 3`. -/
theorem gap_count_le_two_rows {W l : ℕ} (hl : 2 ≤ l) (A C : Finset (GridV 2 W))
    (hdist : ∀ a ∈ A, ∀ c ∈ C, l ≤ cheb a c) :
    gapCount (A.image Prod.snd) (C.image Prod.snd) ≤ W / (2 * l) + 3 := by
  apply gap_count_le W l _ _ hl
  intro a ha c hc
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.1 hc
  exact two_rows_col_dist a₀ c₀ hl (hdist a₀ ha₀ c₀ hc₀)

/-! ### 11. Sanity checks -/

/-- Alternating `C`-columns every fourth column with one `A`-column in between: the
leading gap is empty, the two internal gaps and the trailing gap contain `A`-columns. -/
example : gapCount ({2, 6, 10} : Finset (Fin 12)) ({0, 4, 8} : Finset (Fin 12)) = 3 := by
  decide

/-- The same configuration has two internal gaps (the trailing gap is not internal). -/
example : internalCount ({2, 6, 10} : Finset (Fin 12)) ({0, 4, 8} : Finset (Fin 12)) = 2 := by
  decide

/-- A single leading gap: `C` is empty, so the whole strip is one gap. -/
example : gapCount ({1, 3} : Finset (Fin 8)) (∅ : Finset (Fin 8)) = 1 := by
  decide

/-- No `A`-column at all means no `A`-gap. -/
example : gapCount (∅ : Finset (Fin 8)) ({1, 3} : Finset (Fin 8)) = 0 := by
  decide

/-- The hypothesis `l ≥ 2` is used: for `l = 2` the configuration `A = {2, 6}`, `C = {0, 4}`
satisfies the column distance condition of the theorem. -/
example : ∀ a ∈ ({2, 6} : Finset (Fin 8)), ∀ c ∈ ({0, 4} : Finset (Fin 8)),
    2 ≤ Nat.dist a.val c.val := by
  decide

/-- The alternating pattern of width `20`: four internal `A`-gaps and one trailing one. -/
example : gapCount ({2, 6, 10, 14, 18} : Finset (Fin 20)) ({0, 4, 8, 12, 16} : Finset (Fin 20))
    = 5 := by decide

/-- Consequently the theorem applies to that configuration and gives the bound. -/
example : gapCount ({2, 6} : Finset (Fin 8)) ({0, 4} : Finset (Fin 8)) ≤ 8 / (2 * 2) + 3 :=
  gap_count_le 8 2 _ _ (by decide) (by decide)

/-- **The two-row strip statement on a concrete configuration.** `A` sits in row `0` and
`C` in row `1`, at column distance `2`; the row difference is `1`, so the Chebyshev
distance is `2` and `gap_count_le_two_rows` applies. -/
example :
    gapCount
        ((({(0, 2), (0, 6)} : Finset (GridV 2 8))).image Prod.snd)
        ((({(1, 0), (1, 4)} : Finset (GridV 2 8))).image Prod.snd) ≤ 8 / (2 * 2) + 3 :=
  gap_count_le_two_rows (by decide) _ _ (by decide)

/-- A configuration violating the distance condition would not be counted as an instance:
`A = {1}` is one column away from the `C`-column `0`. -/
example : ¬ (∀ a ∈ (({(0, 1), (0, 5)} : Finset (GridV 2 8))),
    ∀ c ∈ (({(1, 0), (1, 4)} : Finset (GridV 2 8))), 2 ≤ cheb a c) := by
  decide

end QuantumComplexityTheory.Shallow2DBoundary
