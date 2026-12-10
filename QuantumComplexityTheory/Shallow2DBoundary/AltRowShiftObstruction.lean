/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.104, the row-shift geometric obstruction (`P29-3b`)

Source: `DELTA2D2-P29.md` §5.2 (inventory label P9.104). On the full `H × W` grid (Chebyshev
distance, `dist∞(A, C) = max(|Δrow|, |Δcol|)`), for every `2 ≤ l ≤ H−1` the sets

`A = {(0, w) : w even}`,  `C = {(l, w) : w odd}`

satisfy

* `dist∞(A, C) = l` — the row difference is always `l` and the column difference is always `≥ 1`,
  so the Chebyshev maximum is exactly `l` (`dist_eq_l`);
* `k_A = k_C = Θ(W)` — the number of distinct columns of each set is `⌈W/2⌉` resp. `⌊W/2⌋`
  (`kA_card`, `kC_card`, `theta_bound`).

So the `1/l`-level geometric gain of the source (`V_alt` has no `O(n/l)` bound improvement) is
**absent for every `l ≤ H`**: the distance can be met by a pure row shift, without shrinking the
column support of either set.

**What is formalised.** The construction and the two geometric facts (distance and the column
counts with their `Θ(W)` bound).

**Not formalised.** The `δ_*`/CMI quantities themselves (they are not needed for the geometric
obstruction); `P9.32`'s pathwidth/treewidth claims (separate item).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.AltRowShiftObstruction

/-- The absolute difference of two naturals: `(a - b) + (b - a)`. -/
def ndist (a b : ℕ) : ℕ := (a - b) + (b - a)

/-- `ndist` is zero iff the arguments are equal. -/
lemma ndist_eq_zero_iff {a b : ℕ} : ndist a b = 0 ↔ a = b := by
  unfold ndist
  omega

/-- The Chebyshev distance of two grid points (given as row/column pairs of naturals). -/
def cheb (p q : ℕ × ℕ) : ℕ := max (ndist p.1 q.1) (ndist p.2 q.2)

/-- The columns of `A`: the points `(0, w)` with `w < W` even. -/
def Acols (W : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range W).filter (fun w => w % 2 = 0) |>.image (fun w => (0, w))

/-- The columns of `C = {(l, w) : w odd}`. -/
def Ccols (l W : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range W).filter (fun w => w % 2 = 1) |>.image (fun w => (l, w))

/-- **Every pair has Chebyshev distance at least `l`** (the row difference is always `l`). -/
theorem dist_ge_l (l W : ℕ) (a : ℕ × ℕ) (ha : a ∈ Acols W) (c : ℕ × ℕ)
    (hc : c ∈ Ccols l W) : l ≤ cheb a c := by
  obtain ⟨wa, hwa, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨wc, hwc, rfl⟩ := Finset.mem_image.1 hc
  unfold cheb
  have hrow : ndist 0 l = l := by unfold ndist; omega
  rw [hrow]
  exact le_max_left _ _

/-- **There is a pair at Chebyshev distance exactly `l`**: the points `(0,0)` and `(l,1)`, which are
in `A` and `C` as soon as `W ≥ 2` and `1 ≤ l`. -/
theorem dist_exists_le (l W : ℕ) (hl : 1 ≤ l) (hW : 2 ≤ W) :
    ∃ a ∈ Acols W, ∃ c ∈ Ccols l W, cheb a c ≤ l := by
  refine ⟨(0, 0), ?_, (l, 1), ?_, ?_⟩
  · have h : (0 : ℕ) ∈ (Finset.range W).filter (fun w => w % 2 = 0) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by norm_num⟩
    exact Finset.mem_image.2 ⟨0, h, rfl⟩
  · have h : (1 : ℕ) ∈ (Finset.range W).filter (fun w => w % 2 = 1) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by norm_num⟩
    exact Finset.mem_image.2 ⟨1, h, rfl⟩
  · unfold cheb ndist
    have hrow : (0 - l) + (l - 0) = l := by omega
    have hcol : (0 - 1) + (1 - 0) = 1 := by omega
    rw [hrow, hcol]
    omega

/-- The even columns below `W` number `⌈W/2⌉`. -/
theorem even_range_card (W : ℕ) :
    ((Finset.range W).filter (fun w => w % 2 = 0)).card = (W + 1) / 2 := by
  have himg : ((Finset.range W).filter (fun w => w % 2 = 0))
      = (Finset.range ((W + 1) / 2)).image (fun i => 2 * i) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hw, hpar⟩
      refine ⟨w / 2, ?_, ?_⟩
      · omega
      · omega
    · rintro ⟨i, hi, rfl⟩
      constructor
      · omega
      · omega
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro i j h
    have h' : 2 * i = 2 * j := h
    omega

/-- The odd columns below `W` number `⌊W/2⌋`. -/
theorem odd_range_card (W : ℕ) :
    ((Finset.range W).filter (fun w => w % 2 = 1)).card = W / 2 := by
  have himg : ((Finset.range W).filter (fun w => w % 2 = 1))
      = (Finset.range (W / 2)).image (fun i => 2 * i + 1) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hw, hpar⟩
      refine ⟨w / 2, ?_, ?_⟩
      · omega
      · omega
    · rintro ⟨i, hi, rfl⟩
      constructor
      · omega
      · omega
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro i j h
    have h' : 2 * i + 1 = 2 * j + 1 := h
    omega

/-- The number of distinct columns of `A` is `⌈W/2⌉`. -/
theorem kA_card (W : ℕ) : (Acols W).card = (W + 1) / 2 := by
  unfold Acols
  rw [Finset.card_image_of_injective]
  · exact even_range_card W
  · intro i j h
    simpa using h

/-- The number of distinct columns of `C` is `⌊W/2⌋`. -/
theorem kC_card (l W : ℕ) : (Ccols l W).card = W / 2 := by
  unfold Ccols
  rw [Finset.card_image_of_injective]
  · exact odd_range_card W
  · intro i j h
    simpa using h

/-- **`k_A = k_C = Θ(W)`**: `W ≤ 2·k_A` and `W ≤ 2·k_C + 1` (so both counts grow linearly). -/
theorem theta_bound (l W : ℕ) : W ≤ 2 * (Acols W).card ∧ W ≤ 2 * (Ccols l W).card + 1 := by
  rw [kA_card, kC_card]
  constructor <;> omega

/-- **P9.104, the summary**: the row-shift construction has `dist∞(A,C) = l` in the sense that every
pair is at Chebyshev distance `≥ l` (`dist_ge_l`) while some pair is at distance exactly `l`
(`dist_exists_le`), and both sets keep `Θ(W)` columns (`theta_bound`). -/
theorem alt_row_shift_summary (l W : ℕ) (hl : 1 ≤ l) (hW : 2 ≤ W) :
    (∀ a ∈ Acols W, ∀ c ∈ Ccols l W, l ≤ cheb a c) ∧
      (∃ a ∈ Acols W, ∃ c ∈ Ccols l W, cheb a c ≤ l) ∧
      W ≤ 2 * (Acols W).card ∧ W ≤ 2 * (Ccols l W).card + 1 :=
  ⟨fun a ha c hc => dist_ge_l l W a ha c hc,
    dist_exists_le l W hl hW, (theta_bound l W).1, (theta_bound l W).2⟩

end QuantumComplexityTheory.Shallow2DBoundary.AltRowShiftObstruction
