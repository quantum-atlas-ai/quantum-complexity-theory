/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.CutWidthCharacterization
import QuantumComplexityTheory.Shallow2DBoundary.GenericPromiseAlgorithm

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P9.59, the cutwidth window of the square grid

Source: `VALT-DECIDE-P22.md` §2.3, Proposition 2.5 (inventory `P9.59`): for the `m × m` `V_alt`
gate graph, `⌊m/2⌋ ≤ cw(G_alt) ≤ ⌊m/2⌋ + 2 = Θ(√n)`.

**What is formalised.**

* **The upper bound, for every `m`** (`cutWidth_gAlt_square_le`):
  `cutWidth (gAltEdgeFinset m m) ≤ m / 2 + 2`. The order is the row-major order `rowMajor`
  (`rowMajor_isOrder`). A prefix of it of length `k = i * m + j` consists of the rows below `i`
  and the first `j` cells of row `i` (`mem_rowMajor_take_iff`). Its crossing edges fall into three
  classes: at most one horizontal edge, inside row `i`; the vertical edges between rows `i - 1`
  and `i` in the columns from `j` on of one parity; and the vertical edges between rows `i` and
  `i + 1` in the columns below `j` of the other parity
  (`crossingCount_rowMajor_take_le`). A parity class holds at most half of the numbers of an
  interval (`card_range_filter_add_mod_two_le`), so the count is at most
  `1 + (m - j + 1) / 2 + (j + 1) / 2`. The source states the upper bound from six sizes that were
  computed (`m = 4, 5, 6, 8, 10, 12`); here it is a theorem for all `m`.
* The same bound as `cw ≤ √n / 2 + 2` with `n = m * m` cells (`cutWidth_gAlt_square_le_sqrt`).
* **The middle-cut principle** (`cutWidth_ge_of_half_sets`): if every set of half the cells
  crosses at least `c` edges, the cutwidth is at least `c`. It is the route by which the lower
  bound would be proved.
* **The lower bound on the small grids**, `2 ≤ m ≤ 3` (`cutWidth_gAlt_square_ge_small`,
  `gAlt_square_cutWidth_window_small`): the half of such a grid is a non-trivial cut and the grid
  is connected, so it crosses an edge.
* **The edges of `G_alt` on the square, in terms of cells** (`mem_gAltEdgeFinset_iff`): a pair is
  an edge iff the second cell is to the right of the first, or above it in a column where `V_alt`
  has an edge. The rest of the file goes through this interface. The index of a cell `(w, h)` is
  `w * m + h` (column-major, `idx`), not the row-major position `h * m + w` (`pos`); the two are
  kept apart (`lt_iff_pos` compares indices, `mem_rowMajor_take_iff` positions).

**Not formalised.** The lower bound `⌊m/2⌋ ≤ cw` for `m ≥ 4`. The source takes it from
`cw ≥ pw ≥ tw` and a treewidth lower bound of `R388`, which is the missing half of `P9.32`. The
route tried here was the middle cut: every set of half the cells would have to cross at least
`m / 2` edges. A probe script confirms that numerically up to `m = 10` (the minimum is exactly
`m / 2` for even `m` and `(m + 1) / 2` for odd `m`), but no proof was found. A first attempt
summed, over pairs of consecutive rows, the bound "crossing ≥ (vertical edges of the pair) −
(cells of the lower row outside `S`) − (cells of the upper row inside `S`)" and mis-signed the
result: the sum is a difference between the counts of two kinds of rows, which has no lower
bound. The repairs that were examined (full and empty rows, a decomposition into ladders, column
counts) each have counterexamples or are too weak. `cutWidth_ge_of_half_sets` is the bridge that
is left: the item is complete once the half-size inequality is proved.

The consequence `2^{Θ(√n)}` for the uniform bond bound is the reading of the source through
`P9.56`; it is not restated here.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.SquareCutwidthWindow

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### Cells and indices -/

variable (m : ℕ)

/-- The index of the cell `(w, h)` (column `w`, row `h`) of the `m × m` grid. -/
def idx (w h : Fin m) : Fin (m * m) :=
  ⟨w.val * m + h.val, by
    have hw : w.val + 1 ≤ m := Nat.succ_le_of_lt w.isLt
    have h1 : w.val * m + h.val < w.val * m + m := Nat.add_lt_add_left h.isLt _
    have h2 : w.val * m + m = (w.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
    rw [h2] at h1
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right m hw)⟩

@[simp] lemma idx_val (w h : Fin m) : (idx m w h).val = w.val * m + h.val := rfl

lemma idx_inj {w₁ h₁ w₂ h₂ : Fin m} (h : idx m w₁ h₁ = idx m w₂ h₂) : w₁ = w₂ ∧ h₁ = h₂ := by
  have h' := congrArg Fin.val h
  have heq : w₁.val * m + h₁.val = w₂.val * m + h₂.val := h'
  have h1 := w₁.isLt
  have h2 := w₂.isLt
  have h3 := h₁.isLt
  have h4 := h₂.isLt
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact absurd h1 (Nat.not_lt_zero _)
  · have hw : w₁.val = w₂.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h5 : (w₁.val + 1) * m ≤ w₂.val * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hlt)
        have h6 : w₁.val * m + m = (w₁.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
        rw [← h6] at h5
        omega
      · have h5 : (w₂.val + 1) * m ≤ w₁.val * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hlt)
        have h6 : w₂.val * m + m = (w₂.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
        rw [← h6] at h5
        omega
    rw [hw] at heq
    exact ⟨Fin.ext hw, Fin.ext (by omega)⟩

lemma idx_eq_gridEquiv (w h : Fin m) : idx m w h = gridEquiv m m (w, h) := by
  have h1 : (finProdFinEquiv (w, h) : Fin (m * m)).val = h.val + m * w.val := rfl
  apply Fin.ext
  simp only [idx_val, gridEquiv]
  rw [h1]
  ring

/-- The cell of an index: column `a / m`, row `a % m`. -/
def cell (a : Fin (m * m)) : Fin m × Fin m := (gridEquiv m m).symm a

@[simp] lemma cell_idx (w h : Fin m) : cell m (idx m w h) = (w, h) := by
  rw [cell, idx_eq_gridEquiv, Equiv.symm_apply_apply]

@[simp] lemma idx_cell (a : Fin (m * m)) : idx m (cell m a).1 (cell m a).2 = a := by
  rw [idx_eq_gridEquiv]
  exact Equiv.apply_symm_apply (gridEquiv m m) a

lemma idx_val_cell (a : Fin (m * m)) : a.val = (cell m a).1.val * m + (cell m a).2.val := by
  rw [← idx_val, idx_cell]

lemma cell_fst_val (a : Fin (m * m)) : (cell m a).1.val = a.val / m := by
  rw [cell, gridEquiv, finProdFinEquiv_symm_apply]
  rfl

lemma cell_snd_val (a : Fin (m * m)) : (cell m a).2.val = a.val % m := by
  rw [cell, gridEquiv, finProdFinEquiv_symm_apply]
  rfl

lemma cell_fst_lt (a : Fin (m * m)) : (cell m a).1.val < m := (cell m a).1.isLt

lemma cell_snd_lt (a : Fin (m * m)) : (cell m a).2.val < m := (cell m a).2.isLt

/-! ### The edges of `G_alt` on the square, read on cells -/

variable {m : ℕ}

/-- `v` is the cell to the right of `u`. -/
def RightOf (u v : Fin m × Fin m) : Prop := v.2 = u.2 ∧ v.1.val = u.1.val + 1

/-- `v` is the cell above `u`, in a column where `V_alt` has an edge. Following the source, the
parity condition is read on the lower cell `u`. -/
def AboveOf (u v : Fin m × Fin m) : Prop :=
  v.1 = u.1 ∧ v.2.val = u.2.val + 1 ∧ (u.1.val + u.2.val) % 2 = 0

/-- The oriented edges of `G_alt` on the square: `b` is to the right of `a`, or above `a` in a
column with an edge. -/
def AdjIdx (a b : Fin (m * m)) : Prop :=
  RightOf (cell m a) (cell m b) ∨ AboveOf (cell m a) (cell m b)

/-- **The index order on cells.** The index of a cell is `w * m + h`, so along a row it grows from
left to right and along a column from bottom to top. -/
lemma lt_iff_pos (a b : Fin (m * m)) :
    a < b ↔ (cell m a).1.val * m + (cell m a).2.val < (cell m b).1.val * m + (cell m b).2.val := by
  have h1 := idx_val_cell m a
  have h2 := idx_val_cell m b
  rw [Fin.lt_def, h1, h2]

lemma lt_of_rightOf {u v : Fin m × Fin m} {a b : Fin (m * m)} (hu : u = cell m a)
    (hv : v = cell m b) (h : RightOf u v) : a < b := by
  rw [lt_iff_pos, ← hu, ← hv]
  obtain ⟨hr, hc⟩ := h
  have h1 := u.2.isLt
  rw [hr, hc, Nat.add_mul, Nat.one_mul]
  omega

lemma gt_of_rightOf {u v : Fin m × Fin m} {a b : Fin (m * m)} (hu : u = cell m a)
    (hv : v = cell m b) (h : RightOf v u) : b < a := by
  rw [lt_iff_pos, ← hu, ← hv]
  obtain ⟨hr, hc⟩ := h
  have h1 := v.2.isLt
  rw [hr, hc, Nat.add_mul, Nat.one_mul]
  omega

lemma lt_of_aboveOf {u v : Fin m × Fin m} {a b : Fin (m * m)} (hu : u = cell m a)
    (hv : v = cell m b) (h : AboveOf u v) : a < b := by
  rw [lt_iff_pos, ← hu, ← hv]
  obtain ⟨hc, hr, -⟩ := h
  rw [hc, hr]
  omega

lemma gt_of_aboveOf {u v : Fin m × Fin m} {a b : Fin (m * m)} (hu : u = cell m a)
    (hv : v = cell m b) (h : AboveOf v u) : b < a := by
  rw [lt_iff_pos, ← hu, ← hv]
  obtain ⟨hc, hr, -⟩ := h
  rw [hc, hr]
  omega

lemma right_step_of_hAdjM1 {u v : Fin m × Fin m} (h : hAdjM1 u v) :
    v.1.val = u.1.val + 1 ∨ u.1.val = v.1.val + 1 := by
  obtain ⟨-, hd, hne⟩ := h
  omega

lemma right_step_of_hAdjM3 {u v : Fin m × Fin m} (h : hAdjM3 u v) :
    v.1.val = u.1.val + 1 ∨ u.1.val = v.1.val + 1 := by
  obtain ⟨-, hd, hne⟩ := h
  omega

/-- Any relation of `G_alt` between two cells makes one the right neighbour or the upper
neighbour of the other. -/
lemma right_or_above_of_gAltAdj {u v : Fin m × Fin m} (h : gAltAdj m m u v) :
    RightOf u v ∨ AboveOf u v ∨ RightOf v u := by
  unfold gAltAdj at h
  rcases h with h1 | ⟨hc, hr, hp⟩ | h3
  · obtain ⟨hr, hc⟩ := h1
    rcases right_step_of_hAdjM1 ⟨hr, hc.1, hc.2⟩ with step | step
    · exact Or.inl ⟨hr.symm, step⟩
    · exact Or.inr (Or.inr ⟨hr, step⟩)
  · exact Or.inr (Or.inl ⟨hc.symm, hr, hp⟩)
  · obtain ⟨hr, hc⟩ := h3
    rcases right_step_of_hAdjM3 ⟨hr, hc.1, hc.2⟩ with step | step
    · exact Or.inl ⟨hr.symm, step⟩
    · exact Or.inr (Or.inr ⟨hr, step⟩)

/-- **The edges of `G_alt` on the `m × m` grid, in terms of cells.** A pair is an (oriented) edge
iff the second cell is to the right of the first, or above it in a column where `V_alt` has an
edge. -/
theorem mem_gAltEdgeFinset_iff (a b : Fin (m * m)) :
    (a, b) ∈ gAltEdgeFinset m m ↔ AdjIdx a b := by
  rw [mem_gAltEdgeFinset]
  constructor
  · rintro ⟨hlt, hadj⟩
    rw [gAltGraph, SimpleGraph.fromRel_adj] at hadj
    obtain ⟨-, hrel | hrel⟩ := hadj
    · rcases right_or_above_of_gAltAdj hrel with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (gt_of_rightOf rfl rfl h) (Nat.lt_asymm hlt)
    · rcases right_or_above_of_gAltAdj hrel with h | h | h
      · exact absurd (gt_of_rightOf rfl rfl h) (Nat.lt_asymm hlt)
      · exact absurd (gt_of_aboveOf rfl rfl h) (Nat.lt_asymm hlt)
      · exact Or.inl h
  · rintro (⟨hr, hc⟩ | ⟨hc, hr, hp⟩)
    · have hstep : (cell m a).1.val + 1 < m := by rw [← hc]; exact (cell m b).1.isLt
      have h := gAltGraph_adj_col_succ m m (cell m b).2 (cell m a).1.isLt hstep
      rw [hr] at h
      have e2 : (⟨(cell m a).1.val + 1, hstep⟩ : Fin m) = (cell m b).1 := Fin.ext hc.symm
      have hadj : (gAltGraph m m).Adj (cell m a) (cell m b) := by
        show (gAltGraph m m).Adj ((cell m a).1, (cell m a).2) ((cell m b).1, (cell m b).2)
        rw [hr, ← e2]
        exact h
      exact ⟨lt_of_rightOf rfl rfl ⟨hr, hc⟩, hadj⟩
    · have hadj : gAltAdj m m (cell m a) (cell m b) := Or.inr (Or.inl ⟨hc.symm, hr, hp⟩)
      have hne : cell m a ≠ cell m b := by
        intro h
        have := congrArg (fun p : Fin m × Fin m => p.2.val) h
        omega
      exact ⟨lt_of_aboveOf rfl rfl ⟨hc, hr, hp⟩, gAltGraph_adj_of_gAltAdj hadj hne⟩

/-- The vertical edge of column `w` between the rows `h` and `h + 1`, oriented upwards, is an edge
whenever `w + h` is even. -/
lemma mem_gAltEdgeFinset_above (w : Fin m) {h h' : Fin m} (hh : h'.val = h.val + 1)
    (hp : (w.val + h.val) % 2 = 0) :
    (idx m w h, idx m w h') ∈ gAltEdgeFinset m m := by
  simp only [mem_gAltEdgeFinset_iff, AdjIdx, cell_idx]
  exact Or.inr ⟨rfl, hh, hp⟩

/-! ### The row-major order -/

variable (m : ℕ)

/-- The entry number `r` of the row-major order: row `r / m`, column `r % m`. -/
def rmEntry (m : ℕ) (hm : 0 < m) (r : ℕ) : Fin (m * m) :=
  idx m ⟨r % m, Nat.mod_lt r hm⟩ ⟨r / m % m, Nat.mod_lt _ hm⟩

/-- **The row-major order of the cells**: row by row, and inside a row from left to right. -/
def rowMajor (m : ℕ) (hm : 0 < m) : List (Fin (m * m)) :=
  (List.range (m * m)).map (rmEntry m hm)

/-- The row-major position of a cell: `h * m + w`. -/
def pos (a : Fin (m * m)) : ℕ := (cell m a).2.val * m + (cell m a).1.val

/-- The cell of the entry number `r` of the row-major order: its row-major position is `r`. -/
lemma cell_rmEntry (m : ℕ) (hm : 0 < m) {r : ℕ} (hr : r < m * m) :
    (cell m (rmEntry m hm r)).1.val = r % m ∧ (cell m (rmEntry m hm r)).2.val = r / m := by
  have h2 : r / m % m = r / m := Nat.mod_eq_of_lt (Nat.div_lt_iff_lt_mul hm |>.mpr hr)
  simp only [rmEntry, cell_idx, Fin.val_mk, h2]
  exact And.intro trivial trivial

lemma rmEntry_of_pos (m : ℕ) (hm : 0 < m) {r : ℕ} (hr : r < m * m) :
    rmEntry m hm r = idx m ⟨r % m, Nat.mod_lt r hm⟩ ⟨r / m, Nat.div_lt_iff_lt_mul hm |>.mpr hr⟩ := by
  obtain ⟨c1, c2⟩ := cell_rmEntry m hm hr
  have e1 : (⟨r % m, Nat.mod_lt r hm⟩ : Fin m) = (cell m (rmEntry m hm r)).1 := by
    apply Fin.ext
    rw [c1]
  have e2 : (⟨r / m, Nat.div_lt_iff_lt_mul hm |>.mpr hr⟩ : Fin m) = (cell m (rmEntry m hm r)).2 := by
    apply Fin.ext
    rw [c2]
  rw [← idx_cell m (rmEntry m hm r), e1, e2]

/-- The row-major position of a cell, read back: column `pos % m`, row `pos / m`. -/
lemma pos_mod (a : Fin (m * m)) : pos m a % m = (cell m a).1.val := by
  rw [pos, Nat.add_comm, Nat.mul_comm (cell m a).2.val m, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (cell m a).1.isLt]

lemma pos_div (m : ℕ) (hm : 0 < m) (a : Fin (m * m)) : pos m a / m = (cell m a).2.val := by
  rw [pos, Nat.add_comm, Nat.mul_comm (cell m a).2.val m, Nat.add_mul_div_left _ _ hm,
    Nat.div_eq_of_lt (cell m a).1.isLt, Nat.zero_add]

/-- The cell at row-major position `p < m * m` is the entry number `p` of the row-major order. -/
lemma rmEntry_pos (m : ℕ) (hm : 0 < m) (a : Fin (m * m)) (ha : pos m a < m * m) :
    rmEntry m hm (pos m a) = a := by
  have e1 : (⟨pos m a % m, Nat.mod_lt (pos m a) hm⟩ : Fin m) = (cell m a).1 := by
    apply Fin.ext
    exact pos_mod m a
  have e2 : (⟨pos m a / m, Nat.div_lt_iff_lt_mul hm |>.mpr ha⟩ : Fin m) = (cell m a).2 := by
    apply Fin.ext
    exact pos_div m hm a
  rw [rmEntry_of_pos m hm ha, e1, e2]
  exact idx_cell m a

/-- The row-major order is an order of the vertex set. -/
theorem rowMajor_isOrder (m : ℕ) (hm : 0 < m) : IsOrder (rowMajor m hm) Finset.univ := by
  constructor
  · rw [rowMajor]
    refine (List.nodup_map_iff_inj_on List.nodup_range).mpr ?_
    intro r hr r' hr' hrr
    simp only [List.mem_range] at hr hr'
    rw [rmEntry_of_pos m hm hr, rmEntry_of_pos m hm hr'] at hrr
    obtain ⟨e1, e2⟩ := idx_inj m hrr
    have f1 : r % m = r' % m := congrArg Fin.val e1
    have f2 : r / m = r' / m := congrArg Fin.val e2
    have f3 := Nat.div_add_mod r m
    have f4 := Nat.div_add_mod r' m
    rw [← f2] at f4
    omega
  · ext a
    constructor
    · intro _
      exact Finset.mem_univ a
    · intro _
      rw [rowMajor, List.mem_toFinset, List.mem_map]
      have h1 := (cell m a).2.isLt
      have h2 := (cell m a).1.isLt
      have h3 : (cell m a).2.val * m + m = ((cell m a).2.val + 1) * m := by
        rw [Nat.add_mul, Nat.one_mul]
      have h4 : ((cell m a).2.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h1)
      have h5 : 0 < m := hm
      have ha : pos m a < m * m := by simp only [pos]; omega
      exact ⟨pos m a, List.mem_range.mpr ha, rmEntry_pos m hm a ha⟩

/-- **Membership in a prefix of the row-major order.** The prefix of length `k` consists of the
cells whose row-major position is below `k`. -/
lemma mem_rowMajor_take_toFinset_iff (m : ℕ) (hm : 0 < m) {k : ℕ} (hk : k ≤ m * m)
    (a : Fin (m * m)) :
    a ∈ ((rowMajor m hm).take k).toFinset ↔ pos m a < k := by
  rw [rowMajor, ← List.map_take, List.take_range, Nat.min_eq_left hk, List.mem_toFinset,
    List.mem_map]
  constructor
  · rintro ⟨r, hr, hre⟩
    simp only [List.mem_range] at hr
    obtain ⟨c1, c2⟩ := cell_rmEntry m hm (r := r) (by omega)
    rw [hre] at c1 c2
    simp only [pos]
    rw [c1, c2, Nat.mul_comm, Nat.div_add_mod r m]
    exact hr
  · intro hpos
    have h1 := (cell m a).2.isLt
    have h2 := (cell m a).1.isLt
    have h3 : (cell m a).2.val * m + m = ((cell m a).2.val + 1) * m := by
      rw [Nat.add_mul, Nat.one_mul]
    have h4 : ((cell m a).2.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h1)
    refine ⟨pos m a, ?_, ?_⟩
    · simp only [List.mem_range]
      have h5 : 0 < m := hm
      omega
    · exact rmEntry_pos m hm a (by omega)

/-- Comparing row-major positions. -/
lemma pos_lt_iff {m h i w j : ℕ} (hw : w < m) (hj : j < m) :
    h * m + w < i * m + j ↔ h < i ∨ (h = i ∧ w < j) := by
  constructor
  · intro hlt
    rcases lt_trichotomy h i with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by subst h1; omega⟩
    · exfalso
      have h2 : (i + 1) * m ≤ h * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h1)
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
  · rintro (h1 | ⟨rfl, h1⟩)
    · have h2 : (h + 1) * m ≤ i * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h1)
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
    · omega

/-- With `k = i * m + j` the prefix of length `k` of the row-major order consists of the rows
below `i` and, in row `i`, of the columns below `j`. -/
lemma mem_rowMajor_take_iff (m : ℕ) (hm : 0 < m) {k i j : ℕ} (hk : k ≤ m * m)
    (hij : k = i * m + j) (hj : j < m) (a : Fin (m * m)) :
    a ∈ ((rowMajor m hm).take k).toFinset ↔
      (cell m a).2.val < i ∨ ((cell m a).2.val = i ∧ (cell m a).1.val < j) := by
  rw [mem_rowMajor_take_toFinset_iff m hm hk, hij]
  exact pos_lt_iff (cell m a).1.isLt hj

/-! ### Parity counts -/

/-- **The even numbers among `0, …, n - 1` are `(n + 1) / 2` many.** -/
lemma card_range_filter_even (n : ℕ) :
    ((Finset.range n).filter (fun t => t % 2 = 0)).card = (n + 1) / 2 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp [h])]
      have := ih
      omega
    · have := ih
      omega

/-- **The odd numbers among `0, …, n - 1` are `n / 2` many.** -/
lemma card_range_filter_odd (n : ℕ) :
    ((Finset.range n).filter (fun t => t % 2 = 1)).card = n / 2 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp [h])]
      have := ih
      omega
    · have := ih
      omega

/-- Among `0, …, n - 1`, at most `(n + 1) / 2` numbers `t` have `(t + c) % 2 = 0`. -/
lemma card_range_filter_add_mod_two_le (n c : ℕ) :
    ((Finset.range n).filter (fun t => (t + c) % 2 = 0)).card ≤ (n + 1) / 2 := by
  by_cases hc : c % 2 = 0
  · have key : ∀ t ∈ Finset.range n, ((t + c) % 2 = 0) ↔ (t % 2 = 0) := fun t _ => by omega
    rw [Finset.filter_congr key]
    exact le_of_eq (card_range_filter_even n)
  · have hc1 : c % 2 = 1 := by omega
    have key : ∀ t ∈ Finset.range n, ((t + c) % 2 = 0) ↔ (t % 2 = 1) := fun t _ => by omega
    rw [Finset.filter_congr key]
    have := card_range_filter_odd n
    omega

/-- **The even numbers among `0, …, m - 1` are `(m + 1) / 2` many.** -/
lemma card_fin_filter_even (m : ℕ) :
    ((Finset.univ : Finset (Fin m)).filter (fun w => w.val % 2 = 0)).card = (m + 1) / 2 := by
  classical
  have hmap : Set.MapsTo (fun w : Fin m => w.val / 2)
      ↑((Finset.univ : Finset (Fin m)).filter (fun w => w.val % 2 = 0))
      ↑(Finset.range ((m + 1) / 2)) := by
    intro w hw
    have hw0 : w.val % 2 = 0 := (Finset.mem_filter.mp hw).2
    have hlt := w.isLt
    show w.val / 2 ∈ Finset.range ((m + 1) / 2)
    simp only [Finset.mem_range]
    generalize hv : w.val = x at hw0 hlt
    omega
  have hinj : Set.InjOn (fun w : Fin m => w.val / 2)
      ↑((Finset.univ : Finset (Fin m)).filter (fun w => w.val % 2 = 0)) := by
    intro w₁ hw₁ w₂ hw₂ h
    have hw1 : w₁.val % 2 = 0 := (Finset.mem_filter.mp hw₁).2
    have hw2 : w₂.val % 2 = 0 := (Finset.mem_filter.mp hw₂).2
    have h' : w₁.val / 2 = w₂.val / 2 := h
    apply Fin.ext
    generalize hv1 : w₁.val = x1 at hw1 h' ⊢
    generalize hv2 : w₂.val = x2 at hw2 h' ⊢
    omega
  have hmap2 : Set.MapsTo
      (fun t : Fin ((m + 1) / 2) => (⟨2 * t.val, by have := t.isLt; omega⟩ : Fin m))
      ↑(Finset.univ : Finset (Fin ((m + 1) / 2)))
      ↑((Finset.univ : Finset (Fin m)).filter (fun w => w.val % 2 = 0)) := by
    intro t _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  have hinj2 : Set.InjOn (fun t : Fin ((m + 1) / 2) =>
        (⟨2 * t.val, by have := t.isLt; omega⟩ : Fin m))
      ↑(Finset.univ : Finset (Fin ((m + 1) / 2))) := by
    intro t₁ _ t₂ _ h
    have h' : 2 * t₁.val = 2 * t₂.val := congrArg Fin.val h
    apply Fin.ext
    omega
  apply Nat.le_antisymm
  · calc ((Finset.univ : Finset (Fin m)).filter (fun w => w.val % 2 = 0)).card
        ≤ (Finset.range ((m + 1) / 2)).card := Finset.card_le_card_of_injOn _ hmap hinj
      _ = (m + 1) / 2 := Finset.card_range _
  · calc (m + 1) / 2 = (Finset.univ : Finset (Fin ((m + 1) / 2))).card := (Fintype.card_fin _).symm
      _ ≤ ((Finset.univ : Finset (Fin m)).filter (fun w => w.val % 2 = 0)).card :=
          Finset.card_le_card_of_injOn _ hmap2 hinj2

/-! ### The upper bound: the row-major order -/

/-- The horizontal edge of row `i` from column `w` to column `w + 1`. -/
def hEdge (m : ℕ) (hm : 0 < m) (i w : ℕ) : Fin (m * m) × Fin (m * m) :=
  (idx m ⟨w % m, Nat.mod_lt _ hm⟩ ⟨i % m, Nat.mod_lt _ hm⟩,
    idx m ⟨(w + 1) % m, Nat.mod_lt _ hm⟩ ⟨i % m, Nat.mod_lt _ hm⟩)

/-- The vertical edge of column `w` from row `i` to row `i + 1`. -/
def vEdge (m : ℕ) (hm : 0 < m) (i w : ℕ) : Fin (m * m) × Fin (m * m) :=
  (idx m ⟨w % m, Nat.mod_lt _ hm⟩ ⟨i % m, Nat.mod_lt _ hm⟩,
    idx m ⟨w % m, Nat.mod_lt _ hm⟩ ⟨(i + 1) % m, Nat.mod_lt _ hm⟩)

lemma hEdge_eq (m : ℕ) (hm : 0 < m) {i w : ℕ} (hw : w < m) (hw1 : w + 1 < m) (hi : i < m) :
    hEdge m hm i w = (idx m ⟨w, hw⟩ ⟨i, hi⟩, idx m ⟨w + 1, hw1⟩ ⟨i, hi⟩) := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [hEdge, idx_val, Nat.mod_eq_of_lt hw,
    Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt hi]

lemma vEdge_eq (m : ℕ) (hm : 0 < m) {i w : ℕ} (hw : w < m) (hi : i < m) (hi1 : i + 1 < m) :
    vEdge m hm i w = (idx m ⟨w, hw⟩ ⟨i, hi⟩, idx m ⟨w, hw⟩ ⟨i + 1, hi1⟩) := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [vEdge, idx_val, Nat.mod_eq_of_lt hw,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi1]

lemma vEdge_inj (m : ℕ) (hm : 0 < m) (i : ℕ) {w₁ w₂ : Fin m}
    (h : vEdge m hm i w₁.val = vEdge m hm i w₂.val) : w₁ = w₂ := by
  have h1 := congrArg Prod.fst h
  simp only [vEdge] at h1
  obtain ⟨e1, -⟩ := idx_inj m h1
  have f1 : w₁.val % m = w₂.val % m := congrArg Fin.val e1
  have b1 := w₁.isLt
  have b2 := w₂.isLt
  rw [Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2] at f1
  exact Fin.ext f1

lemma vEdge_inj' (m : ℕ) (hm : 0 < m) (i : ℕ) :
    Function.Injective (fun w : Fin m => vEdge m hm i w.val) := fun w₁ w₂ h => vEdge_inj m hm i h

lemma hEdge_inj (m : ℕ) (hm : 0 < m) (i : ℕ) {w₁ w₂ : Fin m}
    (h : hEdge m hm i w₁.val = hEdge m hm i w₂.val) : w₁ = w₂ := by
  have h1 := congrArg Prod.fst h
  simp only [hEdge] at h1
  obtain ⟨e1, -⟩ := idx_inj m h1
  have f1 : w₁.val % m = w₂.val % m := congrArg Fin.val e1
  have b1 := w₁.isLt
  have b2 := w₂.isLt
  rw [Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2] at f1
  exact Fin.ext f1

/-- At most one column `w` has `w + 1 = j`. -/
lemma card_filter_succ_eq_le_one (m j : ℕ) :
    ((Finset.univ : Finset (Fin m)).filter (fun w => w.val + 1 = j)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  apply Fin.ext
  omega

/-- The cells `w` with `j ≤ w` and `(w + i - 1)` even, mapped to `w - j`. -/
lemma card_filter_ge_le (m i j : ℕ) :
    ((Finset.univ : Finset (Fin m)).filter (fun w => j ≤ w.val ∧ (w.val + (i - 1)) % 2 = 0)).card
      ≤ (m - j + 1) / 2 := by
  classical
  calc ((Finset.univ : Finset (Fin m)).filter (fun w => j ≤ w.val ∧ (w.val + (i - 1)) % 2 = 0)).card
      ≤ ((Finset.range (m - j)).filter (fun t => (t + (j + (i - 1))) % 2 = 0)).card := by
        refine Finset.card_le_card_of_injOn (fun w : Fin m => w.val - j) ?_ ?_
        · intro w hw
          have hw1 : j ≤ w.val := (Finset.mem_filter.mp hw).2.1
          have hw2 : (w.val + (i - 1)) % 2 = 0 := (Finset.mem_filter.mp hw).2.2
          have hlt := w.isLt
          have hkey : w.val - j + (j + (i - 1)) = w.val + (i - 1) := by omega
          have hin : w.val - j ∈ Finset.range (m - j) ∧
              ((w.val - j) + (j + (i - 1))) % 2 = 0 := ⟨by simp only [Finset.mem_range]; omega,
              by rw [hkey]; exact hw2⟩
          exact Finset.mem_filter.mpr hin
        · intro w₁ hw₁ w₂ hw₂ h
          have hw11 : j ≤ w₁.val := (Finset.mem_filter.mp hw₁).2.1
          have hw21 : j ≤ w₂.val := (Finset.mem_filter.mp hw₂).2.1
          have h' : w₁.val - j = w₂.val - j := h
          apply Fin.ext
          omega
    _ ≤ (m - j + 1) / 2 := card_range_filter_add_mod_two_le _ _

/-- The cells `w` below `j` with `(w + i)` even. -/
lemma card_filter_lt_le (m i j : ℕ) :
    ((Finset.univ : Finset (Fin m)).filter (fun w => w.val < j ∧ (w.val + i) % 2 = 0)).card
      ≤ (j + 1) / 2 := by
  classical
  calc ((Finset.univ : Finset (Fin m)).filter (fun w => w.val < j ∧ (w.val + i) % 2 = 0)).card
      ≤ ((Finset.range j).filter (fun t => (t + i) % 2 = 0)).card := by
        refine Finset.card_le_card_of_injOn (fun w : Fin m => w.val) ?_ ?_
        · intro w hw
          have hw1 : w.val < j := (Finset.mem_filter.mp hw).2.1
          have hw2 : (w.val + i) % 2 = 0 := (Finset.mem_filter.mp hw).2.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw1, hw2⟩
        · intro w₁ hw₁ w₂ hw₂ h
          apply Fin.ext
          exact h
    _ ≤ (j + 1) / 2 := card_range_filter_add_mod_two_le _ _

/-- **Every cut of the row-major order crosses at most `m / 2 + 2` edges.** -/
theorem crossingCount_rowMajor_take_le (m : ℕ) (hm : 0 < m) {k : ℕ} (hk : k ≤ m * m) :
    crossingCount (gAltEdgeFinset m m) ((rowMajor m hm).take k).toFinset ≤ m / 2 + 2 := by
  classical
  have hj : k % m < m := Nat.mod_lt _ hm
  have hij : k = k / m * m + k % m := by rw [Nat.mul_comm]; exact (Nat.div_add_mod k m).symm
  have hmem := mem_rowMajor_take_iff m hm hk hij hj
  -- the three classes of candidate crossing edges
  set A := ((Finset.univ : Finset (Fin m)).filter (fun w => w.val + 1 = k % m)).image
    (fun w => hEdge m hm (k / m) w.val) with hA
  set B := ((Finset.univ : Finset (Fin m)).filter
    (fun w => k % m ≤ w.val ∧ (w.val + (k / m - 1)) % 2 = 0)).image
    (fun w => vEdge m hm (k / m - 1) w.val) with hB
  set C := ((Finset.univ : Finset (Fin m)).filter
    (fun w => w.val < k % m ∧ (w.val + k / m) % 2 = 0)).image
    (fun w => vEdge m hm (k / m) w.val) with hC
  have hsub : (gAltEdgeFinset m m).filter
      (fun e => crossesDecide ((rowMajor m hm).take k).toFinset e) ⊆ A ∪ B ∪ C := by
    intro e he
    simp only [Finset.mem_filter] at he
    obtain ⟨heE, hcr⟩ := he
    have hcr2 : CrossesEdge ((rowMajor m hm).take k).toFinset e := hcr
    rw [crosses_iff] at hcr2
    rw [mem_gAltEdgeFinset_iff] at heE
    have eEq : e = (idx m (cell m e.1).1 (cell m e.1).2, idx m (cell m e.2).1 (cell m e.2).2) :=
      Prod.ext (idx_cell m e.1).symm (idx_cell m e.2).symm
    have hc1 := (cell m e.1).1.isLt
    have hc2 := (cell m e.1).2.isLt
    have hc3 := (cell m e.2).1.isLt
    have hc4 := (cell m e.2).2.isLt
    rcases hcr2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hmem] at h1 h2
      rcases heE with ⟨hr, hc⟩ | ⟨hc, hr, hp⟩
      · -- to the right: in the current row, at the step `w + 1 = k % m`
        rw [hr, hc] at h2
        have hcase : (cell m e.1).2.val = k / m := by omega
        have hstep : (cell m e.1).1.val + 1 = k % m := by omega
        have him : k / m < m := by omega
        have key : ∀ w0 : Fin m, w0 = (cell m e.1).1 → e = hEdge m hm (k / m) w0.val := by
          intro w0 hw0
          rw [eEq]
          show (idx m (cell m e.1).1 (cell m e.1).2, idx m (cell m e.2).1 (cell m e.2).2) = _
          rw [show (cell m e.1).2 = ⟨k / m, him⟩ from Fin.ext hcase,
            show (cell m e.2).2 = ⟨k / m, him⟩ from Fin.ext (by
              show (cell m e.2).2.val = k / m
              rw [hr, hcase]),
            show (cell m e.2).1 = ⟨(cell m e.1).1.val + 1, by rw [← hc]; exact hc3⟩ from
              Fin.ext hc]
          rw [hw0, hEdge_eq m hm hc1 (by rw [← hc]; exact hc3) him]
        simp only [hA]
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        have hmemA : (cell m e.1).1 ∈
            (Finset.univ : Finset (Fin m)).filter (fun w => w.val + 1 = k % m) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep⟩
        rw [key _ rfl]
        exact Finset.mem_image_of_mem (f := fun w : Fin m => hEdge m hm (k / m) w.val) hmemA
      · -- above: in the current row with a column below `k % m` (`C`), or in the row below
        -- with a column from `k % m` on (`B`)
        rw [hr, congrArg Fin.val hc] at h2
        have hcol : (cell m e.2).1 = (cell m e.1).1 := Fin.ext (congrArg Fin.val hc)
        by_cases hcase : (cell m e.1).2.val = k / m
        · have him : k / m < m := by omega
          have him1 : k / m + 1 < m := by omega
          have key : ∀ w0 : Fin m, w0 = (cell m e.1).1 → e = vEdge m hm (k / m) w0.val := by
            intro w0 hw0
            rw [eEq]
            show (idx m (cell m e.1).1 (cell m e.1).2, idx m (cell m e.2).1 (cell m e.2).2) = _
            rw [show (cell m e.1).2 = ⟨k / m, him⟩ from Fin.ext hcase, hcol,
              show (cell m e.2).2 = ⟨k / m + 1, him1⟩ from Fin.ext (by
                show (cell m e.2).2.val = k / m + 1
                rw [hr, hcase])]
            rw [hw0, vEdge_eq m hm hc1 him him1]
          simp only [hC]
          apply Finset.mem_union_right
          have hmemC : (cell m e.1).1 ∈ (Finset.univ : Finset (Fin m)).filter
              (fun w => w.val < k % m ∧ (w.val + k / m) % 2 = 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
          rw [key _ rfl]
          exact Finset.mem_image_of_mem _ hmemC
        · have him : k / m - 1 < m := by omega
          have him1 : k / m - 1 + 1 < m := by omega
          have key : ∀ w0 : Fin m, w0 = (cell m e.1).1 → e = vEdge m hm (k / m - 1) w0.val := by
            intro w0 hw0
            rw [eEq]
            show (idx m (cell m e.1).1 (cell m e.1).2, idx m (cell m e.2).1 (cell m e.2).2) = _
            rw [show (cell m e.1).2 = ⟨k / m - 1, him⟩ from Fin.ext (by
                show (cell m e.1).2.val = k / m - 1
                omega), hcol,
              show (cell m e.2).2 = ⟨k / m - 1 + 1, him1⟩ from Fin.ext (by
                show (cell m e.2).2.val = k / m - 1 + 1
                omega)]
            rw [hw0, vEdge_eq m hm hc1 him him1]
          simp only [hB]
          apply Finset.mem_union_left
          apply Finset.mem_union_right
          have hmemB : (cell m e.1).1 ∈ (Finset.univ : Finset (Fin m)).filter
              (fun w => k % m ≤ w.val ∧ (w.val + (k / m - 1)) % 2 = 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
          rw [key _ rfl]
          exact Finset.mem_image_of_mem _ hmemB
    · -- the other orientation contradicts the order of the indices
      exfalso
      rw [hmem] at h1 h2
      rcases heE with ⟨hr, hc⟩ | ⟨hc, hr, hp⟩
      · rw [hr, hc] at h1
        omega
      · rw [hr, congrArg Fin.val hc] at h1
        omega
  -- count
  unfold crossingCount
  calc ((gAltEdgeFinset m m).filter (fun e => crossesDecide ((rowMajor m hm).take k).toFinset e)).card
      ≤ (A ∪ B ∪ C).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card + C.card := by
        rw [Finset.union_assoc]
        refine le_trans (Finset.card_union_le _ _) ?_
        have hu := Finset.card_union_le B C
        omega
    _ ≤ 1 + (m - k % m + 1) / 2 + (k % m + 1) / 2 := by
        rw [hA]
        rw [Finset.card_image_of_injective _ (fun w₁ w₂ h => hEdge_inj m hm _ h)]
        rw [hB]
        rw [Finset.card_image_of_injective _ (fun w₁ w₂ h => vEdge_inj m hm _ h)]
        rw [hC]
        rw [Finset.card_image_of_injective _ (fun w₁ w₂ h => vEdge_inj m hm _ h)]
        exact Nat.add_le_add (Nat.add_le_add (card_filter_succ_eq_le_one m _)
          (card_filter_ge_le m _ _)) (card_filter_lt_le m _ _)
    _ ≤ m / 2 + 2 := by omega

/-- **`P9.59`, upper bound**: the cutwidth of the `m × m` grid is at most `m / 2 + 2`. -/
theorem cutWidth_gAlt_square_le (m : ℕ) : cutWidth (gAltEdgeFinset m m) ≤ m / 2 + 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : cutWidth (gAltEdgeFinset 0 0) = 0 := by
      refine le_antisymm ?_ (Nat.zero_le _)
      have h1 := cutWidth_le_orderMax (gAltEdgeFinset 0 0) ([] : List (Fin (0 * 0))) ⟨by simp, by simp⟩
      rwa [orderMax_nil, crossingCount_empty] at h1
    omega
  · have hlen : (rowMajor m hm).length = m * m := by rw [rowMajor, List.length_map, List.length_range]
    refine le_trans (cutWidth_le_orderMax _ (rowMajor m hm) (rowMajor_isOrder m hm)) ?_
    rw [orderMax]
    refine Finset.sup_le_iff.mpr ?_
    intro k hk
    simp only [Finset.mem_range] at hk
    exact crossingCount_rowMajor_take_le m hm (by omega)


/-! ### The lower bound: what is proved, and what is left -/

/-- The prefix of length `k ≤ l.length` of an order without repetition has `k` elements. -/
lemma card_take_toFinset {n : ℕ} (l : List (Fin n)) (hl : IsOrder l Finset.univ) {k : ℕ}
    (hk : k ≤ l.length) : ((l.take k).toFinset).card = k := by
  have h1 := List.card_toFinset (l.take k)
  rw [List.dedup_eq_self.mpr ((List.Nodup.sublist (List.take_sublist k l)) hl.1),
    List.length_take, Nat.min_eq_left hk] at h1
  exact h1

lemma length_isOrder {n : ℕ} (l : List (Fin n)) (hl : IsOrder l Finset.univ) :
    l.length = n := by
  have h1 : l.toFinset.card = n := by rw [hl.2, Finset.card_univ, Fintype.card_fin]
  have h2 := List.card_toFinset l
  rw [List.dedup_eq_self.mpr hl.1] at h2
  omega

/-- **The middle-cut principle.** If every set of half the cells crosses at least `c` edges, the
cutwidth is at least `c`: the prefix of length `m * m / 2` of an optimal order is such a set. -/
theorem cutWidth_ge_of_half_sets (m c : ℕ)
    (h : ∀ S : Finset (Fin (m * m)), S.card = (m * m) / 2 →
      c ≤ crossingCount (gAltEdgeFinset m m) S) :
    c ≤ cutWidth (gAltEdgeFinset m m) := by
  obtain ⟨l, hl, hopt⟩ := exists_order_orderMax_eq_cutWidth (gAltEdgeFinset m m)
  have hlen := length_isOrder l hl
  have hkle : (m * m) / 2 ≤ l.length := by omega
  have hcut := le_orderMax (crossingCount (gAltEdgeFinset m m)) l hkle
  have hhalf := h ((l.take ((m * m) / 2)).toFinset) (card_take_toFinset l hl hkle)
  rw [hopt] at hcut
  omega

/-- A cut that is neither empty nor everything crosses an edge: the grid is connected. -/
lemma one_le_crossingCount_of_nontrivial (m : ℕ) (hm : 2 ≤ m) (S : Finset (Fin (m * m)))
    (hne : S ≠ ∅) (hnu : S ≠ Finset.univ) : 1 ≤ crossingCount (gAltEdgeFinset m m) S := by
  obtain ⟨u, hu, v, hv, huv⟩ :=
    (GenericPromiseAlgorithm.crosses_gAltEdgeFinset_iff m m hm hm S).mpr ⟨hne, hnu⟩
  have hmem : (u, v) ∈ (gAltEdgeFinset m m).filter (fun e => crossesDecide S e) ∨
      (v, u) ∈ (gAltEdgeFinset m m).filter (fun e => crossesDecide S e) := by
    rcases huv with h | h
    · refine Or.inl (Finset.mem_filter.mpr ⟨h, ?_⟩)
      exact crosses_iff S _ |>.mpr (Or.inl ⟨hu, hv⟩)
    · refine Or.inr (Finset.mem_filter.mpr ⟨h, ?_⟩)
      exact crosses_iff S _ |>.mpr (Or.inr ⟨hu, hv⟩)
  unfold crossingCount
  have hpos : 0 < ((gAltEdgeFinset m m).filter (fun e => crossesDecide S e)).card := by
    rcases hmem with h | h
    · exact Finset.card_pos.mpr ⟨_, h⟩
    · exact Finset.card_pos.mpr ⟨_, h⟩
  omega

/-- **`P9.59`, lower bound on the small grids**: for `2 ≤ m ≤ 3` the cutwidth is at least `m / 2`.
The half of such a grid is a non-trivial cut, and the grid is connected. -/
theorem cutWidth_gAlt_square_ge_small (m : ℕ) (hm : 2 ≤ m) (hm3 : m ≤ 3) :
    m / 2 ≤ cutWidth (gAltEdgeFinset m m) := by
  have h' : ∀ S : Finset (Fin (m * m)), S.card = (m * m) / 2 →
      1 ≤ crossingCount (gAltEdgeFinset m m) S := by
    intro S hS
    apply one_le_crossingCount_of_nontrivial m hm S
    · intro h
      rw [h, Finset.card_empty] at hS
      have hpos : 2 ≤ m * m := le_trans (by omega) (Nat.le_mul_of_pos_right m (by omega))
      omega
    · intro h
      rw [h, Finset.card_univ, Fintype.card_fin] at hS
      have hlt : (m * m) / 2 < m * m := Nat.div_lt_self (Nat.mul_pos (by omega) (by omega)) (by omega)
      omega
  have hbase := cutWidth_ge_of_half_sets m 1 h'
  rcases Nat.lt_or_ge m 2 with h | h
  · omega
  · rcases Nat.lt_or_ge m 3 with h3 | h3
    · have hm2 : m = 2 := by omega
      subst hm2
      omega
    · have hm3' : m = 3 := by omega
      subst hm3'
      omega

/-- **`P9.59` on the small grids** (`m ≤ 3`): the window `m / 2 ≤ cw ≤ m / 2 + 2` holds. -/
theorem gAlt_square_cutWidth_window_small (m : ℕ) (hm : 2 ≤ m) (hm3 : m ≤ 3) :
    m / 2 ≤ cutWidth (gAltEdgeFinset m m) ∧ cutWidth (gAltEdgeFinset m m) ≤ m / 2 + 2 :=
  ⟨cutWidth_gAlt_square_ge_small m hm hm3, cutWidth_gAlt_square_le m⟩

/-- **`P9.59` in the form `Θ(√n)` with the constant of the upper end**: with `n = m * m` cells the
cutwidth is at most `√n / 2 + 2`. -/
theorem cutWidth_gAlt_square_le_sqrt (m : ℕ) :
    (cutWidth (gAltEdgeFinset m m) : ℝ) ≤ Real.sqrt (m * m) / 2 + 2 := by
  have h1 := cutWidth_gAlt_square_le m
  have h3 : (2 * (m / 2) : ℕ) ≤ m := by
    have h := Nat.div_add_mod m 2
    omega
  have h4 : (((2 * (m / 2) : ℕ) : ℝ)) ≤ (m : ℝ) := by exact_mod_cast h3
  have h5 : ((cutWidth (gAltEdgeFinset m m) : ℕ) : ℝ) ≤ ((m / 2 : ℕ) : ℝ) + 2 := by
    exact_mod_cast h1
  push_cast at h4
  have h6 : Real.sqrt ((m : ℝ) * m) = m := by
    rw [← sq, Real.sqrt_sq (Nat.cast_nonneg m)]
  rw [h6]
  linarith

end

end QuantumComplexityTheory.Shallow2DBoundary.SquareCutwidthWindow
