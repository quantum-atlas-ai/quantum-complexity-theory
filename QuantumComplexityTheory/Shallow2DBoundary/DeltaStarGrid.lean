import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Fin.Basic
import QuantumComplexityTheory.Shallow2DBoundary.DeltaStar
import QuantumComplexityTheory.Shallow2DBoundary.EffectiveGraph

/-!

# shallow-2d formalization: the `W × H` grid geometry and the grid form of `δ_*`

`DeltaStar.lean` defines `deltaStar p dist l` for an **arbitrary** distance
`dist : Fin n → Fin n → ℕ`. The source document
the research draft §1.1 uses one specific
geometry: the `W × H` grid with the Chebyshev metric. This file instantiates the
abstract functional on that geometry, without repeating any of the analysis of
`DeltaStar.lean`.

It supplies:

* `GridV W H = Fin W × Fin H`, the vertices of the grid (row, column), reused
  from `EffectiveGraph.lean`;
* `gridIdx W H : GridV W H ≃ Fin (W * H)`, the row-major numbering
  `(row, col) ↦ col + H * row` (Mathlib's `finProdFinEquiv`), and its inverse
  `gridOf W H i`, whose coordinates are `i / H` and `i % H`
  (`gridOf_fst`, `gridOf_snd`), together with the two round trips
  `gridOf_gridIdx`, `gridIdx_gridOf`;
* `cheb u v = max (Nat.dist u.1 v.1) (Nat.dist u.2 v.2)`, the Chebyshev distance on
  the grid, with `cheb_self`, `cheb_comm`, `cheb_nonneg`, `cheb_eq_zero_iff` and the
  diameter bound `cheb_le_diam : cheb u v ≤ max (W - 1) (H - 1)`;
* `gridDist W H i j = cheb (gridOf i) (gridOf j)`, the induced distance on the
  row-major numbering `Fin (W * H)`, with `gridDist_comm`, `gridDist_self`,
  `gridDist_le_diam` and the **attainment** statement `gridDist_diam_attained`: when
  `W, H ≥ 1` the bound `max (W - 1) (H - 1)` is the true diameter;
* `deltaStarGrid p l = deltaStar p (gridDist W H) l`, the grid version of `δ_*`;
* `not_isDeltaCandidate_grid_of_gt_diam`,
  `candidates_grid_eq_empty_of_gt_diam` and
  **`deltaStarGrid_eq_zero_of_gt_diam`**: for `l > max (W - 1) (H - 1)` there is no
  candidate triple, hence `δ_* = 0`;
* the generic monotonicity `deltaStar_mono` (a larger `l` shrinks the candidate set,
  so `δ_*` is antitone **provided** `0 ≤ δ_*(l)`) and its grid form
  `deltaStarGrid_mono`, plus the corollary
  `deltaStarGrid_mono_of_forall_nonneg` from a pointwise nonnegativity hypothesis on
  the classical CMI and the concrete `deltaStarGrid_product_mono`;
* the product-distribution instances `deltaStarGrid_product_eq_zero` and
  `deltaStarGrid_product_nonneg`.

Scope and honest gaps. `deltaStarGrid_mono` carries the hypothesis
`0 ≤ deltaStarGrid p l`. The proof only needs that inequality, and it is not available
in this file: for a genuine probability distribution it is the classical strong
subadditivity of the Shannon entropy, which `DeltaStar.lean` (phase 2ae) already lists
as unproved, while `p : Prob (W * H)` here is an arbitrary real-valued function, so
negative candidate values are not excluded. The unconditional monotonicity is
therefore **not** proved here, and the grid file does not claim it. Nothing here
touches an inventory row; nothing here claims `P9.78` or the shallow-2d problem as a
whole.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-! ### 1. The grid and its row-major numbering -/

/- Grid vertices reuse `GridV` from `EffectiveGraph`: `u.1 : Fin W` is the row
and `u.2 : Fin H` is the column. The type remains `Fin W × Fin H`. -/

/-- **The row-major numbering** of the `W × H` grid: Mathlib's
`finProdFinEquiv` sends `(row, col)` to `col + H * row`. -/
def gridIdx (W H : ℕ) : GridV W H ≃ Fin (W * H) := finProdFinEquiv

/-- **The cell with row-major number `i`**: the inverse of `gridIdx`, i.e. row
`i / H` and column `i % H`. -/
def gridOf (W H : ℕ) : Fin (W * H) → GridV W H := (gridIdx W H).symm

/-- The row-major number of a cell, spelled out. -/
@[simp]
theorem gridIdx_apply (W H : ℕ) (v : GridV W H) :
    (gridIdx W H v).val = v.2.val + H * v.1.val := rfl

/-- **Round trip**: numbering a cell and reading it back returns the cell. -/
@[simp]
theorem gridOf_gridIdx (W H : ℕ) (v : GridV W H) : gridOf W H (gridIdx W H v) = v :=
  (gridIdx W H).symm_apply_apply v

/-- **Round trip**: the cell of a number has that number. -/
@[simp]
theorem gridIdx_gridOf (W H : ℕ) (i : Fin (W * H)) : gridIdx W H (gridOf W H i) = i :=
  (gridIdx W H).apply_symm_apply i

/-- The row of the cell with number `i` is `i / H`. -/
theorem gridOf_fst (W H : ℕ) (i : Fin (W * H)) : (gridOf W H i).1 = i.divNat := rfl

/-- The column of the cell with number `i` is `i % H`. -/
theorem gridOf_snd (W H : ℕ) (i : Fin (W * H)) : (gridOf W H i).2 = i.modNat := rfl

/-- The row of the cell with number `i`, as a natural number: `i / H`. -/
theorem gridOf_fst_val (W H : ℕ) (i : Fin (W * H)) :
    (gridOf W H i).1.val = i.val / H := rfl

/-- The column of the cell with number `i`, as a natural number: `i % H`. -/
theorem gridOf_snd_val (W H : ℕ) (i : Fin (W * H)) :
    (gridOf W H i).2.val = i.val % H := rfl

/-! ### 2. The Chebyshev distance -/

/-- **The Chebyshev distance** (the `ℓ^∞` metric) on the grid: the larger of the
integer distances of the rows and of the columns. -/
def cheb {W H : ℕ} (u v : GridV W H) : ℕ :=
  max (Nat.dist u.1.val v.1.val) (Nat.dist u.2.val v.2.val)

/-- The Chebyshev distance of a cell from itself is zero. -/
@[simp]
theorem cheb_self {W H : ℕ} (u : GridV W H) : cheb u u = 0 := by
  simp [cheb]

/-- The Chebyshev distance is symmetric. -/
theorem cheb_comm {W H : ℕ} (u v : GridV W H) : cheb u v = cheb v u := by
  simp [cheb, Nat.dist_comm]

/-- The Chebyshev distance is nonnegative (trivially, in `ℕ`). -/
theorem cheb_nonneg {W H : ℕ} (u v : GridV W H) : 0 ≤ cheb u v :=
  Nat.zero_le _

/-- **The Chebyshev distance vanishes exactly on equal cells.** -/
theorem cheb_eq_zero_iff {W H : ℕ} {u v : GridV W H} : cheb u v = 0 ↔ u = v := by
  rw [cheb, Nat.max_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact Prod.ext (Fin.ext (Nat.eq_of_dist_eq_zero h1)) (Fin.ext (Nat.eq_of_dist_eq_zero h2))
  · rintro rfl
    exact ⟨by simp, by simp⟩

/-- **A single coordinate distance is bounded by the side length minus one.** -/
theorem fin_dist_le {W : ℕ} (a b : Fin W) : Nat.dist a.val b.val ≤ W - 1 := by
  have ha : a.val ≤ W - 1 := Nat.le_pred_of_lt a.2
  have hb : b.val ≤ W - 1 := Nat.le_pred_of_lt b.2
  rw [Nat.dist_eq_max_sub_min]
  exact (Nat.sub_le _ _).trans (max_le ha hb)

/-- **The diameter bound**: the Chebyshev distance of two grid cells is at most
`max (W - 1) (H - 1)`. When `W = 0` or `H = 0` the grid has no vertices, so the
statement is vacuous while the bound still makes sense in `ℕ`. -/
theorem cheb_le_diam {W H : ℕ} (u v : GridV W H) :
    cheb u v ≤ max (W - 1) (H - 1) := by
  refine max_le ?_ ?_
  · exact (fin_dist_le u.1 v.1).trans (le_max_left _ _)
  · exact (fin_dist_le u.2 v.2).trans (le_max_right _ _)

/-! ### 3. The distance on the row-major numbering -/

/-- **The grid distance in row-major coordinates**: the Chebyshev distance between
the cells numbered `i` and `j`. -/
def gridDist (W H : ℕ) : Fin (W * H) → Fin (W * H) → ℕ :=
  fun i j => cheb (gridOf W H i) (gridOf W H j)

/-- The defining equation of `gridDist`. -/
@[simp]
theorem gridDist_apply (W H : ℕ) (i j : Fin (W * H)) :
    gridDist W H i j = cheb (gridOf W H i) (gridOf W H j) := rfl

/-- `gridDist` is symmetric. -/
theorem gridDist_comm (W H : ℕ) (i j : Fin (W * H)) :
    gridDist W H i j = gridDist W H j i :=
  cheb_comm _ _

/-- `gridDist` vanishes on the diagonal. -/
theorem gridDist_self (W H : ℕ) (i : Fin (W * H)) : gridDist W H i i = 0 := by
  simp

/-- **The diameter bound for `gridDist`**. -/
theorem gridDist_le_diam (W H : ℕ) (i j : Fin (W * H)) :
    gridDist W H i j ≤ max (W - 1) (H - 1) :=
  cheb_le_diam _ _

/-- **The grid distance in terms of the row-major numbers alone**: comparing the row
quotients `i / H`, `j / H` and the column remainders `i % H`, `j % H`. This records
that the numbering really is row-major, so downstream statements can use
`gridDist` without unfolding the equivalence. -/
theorem gridDist_eq (W H : ℕ) (i j : Fin (W * H)) :
    gridDist W H i j =
      max (Nat.dist (i.val / H) (j.val / H)) (Nat.dist (i.val % H) (j.val % H)) :=
  rfl

/-- **The diameter is attained** (for a nonempty grid): the opposite corners
`(W - 1, 0)` and `(0, H - 1)` are at Chebyshev distance exactly
`max (W - 1) (H - 1)`. So the bound `gridDist_le_diam` is tight, and the hypothesis
`l > max (W - 1) (H - 1)` of `deltaStarGrid_eq_zero_of_gt_diam` cannot be weakened to
a smaller threshold. -/
theorem gridDist_diam_attained {W H : ℕ} (hW : 0 < W) (hH : 0 < H) :
    ∃ i j : Fin (W * H), gridDist W H i j = max (W - 1) (H - 1) := by
  refine ⟨gridIdx W H (⟨W - 1, by omega⟩, ⟨0, hH⟩),
    gridIdx W H (⟨0, by omega⟩, ⟨H - 1, by omega⟩), ?_⟩
  simp [gridDist, cheb, Nat.dist_zero_right, Nat.dist_zero_left]

/-! ### 4. The grid version of `δ_*` -/

/-- **The grid form of `δ_*`**: the abstract functional `deltaStar` instantiated at
the Chebyshev distance of the `W × H` grid, with vertices numbered row-major. -/
def deltaStarGrid {W H : ℕ} (p : Prob (W * H)) (l : ℕ) : ℝ :=
  deltaStar p (gridDist W H) l

/-- The defining equation of `deltaStarGrid`. -/
theorem deltaStarGrid_def {W H : ℕ} (p : Prob (W * H)) (l : ℕ) :
    deltaStarGrid p l = deltaStar p (gridDist W H) l := rfl

/-- **The `distInf` of two singletons is the distance of the pair.** -/
theorem distInf_singleton {n : ℕ} (dist : Fin n → Fin n → ℕ) (i j : Fin n) :
    distInf dist {i} {j} = dist i j := by
  have hne : (({i} : Finset (Fin n)).product ({j} : Finset (Fin n))).Nonempty :=
    ⟨(i, j), by simp⟩
  unfold distInf
  rw [dite_eq_left hne]
  refine le_antisymm ?_ ?_
  · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(i, j), by simp, rfl⟩)
  · rw [Finset.le_min'_iff]
    intro y hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    have hq' : q = (i, j) := by simpa using hq
    rw [hq']

/-! ### 5. No candidate beyond the diameter -/

/-- **No triple is a `δ_*` candidate when `l` exceeds the diameter.** Every candidate
has `l ≤ distInf` for the grid distance, and every grid distance is at most
`max (W - 1) (H - 1)` (`gridDist_le_diam`). Empty sides are handled separately because
`distInf` is declared `0` there. -/
theorem not_isDeltaCandidate_grid_of_gt_diam {W H : ℕ} {l : ℕ}
    (hl : max (W - 1) (H - 1) < l) (A B C : Finset (Fin (W * H))) :
    ¬ IsDeltaCandidate (gridDist W H) l A B C := by
  rintro ⟨-, -, -, hdist⟩
  have h0 : l ≤ max (W - 1) (H - 1) := by
    rcases A.eq_empty_or_nonempty with hA | hA
    · rw [hA, distInf_empty_left] at hdist
      omega
    · rcases C.eq_empty_or_nonempty with hC | hC
      · rw [hC, distInf_empty_right] at hdist
        omega
      · obtain ⟨a, ha⟩ := hA
        obtain ⟨c, hc⟩ := hC
        exact hdist.trans ((distInf_le _ ha hc).trans (gridDist_le_diam W H a c))
  omega

/-- **The candidate set is empty beyond the diameter.** -/
theorem candidates_grid_eq_empty_of_gt_diam {W H : ℕ} {l : ℕ}
    (hl : max (W - 1) (H - 1) < l) :
    candidates (W * H) (gridDist W H) l = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr ?_
  intro q hq
  exact not_isDeltaCandidate_grid_of_gt_diam hl q.1 q.2.1 q.2.2
    ((mem_candidates (gridDist W H) l q).mp hq)

/-- **`δ_*` of the grid vanishes beyond the diameter**: if
`l > max (W - 1) (H - 1)` then there is no candidate triple, so the maximum over the
empty candidate set is `0`. -/
theorem deltaStarGrid_eq_zero_of_gt_diam {W H : ℕ} (p : Prob (W * H)) {l : ℕ}
    (hl : max (W - 1) (H - 1) < l) : deltaStarGrid p l = 0 :=
  deltaStar_eq_zero_of_empty_candidates p (gridDist W H) l
    (candidates_grid_eq_empty_of_gt_diam hl)

/-- **There are still candidates at `l = max (W - 1) (H - 1)`**: on a nonempty grid the
candidate set at exactly the diameter is nonempty. So the "empty candidate set" argument
used by `deltaStarGrid_eq_zero_of_gt_diam` is unavailable at `l = max (W - 1) (H - 1)`,
i.e. the strict inequality `>` there cannot be replaced by `≥` in that argument. (This
does not claim that `δ_*` itself is nonzero at the diameter; that would need a specific
distribution with positive CMI there, which is not constructed here.)

At `l = 0` the empty triple `(∅, ∅, ∅)` is a candidate. For `l = max (W - 1) (H - 1) > 0`
the opposite corners `(W - 1, 0)` and `(0, H - 1)` are distinct cells at distance
exactly `max (W - 1) (H - 1)` (`gridDist_diam_attained`), so the singleton triple
`({i}, ∅, {j})` is a candidate. -/
theorem candidates_grid_nonempty_of_diam {W H : ℕ} (hW : 0 < W) (hH : 0 < H) :
    (candidates (W * H) (gridDist W H) (max (W - 1) (H - 1))).Nonempty := by
  rcases Nat.eq_zero_or_pos (max (W - 1) (H - 1)) with h0 | hpos
  · refine ⟨(∅, ∅, ∅), (mem_candidates _ _ _).mpr ⟨by simp, by simp, by simp, ?_⟩⟩
    rw [h0]
    simp [distInf]
  · set u : GridV W H := (⟨W - 1, by omega⟩, ⟨0, hH⟩) with hu
    set v : GridV W H := (⟨0, by omega⟩, ⟨H - 1, by omega⟩) with hv
    have huv : u ≠ v := by
      intro h
      have h1 : W - 1 = 0 := by
        simpa [hu, hv] using congrArg (fun p : GridV W H => p.1.val) h
      have h2 : (0 : ℕ) = H - 1 := by
        simpa [hu, hv] using congrArg (fun p : GridV W H => p.2.val) h
      omega
    have hd : gridDist W H (gridIdx W H u) (gridIdx W H v) = max (W - 1) (H - 1) := by
      simp [gridDist, cheb, hu, hv, Nat.dist_zero_right, Nat.dist_zero_left]
    refine ⟨({gridIdx W H u}, ∅, {gridIdx W H v}), (mem_candidates _ _ _).mpr ?_⟩
    refine ⟨by simp, ?_, by simp, ?_⟩
    · rw [Finset.disjoint_singleton]
      exact fun h => huv ((gridIdx W H).injective h)
    · rw [distInf_singleton, hd]

/-! ### 6. Monotonicity in `l`

Passing from `l` to a larger `l'` can only **shrink** the candidate set, since
`IsDeltaCandidate dist l' A B C → IsDeltaCandidate dist l A B C` for `l ≤ l'`. A maximum
over a smaller set is at most the maximum over the larger set, **provided `δ_*(l)` is
nonnegative**: if the smaller candidate set is empty then `δ_*(l') = 0`, and the
inequality `0 ≤ δ_*(l)` is exactly the missing hypothesis. -/

/-- **Larger `l` gives fewer candidates.** -/
theorem isDeltaCandidate_mono {n : ℕ} (dist : Fin n → Fin n → ℕ) {l l' : ℕ} (hl : l ≤ l')
    {A B C : Finset (Fin n)} (h : IsDeltaCandidate dist l' A B C) :
    IsDeltaCandidate dist l A B C :=
  ⟨h.1, h.2.1, h.2.2.1, hl.trans h.2.2.2⟩

/-- **The candidate set shrinks as `l` grows**, in `Finset` form. -/
theorem candidates_antitone {n : ℕ} (dist : Fin n → Fin n → ℕ) {l l' : ℕ} (hl : l ≤ l') :
    candidates n dist l' ⊆ candidates n dist l := by
  intro q hq
  exact (mem_candidates dist l q).mpr
    (isDeltaCandidate_mono dist hl ((mem_candidates dist l' q).mp hq))

/-- **`δ_*` is antitone in `l` as soon as `δ_*(l) ≥ 0`.** The value at the larger
`l'` is a maximum over a subset of the candidates at `l`, so it is bounded by the value
at `l` whenever that value is nonnegative. -/
theorem deltaStar_mono {n : ℕ} (p : Prob n) (dist : Fin n → Fin n → ℕ) {l l' : ℕ}
    (h : 0 ≤ deltaStar p dist l) (hl : l ≤ l') :
    deltaStar p dist l' ≤ deltaStar p dist l := by
  refine deltaStar_le_of_forall_le p dist l' h ?_
  intro A B C hc
  exact le_deltaStar_of_mem p dist l (A, B, C)
    ((mem_candidates dist l (A, B, C)).mpr (isDeltaCandidate_mono dist hl hc))

/-- **The grid version of `deltaStar_mono`**: for `l ≤ l'`, the value at `l'` is at
most the value at `l`, provided `δ_*(l) ≥ 0`.

The hypothesis is not discharged here. The proof of monotonicity only needs the
nonnegativity of the value at the **smaller** `l`: if the candidate set at `l'` is
empty then `δ_*(l') = 0`, so `0 ≤ δ_*(l)` is exactly what is missing. For a genuine
probability distribution that nonnegativity is the classical strong subadditivity of
the Shannon entropy, which `DeltaStar.lean` (phase 2ae) already lists as unproved; and
`p : Prob (W * H)` is an arbitrary real-valued function, so even the `l ≥ 1` case is
not available from `deltaStar_nonneg_zero`. The unconditional statement is therefore
**not** claimed. -/
theorem deltaStarGrid_mono {W H : ℕ} (p : Prob (W * H)) {l l' : ℕ}
    (h : 0 ≤ deltaStarGrid p l) (hl : l ≤ l') :
    deltaStarGrid p l' ≤ deltaStarGrid p l :=
  deltaStar_mono p (gridDist W H) h hl

/-- **The grid form of monotonicity from pointwise nonnegativity of the CMI.** This is
the hypothesis a proof of classical strong subadditivity would discharge; it implies
`0 ≤ δ_*(l)` through `deltaStar_nonneg_of_forall_nonneg`. -/
theorem deltaStarGrid_mono_of_forall_nonneg {W H : ℕ} (p : Prob (W * H))
    (h : ∀ A B C : Finset (Fin (W * H)), 0 ≤ classicalCMI p A B C) {l l' : ℕ}
    (hl : l ≤ l') : deltaStarGrid p l' ≤ deltaStarGrid p l :=
  deltaStar_mono p (gridDist W H)
    (deltaStar_nonneg_of_forall_nonneg p (gridDist W H) l (fun A B C _ => h A B C)) hl

/-- **`δ_*` of the grid is nonnegative** once every candidate CMI is nonnegative. -/
theorem deltaStarGrid_nonneg_of_forall_nonneg {W H : ℕ} (p : Prob (W * H)) (l : ℕ)
    (h : ∀ A B C : Finset (Fin (W * H)), IsDeltaCandidate (gridDist W H) l A B C →
      0 ≤ classicalCMI p A B C) :
    0 ≤ deltaStarGrid p l :=
  deltaStar_nonneg_of_forall_nonneg p (gridDist W H) l h

/-! ### 7. Product distributions on the grid

For a normalized product distribution the candidate CMI vanishes identically
(`deltaStar_product_eq_zero`), so both the value and the monotonicity statement are
unconditional in that case. -/

/-- **`δ_*` of the grid vanishes for a normalized product distribution.** -/
theorem deltaStarGrid_product_eq_zero {W H : ℕ} (q : Fin (W * H) → Bool → ℝ)
    (hq : ∀ i, ∑ b, q i b = 1) (l : ℕ) :
    deltaStarGrid (productProb q) l = 0 :=
  deltaStar_product_eq_zero q hq (gridDist W H) l

/-- **`δ_*` of the grid is nonnegative for a normalized product distribution.** -/
theorem deltaStarGrid_product_nonneg {W H : ℕ} (q : Fin (W * H) → Bool → ℝ)
    (hq : ∀ i, ∑ b, q i b = 1) (l : ℕ) :
    0 ≤ deltaStarGrid (productProb q) l :=
  deltaStar_product_nonneg q hq (gridDist W H) l

/-- **Monotonicity is unconditional for product distributions on the grid**: both
values are zero, so a larger `l` never increases `δ_*` there. This shows that the
hypothesis of `deltaStarGrid_mono` is satisfiable and that the grid file does prove a
genuine (if restricted) instance of the monotonicity statement. -/
theorem deltaStarGrid_product_mono {W H : ℕ} (q : Fin (W * H) → Bool → ℝ)
    (hq : ∀ i, ∑ b, q i b = 1) {l l' : ℕ} (_hl : l ≤ l') :
    deltaStarGrid (productProb q) l' ≤ deltaStarGrid (productProb q) l := by
  rw [deltaStarGrid_product_eq_zero q hq l', deltaStarGrid_product_eq_zero q hq l]

end

end QuantumComplexityTheory.Shallow2DBoundary
