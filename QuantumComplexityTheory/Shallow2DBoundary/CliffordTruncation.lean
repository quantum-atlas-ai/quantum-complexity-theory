import QuantumComplexityTheory.Shallow2DBoundary.DeltaStarGrid
import QuantumComplexityTheory.Shallow2DBoundary.EffectiveComponents

/-!

# shallow-2d formalization: exact truncation of `δ_*` for the B-family effective graph (P11.6)

Source: the research draft §4.3 (stabilizer rank
formula and the finite-range truncation) and `DELTA-VALT-P17.md` §3.3–3.4 (propositions
B3 and B4), inventory row `P11.6`:

> for a finite-range CZ / graph-state Clifford family, `δ_*(l) = 0` exactly once
> `l > D_max`, where `D_max = max_c diam_∞(C_c)` is the largest Chebyshev diameter of a
> connected component of the effective graph `G_eff`.

This file proves the two halves of that statement that do **not** need a new entropy
inequality, and isolates the one ingredient that does.

## 1. Geometry (proposition B3 and the `V_even` diameter bound)

`EffectiveGraph.lean` shows that every connected component of the depth-3 brickwork
effective graph `G_eff = M2 ∪ M3` is a fibre of `slot v = (⌊(w+1)/2⌋, ⌊h/2⌋)` and that
`comp W H g j = cols W g ×ˢ rows H j` with `cols W g ⊆ {2g−1, 2g}` and
`rows H j ⊆ {2j, 2j+1}` (`comp_eq_product`, `mem_cols_iff`, `mem_rows_iff`). Hence:

* `comp_col_dist_le_one`: two cells of one component have brickwork columns at distance
  at most one, i.e. **a component occupies at most two adjacent columns** (B3);
* `comp_diam_le_one`: two cells of one component are at Chebyshev distance at most one,
  so `D_max ≤ 1` for the even (`V_even`) layout (B4);
* the pure vertical matching `M2` alone is handled separately: `vReach_cheb_le_one`
  says two cells joined by a chain of row-pair edges are in the same column and
  adjacent rows, again Chebyshev distance at most one. This is the `G_eff` of a circuit
  whose only non-trivial two-qubit layer is the row-pair matching `V_even`;
* the B-family layout of `DELTA-VALT-P17.md`, whose effective graph is `G_eff = M2 ∪ M1`
  (`V_even` together with the *other* horizontal matching `H1`), is treated in the
  `M1` block: `slotM1 v = (⌊w/2⌋, ⌊h/2⌋)`, `compM1 W H g j = colsM1 W g ×ˢ rows H j`,
  and again `compM1_diam_le_one` (Chebyshev diameter at most one) and
  `compM1_col_dist_le_one` (at most two adjacent columns). This is the layout for which
  R383's numerical `B`-family zeros are recorded.

## 2. Algebra (proposition B2 read on `δ_*`)

`deltaStar_eq_zero_of_forall_zero` (`DeltaStar.lean`) reduces `δ_* = 0` to the vanishing
of the classical CMI on every candidate triple. `classicalCMI_eq_zero_of_block_additive`
supplies that vanishing from **block additivity of the region entropy** — the algebraic
content of "`p` factorizes over the components" used in the four-term cancellation of
`DELTA-VALT-P17.md` §3.2:

if `H(S) = ∑_{b ∈ P} g_b(S ∩ b)` for some family of blocks `P` and arbitrary functions
`g_b`, and no block meets both `A` and `C`, then `I_p(A : C | B) = 0`. The two entropic
differences `H(A ∪ B) − H(B)` and `H(A ∪ B ∪ C) − H(B ∪ C)` only see the blocks meeting
`A`, and on those the sets `A ∪ B` and `A ∪ B ∪ C` agree because `C` misses them.

This is *purely* the four-term cancellation: no strong subadditivity, no Markov property
and no geometric separation of `B` from `A, C` is used, matching the remark after
proposition B2.

## 3. `δ_*` truncation

`deltaStar_eq_zero_of_block_additive` combines the two: if every block of the family has
`dist`-diameter at most `D` and `l > D`, then no candidate triple can put a cell of `A`
and a cell of `C` in a common block (that would force `l ≤ D`), so every candidate CMI
vanishes and `δ_* = 0`. Its grid instances are `deltaStarGrid_eq_zero_of_block_additive`
(component family of `G_eff = M2 ∪ M3`) and `deltaStarGrid_eq_zero_of_block_additive_M1`
(component family of the B-family graph `G_eff = M2 ∪ M1`): for both, `l ≥ 2` gives
`δ_*(l) = 0`.

## Scope and honest gaps

The truncation theorems are stated with one explicit hypothesis, `hH : ∀ S,
regionEntropy p S = ∑ b ∈ P, g b (S ∩ b)`. For a distribution that factorizes over the
components this is **entropy additivity under tensor products**, which this repository
does not prove: `EffectiveComponents.lean` gives the pointwise factorization of the Born
distribution (`effectiveComponents_factorization`, `prob_sum_blockProduct`) but its own
header records that the entropy-side corollary is not available, and `DeltaStar.lean`
only proves the fully product case (`regionEntropy_productProb`, one site per block).
So the unconditional statement `δ_*(l) = 0 for l > D_max` for a CZ circuit is **not**
claimed here; what is proved is the exact reduction plus the complete geometry, with the
remaining entropy-additivity step listed in the directory README ("未证清单").

Nothing here touches an inventory row beyond recording progress on `P11.6`; nothing here
claims `P9.78`, `P11.8`, Napp's problem or the shallow-2d problem as a whole, and the
general-Clifford obstruction of P13 §4.3 is not addressed.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-! ### 1. Geometry: columns and diameter of a component of `G_eff` -/

/-- **Membership in `comp` as a product of its columns and rows.** The component with
label `(g, j)` is `cols W g × rows H j`. -/
theorem mem_comp_product {W H g j : ℕ} {u : GridV W H} :
    u ∈ comp W H g j ↔ u.1 ∈ cols W g ∧ u.2 ∈ rows H j := by
  rw [comp_eq_product, Finset.mem_product]

/-- **Proposition B3 in coordinate form: a component occupies at most two adjacent
columns.** Two cells of the same component of `G_eff` have brickwork columns (`u.1`,
the horizontal coordinate `w`) at distance at most one, because both columns lie in
`{2g − 1, 2g}`. -/
theorem comp_col_dist_le_one {W H g j : ℕ} {u v : GridV W H}
    (hu : u ∈ comp W H g j) (hv : v ∈ comp W H g j) :
    Nat.dist u.1.val v.1.val ≤ 1 := by
  rw [mem_comp_product] at hu hv
  have hu' := (mem_cols_iff).mp hu.1
  have hv' := (mem_cols_iff).mp hv.1
  unfold Nat.dist
  omega

/-- **A component occupies at most two adjacent rows.** The row coordinate `u.2 = h`
lies in `{2j, 2j + 1}`. -/
theorem comp_row_dist_le_one {W H g j : ℕ} {u v : GridV W H}
    (hu : u ∈ comp W H g j) (hv : v ∈ comp W H g j) :
    Nat.dist u.2.val v.2.val ≤ 1 := by
  rw [mem_comp_product] at hu hv
  have hu' := (mem_rows_iff).mp hu.2
  have hv' := (mem_rows_iff).mp hv.2
  unfold Nat.dist
  omega

/-- **The Chebyshev diameter of a component of `G_eff` is at most one.** This is the
`D_max = 1` of the even (`V_even`) layout in `DELTA-VALT-P17.md` §3.4: a component is
contained in a `2 × 2` block (or a degenerate `1 × 2` / `2 × 1` / single-cell piece). -/
theorem comp_diam_le_one {W H g j : ℕ} {u v : GridV W H}
    (hu : u ∈ comp W H g j) (hv : v ∈ comp W H g j) : cheb u v ≤ 1 :=
  max_le (comp_col_dist_le_one hu hv) (comp_row_dist_le_one hu hv)

/-! #### The pure vertical matching `M2` (`V_even`) -/

/-- Reachability along row-pair (`M2`, i.e. `V_even`) edges only. This is the effective
graph of a circuit whose only non-trivial two-qubit layer is the row-pair matching. -/
def vReach {W H : ℕ} (u v : GridV W H) : Prop := Relation.ReflTransGen vAdj u v

/-- Vertices joined by row-pair edges lie in the same column. -/
theorem vReach_col {W H : ℕ} {u v : GridV W H} (h : vReach u v) : u.1 = v.1 := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans hbc.1

/-- Vertices joined by row-pair edges lie in the same row pair `{2j, 2j+1}`. -/
theorem vReach_rowpair {W H : ℕ} {u v : GridV W H} (h : vReach u v) :
    u.2.val / 2 = v.2.val / 2 := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans hbc.2.1

/-- **`V_even` components have Chebyshev diameter at most one.** Two cells connected by
row-pair edges share a column and a row pair, so their Chebyshev distance is `≤ 1`. -/
theorem vReach_cheb_le_one {W H : ℕ} {u v : GridV W H} (h : vReach u v) : cheb u v ≤ 1 := by
  have hcol : u.1 = v.1 := vReach_col h
  have hrow : u.2.val / 2 = v.2.val / 2 := vReach_rowpair h
  refine max_le ?_ ?_
  · rw [hcol, Nat.dist_self]
    exact Nat.zero_le 1
  · rcases eq_or_ne u.2.val v.2.val with heq | hne
    · rw [heq, Nat.dist_self]
      exact Nat.zero_le 1
    · rcases div_two_eq_imp hrow hne with hstep | hstep <;> (unfold Nat.dist; omega)

/-! #### The component family of `G_eff` on the row-major numbering

`deltaStar`/`deltaStarGrid` live on the row-major numbering `Fin (W * H)`
(`DeltaStarGrid.gridIdx`), while the components of `G_eff` are sets of grid cells
(`EffectiveGraph.comp`). The next definitions transport the component of a cell to the
register numbering and collect them into the block family used by `δ_*`. -/

/-- **The `G_eff` component through `v`, as a block of the row-major register.** -/
def compIdx {W H : ℕ} (v : GridV W H) : Finset (Fin (W * H)) :=
  (comp W H (slot v).1 (slot v).2).image (gridIdx W H)

/-- **The family of all `G_eff` components**, as blocks of the row-major register. Every
cell lies in the component through itself (`mem_comp_self`), so no quotient
construction is needed: the family is the image of the map `v ↦ compIdx v`. -/
def compFamily (W H : ℕ) : Finset (Finset (Fin (W * H))) :=
  (Finset.univ : Finset (GridV W H)).image (fun v => compIdx v)

/-- Membership in a transported component, read on grid cells. -/
theorem mem_compIdx {W H : ℕ} {v : GridV W H} {i : Fin (W * H)} :
    i ∈ compIdx v ↔ gridOf W H i ∈ comp W H (slot v).1 (slot v).2 := by
  unfold compIdx
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rwa [gridOf_gridIdx]
  · intro h
    exact ⟨gridOf W H i, h, gridIdx_gridOf W H i⟩

/-- **`D_max ≤ 1` for the `G_eff` component family**: two cells of one block are at
Chebyshev distance at most one. -/
theorem compFamily_gridDist_le_one {W H : ℕ} {b : Finset (Fin (W * H))}
    (hb : b ∈ compFamily W H) {i j : Fin (W * H)} (hi : i ∈ b) (hj : j ∈ b) :
    gridDist W H i j ≤ 1 := by
  rw [compFamily, Finset.mem_image] at hb
  obtain ⟨v, -, hv⟩ := hb
  rw [← hv] at hi hj
  rw [mem_compIdx] at hi hj
  exact comp_diam_le_one hi hj

/-- **Proposition B3 on the register**: two cells of one `G_eff` component have brickwork
columns at distance at most one, i.e. each component occupies at most two adjacent
columns. -/
theorem compFamily_col_dist_le_one {W H : ℕ} {b : Finset (Fin (W * H))}
    (hb : b ∈ compFamily W H) {i j : Fin (W * H)} (hi : i ∈ b) (hj : j ∈ b) :
    Nat.dist (gridOf W H i).1.val (gridOf W H j).1.val ≤ 1 := by
  rw [compFamily, Finset.mem_image] at hb
  obtain ⟨v, -, hv⟩ := hb
  rw [← hv] at hi hj
  rw [mem_compIdx] at hi hj
  exact comp_col_dist_le_one hi hj

/-- **Membership in `comp` through the label**: a cell lies in the component `(g, j)` exactly
when its `slot` is `(g, j)`. -/
theorem mem_comp_iff_slot {W H g j : ℕ} {u : GridV W H} :
    u ∈ comp W H g j ↔ slot u = (g, j) := by
  simp [comp]

/-- **Components with different labels are disjoint.** -/
theorem comp_disjoint {W H : ℕ} {v w : GridV W H} (h : slot v ≠ slot w) :
    Disjoint (comp W H (slot v).1 (slot v).2) (comp W H (slot w).1 (slot w).2) := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  rw [mem_comp_iff_slot] at hu hu'
  exact h (hu.symm.trans hu')

/-- Cells with the same `slot` give the same transported component. -/
theorem compIdx_eq_of_slot_eq {W H : ℕ} {v w : GridV W H} (h : slot v = slot w) :
    compIdx v = compIdx w := by
  unfold compIdx
  rw [h]

/-- **The transported `G_eff` components form a partition**: they are pairwise disjoint. -/
theorem compFamily_pairwiseDisjoint (W H : ℕ) :
    ∀ b ∈ compFamily W H, ∀ b' ∈ compFamily W H, b ≠ b' → Disjoint b b' := by
  intro b hb b' hb' hne
  rw [compFamily, Finset.mem_image] at hb hb'
  obtain ⟨v, -, rfl⟩ := hb
  obtain ⟨w, -, rfl⟩ := hb'
  have hslot : slot v ≠ slot w := fun h => hne (compIdx_eq_of_slot_eq h)
  have hsd : Disjoint (comp W H (slot v).1 (slot v).2) (comp W H (slot w).1 (slot w).2) :=
    comp_disjoint hslot
  unfold compIdx
  rw [Finset.disjoint_left]
  intro i hi hi'
  rw [Finset.mem_image] at hi hi'
  obtain ⟨u, hu, hui⟩ := hi
  obtain ⟨u', hu', hu'i⟩ := hi'
  have huu : u = u' := (gridIdx W H).injective (hui.trans hu'i.symm)
  subst huu
  exact Finset.disjoint_left.mp hsd hu hu'

/-- **The transported `G_eff` components cover the register.** -/
theorem compFamily_cover (W H : ℕ) (i : Fin (W * H)) :
    ∃ b ∈ compFamily W H, i ∈ b := by
  refine ⟨compIdx (gridOf W H i), ?_, ?_⟩
  · rw [compFamily, Finset.mem_image]
    exact ⟨gridOf W H i, Finset.mem_univ _, rfl⟩
  · rw [mem_compIdx]
    exact mem_comp_self _

/-! #### The B-family layout `V_even ∪ H1` (`M2 ∪ M1`)

`DELTA-VALT-P17.md` §3.3 states B3 for the B family, whose effective graph is the
row-pair matching `V` together with the *other* horizontal matching `H1` (`M1` here),
i.e. `G_eff = M2 ∪ M1`. This is the same "`2 × 2` block" geometry as `M2 ∪ M3` with the
parity of the horizontal pairing shifted; the invariant label becomes
`slotM1 v = (⌊w/2⌋, ⌊h/2⌋)` instead of `(⌊(w+1)/2⌋, ⌊h/2⌋)`.

`hAdjM1` already exists in `EffectiveGraph.lean` (recorded there as the layer that acts
trivially on `|0⟩`); this section only adds the reachability components it induces. -/

/-- The `M1`-layout component label: `(⌊w/2⌋, ⌊h/2⌋)`. Columns `2k, 2k+1` share it. -/
def slotM1 {W H : ℕ} (v : GridV W H) : ℕ × ℕ := (v.1.val / 2, v.2.val / 2)

/-- The B-family effective adjacency `G_eff = M2 ∪ M1`. -/
def effAdjM1 {W H : ℕ} (u v : GridV W H) : Prop := vAdj u v ∨ hAdjM1 u v

instance decidableEffAdjM1 {W H : ℕ} : DecidableRel (@effAdjM1 W H) := fun u v => by
  unfold effAdjM1
  infer_instance

/-- Reachability in the B-family effective graph `M2 ∪ M1`. -/
def ReachM1 {W H : ℕ} (u v : GridV W H) : Prop := Relation.ReflTransGen effAdjM1 u v

/-- `slotM1` is invariant along `G_eff = M2 ∪ M1` edges. -/
theorem effAdjM1_slot {W H : ℕ} {u v : GridV W H} (h : effAdjM1 u v) :
    slotM1 u = slotM1 v := by
  rcases h with hv | hh
  · refine Prod.ext ?_ ?_
    · show u.1.val / 2 = v.1.val / 2
      rw [hv.1]
    · show u.2.val / 2 = v.2.val / 2
      exact hv.2.1
  · refine Prod.ext ?_ ?_
    · show u.1.val / 2 = v.1.val / 2
      exact hh.2.1
    · show u.2.val / 2 = v.2.val / 2
      rw [hh.1]

/-- `slotM1` is invariant along `M2 ∪ M1` paths. -/
theorem reachM1_slot {W H : ℕ} {u v : GridV W H} (h : ReachM1 u v) :
    slotM1 u = slotM1 v := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (effAdjM1_slot hbc)

/-- Columns `w` with `⌊w/2⌋ = g`, i.e. `{2g, 2g+1} ∩ [0, W)`. -/
def colsM1 (W k : ℕ) : Finset (Fin W) :=
  Finset.univ.filter (fun w => w.val / 2 = k)

/-- Membership in `colsM1`, spelled out. -/
theorem mem_colsM1_iff {W k : ℕ} {w : Fin W} :
    w ∈ colsM1 W k ↔ w.val = 2 * k ∨ w.val = 2 * k + 1 := by
  simp only [colsM1, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmod : w.val % 2 < 2 := Nat.mod_lt _ (by norm_num : 0 < 2)
  have hdm := Nat.div_add_mod w.val 2
  constructor
  · intro h; omega
  · rintro (h | h) <;> omega

/-- The (B-family) component with label `(g, j)`. -/
def compM1 (W H g j : ℕ) : Finset (GridV W H) :=
  Finset.univ.filter (fun v => slotM1 v = (g, j))

/-- The `M1`-layout component is the product of its columns and rows. -/
theorem compM1_eq_product (W H g j : ℕ) : compM1 W H g j = colsM1 W g ×ˢ rows H j := by
  ext v
  simp [compM1, colsM1, rows, slotM1, Prod.ext_iff]

/-- Membership in an `M1`-layout component, as a product. -/
theorem mem_compM1_product {W H g j : ℕ} {u : GridV W H} :
    u ∈ compM1 W H g j ↔ u.1 ∈ colsM1 W g ∧ u.2 ∈ rows H j := by
  rw [compM1_eq_product, Finset.mem_product]

/-- **B3 for the B family: at most two adjacent columns.** -/
theorem compM1_col_dist_le_one {W H g j : ℕ} {u v : GridV W H}
    (hu : u ∈ compM1 W H g j) (hv : v ∈ compM1 W H g j) :
    Nat.dist u.1.val v.1.val ≤ 1 := by
  rw [mem_compM1_product] at hu hv
  have hu' := (mem_colsM1_iff).mp hu.1
  have hv' := (mem_colsM1_iff).mp hv.1
  unfold Nat.dist
  omega

/-- An `M1`-layout component also occupies at most two adjacent rows. -/
theorem compM1_row_dist_le_one {W H g j : ℕ} {u v : GridV W H}
    (hu : u ∈ compM1 W H g j) (hv : v ∈ compM1 W H g j) :
    Nat.dist u.2.val v.2.val ≤ 1 := by
  rw [mem_compM1_product] at hu hv
  have hu' := (mem_rows_iff).mp hu.2
  have hv' := (mem_rows_iff).mp hv.2
  unfold Nat.dist
  omega

/-- **`D_max = 1` for the B-family layout `V_even ∪ H1`.** -/
theorem compM1_diam_le_one {W H g j : ℕ} {u v : GridV W H}
    (hu : u ∈ compM1 W H g j) (hv : v ∈ compM1 W H g j) : cheb u v ≤ 1 :=
  max_le (compM1_col_dist_le_one hu hv) (compM1_row_dist_le_one hu hv)

/-- The `M1`-layout component through `v`, as a block of the row-major register. -/
def compM1Idx {W H : ℕ} (v : GridV W H) : Finset (Fin (W * H)) :=
  (compM1 W H (slotM1 v).1 (slotM1 v).2).image (gridIdx W H)

/-- The family of all `M1`-layout components, as blocks of the row-major register. -/
def compM1Family (W H : ℕ) : Finset (Finset (Fin (W * H))) :=
  (Finset.univ : Finset (GridV W H)).image (fun v => compM1Idx v)

/-- Membership in a transported `M1`-layout component. -/
theorem mem_compM1Idx {W H : ℕ} {v : GridV W H} {i : Fin (W * H)} :
    i ∈ compM1Idx v ↔ gridOf W H i ∈ compM1 W H (slotM1 v).1 (slotM1 v).2 := by
  unfold compM1Idx
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rwa [gridOf_gridIdx]
  · intro h
    exact ⟨gridOf W H i, h, gridIdx_gridOf W H i⟩

/-- **`D_max ≤ 1` for the B-family component family `V_even ∪ H1`.** -/
theorem compM1Family_gridDist_le_one {W H : ℕ} {b : Finset (Fin (W * H))}
    (hb : b ∈ compM1Family W H) {i j : Fin (W * H)} (hi : i ∈ b) (hj : j ∈ b) :
    gridDist W H i j ≤ 1 := by
  rw [compM1Family, Finset.mem_image] at hb
  obtain ⟨v, -, hv⟩ := hb
  rw [← hv] at hi hj
  rw [mem_compM1Idx] at hi hj
  exact compM1_diam_le_one hi hj

/-- **B3 on the register for the B family**: a component of `V_even ∪ H1` occupies at
most two adjacent columns. -/
theorem compM1Family_col_dist_le_one {W H : ℕ} {b : Finset (Fin (W * H))}
    (hb : b ∈ compM1Family W H) {i j : Fin (W * H)} (hi : i ∈ b) (hj : j ∈ b) :
    Nat.dist (gridOf W H i).1.val (gridOf W H j).1.val ≤ 1 := by
  rw [compM1Family, Finset.mem_image] at hb
  obtain ⟨v, -, hv⟩ := hb
  rw [← hv] at hi hj
  rw [mem_compM1Idx] at hi hj
  exact compM1_col_dist_le_one hi hj

/-! ### 2. Block-additive entropy: the four-term cancellation (proposition B2) -/

/-- **The classical CMI vanishes when the region entropy is additive over a block family
that separates `A` from `C`.**

Assume `H(S) = ∑_{b ∈ P} g_b(S ∩ b)` for arbitrary block functions `g_b`, and assume no
block meeting `A` meets `C` (`hsep`). Then `I_p(A : C | B) = 0`.

The proof is the four-term cancellation of `DELTA-VALT-P17.md` §3.2. Write
`Δ(S) = H(A ∪ S) − H(S)`; block additivity gives
`Δ(S) = ∑_b (g_b((A ∪ S) ∩ b) − g_b(S ∩ b))`, and `I = Δ(B) − Δ(B ∪ C)`. For a block
`b` that misses `A`, both summands are `g_b(S ∩ b) − g_b(S ∩ b) = 0`; for a block that
meets `A`, the hypothesis `C ∩ b = ∅` makes `A ∪ B` and `A ∪ B ∪ C` agree inside `b`,
and `B` and `B ∪ C` agree as well. Hence every summand of `Δ(B) − Δ(B ∪ C)` vanishes.

No disjointness of `A, B, C`, no covering, no strong subadditivity and no position of `B`
are used. -/
theorem classicalCMI_eq_zero_of_block_additive {n : ℕ} (p : Prob n)
    (P : Finset (Finset (Fin n))) (g : Finset (Fin n) → Finset (Fin n) → ℝ)
    (hH : ∀ S : Finset (Fin n), regionEntropy p S = ∑ b ∈ P, g b (S ∩ b))
    {A B C : Finset (Fin n)}
    (hsep : ∀ b ∈ P, (A ∩ b).Nonempty → C ∩ b = ∅) :
    classicalCMI p A B C = 0 := by
  classical
  have hDelta : ∀ S : Finset (Fin n),
      regionEntropy p (A ∪ S) - regionEntropy p S =
        ∑ b ∈ P, (g b ((A ∪ S) ∩ b) - g b (S ∩ b)) := by
    intro S
    rw [hH (A ∪ S), hH S, Finset.sum_sub_distrib]
  have hmain : classicalCMI p A B C =
      (regionEntropy p (A ∪ B) - regionEntropy p B) -
        (regionEntropy p (A ∪ B ∪ C) - regionEntropy p (B ∪ C)) := by
    unfold classicalCMI
    ring
  have htriple : A ∪ B ∪ C = A ∪ (B ∪ C) := Finset.union_assoc A B C
  rw [hmain, hDelta B, htriple, hDelta (B ∪ C), ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero (fun b hb => ?_)
  by_cases hA : (A ∩ b).Nonempty
  · have hC : C ∩ b = ∅ := hsep b hb hA
    have hBC : (B ∪ C) ∩ b = B ∩ b := by
      calc (B ∪ C) ∩ b = B ∩ b ∪ C ∩ b := Finset.union_inter_distrib_right B C b
        _ = B ∩ b ∪ ∅ := by rw [hC]
        _ = B ∩ b := Finset.union_empty _
    have hABC : (A ∪ (B ∪ C)) ∩ b = (A ∪ B) ∩ b := by
      calc (A ∪ (B ∪ C)) ∩ b = A ∩ b ∪ (B ∪ C) ∩ b :=
            Finset.union_inter_distrib_right A (B ∪ C) b
        _ = A ∩ b ∪ (B ∩ b ∪ C ∩ b) := by rw [Finset.union_inter_distrib_right]
        _ = A ∩ b ∪ (B ∩ b ∪ ∅) := by rw [hC]
        _ = A ∩ b ∪ B ∩ b := by rw [Finset.union_empty]
        _ = (A ∪ B) ∩ b := (Finset.union_inter_distrib_right A B b).symm
    rw [hBC, hABC]
    ring
  · have hAe : A ∩ b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have h1 : (A ∪ B) ∩ b = B ∩ b := by
      calc (A ∪ B) ∩ b = A ∩ b ∪ B ∩ b := Finset.union_inter_distrib_right A B b
        _ = ∅ ∪ B ∩ b := by rw [hAe]
        _ = B ∩ b := Finset.empty_union _
    have h2 : (A ∪ (B ∪ C)) ∩ b = (B ∪ C) ∩ b := by
      calc (A ∪ (B ∪ C)) ∩ b = A ∩ b ∪ (B ∪ C) ∩ b :=
            Finset.union_inter_distrib_right A (B ∪ C) b
        _ = ∅ ∪ (B ∪ C) ∩ b := by rw [hAe]
        _ = (B ∪ C) ∩ b := Finset.empty_union _
    rw [h1, h2]
    ring

/-! ### 3. `δ_*` truncation beyond the component diameter -/

/-- **`δ_*(l) = 0` once `l` exceeds every block diameter.** If the region entropy is
additive over the block family `P` and every block has `dist`-diameter at most `D < l`,
then no candidate triple can contain a pair of cells at distance `≥ l` inside one block,
so `A` and `C` are separated blockwise and every candidate CMI vanishes.

This is the abstract form of corollary B4 of `DELTA-VALT-P17.md` §3.4. The hypothesis
`hH` is the entropy additivity over the components that
`EffectiveComponents.lean` does not provide (see the module docstring). -/
theorem deltaStar_eq_zero_of_block_additive {n : ℕ} (p : Prob n)
    (dist : Fin n → Fin n → ℕ) (P : Finset (Finset (Fin n)))
    (g : Finset (Fin n) → Finset (Fin n) → ℝ)
    (hH : ∀ S : Finset (Fin n), regionEntropy p S = ∑ b ∈ P, g b (S ∩ b))
    {D l : ℕ} (hdiam : ∀ b ∈ P, ∀ u ∈ b, ∀ v ∈ b, dist u v ≤ D) (hl : D < l) :
    deltaStar p dist l = 0 := by
  refine deltaStar_eq_zero_of_forall_zero p dist l (fun A B C hc => ?_)
  refine classicalCMI_eq_zero_of_block_additive p P g hH (fun b hb hne => ?_)
  refine Finset.eq_empty_iff_forall_notMem.mpr (fun c hc' => ?_)
  obtain ⟨a, ha⟩ := hne
  rw [Finset.mem_inter] at ha hc'
  have hdist : l ≤ distInf dist A C := hc.2.2.2
  have hle : l ≤ D :=
    hdist.trans ((distInf_le dist ha.1 hc'.1).trans (hdiam b hb a ha.2 c hc'.2))
  omega

/-- **Corollary B4 for the `G_eff` component family.** With the block family given by the
connected components of the brickwork effective graph `G_eff = M2 ∪ M3` and the Chebyshev
distance, `δ_*(l) = 0` for every `l ≥ 2` — the `D_max = 1` case of the even (`V_even`)
layout. -/
theorem deltaStarGrid_eq_zero_of_block_additive {W H : ℕ} (p : Prob (W * H))
    (g : Finset (Fin (W * H)) → Finset (Fin (W * H)) → ℝ)
    (hH : ∀ S : Finset (Fin (W * H)),
      regionEntropy p S = ∑ b ∈ compFamily W H, g b (S ∩ b))
    {l : ℕ} (hl : 1 < l) :
    deltaStarGrid p l = 0 := by
  rw [deltaStarGrid_def]
  exact deltaStar_eq_zero_of_block_additive p (gridDist W H) (compFamily W H) g hH
    (fun b hb u hu v hv => compFamily_gridDist_le_one hb hu hv) hl

/-- **Corollary B4 for the B family `V_even ∪ H1`.** With the block family given by the
connected components of `G_eff = M2 ∪ M1` and the Chebyshev distance, `δ_*(l) = 0` for
every `l ≥ 2`. This is the `D_max = 1` row of the table in `DELTA-VALT-P17.md` §3.4 for
the `V_even` layout, and the exact version of the numerical `B`-family zero of R383. -/
theorem deltaStarGrid_eq_zero_of_block_additive_M1 {W H : ℕ} (p : Prob (W * H))
    (g : Finset (Fin (W * H)) → Finset (Fin (W * H)) → ℝ)
    (hH : ∀ S : Finset (Fin (W * H)),
      regionEntropy p S = ∑ b ∈ compM1Family W H, g b (S ∩ b))
    {l : ℕ} (hl : 1 < l) :
    deltaStarGrid p l = 0 := by
  rw [deltaStarGrid_def]
  exact deltaStar_eq_zero_of_block_additive p (gridDist W H) (compM1Family W H) g hH
    (fun b hb u hu v hv => compM1Family_gridDist_le_one hb hu hv) hl

end

end QuantumComplexityTheory.Shallow2DBoundary
