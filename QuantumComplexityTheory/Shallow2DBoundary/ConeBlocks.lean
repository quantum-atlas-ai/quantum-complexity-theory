import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Relation
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.ConeStrip

/-!

# shallow-2d formalization: the constant-size block decomposition of the cone strip (P5 lemma 4)

Source: the research draft §3.2,
lemma 4 (inventory row `L9.4`). Inside the pre-crossing light cone of a straight
column cut `c` (`L = {w ≤ c}`, `R = {w > c}`) of the depth-3 brickwork
`H₀, V, H₁`, the circuit graph before the crossing layer falls apart into
pairwise disjoint constant-size blocks:

* odd `c`: the left block of row pair `j` is
  `B_j = {(c-1,2j), (c,2j), (c-1,2j+1), (c,2j+1)}`, i.e. the two rows
  `2j, 2j+1` times the two columns `c-1, c` (four qubits); if `H` is odd the
  last row pair contributes only the two qubits of row `H - 1`. The right blocks
  are the same with the columns `c+1, c+2`.
* even `c`: the strip is the single column `c` and the initial single-qubit
  layer is a product, so every block is a single qubit on its own row.

Objects (all on the grid `GridV W H = Fin W × Fin H` of `EffectiveGraph.lean`):

* `colPair W k` is the column pair `{2k, 2k+1}` truncated to `0, …, W-1`;
* `blk W H k j = colPair W k ×ˢ rows H j` is the `2 × 2` block on the column
  pair `k` and the row pair `j` (`rows H j` is the truncated row pair of
  `EffectiveGraph.lean`);
* `leftBlock W H c j = blk W H ((c-1)/2) j` and
  `rightBlock W H c j = blk W H ((c+1)/2) j` are the two families of blocks of
  an odd cut;
* `rowPairCount H = ⌈H/2⌉` is the number of row pairs;
* `blkLabel v = (v.1.val / 2, v.2.val / 2)` is the block label of a vertex;
* `pointBlock v = {v}` is the singleton block of an even cut.

Main results:

* `preCrossAdj_blkLabel`: an `H₀` edge preserves the row and the column half, and
  a `V` edge preserves the column and the row half; consequently every
  pre-crossing edge joins two vertices with the same block label
  (`reflTransGen_blkLabel` for whole paths).
* `blk_no_cross_edge`: if `u` lies in the block `(k,j)`, `v` in the block
  `(k',j')` and `u`, `v` are `H₀`/`V`-adjacent, then `(k,j) = (k',j')` — there
  are no edges between different blocks (`leftBlock_no_cross_edge`,
  `leftBlock_rightBlock_not_adj`).
* `leftBlocks_union` / `rightBlocks_union`: the blocks of one side cover exactly
  the two columns of that side, hence (`leftBlocks_eq_coneLeft`,
  `rightBlocks_eq_coneRight`, `coneStrip_odd_blocks`) the union of all blocks is
  the cone strip `coneStrip` of `ConeStrip.lean`.
* `leftBlocks_pairwise_disjoint`, `leftBlock_disjoint_rightBlock`: blocks with
  different row pairs (or on different sides) are disjoint.
* `leftBlock_card_of_full_row` / `leftBlock_card_last` / `rightBlock_card_of_full_row`
  / `rightBlock_card_last`: every block has `4` vertices, or `2` for the last row
  pair when `H` is odd; `blk_card_le_four` records the general bound.
* `leftBlocks_card` / `rightBlocks_card`: there are exactly `⌈H/2⌉` blocks per
  side.
* `reach_of_mem_blk`: two vertices of one block are connected by `H₀ ∪ V` steps,
  so the blocks are exactly the connected components of the pre-crossing graph
  inside the strip, not just a partition of it.
* `coneLeft_block_decomposition` / `coneStrip_block_decomposition`: the packaged
  form of the lemma.

Scope. This file is purely combinatorial and graph-level. It does **not**
formalize the tensor factorization of the state on the strip (P5 theorem 1,
`T9.1`), the per-block rank-one criterion (P5 corollary 1.1, `C9.2`), the
`O(n)` decision procedure (`T9.3`), or the row-cut mirror version. It does not
claim the shallow-2d question complete. See `README.md`, phase 2az.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

/-! ### Column pairs and row pairs -/

/-- The column pair `{2k, 2k + 1}` truncated to the columns `0, …, W - 1`. -/
def colPair (W k : ℕ) : Finset (Fin W) :=
  Finset.univ.filter (fun w => w.val / 2 = k)

@[simp] lemma mem_colPair {W k : ℕ} {w : Fin W} :
    w ∈ colPair W k ↔ w.val / 2 = k := by
  simp [colPair]

/-- Halving a natural number selects the pair `{2k, 2k+1}`. -/
lemma div_two_eq_iff {n k : ℕ} : n / 2 = k ↔ n = 2 * k ∨ n = 2 * k + 1 := by
  have hdm := Nat.div_add_mod n 2
  have hmod : n % 2 < 2 := Nat.mod_lt _ (by norm_num : 0 < 2)
  constructor
  · intro h; omega
  · rintro (h | h) <;> omega

/-- Membership in the column pair, written with the two explicit columns. -/
lemma mem_colPair_iff {W k : ℕ} {w : Fin W} :
    w ∈ colPair W k ↔ w.val = 2 * k ∨ w.val = 2 * k + 1 := by
  rw [mem_colPair, div_two_eq_iff]

lemma colPair_card_le_two (W k : ℕ) : (colPair W k).card ≤ 2 := by
  have himg : (colPair W k).image (fun w : Fin W => w.val) ⊆
      ({2 * k, 2 * k + 1} : Finset ℕ) := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨w, hw, rfl⟩ := hn
    rw [mem_colPair_iff] at hw
    rcases hw with h | h <;> simp [h]
  have hcard := Finset.card_le_card himg
  have hinj : Set.InjOn (fun w : Fin W => w.val) (↑(colPair W k) : Set (Fin W)) := by
    intro a _ b _ hab
    exact Fin.ext (by simpa using hab)
  rw [Finset.card_image_of_injOn hinj] at hcard
  have h2 : ({2 * k, 2 * k + 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  omega

/-- The column pair has two columns exactly when the odd column `2k + 1` exists. -/
lemma colPair_card_eq_two_iff {W k : ℕ} :
    (colPair W k).card = 2 ↔ 2 * k + 1 < W := by
  constructor
  · intro hcard
    obtain ⟨a, b, ha, hb, hab⟩ :=
      Finset.one_lt_card_iff.mp (show 1 < (colPair W k).card by omega)
    rw [mem_colPair_iff] at ha hb
    have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have ha' := a.isLt
    have hb' := b.isLt
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega
  · intro hlt
    have h1 : 1 < (colPair W k).card := by
      rw [Finset.one_lt_card_iff]
      refine ⟨⟨2 * k, by omega⟩, ⟨2 * k + 1, hlt⟩, ?_, ?_, ?_⟩
      · rw [mem_colPair_iff]; left; rfl
      · rw [mem_colPair_iff]; right; rfl
      · intro heq
        have hh : (2 * k : ℕ) = 2 * k + 1 := congrArg Fin.val heq
        omega
    have := colPair_card_le_two W k
    omega

/-- Distinct column pairs are disjoint. -/
lemma colPair_disjoint {W k k' : ℕ} (h : k ≠ k') : Disjoint (colPair W k) (colPair W k') := by
  rw [Finset.disjoint_left]
  intro w hw hw'
  rw [mem_colPair] at hw hw'
  exact h (hw.symm.trans hw')

/-- Distinct row pairs are disjoint. -/
lemma rows_disjoint {H j j' : ℕ} (h : j ≠ j') : Disjoint (rows H j) (rows H j') := by
  rw [Finset.disjoint_left]
  intro a ha ha'
  rw [mem_rows_iff] at ha ha'
  omega

lemma rows_card_eq_zero_iff {H j : ℕ} : (rows H j).card = 0 ↔ H ≤ 2 * j := by
  constructor
  · intro hcard
    by_contra hlt
    have hlt' : 2 * j < H := by omega
    have hmem : (⟨2 * j, hlt'⟩ : Fin H) ∈ rows H j := by
      rw [mem_rows_iff]; left; rfl
    have hpos : 0 < (rows H j).card := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  · intro hle
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rw [mem_rows_iff] at ha
    have := a.isLt
    omega

/-- The row pair has two rows exactly when the odd row `2j + 1` exists. -/
lemma rows_pair_card_eq_two_iff {H j : ℕ} : (rows H j).card = 2 ↔ 2 * j + 1 < H := by
  constructor
  · intro hcard
    obtain ⟨a, b, ha, hb, hab⟩ :=
      Finset.one_lt_card_iff.mp (show 1 < (rows H j).card by omega)
    rw [mem_rows_iff] at ha hb
    have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have ha' := a.isLt
    have hb' := b.isLt
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega
  · intro hlt
    have h1 : 1 < (rows H j).card := by
      rw [Finset.one_lt_card_iff]
      refine ⟨⟨2 * j, by omega⟩, ⟨2 * j + 1, hlt⟩, ?_, ?_, ?_⟩
      · rw [mem_rows_iff]; left; rfl
      · rw [mem_rows_iff]; right; rfl
      · intro heq
        have hh : (2 * j : ℕ) = 2 * j + 1 := congrArg Fin.val heq
        omega
    have := rows_card_le_two H j
    omega

/-- The row pair has one row exactly when `2j` is the last row of the grid. -/
lemma rows_card_eq_one_iff {H j : ℕ} :
    (rows H j).card = 1 ↔ 2 * j < H ∧ H ≤ 2 * j + 1 := by
  have h2 := rows_card_le_two H j
  have h0 := rows_card_eq_zero_iff (H := H) (j := j)
  have ht := rows_pair_card_eq_two_iff (H := H) (j := j)
  omega

/-- Every row pair index below `⌈H/2⌉` really carries a row. -/
lemma rows_card_pos_of_mem_range {H j : ℕ} (hj : j < (H + 1) / 2) :
    0 < (rows H j).card := by
  have hlt : 2 * j < H := by omega
  refine Finset.card_pos.mpr ⟨⟨2 * j, hlt⟩, ?_⟩
  rw [mem_rows_iff]; left; rfl

/-! ### Blocks -/

/-- Number of row pairs `{2j, 2j + 1}` in `H` rows, i.e. `⌈H/2⌉`. -/
def rowPairCount (H : ℕ) : ℕ := (H + 1) / 2

/-- The constant-size block on the column pair `k` and the row pair `j`: the
`2 × 2` square `{2k, 2k+1} × {2j, 2j+1}` truncated to the grid. -/
def blk (W H k j : ℕ) : Finset (GridV W H) := colPair W k ×ˢ rows H j

@[simp] lemma mem_blk {W H k j : ℕ} {v : GridV W H} :
    v ∈ blk W H k j ↔ v.1.val / 2 = k ∧ v.2.val / 2 = j := by
  simp [blk, colPair, rows]

/-- The block label of a vertex: the column half and the row half. -/
def blkLabel {W H : ℕ} (v : GridV W H) : ℕ × ℕ := (v.1.val / 2, v.2.val / 2)

lemma mem_blk_iff_label {W H k j : ℕ} {v : GridV W H} :
    v ∈ blk W H k j ↔ blkLabel v = (k, j) := by
  rw [mem_blk]
  simp [blkLabel, Prod.ext_iff]

/-- The block of row pair `j` on the two columns `c - 1, c` left of an odd cut. -/
def leftBlock (W H c j : ℕ) : Finset (GridV W H) := blk W H ((c - 1) / 2) j

/-- The block of row pair `j` on the two columns `c + 1, c + 2` right of an odd cut. -/
def rightBlock (W H c j : ℕ) : Finset (GridV W H) := blk W H ((c + 1) / 2) j

lemma blk_card (W H k j : ℕ) :
    (blk W H k j).card = (colPair W k).card * (rows H j).card :=
  Finset.card_product _ _

/-- **Every block has at most four vertices.** -/
theorem blk_card_le_four (W H k j : ℕ) : (blk W H k j).card ≤ 4 := by
  rw [blk_card]
  exact card_product_le_four _ _ (colPair_card_le_two W k) (rows_card_le_two H j)

/-! ### Block sizes for an odd cut -/

/-- The left block on a full column pair has `2` vertices per row. -/
theorem leftBlock_card {W H c j : ℕ} (hc : c % 2 = 1) (hW : c < W) :
    (leftBlock W H c j).card = 2 * (rows H j).card := by
  rw [leftBlock, blk_card]
  have hk : (colPair W ((c - 1) / 2)).card = 2 := by
    rw [colPair_card_eq_two_iff]; omega
  rw [hk]

/-- **A left block on a full row pair is a four-qubit block.** -/
theorem leftBlock_card_of_full_row {W H c j : ℕ} (hc : c % 2 = 1) (hW : c < W)
    (hj : 2 * j + 1 < H) : (leftBlock W H c j).card = 4 := by
  rw [leftBlock_card hc hW, rows_pair_card_eq_two_iff.mpr hj]

/-- **The last left block of an odd-height grid is a two-qubit block.** -/
theorem leftBlock_card_last {W H c j : ℕ} (hc : c % 2 = 1) (hW : c < W)
    (hj : 2 * j < H) (hj' : H ≤ 2 * j + 1) : (leftBlock W H c j).card = 2 := by
  rw [leftBlock_card hc hW, rows_card_eq_one_iff.mpr ⟨hj, hj'⟩]

/-- The right block on a full column pair has `2` vertices per row. -/
theorem rightBlock_card {W H c j : ℕ} (hc : c % 2 = 1) (hW : c + 2 < W) :
    (rightBlock W H c j).card = 2 * (rows H j).card := by
  rw [rightBlock, blk_card]
  have hk : (colPair W ((c + 1) / 2)).card = 2 := by
    rw [colPair_card_eq_two_iff]; omega
  rw [hk]

/-- **A right block on a full row pair is a four-qubit block.** -/
theorem rightBlock_card_of_full_row {W H c j : ℕ} (hc : c % 2 = 1) (hW : c + 2 < W)
    (hj : 2 * j + 1 < H) : (rightBlock W H c j).card = 4 := by
  rw [rightBlock_card hc hW, rows_pair_card_eq_two_iff.mpr hj]

/-- **The last right block of an odd-height grid is a two-qubit block.** -/
theorem rightBlock_card_last {W H c j : ℕ} (hc : c % 2 = 1) (hW : c + 2 < W)
    (hj : 2 * j < H) (hj' : H ≤ 2 * j + 1) : (rightBlock W H c j).card = 2 := by
  rw [rightBlock_card hc hW, rows_card_eq_one_iff.mpr ⟨hj, hj'⟩]

/-- **Every block of an odd cut has size `4`, or `2` for the last row pair.** -/
theorem leftBlock_card_eq_four_or_two {W H c j : ℕ} (hc : c % 2 = 1) (hW : c < W)
    (hj : j < rowPairCount H) :
    (leftBlock W H c j).card = 4 ∨ (leftBlock W H c j).card = 2 := by
  have hle : (rows H j).card ≤ 2 := rows_card_le_two H j
  have hpos : 0 < (rows H j).card := rows_card_pos_of_mem_range hj
  rw [leftBlock_card hc hW]
  omega

/-- **Every right block of an odd cut has size `4`, or `2` for the last row pair.** -/
theorem rightBlock_card_eq_four_or_two {W H c j : ℕ} (hc : c % 2 = 1) (hW : c + 2 < W)
    (hj : j < rowPairCount H) :
    (rightBlock W H c j).card = 4 ∨ (rightBlock W H c j).card = 2 := by
  have hle : (rows H j).card ≤ 2 := rows_card_le_two H j
  have hpos : 0 < (rows H j).card := rows_card_pos_of_mem_range hj
  rw [rightBlock_card hc hW]
  omega

/-! ### Label preservation: there are no edges between different blocks -/

/-- **Both layers preserve the block label.** An `H₀` edge keeps the row and the
column half, a `V` edge keeps the column and the row half. -/
lemma preCrossAdj_blkLabel {W H c : ℕ} {u v : GridV W H} (h : preCrossAdj c u v) :
    blkLabel u = blkLabel v := by
  rcases h.2 with hh | hv
  · simp only [blkLabel, Prod.mk.injEq]
    exact ⟨hh.2.1, by rw [hh.1]⟩
  · simp only [blkLabel, Prod.mk.injEq]
    exact ⟨by rw [hv.1], hv.2.1⟩

/-- Along a whole pre-crossing path the block label is constant. -/
lemma reflTransGen_blkLabel {W H c : ℕ} {u v : GridV W H}
    (h : Relation.ReflTransGen (preCrossAdj c) u v) : blkLabel u = blkLabel v := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (preCrossAdj_blkLabel hbc)

/-- **No pre-crossing edge joins two different blocks.** -/
theorem blk_no_cross_edge {W H c k j k' j' : ℕ} {u v : GridV W H}
    (hu : u ∈ blk W H k j) (hv : v ∈ blk W H k' j') (hadj : preCrossAdj c u v) :
    k = k' ∧ j = j' := by
  have h := preCrossAdj_blkLabel hadj
  rw [mem_blk] at hu hv
  rw [Prod.ext_iff] at h
  exact ⟨hu.1.symm.trans (h.1.trans hv.1), hu.2.symm.trans (h.2.trans hv.2)⟩

/-- **Two blocks of the same side with different row pairs are not adjacent.** -/
theorem leftBlock_no_cross_edge {W H c j j' : ℕ} {u v : GridV W H}
    (hu : u ∈ leftBlock W H c j) (hv : v ∈ leftBlock W H c j')
    (hadj : preCrossAdj c u v) : j = j' :=
  (blk_no_cross_edge hu hv hadj).2

/-- **A left block and a right block are never adjacent** (`c` odd). -/
theorem leftBlock_rightBlock_not_adj {W H c j j' : ℕ} (hc : c % 2 = 1)
    {u v : GridV W H} (hu : u ∈ leftBlock W H c j) (hv : v ∈ rightBlock W H c j')
    (hadj : preCrossAdj c u v) : False := by
  have h := (blk_no_cross_edge hu hv hadj).1
  omega

/-! ### The blocks cover the strip -/

/-- **The left blocks cover the two columns `c - 1, c`.** -/
theorem leftBlocks_union {W H c : ℕ} (hc : c % 2 = 1) :
    (Finset.range (rowPairCount H)).biUnion (fun j => leftBlock W H c j) =
      coneColumnVertices W H (c - 1) ∪ coneColumnVertices W H c := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_range, rowPairCount, leftBlock, mem_blk,
    Finset.mem_union, mem_coneColumnVertices]
  constructor
  · rintro ⟨j, -, hcol, -⟩
    omega
  · intro h
    refine ⟨v.2.val / 2, ?_, ?_, rfl⟩
    · have := v.2.isLt; omega
    · rcases h with h | h <;> omega

/-- **The right blocks cover the two columns `c + 1, c + 2`.** -/
theorem rightBlocks_union {W H c : ℕ} (hc : c % 2 = 1) :
    (Finset.range (rowPairCount H)).biUnion (fun j => rightBlock W H c j) =
      coneColumnVertices W H (c + 1) ∪ coneColumnVertices W H (c + 2) := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_range, rowPairCount, rightBlock, mem_blk,
    Finset.mem_union, mem_coneColumnVertices]
  constructor
  · rintro ⟨j, -, hcol, -⟩
    omega
  · intro h
    refine ⟨v.2.val / 2, ?_, ?_, rfl⟩
    · have := v.2.isLt; omega
    · rcases h with h | h <;> omega

/-- Every vertex of column `c - 1` lies in the left cone (odd `c`, `c < W`). -/
lemma mem_coneLeft_of_col_pred {W H c : ℕ} (hc : c % 2 = 1) (hW : c < W) {v : GridV W H}
    (h : v.1.val = c - 1) : v ∈ coneLeft W H c := by
  have hcast : (⟨c - 1, by omega⟩ : Fin W) = v.1 := Fin.ext (by simp [h])
  have hp := mem_coneLeft_pred (W := W) (H := H) hc hW v.2
  rw [hcast] at hp
  simpa using hp

/-- Every vertex of column `c + 2` lies in the right cone (odd `c`, `c + 2 < W`). -/
lemma mem_coneRight_of_col_succ {W H c : ℕ} (hc : c % 2 = 1) (hW : c + 2 < W)
    {v : GridV W H} (h : v.1.val = c + 2) : v ∈ coneRight W H c := by
  have hcast : (⟨c + 2, by omega⟩ : Fin W) = v.1 := Fin.ext (by simp [h])
  have hp := mem_coneRight_succ (W := W) (H := H) hc hW v.2
  rw [hcast] at hp
  simpa using hp

/-- **Odd cut, exact left cone.** The left pre-crossing light cone is exactly the
two columns `c - 1, c`. -/
theorem coneLeft_odd_eq {W H c : ℕ} (hc : c % 2 = 1) (hW : c < W) :
    coneLeft W H c = coneColumnVertices W H (c - 1) ∪ coneColumnVertices W H c := by
  refine Finset.Subset.antisymm (coneLeft_odd_subset hc) ?_
  intro v hv
  rcases Finset.mem_union.mp hv with h | h
  · rw [mem_coneColumnVertices] at h
    exact mem_coneLeft_of_col_pred hc hW h
  · rw [mem_coneColumnVertices] at h
    rw [coneLeft, mem_lightCone]
    exact ⟨v, mem_coneColumnVertices.mpr h, Relation.ReflTransGen.refl⟩

/-- **Odd cut, exact right cone.** The right pre-crossing light cone is exactly
the two columns `c + 1, c + 2` (the second possibly truncated away). -/
theorem coneRight_odd_eq {W H c : ℕ} (hc : c % 2 = 1) :
    coneRight W H c = coneColumnVertices W H (c + 1) ∪ coneColumnVertices W H (c + 2) := by
  refine Finset.Subset.antisymm (coneRight_odd_subset hc) ?_
  intro v hv
  rcases Finset.mem_union.mp hv with h | h
  · rw [mem_coneColumnVertices] at h
    rw [coneRight, mem_lightCone]
    exact ⟨v, mem_coneColumnVertices.mpr h, Relation.ReflTransGen.refl⟩
  · rw [mem_coneColumnVertices] at h
    have hW : c + 2 < W := by have := v.1.isLt; omega
    exact mem_coneRight_of_col_succ hc hW h

/-- **Odd cut, exact strip.** The joint pre-crossing light cone is exactly the
four columns `c - 1, c, c + 1, c + 2`. -/
theorem coneStrip_odd_eq {W H c : ℕ} (hc : c % 2 = 1) (hW : c < W) :
    coneStrip W H c =
      coneColumnVertices W H (c - 1) ∪ coneColumnVertices W H c ∪ coneColumnVertices W H (c + 1) ∪ coneColumnVertices W H (c + 2) := by
  rw [coneStrip, coneLeft_odd_eq hc hW, coneRight_odd_eq hc]
  simp only [Finset.union_assoc]

/-- **The left blocks partition the left cone.** -/
theorem leftBlocks_eq_coneLeft {W H c : ℕ} (hc : c % 2 = 1) (hW : c < W) :
    (Finset.range (rowPairCount H)).biUnion (fun j => leftBlock W H c j) =
      coneLeft W H c := by
  rw [leftBlocks_union hc, ← coneLeft_odd_eq hc hW]

/-- **The right blocks partition the right cone.** -/
theorem rightBlocks_eq_coneRight {W H c : ℕ} (hc : c % 2 = 1) :
    (Finset.range (rowPairCount H)).biUnion (fun j => rightBlock W H c j) =
      coneRight W H c := by
  rw [rightBlocks_union hc, ← coneRight_odd_eq hc]

/-- **The blocks cover the whole cone strip.** -/
theorem coneStrip_odd_blocks {W H c : ℕ} (hc : c % 2 = 1) (hW : c < W) :
    (Finset.range (rowPairCount H)).biUnion (fun j => leftBlock W H c j) ∪
      (Finset.range (rowPairCount H)).biUnion (fun j => rightBlock W H c j) =
        coneStrip W H c := by
  rw [leftBlocks_eq_coneLeft hc hW, rightBlocks_eq_coneRight hc, coneStrip]

/-! ### Pairwise disjointness -/

/-- **Blocks with different row pairs are disjoint.** -/
theorem leftBlocks_pairwise_disjoint {W H c : ℕ} :
    ∀ j ∈ Finset.range (rowPairCount H), ∀ j' ∈ Finset.range (rowPairCount H), j ≠ j' →
      Disjoint (leftBlock W H c j) (leftBlock W H c j') := by
  intro j _ j' _ hne
  rw [Finset.disjoint_left]
  intro v hv hv'
  simp only [leftBlock, mem_blk] at hv hv'
  exact hne (by omega)

/-- **Right blocks with different row pairs are disjoint.** -/
theorem rightBlocks_pairwise_disjoint {W H c : ℕ} :
    ∀ j ∈ Finset.range (rowPairCount H), ∀ j' ∈ Finset.range (rowPairCount H), j ≠ j' →
      Disjoint (rightBlock W H c j) (rightBlock W H c j') := by
  intro j _ j' _ hne
  rw [Finset.disjoint_left]
  intro v hv hv'
  simp only [rightBlock, mem_blk] at hv hv'
  exact hne (by omega)

/-- **A left block and a right block are disjoint** (`c` odd). -/
theorem leftBlock_disjoint_rightBlock {W H c j j' : ℕ} (hc : c % 2 = 1) :
    Disjoint (leftBlock W H c j) (rightBlock W H c j') := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  simp only [leftBlock, rightBlock, mem_blk] at hv hv'
  omega

/-! ### The number of blocks -/

/-- The left block of a row pair below `⌈H/2⌉` is nonempty (`c` odd, `c < W`). -/
lemma leftBlock_nonempty {W H c j : ℕ} (hc : c % 2 = 1) (hW : c < W)
    (hj : j < rowPairCount H) : (leftBlock W H c j).Nonempty := by
  have hcol : (colPair W ((c - 1) / 2)).Nonempty := by
    refine ⟨⟨c - 1, by omega⟩, ?_⟩
    rw [mem_colPair]
  have hrow : (rows H j).Nonempty := by
    have hlt : 2 * j < H := by
      have : j < (H + 1) / 2 := hj
      omega
    exact ⟨⟨2 * j, hlt⟩, by rw [mem_rows_iff]; left; rfl⟩
  obtain ⟨a, ha⟩ := hcol
  obtain ⟨b, hb⟩ := hrow
  exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩⟩

/-- The right blocks are nonempty when both right columns exist. -/
lemma rightBlock_nonempty {W H c j : ℕ} (hc : c % 2 = 1) (hW : c + 2 < W)
    (hj : j < rowPairCount H) : (rightBlock W H c j).Nonempty := by
  have hcol : (colPair W ((c + 1) / 2)).Nonempty := by
    refine ⟨⟨c + 1, by omega⟩, ?_⟩
    rw [mem_colPair]
  have hrow : (rows H j).Nonempty := by
    have hlt : 2 * j < H := by
      have : j < (H + 1) / 2 := hj
      omega
    exact ⟨⟨2 * j, hlt⟩, by rw [mem_rows_iff]; left; rfl⟩
  obtain ⟨a, ha⟩ := hcol
  obtain ⟨b, hb⟩ := hrow
  exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩⟩

/-- **There are exactly `⌈H/2⌉` left blocks.** -/
theorem leftBlocks_card {W H c : ℕ} (hc : c % 2 = 1) (hW : c < W) :
    ((Finset.range (rowPairCount H)).image (fun j => leftBlock W H c j)).card =
      rowPairCount H := by
  rw [Finset.card_image_of_injOn]
  · simp
  · intro j hj j' hj' heq
    by_contra hne
    obtain ⟨v, hv⟩ := leftBlock_nonempty hc hW (Finset.mem_range.mp hj)
    have hvj : v.2.val / 2 = j := by
      have h := hv
      simp only [leftBlock, mem_blk] at h
      exact h.2
    have heq' : leftBlock W H c j = leftBlock W H c j' := heq
    rw [heq'] at hv
    simp only [leftBlock, mem_blk] at hv
    omega

/-- **There are exactly `⌈H/2⌉` right blocks.** -/
theorem rightBlocks_card {W H c : ℕ} (hc : c % 2 = 1) (hW : c + 2 < W) :
    ((Finset.range (rowPairCount H)).image (fun j => rightBlock W H c j)).card =
      rowPairCount H := by
  rw [Finset.card_image_of_injOn]
  · simp
  · intro j hj j' hj' heq
    by_contra hne
    obtain ⟨v, hv⟩ := rightBlock_nonempty hc hW (Finset.mem_range.mp hj)
    have hvj : v.2.val / 2 = j := by
      have h := hv
      simp only [rightBlock, mem_blk] at h
      exact h.2
    have heq' : rightBlock W H c j = rightBlock W H c j' := heq
    rw [heq'] at hv
    simp only [rightBlock, mem_blk] at hv
    omega

/-! ### The even cut: singleton blocks -/

/-- The singleton block of a vertex, used for the even cut where the initial
single-qubit layer is a product. -/
def pointBlock {W H : ℕ} (v : GridV W H) : Finset (GridV W H) := {v}

@[simp] lemma mem_pointBlock {W H : ℕ} {v x : GridV W H} : x ∈ pointBlock v ↔ x = v := by
  simp [pointBlock]

lemma pointBlock_card {W H : ℕ} (v : GridV W H) : (pointBlock v).card = 1 :=
  Finset.card_singleton v

/-- Distinct singleton blocks are disjoint. -/
lemma pointBlock_disjoint {W H : ℕ} {u v : GridV W H} (h : u ≠ v) :
    Disjoint (pointBlock u) (pointBlock v) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [mem_pointBlock] at hx hx'
  exact h (hx.symm.trans hx')

/-- A set is the union of its singleton blocks. -/
lemma biUnion_pointBlock {W H : ℕ} (S : Finset (GridV W H)) :
    S.biUnion (fun v => pointBlock v) = S := by
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨v, hv, hx⟩
    rw [mem_pointBlock] at hx
    simpa [hx] using hv
  · intro hx
    exact ⟨x, hx, by simp [pointBlock]⟩

/-- **Even cut: the strip is a single column and each qubit is its own block.** -/
theorem coneLeft_even_blocks {W H c : ℕ} (_hc : c % 2 = 0) :
    (coneLeft W H c).biUnion (fun v => pointBlock v) = coneLeft W H c :=
  biUnion_pointBlock _

/-- **Even cut: there is no pre-crossing edge at all.** -/
theorem even_no_cross_edge {W H c : ℕ} (hc : c % 2 = 0) {u v : GridV W H} :
    ¬ preCrossAdj c u v :=
  not_preCrossAdj_of_even hc

/-! ### One step inside a block

Two vertices of one block are always connected by `H₀ ∪ V` steps, so the blocks
are the connected components of the pre-crossing graph inside the strip and not
merely a partition of it. The proof walks both vertices to the corner `(2k, 2j)`
of the block. -/

/-- `H₀`/`V`-reachability from a vertex of the block `(k,j)` to the corner
`(2k, 2j)` of the block. -/
lemma reach_blk_corner {W H c k j : ℕ} (hc : c % 2 = 1) (hkW : 2 * k < W)
    (hjH : 2 * j < H) {u : GridV W H} (hu : u ∈ blk W H k j) :
    Relation.ReflTransGen (preCrossAdj c) u (⟨2 * k, hkW⟩, ⟨2 * j, hjH⟩) := by
  rw [mem_blk] at hu
  obtain ⟨hcol, hrow⟩ := hu
  have hcol' : u.1.val = 2 * k ∨ u.1.val = 2 * k + 1 := div_two_eq_iff.mp hcol
  have hrow' : u.2.val = 2 * j ∨ u.2.val = 2 * j + 1 := div_two_eq_iff.mp hrow
  rcases hcol' with hc' | hc' <;> rcases hrow' with hr' | hr'
  · have hu' : u = (⟨2 * k, hkW⟩, ⟨2 * j, hjH⟩) := by
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · exact hc'
      · exact hr'
    rw [hu']
  · -- same column `2k`, lower row: one `V` step
    have hstep : preCrossAdj c u (⟨2 * k, hkW⟩, ⟨2 * j, hjH⟩) := by
      refine ⟨hc, Or.inr ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · exact Fin.ext hc'
      · show u.2.val / 2 = 2 * j / 2
        omega
      · intro heq
        have hh : u.2.val = 2 * j := congrArg Fin.val heq
        omega
    exact Relation.ReflTransGen.single hstep
  · -- same row `2j`, right column: one `H₀` step
    have hstep : preCrossAdj c u (⟨2 * k, hkW⟩, ⟨2 * j, hjH⟩) := by
      refine ⟨hc, Or.inl ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · exact Fin.ext hr'
      · show u.1.val / 2 = 2 * k / 2
        omega
      · intro heq
        have hh : u.1.val = 2 * k := congrArg Fin.val heq
        omega
    exact Relation.ReflTransGen.single hstep
  · -- the far corner: first `V` up, then `H₀` left
    have hV : preCrossAdj c u (u.1, ⟨2 * j, hjH⟩) := by
      refine ⟨hc, Or.inr ?_⟩
      refine ⟨rfl, ?_, ?_⟩
      · show u.2.val / 2 = 2 * j / 2
        omega
      · intro heq
        have hh : u.2.val = 2 * j := congrArg Fin.val heq
        omega
    have hH : preCrossAdj c (u.1, ⟨2 * j, hjH⟩) (⟨2 * k, hkW⟩, ⟨2 * j, hjH⟩) := by
      refine ⟨hc, Or.inl ?_⟩
      refine ⟨rfl, ?_, ?_⟩
      · show u.1.val / 2 = 2 * k / 2
        omega
      · intro heq
        have hh : u.1.val = 2 * k := congrArg Fin.val heq
        omega
    exact Relation.ReflTransGen.head hV (Relation.ReflTransGen.single hH)

/-- **Two vertices of one block are connected by `H₀ ∪ V` steps.** -/
theorem reach_of_mem_blk {W H c k j : ℕ} (hc : c % 2 = 1) {u v : GridV W H}
    (hu : u ∈ blk W H k j) (hv : v ∈ blk W H k j) :
    Relation.ReflTransGen (preCrossAdj c) u v := by
  have hu' := hu
  rw [mem_blk] at hu'
  have hkW : 2 * k < W := by have := u.1.isLt; omega
  have hjH : 2 * j < H := by have := u.2.isLt; omega
  have huc := reach_blk_corner hc hkW hjH hu
  have hvc := reach_blk_corner hc hkW hjH hv
  exact huc.trans (reflTransGen_symm (fun a b hab => preCrossAdj_symm hab) hvc)

/-! ### The packaged statements -/

/-- **P5 lemma 4, odd cut, left side.** The left pre-crossing light cone is the
disjoint union of the `⌈H/2⌉` blocks `B_j = {2j, 2j+1} × {c-1, c}`, each of size
four (two for the last row pair of an odd-height grid), and no `H₀`/`V` edge joins
two different left blocks. -/
theorem coneLeft_block_decomposition {W H c : ℕ} (hc : c % 2 = 1) (hW : c < W) :
    (Finset.range (rowPairCount H)).biUnion (fun j => leftBlock W H c j) =
        coneLeft W H c ∧
      (∀ j ∈ Finset.range (rowPairCount H), ∀ j' ∈ Finset.range (rowPairCount H),
        j ≠ j' → Disjoint (leftBlock W H c j) (leftBlock W H c j')) ∧
      (∀ j ∈ Finset.range (rowPairCount H),
        (leftBlock W H c j).card = 4 ∨ (leftBlock W H c j).card = 2) ∧
      (∀ j ∈ Finset.range (rowPairCount H), ∀ j' ∈ Finset.range (rowPairCount H),
        ∀ u v : GridV W H, u ∈ leftBlock W H c j → v ∈ leftBlock W H c j' →
          preCrossAdj c u v → j = j') :=
  ⟨leftBlocks_eq_coneLeft hc hW, leftBlocks_pairwise_disjoint,
    fun _ hj => leftBlock_card_eq_four_or_two hc hW (Finset.mem_range.mp hj),
    fun _ _ _ _ _ _ hu hv hadj => leftBlock_no_cross_edge hu hv hadj⟩

/-- **P5 lemma 4, odd cut, both sides.** The whole pre-crossing cone strip is the
disjoint union of the left and right blocks; the two sides are disjoint and
never adjacent, each block has size four (or two on the last row pair of an
odd-height grid), and every `H₀`/`V` edge stays inside one block. -/
theorem coneStrip_block_decomposition {W H c : ℕ} (hc : c % 2 = 1) (hW : c < W)
    (hWr : c + 2 < W) :
    ((Finset.range (rowPairCount H)).biUnion (fun j => leftBlock W H c j) ∪
        (Finset.range (rowPairCount H)).biUnion (fun j => rightBlock W H c j) =
          coneStrip W H c) ∧
      (∀ j ∈ Finset.range (rowPairCount H), ∀ j' ∈ Finset.range (rowPairCount H),
        j ≠ j' → Disjoint (leftBlock W H c j) (leftBlock W H c j') ∧
          Disjoint (rightBlock W H c j) (rightBlock W H c j')) ∧
      (∀ j ∈ Finset.range (rowPairCount H), ∀ j' ∈ Finset.range (rowPairCount H),
        Disjoint (leftBlock W H c j) (rightBlock W H c j')) ∧
      (∀ j ∈ Finset.range (rowPairCount H),
        ((leftBlock W H c j).card = 4 ∨ (leftBlock W H c j).card = 2) ∧
          ((rightBlock W H c j).card = 4 ∨ (rightBlock W H c j).card = 2)) ∧
      (∀ (u v : GridV W H) (k j k' j' : ℕ), u ∈ blk W H k j → v ∈ blk W H k' j' →
        preCrossAdj c u v → k = k' ∧ j = j') :=
  ⟨coneStrip_odd_blocks hc hW,
    fun j hj j' hj' hne => ⟨leftBlocks_pairwise_disjoint j hj j' hj' hne,
      rightBlocks_pairwise_disjoint j hj j' hj' hne⟩,
    fun _ _ _ _ => leftBlock_disjoint_rightBlock hc,
    fun _ hj => ⟨leftBlock_card_eq_four_or_two hc hW (Finset.mem_range.mp hj),
      rightBlock_card_eq_four_or_two hc hWr (Finset.mem_range.mp hj)⟩,
    fun _ _ _ _ _ _ hu hv hadj => blk_no_cross_edge hu hv hadj⟩

/-! ### Concrete checks at `H = 4`, `W = 4` -/

/-- The left block of the cut `c = 1` on row pair `0` is the square
`{0, 1} × {0, 1}`, as in the source's `B_0`. -/
example : leftBlock 4 4 1 0 = ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (GridV 4 4)) := by
  decide

example : (leftBlock 4 4 1 0).card = 4 := by decide

example : (leftBlock 4 4 1 1).card = 4 := by decide

example : (rightBlock 4 4 1 0).card = 4 := by decide

/-- `4 × 4`, `c = 1`: two blocks per side. -/
example : (Finset.range (rowPairCount 4)).biUnion (fun j => leftBlock 4 4 1 j) =
    coneColumnVertices 4 4 0 ∪ coneColumnVertices 4 4 1 := by decide

example : (Finset.range (rowPairCount 4)).biUnion (fun j => rightBlock 4 4 1 j) =
    coneColumnVertices 4 4 2 ∪ coneColumnVertices 4 4 3 := by decide

example : Disjoint (leftBlock 4 4 1 0) (leftBlock 4 4 1 1) := by decide

example : Disjoint (leftBlock 4 4 1 0) (rightBlock 4 4 1 0) := by decide

/-- Odd height `H = 5`: the last left block is the two-qubit block of row `4`. -/
example : (leftBlock 4 5 1 2).card = 2 := by decide

example : leftBlock 4 5 1 2 = ({(0, 4), (1, 4)} : Finset (GridV 4 5)) := by decide

/-- `c = 3` on the `4 × 4` grid: the right columns are truncated away. -/
example : (rightBlock 4 4 3 0).card = 0 := by decide

end QuantumComplexityTheory.Shallow2DBoundary
