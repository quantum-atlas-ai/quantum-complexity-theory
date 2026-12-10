import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.EffectiveGraph
import QuantumComplexityTheory.Shallow2DBoundary.RowCutProfile

/-!

# shallow-2d formalization: the two-qubit gate graph is a disjoint union of row-pair strips

Source: `PAPER-STRUCTURED-v20.md` §9.18.2, lemma L9.6 (inventory row `L9.6`,
"P9 引理 2.1"): for the standard `H,V,H` brickwork the **full** two-qubit gate graph
`G` on the `W × H` grid is the disjoint union of the row-pair strips
`R_j = {2j, 2j+1} × [W]`, the last strip being `{H-1} × [W]` when `H` is odd.

The three layers are the ones of `EffectiveGraph.lean`:

* `H_0 = M1`: horizontal edges `(2k, h) — (2k+1, h)` (`hAdjM1`, even left column);
* `V = M2`: row-pair vertical edges `(w, 2j) — (w, 2j+1)` (`vAdj`);
* `H_1 = M3`: horizontal edges `(2k+1, h) — (2k+2, h)` (`hAdjM3`, odd left column).

`EffectiveGraph.effAdj` is only `M2 ∪ M3` (the first `CZ` layer is trivial on
`|0…0⟩`); L9.6 is about the gate graph, so the present file adds `M1` back and
works with the full adjacency `twoQubitAdj = M1 ∪ V ∪ M3`.

Objects:

* `stripCells W H j` is the strip `R_j`: all cells whose row lies in the row pair
  `{2j, 2j+1}` (reusing `EffectiveGraph.rows`), times all columns;
* `twoQubitAdj W H u v` is the directed two-qubit adjacency `M1 ∪ V ∪ M3`;
* `twoQubitGraph W H` is the simple graph with adjacency `twoQubitAdj u v ∨
  twoQubitAdj v u`;
* `stripGraph W H j` is the subgraph of `twoQubitGraph W H` induced on `R_j`.

Main results:

* `twoQubitAdj_strip` / `twoQubitGraph_adj_strip` / `no_edge_between_strips`:
  every edge of the two-qubit graph joins two cells of one and the same row-pair
  strip, so no edge joins two different strips;
* `existsUnique_stripCells_of_adj`: the strip containing both endpoints of an edge
  is unique;
* `twoQubitGraph_adj_iff_exists_stripGraph`: adjacency in `G` is adjacency in the
  induced strip subgraph of exactly one strip — the sense in which
  `G = ⊔_j G[R_j]`;
* `twoQubitEdges_eq_biUnion` / `stripEdges_unique`: the same decomposition at the
  level of edge finsets, with each edge in exactly one strip's edge set;
* `stripCells_card` / `stripCells_card_last`: a full strip has `2 * W` cells and
  the last strip of an odd `H` has `W` cells;
* `reachable_of_same_strip` and `stripGraph_preconnected`: the cells of a strip are
  connected inside `G` (only `M1`, `V`, `M3` are used), and the induced strip
  subgraph is preconnected whenever the strip is nonempty.

Scope. This file is a pure statement about the brickwork **gate graph**. It does
not formalize the state-level strip decomposition T9.7, the cut-rank factorization
`rank(B_S) = ∏_j rank(B_{S_j})`, `δ_*`, or the shallow-2d question as a whole.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

/-! ### Row-pair strips of the `W × H` grid

The cells are `GridV W H = Fin W × Fin H` (column, row) of `EffectiveGraph.lean`,
and the rows of strip `j` are `EffectiveGraph.rows H j = {h | h / 2 = j}`, i.e.
exactly the row pair `{2j, 2j+1}` intersected with `[0, H)`. -/

/-- **The row-pair strip `R_j`**: every cell whose row lies in the row pair
`{2j, 2j+1}`, with all `W` columns. -/
def stripCells (W H j : ℕ) : Finset (GridV W H) :=
  (Finset.univ : Finset (Fin W)) ×ˢ rows H j

/-- Membership in the strip `R_j` in terms of the row coordinate. -/
@[simp] lemma mem_stripCells {W H j : ℕ} {u : GridV W H} :
    u ∈ stripCells W H j ↔ u.2.val / 2 = j := by
  simp [stripCells, rows]

/-- Membership in the strip `R_j` read as a set, i.e. as a subtype of the grid. -/
lemma mem_stripCells_coe {W H j : ℕ} {u : GridV W H} :
    u ∈ (stripCells W H j : Set (GridV W H)) ↔ u.2.val / 2 = j := by
  rw [Finset.mem_coe, mem_stripCells]

/-- A full row pair consists of the two rows `2j` and `2j + 1`. -/
lemma rows_eq_pair {H j : ℕ} (hj : 2 * j + 1 < H) :
    rows H j = {(⟨2 * j, by omega⟩ : Fin H), ⟨2 * j + 1, hj⟩} := by
  ext h
  rw [mem_rows_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  · rintro (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])

/-- **A full row pair has two rows.** -/
lemma rows_card_two {H j : ℕ} (hj : 2 * j + 1 < H) : (rows H j).card = 2 := by
  rw [rows_eq_pair hj, Finset.card_pair]
  intro h
  have hv := congrArg Fin.val h
  simp only at hv
  omega

/-- The last strip of an odd `H` consists of the single row `H - 1 = 2j`. -/
lemma rows_eq_single {H j : ℕ} (hj : H = 2 * j + 1) :
    rows H j = {(⟨2 * j, by omega⟩ : Fin H)} := by
  ext h
  rw [mem_rows_iff]
  simp only [Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact Fin.ext h
    · omega
  · intro h
    exact Or.inl (by rw [h])

/-- **The last strip of an odd `H` has a single row.** -/
lemma rows_card_single {H j : ℕ} (hj : H = 2 * j + 1) : (rows H j).card = 1 := by
  rw [rows_eq_single hj, Finset.card_singleton]

/-- The strip index set: the row pairs actually occurring in an `H`-row grid. -/
def stripIndices (H : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin H)).image (fun h => h.val / 2)

lemma mem_stripIndices {H j : ℕ} :
    j ∈ stripIndices H ↔ ∃ h : Fin H, h.val / 2 = j := by
  simp [stripIndices]

/-- Distinct row-pair strips are disjoint. -/
lemma stripCells_disjoint {W H j j' : ℕ} (h : j ≠ j') :
    Disjoint (stripCells W H j) (stripCells W H j') := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  simp only [mem_stripCells] at hu hu'
  exact h (hu.symm.trans hu')

/-- The row-pair strips cover the whole grid. -/
lemma stripCells_biUnion (W H : ℕ) :
    (stripIndices H).biUnion (stripCells W H) = Finset.univ := by
  ext u
  constructor
  · intro _
    exact Finset.mem_univ u
  · intro _
    exact Finset.mem_biUnion.mpr
      ⟨u.2.val / 2, mem_stripIndices.mpr ⟨u.2, rfl⟩, by simp⟩

/-- Two strips containing a common cell are equal. -/
lemma stripCells_eq_of_mem {W H j j' : ℕ} {u : GridV W H}
    (hu : u ∈ stripCells W H j) (hu' : u ∈ stripCells W H j') : j = j' := by
  simp only [mem_stripCells] at hu hu'
  rw [← hu, ← hu']

/-- **A full strip has `2 * W` cells.** -/
lemma stripCells_card {W H j : ℕ} (hj : 2 * j + 1 < H) :
    (stripCells W H j).card = 2 * W := by
  rw [stripCells, Finset.card_product, rows_card_two hj, Finset.card_univ,
    Fintype.card_fin, Nat.mul_comm]

/-- **The last strip of an odd `H` has `W` cells.** -/
lemma stripCells_card_last {W H j : ℕ} (hj : H = 2 * j + 1) :
    (stripCells W H j).card = W := by
  rw [stripCells, Finset.card_product, rows_card_single hj, Finset.card_univ,
    Fintype.card_fin, Nat.mul_one]

/-! ### The two-qubit gate graph of the `H,V,H` brickwork -/

/-- **The directed two-qubit adjacency of the depth-three brickwork**: an `H_0`
horizontal edge, a row-pair vertical `V` edge, or an `H_1` horizontal edge. -/
def twoQubitAdj (W H : ℕ) (u v : GridV W H) : Prop :=
  hAdjM1 u v ∨ vAdj u v ∨ hAdjM3 u v

instance decidableTwoQubitAdj (W H : ℕ) : DecidableRel (twoQubitAdj W H) :=
  fun u v => by unfold twoQubitAdj; infer_instance

/-- **The two-qubit gate graph `G`** of the standard `H,V,H` brickwork. It is the
symmetrized, loop-free reading of `twoQubitAdj`. -/
def twoQubitGraph (W H : ℕ) : SimpleGraph (GridV W H) :=
  SimpleGraph.fromRel (twoQubitAdj W H)

/-- The two-qubit adjacency is irreflexive: no layer contains a loop. -/
lemma twoQubitAdj_irrefl {W H : ℕ} (u : GridV W H) : ¬ twoQubitAdj W H u u := by
  rintro (h | h | h)
  · exact hAdjM1_irrefl u h
  · exact vAdj_irrefl u h
  · exact hAdjM3_irrefl u h

lemma twoQubitGraph_adj {W H : ℕ} {u v : GridV W H} :
    (twoQubitGraph W H).Adj u v ↔ twoQubitAdj W H u v ∨ twoQubitAdj W H v u := by
  rw [twoQubitGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨?_, h⟩
    intro he
    subst he
    rcases h with h | h
    · exact twoQubitAdj_irrefl u h
    · exact twoQubitAdj_irrefl u h

instance decidableTwoQubitGraphAdj (W H : ℕ) :
    DecidableRel (twoQubitGraph W H).Adj := fun u v => by
  unfold twoQubitGraph
  infer_instance

/-! ### Every edge stays inside one row-pair strip -/

/-- **No layer leaves a row pair**: a horizontal edge keeps the row, and a
vertical edge joins rows `2j` and `2j+1`, which have the same half. -/
lemma twoQubitAdj_strip {W H : ℕ} {u v : GridV W H} (h : twoQubitAdj W H u v) :
    u.2.val / 2 = v.2.val / 2 := by
  rcases h with ⟨he, -, -⟩ | ⟨-, h2, -⟩ | ⟨he, -, -⟩
  · rw [he]
  · exact h2
  · rw [he]

/-- **Both endpoints of a two-qubit edge lie in one row-pair strip.** -/
theorem twoQubitGraph_adj_strip {W H : ℕ} {u v : GridV W H}
    (h : (twoQubitGraph W H).Adj u v) : u.2.val / 2 = v.2.val / 2 := by
  rcases twoQubitGraph_adj.mp h with h | h
  · exact twoQubitAdj_strip h
  · exact (twoQubitAdj_strip h).symm

/-- **Different strips are not joined by any two-qubit gate.** -/
theorem no_edge_between_strips {W H : ℕ} {u v : GridV W H}
    (h : u.2.val / 2 ≠ v.2.val / 2) : ¬ (twoQubitGraph W H).Adj u v :=
  fun hadj => h (twoQubitGraph_adj_strip hadj)

/-- The strip containing both endpoints of an edge is unique. -/
theorem existsUnique_stripCells_of_adj {W H : ℕ} {u v : GridV W H}
    (h : (twoQubitGraph W H).Adj u v) :
    ∃! j, u ∈ stripCells W H j ∧ v ∈ stripCells W H j := by
  have hs : u.2.val / 2 = v.2.val / 2 := twoQubitGraph_adj_strip h
  refine ⟨u.2.val / 2, ⟨by simp, ?_⟩, ?_⟩
  · simp only [mem_stripCells]
    exact hs.symm
  · rintro j ⟨hu, -⟩
    simp only [mem_stripCells] at hu
    exact hu.symm

/-! ### The induced strip subgraphs -/

/-- **The subgraph `G[R_j]` induced on the row-pair strip `R_j`.** -/
def stripGraph (W H j : ℕ) : SimpleGraph ↥(stripCells W H j : Set (GridV W H)) :=
  (twoQubitGraph W H).induce (stripCells W H j : Set (GridV W H))

/-- Adjacency inside a strip subgraph is adjacency in the ambient graph. -/
@[simp] lemma stripGraph_adj {W H j : ℕ}
    {a b : ↥(stripCells W H j : Set (GridV W H))} :
    (stripGraph W H j).Adj a b ↔ (twoQubitGraph W H).Adj a.1 b.1 :=
  SimpleGraph.induce_adj

/-- A cell of the strip `R_j`, as a vertex of the induced subgraph `G[R_j]`. -/
def stripVertex (W H j : ℕ) (u : GridV W H) (hu : u.2.val / 2 = j) :
    ↥(stripCells W H j : Set (GridV W H)) :=
  ⟨u, by simpa using hu⟩

/-- **L9.6, adjacency form: `G` is the union of the induced strip subgraphs.**
Every edge of the two-qubit graph is an edge of `G[R_j]` for some strip index `j`;
`existsUnique_stripCells_of_adj` and `stripEdges_unique` show that this `j` is
unique, so the union is disjoint. -/
theorem twoQubitGraph_adj_iff_exists_stripGraph {W H : ℕ} {u v : GridV W H} :
    (twoQubitGraph W H).Adj u v ↔
      ∃ (j : ℕ) (hu : u ∈ stripCells W H j) (hv : v ∈ stripCells W H j),
        (stripGraph W H j).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  constructor
  · intro h
    have hs : u.2.val / 2 = v.2.val / 2 := twoQubitGraph_adj_strip h
    exact ⟨u.2.val / 2, by simp, by simp only [mem_stripCells]; exact hs.symm, by
      rw [stripGraph_adj]
      exact h⟩
  · rintro ⟨j, hu, hv, h⟩
    rw [stripGraph_adj] at h
    exact h

/-! ### The same decomposition at the level of edge finsets

The edge finsets list each undirected edge once: an edge of the two-qubit graph is
recorded in the orientation `edgeBefore`, i.e. the smaller `(column, row)` first. -/

/-- The orientation used to list every undirected edge once: lexicographic order on
`(column, row)`. -/
def edgeBefore {W H : ℕ} (u v : GridV W H) : Prop :=
  u.1.val < v.1.val ∨ (u.1.val = v.1.val ∧ u.2.val < v.2.val)

instance decidableEdgeBefore {W H : ℕ} : DecidableRel (@edgeBefore W H) := fun u v => by
  unfold edgeBefore
  infer_instance

/-- The edge set of the two-qubit gate graph, each undirected edge once. -/
def twoQubitEdges (W H : ℕ) : Finset (GridV W H × GridV W H) :=
  Finset.univ.filter (fun e => (twoQubitGraph W H).Adj e.1 e.2 ∧ edgeBefore e.1 e.2)

/-- The edges of the strip `R_j`: the two-qubit edges with both endpoints in `R_j`. -/
def rowPairStripEdges (W H j : ℕ) : Finset (GridV W H × GridV W H) :=
  (twoQubitEdges W H).filter
    (fun e => e.1 ∈ stripCells W H j ∧ e.2 ∈ stripCells W H j)

lemma mem_twoQubitEdges {W H : ℕ} {e : GridV W H × GridV W H} :
    e ∈ twoQubitEdges W H ↔ (twoQubitGraph W H).Adj e.1 e.2 ∧ edgeBefore e.1 e.2 := by
  simp [twoQubitEdges]

lemma mem_stripEdges {W H j : ℕ} {e : GridV W H × GridV W H} :
    e ∈ rowPairStripEdges W H j ↔
      e ∈ twoQubitEdges W H ∧ e.1 ∈ stripCells W H j ∧ e.2 ∈ stripCells W H j := by
  simp [rowPairStripEdges]

/-- **L9.6, edge-set form: the edge set of `G` is the union of the strip edge
sets.** -/
theorem twoQubitEdges_eq_biUnion (W H : ℕ) :
    twoQubitEdges W H = (stripIndices H).biUnion (rowPairStripEdges W H) := by
  ext e
  constructor
  · intro he
    have hadj : (twoQubitGraph W H).Adj e.1 e.2 := (mem_twoQubitEdges.mp he).1
    have hs : e.1.2.val / 2 = e.2.2.val / 2 := twoQubitGraph_adj_strip hadj
    refine Finset.mem_biUnion.mpr
      ⟨e.1.2.val / 2, mem_stripIndices.mpr ⟨e.1.2, rfl⟩, ?_⟩
    exact mem_stripEdges.mpr
      ⟨he, by simp, by simp only [mem_stripCells]; exact hs.symm⟩
  · intro he
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp he
    exact (mem_stripEdges.mp hj).1

/-- **The strip edge sets are pairwise disjoint**: an edge belongs to at most one
strip. -/
theorem stripEdges_unique {W H j j' : ℕ} {e : GridV W H × GridV W H}
    (h : e ∈ rowPairStripEdges W H j) (h' : e ∈ rowPairStripEdges W H j') : j = j' := by
  obtain ⟨-, h1, -⟩ := mem_stripEdges.mp h
  obtain ⟨-, h1', -⟩ := mem_stripEdges.mp h'
  simp only [mem_stripCells] at h1 h1'
  exact h1.symm.trans h1'

/-! ### Each strip is connected

The horizontal layers `H_0`, `H_1` together join consecutive columns of every row
(`M1` covers `(2k, 2k+1)`, `M3` covers `(2k+1, 2k+2)`), and `V` joins the two rows
of a row pair. Hence every strip is connected, and in fact connected using only the
three `CZ` layers — no single-qubit gate is needed. -/

/-- For even `m`, `m + 1` lies in the same column pair: `(m + 1) / 2 = m / 2`. -/
lemma div_two_succ_of_even {m : ℕ} (h : m % 2 = 0) : (m + 1) / 2 = m / 2 := by
  have hk : m = (m / 2) * 2 := by
    have hdm := Nat.div_add_mod m 2
    rw [h, Nat.add_zero] at hdm
    omega
  conv_lhs => rw [hk]
  rw [Nat.mul_comm (m / 2) 2, Nat.mul_add_div (by norm_num : 0 < 2),
    Nat.div_eq_of_lt (by norm_num : 1 < 2), Nat.add_zero]

/-- **One step to the right along a row** is an `M1` or an `M3` edge. -/
lemma adj_col_succ (W H : ℕ) (r : Fin H) {n : ℕ} (h0 : n < W) (h1 : n + 1 < W) :
    (twoQubitGraph W H).Adj ((⟨n, h0⟩ : Fin W), r) ((⟨n + 1, h1⟩ : Fin W), r) := by
  have hne : (⟨n, h0⟩ : Fin W) ≠ ⟨n + 1, h1⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp only at hv
    omega
  refine twoQubitGraph_adj.mpr (Or.inl ?_)
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine Or.inl ⟨rfl, ?_, hne⟩
    show n / 2 = (n + 1) / 2
    exact (div_two_succ_of_even hp).symm
  · refine Or.inr (Or.inr ⟨rfl, ?_, hne⟩)
    show (n + 1) / 2 = (n + 1 + 1) / 2
    have hp' : (n + 1) % 2 = 0 := by
      rw [Nat.add_mod, hp]
    exact (div_two_succ_of_even hp').symm

/-- **The vertical step inside a row pair** is a `V` edge. -/
lemma adj_vert (W H : ℕ) (c : Fin W) {m : ℕ} (h0 : 2 * m < H) (h1 : 2 * m + 1 < H) :
    (twoQubitGraph W H).Adj (c, (⟨2 * m, h0⟩ : Fin H)) (c, (⟨2 * m + 1, h1⟩ : Fin H)) := by
  have hne : (⟨2 * m, h0⟩ : Fin H) ≠ ⟨2 * m + 1, h1⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp only at hv
    omega
  have heven : (2 * m) % 2 = 0 := by
    rw [Nat.mul_comm]
    exact Nat.mul_mod_left m 2
  refine twoQubitGraph_adj.mpr (Or.inl (Or.inr (Or.inl ⟨rfl, ?_, hne⟩)))
  show (2 * m) / 2 = (2 * m + 1) / 2
  exact (div_two_succ_of_even heven).symm

/-- **Walking left from any column to column `0` along a fixed row.** -/
def walk_to_zero_column (W H : ℕ) (r : Fin H) (hw : 0 < W) :
    ∀ (n : ℕ) (hn : n < W),
      (twoQubitGraph W H).Walk ((⟨n, hn⟩ : Fin W), r) ((⟨0, hw⟩ : Fin W), r)
  | 0, hn => by
      have hEq : ((⟨0, hn⟩ : Fin W)) = ⟨0, hw⟩ := Fin.ext rfl
      rw [hEq]
  | n + 1, hn => by
      have hn' : n < W := by omega
      exact SimpleGraph.Walk.cons (adj_col_succ W H r hn' hn).symm
        (walk_to_zero_column W H r hw n hn')

/-- **Cells of one column left of the grid are reachable from column `0`.** -/
lemma reachable_zero_column (W H : ℕ) (r : Fin H) (hw : 0 < W) :
    ∀ (n : ℕ) (hn : n < W),
      (twoQubitGraph W H).Reachable ((⟨0, hw⟩ : Fin W), r) ((⟨n, hn⟩ : Fin W), r)
  | n, hn => (walk_to_zero_column W H r hw n hn).reachable.symm

/-- **Cells of one row are connected** (using `H_0` and `H_1` only). -/
lemma reachable_same_row (W H : ℕ) (r : Fin H) (a b : Fin W) :
    (twoQubitGraph W H).Reachable (a, r) (b, r) := by
  have hw : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  exact (reachable_zero_column W H r hw a.val a.isLt).symm.trans
    (reachable_zero_column W H r hw b.val b.isLt)

/-- **The two rows of a row pair are connected in each column** (using `V`). -/
lemma reachable_vert (W H : ℕ) (c : Fin W) {m : ℕ} (hm : 2 * m + 1 < H)
    (r r' : Fin H) (hr : r.val = 2 * m) (hr' : r'.val = 2 * m + 1) :
    (twoQubitGraph W H).Reachable (c, r) (c, r') := by
  have h0 : 2 * m < H := by omega
  have e1 : r = (⟨2 * m, h0⟩ : Fin H) := Fin.ext hr
  have e2 : r' = (⟨2 * m + 1, hm⟩ : Fin H) := Fin.ext hr'
  rw [e1, e2]
  exact SimpleGraph.Adj.reachable (adj_vert W H c h0 hm)

/-- **L9.6, connectivity form: any two cells of one row-pair strip are connected
in the two-qubit gate graph.** The path only uses `H_0`, `V` and `H_1` edges, all
of which stay inside the strip. -/
theorem reachable_of_same_strip (W H : ℕ) (u v : GridV W H) {j : ℕ}
    (hu : u.2.val / 2 = j) (hv : v.2.val / 2 = j) :
    (twoQubitGraph W H).Reachable u v := by
  have huMem : u.2 ∈ rows H j := by simp [rows, hu]
  have hvMem : v.2 ∈ rows H j := by simp [rows, hv]
  rcases mem_rows_iff.mp huMem with hu2 | hu2 <;>
    rcases mem_rows_iff.mp hvMem with hv2 | hv2
  · have hr : v.2 = u.2 := Fin.ext (by omega)
    show (twoQubitGraph W H).Reachable (u.1, u.2) (v.1, v.2)
    rw [hr]
    exact reachable_same_row W H u.2 u.1 v.1
  · have h2j1 : 2 * j + 1 < H := by
      have := v.2.isLt
      omega
    have hw : 0 < W := by
      have := u.1.isLt
      omega
    refine (reachable_same_row W H u.2 u.1 ⟨0, hw⟩).trans ?_
    refine (reachable_vert W H ⟨0, hw⟩ h2j1 u.2 v.2 hu2 hv2).trans ?_
    exact reachable_same_row W H v.2 ⟨0, hw⟩ v.1
  · have h2j1 : 2 * j + 1 < H := by
      have := u.2.isLt
      omega
    have hw : 0 < W := by
      have := u.1.isLt
      omega
    refine (reachable_same_row W H u.2 u.1 ⟨0, hw⟩).trans ?_
    refine ((reachable_vert W H ⟨0, hw⟩ h2j1 v.2 u.2 hv2 hu2).symm).trans ?_
    exact reachable_same_row W H v.2 ⟨0, hw⟩ v.1
  · have hr : v.2 = u.2 := Fin.ext (by omega)
    show (twoQubitGraph W H).Reachable (u.1, u.2) (v.1, v.2)
    rw [hr]
    exact reachable_same_row W H u.2 u.1 v.1

/-- The strip-membership form of `reachable_of_same_strip`. -/
theorem reachable_of_mem_stripCells (W H j : ℕ) {u v : GridV W H}
    (hu : u ∈ stripCells W H j) (hv : v ∈ stripCells W H j) :
    (twoQubitGraph W H).Reachable u v :=
  reachable_of_same_strip W H u v (mem_stripCells.mp hu) (mem_stripCells.mp hv)

/-! ### Subgraph connectivity

The paths above stay inside one strip, so they lift to the induced graph `G[R_j]`.
We prove the lift for the two building blocks — walking along a row and stepping
across a row pair — and then redo the case analysis inside the strip subgraph. -/

/-- **Strip subgraph version of the row walk**: walking left to column `0` inside
`R_j`. -/
def stripGraph_walk_to_zero_column (W H j : ℕ) (r : Fin H) (hr : r.val / 2 = j)
    (hw : 0 < W) :
    ∀ (n : ℕ) (hn : n < W),
      (stripGraph W H j).Walk (stripVertex W H j ((⟨n, hn⟩ : Fin W), r) hr)
        (stripVertex W H j ((⟨0, hw⟩ : Fin W), r) hr)
  | 0, hn => by
      have hEq : stripVertex W H j ((⟨0, hn⟩ : Fin W), r) hr =
          stripVertex W H j ((⟨0, hw⟩ : Fin W), r) hr :=
        Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
      rw [hEq]
  | n + 1, hn => by
      have hn' : n < W := by omega
      have hadj : (stripGraph W H j).Adj
          (stripVertex W H j ((⟨n + 1, hn⟩ : Fin W), r) hr)
          (stripVertex W H j ((⟨n, hn'⟩ : Fin W), r) hr) :=
        stripGraph_adj.mpr (adj_col_succ W H r hn' hn).symm
      exact SimpleGraph.Walk.cons hadj
        (stripGraph_walk_to_zero_column W H j r hr hw n hn')

/-- **Strip subgraph version of the row walk**, from an arbitrary column. -/
lemma stripGraph_reachable_same_row (W H j : ℕ) (r : Fin H) (hr : r.val / 2 = j)
    (a b : Fin W) :
    (stripGraph W H j).Reachable (stripVertex W H j (a, r) hr)
      (stripVertex W H j (b, r) hr) := by
  have hw : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  exact (stripGraph_walk_to_zero_column W H j r hr hw a.val a.isLt).reachable.trans
    (stripGraph_walk_to_zero_column W H j r hr hw b.val b.isLt).reachable.symm

/-- **Strip subgraph version of the vertical step.** -/
lemma stripGraph_reachable_vert (W H j : ℕ) (c : Fin W) {m : ℕ}
    (hm : 2 * m + 1 < H) (r r' : Fin H) (hr : r.val / 2 = j)
    (hr' : r'.val / 2 = j) (hv : r.val = 2 * m) (hv' : r'.val = 2 * m + 1) :
    (stripGraph W H j).Reachable (stripVertex W H j (c, r) hr)
      (stripVertex W H j (c, r') hr') := by
  have h0 : 2 * m < H := by omega
  have e1 : r = (⟨2 * m, h0⟩ : Fin H) := Fin.ext hv
  have e2 : r' = (⟨2 * m + 1, hm⟩ : Fin H) := Fin.ext hv'
  have hr0 : (⟨2 * m, h0⟩ : Fin H).val / 2 = j := by
    rw [← e1]
    exact hr
  have hr1 : (⟨2 * m + 1, hm⟩ : Fin H).val / 2 = j := by
    rw [← e2]
    exact hr'
  have hwalk : (stripGraph W H j).Walk
      (stripVertex W H j (c, (⟨2 * m, h0⟩ : Fin H)) hr0)
      (stripVertex W H j (c, (⟨2 * m + 1, hm⟩ : Fin H)) hr1) := by
    refine SimpleGraph.Walk.cons ?_ SimpleGraph.Walk.nil
    exact stripGraph_adj.mpr (adj_vert W H c h0 hm)
  have heq1 : stripVertex W H j (c, r) hr =
      stripVertex W H j (c, (⟨2 * m, h0⟩ : Fin H)) hr0 :=
    Subtype.ext (Prod.ext rfl e1)
  have heq2 : stripVertex W H j (c, r') hr' =
      stripVertex W H j (c, (⟨2 * m + 1, hm⟩ : Fin H)) hr1 :=
    Subtype.ext (Prod.ext rfl e2)
  rw [heq1, heq2]
  exact hwalk.reachable

/-- **L9.6, subgraph connectivity: every nonempty strip subgraph `G[R_j]` is
preconnected.** -/
theorem stripGraph_preconnected (W H j : ℕ) :
    (stripGraph W H j).Preconnected := by
  intro a b
  have ha : a.1.2.val / 2 = j := mem_stripCells_coe.mp a.2
  have hb : b.1.2.val / 2 = j := mem_stripCells_coe.mp b.2
  have haEq : a = stripVertex W H j (a.1.1, a.1.2) ha := Subtype.ext rfl
  have hbEq : b = stripVertex W H j (b.1.1, b.1.2) hb := Subtype.ext rfl
  rw [haEq, hbEq]
  have haMem : a.1.2 ∈ rows H j := by simp [rows, ha]
  have hbMem : b.1.2 ∈ rows H j := by simp [rows, hb]
  rcases mem_rows_iff.mp haMem with hu2 | hu2 <;>
    rcases mem_rows_iff.mp hbMem with hv2 | hv2
  · have hr : b.1.2 = a.1.2 := Fin.ext (by omega)
    have hrow : stripVertex W H j (b.1.1, b.1.2) hb =
        stripVertex W H j (b.1.1, a.1.2) ha := Subtype.ext (Prod.ext rfl hr)
    rw [hrow]
    exact stripGraph_reachable_same_row W H j a.1.2 ha a.1.1 b.1.1
  · have h2j1 : 2 * j + 1 < H := by
      have := b.1.2.isLt
      omega
    have hw : 0 < W := by
      have := a.1.1.isLt
      omega
    refine (stripGraph_reachable_same_row W H j a.1.2 ha a.1.1 ⟨0, hw⟩).trans ?_
    refine (stripGraph_reachable_vert W H j ⟨0, hw⟩ h2j1 a.1.2 b.1.2 ha hb hu2 hv2).trans ?_
    exact stripGraph_reachable_same_row W H j b.1.2 hb ⟨0, hw⟩ b.1.1
  · have h2j1 : 2 * j + 1 < H := by
      have := a.1.2.isLt
      omega
    have hw : 0 < W := by
      have := a.1.1.isLt
      omega
    refine (stripGraph_reachable_same_row W H j a.1.2 ha a.1.1 ⟨0, hw⟩).trans ?_
    refine ((stripGraph_reachable_vert W H j ⟨0, hw⟩ h2j1 b.1.2 a.1.2 hb ha hv2 hu2).symm).trans ?_
    exact stripGraph_reachable_same_row W H j b.1.2 hb ⟨0, hw⟩ b.1.1
  · have hr : b.1.2 = a.1.2 := Fin.ext (by omega)
    have hrow : stripVertex W H j (b.1.1, b.1.2) hb =
        stripVertex W H j (b.1.1, a.1.2) ha := Subtype.ext (Prod.ext rfl hr)
    rw [hrow]
    exact stripGraph_reachable_same_row W H j a.1.2 ha a.1.1 b.1.1

/-! ### Sanity checks on the smallest grids

On the `2 × 4` grid (two columns, four rows) the two strips are the row pairs
`{0,1}` and `{2,3}`; each has `2 * 2 = 4` cells, and the two-qubit edge set has
`8` edges: the four `M1` horizontals `(0,h)-(1,h)` and the four `V` row-pair edges.
There is no `M3` edge because the only column pair is `(0,1)`. The `4` edges split
as `4 + 4` over the two strips. On the `3 × 3` grid the last strip `{2}` has `3`
cells. -/

example : (stripCells 2 4 0).card = 4 := by decide

example : (stripCells 2 4 1).card = 4 := by decide

example : (stripCells 3 3 1).card = 3 := by decide

example : (stripCells 2 4 0 : Finset (GridV 2 4)) =
    {((0, 0) : GridV 2 4), (1, 0), (0, 1), (1, 1)} := by decide

example : (twoQubitEdges 2 4).card = 8 := by decide

example : (rowPairStripEdges 2 4 0).card = 4 ∧ (rowPairStripEdges 2 4 1).card = 4 := by decide

example : (rowPairStripEdges 2 4 0 ∪ rowPairStripEdges 2 4 1 : Finset (GridV 2 4 × GridV 2 4)) =
    twoQubitEdges 2 4 := by decide

end QuantumComplexityTheory.Shallow2DBoundary
