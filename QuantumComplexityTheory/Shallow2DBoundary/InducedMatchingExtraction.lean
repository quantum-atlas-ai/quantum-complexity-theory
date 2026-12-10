import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Connectivity

/-!

# shallow-2d formalization: induced matching extraction in `G_alt` (P9.82)

Source: `PAPER-STRUCTURED-v20.md` §9.32.4, lemma P9.82 (source document P26-3.1).
For a vertex subset `S` of the `W × H` grid and `E = E(S)` the number of edges of
`G_alt` with exactly one endpoint in `S`, there is an **induced matching**
`M ⊆ ∂S` — every edge of `M` crosses the cut, and no edge of `G_alt` joins an
endpoint of one edge of `M` to an endpoint of another — with `|M| ≥ E/12`.

Objects:

* `gAltHorizEdges W H`: the horizontal edges `(w,h) — (w+1,h)` of `G_alt` (the two
  brickwork layers `M1`, `M3` together), oriented left to right;
* `gAltVertEdges W H`: the staggered vertical edges `(w,h) — (w,h+1)` with
  `(w+h)` even (the `vAltAdj` of `CrossStripEdges.lean`), oriented bottom to top;
* `gAltEdges W H = gAltHorizEdges ∪ gAltVertEdges`: the edge set of `G_alt`, each
  undirected edge recorded once. `gAltGraph_adj_iff_mem_or_mem` shows that this is
  exactly the edge set of `gAltGraph`;
* `IsCrossing S e`: the edge `e` has exactly one endpoint in `S`;
* `cutCrossingEdges E S = E.filter (IsCrossing S)`, and its horizontal/vertical
  parts `crossingHorizEdges S`, `crossingVertEdges S` with the counts `EH`, `EV`
  (so `E = EH + EV` by `crossingEdges_gAltEdges_card`). The name
  `cutCrossingEdges` is used instead of the source's `crossingEdges` because the
  sibling module `Frontier.lean` already uses `crossingEdges` in this namespace for
  the diagonal frontier of a square grid;
* `edgeEnds e = {e.1, e.2}`: the endpoint set of an edge;
* `IsInducedMatching E S M`: `M ⊆ cutCrossingEdges E S`, and two distinct edges of
  `M` have disjoint endpoint sets and no edge of `E` joins an endpoint of one to
  an endpoint of the other.

Main results:

* `exists_horiz_matching`: choosing one horizontal edge out of every three
  consecutive positions in a row, in the better row parity, gives an induced
  matching of horizontal crossing edges of size `≥ EH/6`;
* `exists_vert_matching`: taking all crossing `V_alt` edges in the better column
  parity gives an induced matching of vertical crossing edges of size `≥ EV/2`;
* **`exists_induced_matching_ge_div_twelve`**: for every `S`, there is an induced
  matching `M ⊆ ∂S` with `12 * |M| ≥ E`.

Scope. This file proves only the existence of an induced matching and the numeric
lower bound `E/12`; it does not prove optimality of the constant (the source's
remark that `E/12` is a by-product of the proof, with the true rank about eight
times larger, is not formalized), and it says nothing about Bell-pair members,
class-level theorems or the `t_×` quantities (P9.83 and onward).

The definition of "induced matching" used here is stated in `IsInducedMatching`:
an induced matching is a set of pairwise induced edges, i.e. distinct edges have
disjoint endpoint sets and no edge of the ambient edge set joins the endpoint set
of one to the endpoint set of the other. That is the reading of the source's
"M 中任意两条边在 G_alt 中不相邻". Note that the definition is a statement about
the chosen set of edges alone: it does not require `M` to be maximal, and it does
not require `M` to be a matching in any graph-theoretic sense other than the one
spelled out.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

/-- An **oriented cell pair** `(u, v)`. The edge sets below orient each undirected
edge once, so that a `Finset (GridEdge W H)` can serve as a set of undirected
edges: horizontal edges point left to right, vertical edges point bottom to top. -/
abbrev GridEdge (W H : ℕ) := GridV W H × GridV W H

/-! ### The edge set of `G_alt` -/

/-- The **horizontal edges of `G_alt`**, oriented left to right: `(w,h) — (w+1,h)`.
Together the two brickwork layers `M1` and `M3` cover all consecutive column pairs,
so no parity restriction appears here (`gAltGraph_adj_iff_mem_or_mem`). -/
def gAltHorizEdges (W H : ℕ) : Finset (GridEdge W H) :=
  Finset.univ.filter (fun e => e.2.2 = e.1.2 ∧ e.2.1.val = e.1.1.val + 1)

/-- The **staggered vertical edges of `G_alt`** (the `V_alt` layer), oriented
bottom to top: `(w,h) — (w,h+1)` with `w + h` even. -/
def gAltVertEdges (W H : ℕ) : Finset (GridEdge W H) :=
  Finset.univ.filter (fun e =>
    e.2.1 = e.1.1 ∧ e.2.2.val = e.1.2.val + 1 ∧ (e.1.1.val + e.1.2.val) % 2 = 0)

/-- **The edge set of `G_alt`**: horizontal edges together with staggered vertical
edges, each undirected edge recorded once in its canonical orientation. -/
def gAltEdges (W H : ℕ) : Finset (GridEdge W H) :=
  gAltHorizEdges W H ∪ gAltVertEdges W H

@[simp] lemma mem_gAltHorizEdges {W H : ℕ} {u v : GridV W H} :
    (u, v) ∈ gAltHorizEdges W H ↔ v.2 = u.2 ∧ v.1.val = u.1.val + 1 := by
  simp [gAltHorizEdges]

@[simp] lemma mem_gAltVertEdges {W H : ℕ} {u v : GridV W H} :
    (u, v) ∈ gAltVertEdges W H ↔
      v.1 = u.1 ∧ v.2.val = u.2.val + 1 ∧ (u.1.val + u.2.val) % 2 = 0 := by
  simp [gAltVertEdges]

/-- Membership of a vertical edge, read as the `V_alt` adjacency of
`CrossStripEdges.lean`. -/
lemma mem_gAltVertEdges_vAltAdj {W H : ℕ} {u v : GridV W H} :
    (u, v) ∈ gAltVertEdges W H ↔ vAltAdj W H u v := by
  rw [mem_gAltVertEdges, vAltAdj]
  exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩

@[simp] lemma mem_gAltEdges {W H : ℕ} {u v : GridV W H} :
    (u, v) ∈ gAltEdges W H ↔
      (v.2 = u.2 ∧ v.1.val = u.1.val + 1) ∨ vAltAdj W H u v := by
  rw [gAltEdges, Finset.mem_union, mem_gAltHorizEdges, mem_gAltVertEdges_vAltAdj]

/-- A horizontal edge is determined by its left endpoint. -/
lemma gAltHorizEdges_eq_of_fst {W H : ℕ} {e f : GridEdge W H}
    (he : e ∈ gAltHorizEdges W H) (hf : f ∈ gAltHorizEdges W H) (h : e.1 = f.1) :
    e = f := by
  have he' := mem_gAltHorizEdges.mp he
  have hf' := mem_gAltHorizEdges.mp hf
  have h1 : e.2.1 = f.2.1 := by
    apply Fin.ext
    rw [he'.2, hf'.2, h]
  have h2 : e.2.2 = f.2.2 := by rw [he'.1, hf'.1, h]
  exact Prod.ext h (Prod.ext h1 h2)

/-- A vertical edge is determined by its lower endpoint. -/
lemma gAltVertEdges_eq_of_fst {W H : ℕ} {e f : GridEdge W H}
    (he : e ∈ gAltVertEdges W H) (hf : f ∈ gAltVertEdges W H) (h : e.1 = f.1) :
    e = f := by
  have he' := mem_gAltVertEdges.mp he
  have hf' := mem_gAltVertEdges.mp hf
  have h1 : e.2.1 = f.2.1 := by rw [he'.1, hf'.1, h]
  have h2 : e.2.2 = f.2.2 := by
    apply Fin.ext
    rw [he'.2.1, hf'.2.1, h]
  exact Prod.ext h (Prod.ext h1 h2)

/-- Every edge of `gAltEdges` is a `G_alt` adjacency (in its stored orientation). -/
lemma gAltAdj_of_mem_gAltEdges {W H : ℕ} {e : GridEdge W H} (h : e ∈ gAltEdges W H) :
    gAltAdj W H e.1 e.2 := by
  rcases mem_gAltEdges.mp h with ⟨hrow, hcol⟩ | hv
  · have hneCol : e.1.1 ≠ e.2.1 := by
      intro heq
      have hval := congrArg Fin.val heq
      omega
    rcases Nat.mod_two_eq_zero_or_one e.1.1.val with hp | hp
    · refine Or.inl ⟨hrow.symm, ?_, hneCol⟩
      show e.1.1.val / 2 = e.2.1.val / 2
      rw [hcol]
      exact (div_two_succ_of_even hp).symm
    · refine Or.inr (Or.inr ⟨hrow.symm, ?_, hneCol⟩)
      show (e.1.1.val + 1) / 2 = (e.2.1.val + 1) / 2
      rw [hcol]
      have hp' : (e.1.1.val + 1) % 2 = 0 := by rw [Nat.add_mod, hp]
      exact (div_two_succ_of_even hp').symm
  · exact Or.inr (Or.inl hv)

/-- The horizontal and vertical edge sets are disjoint. -/
lemma disjoint_gAltHorizEdges_gAltVertEdges (W H : ℕ) :
    Disjoint (gAltHorizEdges W H) (gAltVertEdges W H) := by
  rw [Finset.disjoint_left]
  intro e hh hv
  have hh' := mem_gAltHorizEdges.mp hh
  have hv' := mem_gAltVertEdges.mp hv
  have := congrArg Fin.val hv'.1
  omega

/-- A `G_alt` adjacency joins two distinct cells. -/
lemma gAltAdj_ne {W H : ℕ} {u v : GridV W H} (h : gAltAdj W H u v) : u ≠ v := by
  intro huv
  rcases h with h1 | h2 | h3
  · exact h1.2.2 (congrArg Prod.fst huv)
  · obtain ⟨-, hrow, -⟩ := h2
    have hval := congrArg (fun p : GridV W H => p.2.val) huv
    omega
  · exact h3.2.2 (congrArg Prod.fst huv)

/-- **Every `G_alt` adjacency is recorded by `gAltEdges`, in one of the two
orientations.** -/
theorem exists_oriented_mem_of_gAltAdj {W H : ℕ} {u v : GridV W H}
    (h : gAltAdj W H u v) : (u, v) ∈ gAltEdges W H ∨ (v, u) ∈ gAltEdges W H := by
  rcases h with h1 | h2 | h3
  · -- `M1`: same row, columns in the pair `{2k, 2k+1}`
    obtain ⟨hrow, hhalf, hne⟩ := h1
    have hne' : u.1.val ≠ v.1.val := fun hc => hne (Fin.ext hc)
    rcases div_two_eq_imp hhalf hne' with hc | hc
    · right
      rw [mem_gAltEdges]
      exact Or.inl ⟨hrow, hc⟩
    · left
      rw [mem_gAltEdges]
      exact Or.inl ⟨hrow.symm, hc⟩
  · -- `V_alt`: the lower endpoint is `u`, which is the stored orientation
    obtain ⟨hcol, hrow, hpar⟩ := h2
    left
    rw [mem_gAltEdges]
    exact Or.inr ⟨hcol, hrow, hpar⟩
  · -- `M3`: same row, columns in the pair `{2k+1, 2k+2}`
    obtain ⟨hrow, hhalf, hne⟩ := h3
    have hne' : u.1.val ≠ v.1.val := fun hc => hne (Fin.ext hc)
    have hcol : u.1.val = v.1.val + 1 ∨ v.1.val = u.1.val + 1 := by
      have h1 := Nat.div_add_mod (u.1.val + 1) 2
      have h2 := Nat.div_add_mod (v.1.val + 1) 2
      have h3 : (u.1.val + 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have h4 : (v.1.val + 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    rcases hcol with hc | hc
    · right
      rw [mem_gAltEdges]
      exact Or.inl ⟨hrow, hc⟩
    · left
      rw [mem_gAltEdges]
      exact Or.inl ⟨hrow.symm, hc⟩

/-- **`gAltEdges` is the edge set of `gAltGraph`**: two cells are adjacent in
`G_alt` iff one of the two orientations of their undirected edge is a member of
`gAltEdges`. -/
theorem gAltGraph_adj_iff_mem_or_mem {W H : ℕ} (u v : GridV W H) :
    (gAltGraph W H).Adj u v ↔ (u, v) ∈ gAltEdges W H ∨ (v, u) ∈ gAltEdges W H := by
  rw [gAltGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact exists_oriented_mem_of_gAltAdj h
    · exact (exists_oriented_mem_of_gAltAdj h).symm
  · rintro (h | h)
    · exact ⟨gAltAdj_ne (gAltAdj_of_mem_gAltEdges h), Or.inl (gAltAdj_of_mem_gAltEdges h)⟩
    · exact ⟨(gAltAdj_ne (gAltAdj_of_mem_gAltEdges h)).symm,
        Or.inr (gAltAdj_of_mem_gAltEdges h)⟩

/-- **Non-adjacency in `G_alt` agrees with the forbidden-orientation condition** of
`IsInducedMatching`: no `gAltEdges` member joins two cells iff they are not adjacent
in `gAltGraph`. -/
theorem not_mem_and_not_mem_iff_not_adj {W H : ℕ} (x y : GridV W H) :
    ((x, y) ∉ gAltEdges W H ∧ (y, x) ∉ gAltEdges W H) ↔
      ¬ (gAltGraph W H).Adj x y := by
  rw [gAltGraph_adj_iff_mem_or_mem, not_or]

/-! ### How far apart can the endpoints of a `G_alt` edge be?

`G_alt` joins cells in the same row with consecutive columns (the horizontal
layers) and cells in the same column with consecutive rows (the staggered vertical
layer). Both coordinates of the endpoints therefore differ by at most one. -/

/-- Two naturals with the same half differ by at most one. -/
lemma le_succ_of_div_two_eq {a b : ℕ} (h : a / 2 = b / 2) : a ≤ b + 1 := by
  have ha := Nat.div_add_mod a 2
  have hb := Nat.div_add_mod b 2
  have h1 : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
  omega

/-- **The rows of a `G_alt` edge differ by at most one.** -/
lemma gAltAdj_row_close {W H : ℕ} {u v : GridV W H} (h : gAltAdj W H u v) :
    u.2.val ≤ v.2.val + 1 ∧ v.2.val ≤ u.2.val + 1 := by
  rcases h with h1 | h2 | h3
  · rw [h1.1]
    exact ⟨by omega, by omega⟩
  · obtain ⟨-, hrow, -⟩ := h2
    constructor <;> omega
  · rw [h3.1]
    exact ⟨by omega, by omega⟩

/-- **The columns of a `G_alt` edge differ by at most one.** -/
lemma gAltAdj_col_close {W H : ℕ} {u v : GridV W H} (h : gAltAdj W H u v) :
    u.1.val ≤ v.1.val + 1 ∧ v.1.val ≤ u.1.val + 1 := by
  rcases h with h1 | h2 | h3
  · obtain ⟨-, hhalf, -⟩ := h1
    exact ⟨le_succ_of_div_two_eq hhalf, le_succ_of_div_two_eq hhalf.symm⟩
  · obtain ⟨hcol, -, -⟩ := h2
    rw [hcol]
    exact ⟨by omega, by omega⟩
  · obtain ⟨-, hhalf, -⟩ := h3
    have h1' := le_succ_of_div_two_eq hhalf
    have h2' := le_succ_of_div_two_eq hhalf.symm
    constructor <;> omega

/-- Cells whose rows differ by at least two are not `G_alt` adjacent. -/
lemma not_gAltAdj_of_row_far {W H : ℕ} {u v : GridV W H}
    (hrow : u.2.val + 1 < v.2.val ∨ v.2.val + 1 < u.2.val) : ¬ gAltAdj W H u v := by
  intro h
  have := gAltAdj_row_close h
  omega

/-- Cells whose columns differ by at least two are not `G_alt` adjacent. -/
lemma not_gAltAdj_of_col_far {W H : ℕ} {u v : GridV W H}
    (hcol : u.1.val + 1 < v.1.val ∨ v.1.val + 1 < u.1.val) : ¬ gAltAdj W H u v := by
  intro h
  have := gAltAdj_col_close h
  omega

/-! ### Cutting `S` from its complement -/

/-- **The edge `e` crosses the cut `S | Sᶜ`**: exactly one of its endpoints is in
`S`. -/
def IsCrossing {W H : ℕ} (S : Finset (GridV W H)) (e : GridEdge W H) : Prop :=
  (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)

instance decidableIsCrossing {W H : ℕ} (S : Finset (GridV W H)) :
    DecidablePred (IsCrossing S) := fun e => by unfold IsCrossing; infer_instance

/-- **The edges of `E` crossing the cut `S | Sᶜ`** — the `∂S` of the source. -/
def cutCrossingEdges {W H : ℕ} (E : Finset (GridEdge W H)) (S : Finset (GridV W H)) :
    Finset (GridEdge W H) :=
  E.filter (IsCrossing S)

/-- The **horizontal crossing edges** of `G_alt`. -/
def crossingHorizEdges {W H : ℕ} (S : Finset (GridV W H)) : Finset (GridEdge W H) :=
  cutCrossingEdges (gAltHorizEdges W H) S

/-- The **vertical (`V_alt`) crossing edges** of `G_alt`. -/
def crossingVertEdges {W H : ℕ} (S : Finset (GridV W H)) : Finset (GridEdge W H) :=
  cutCrossingEdges (gAltVertEdges W H) S

/-- `E_H`, the number of horizontal crossing edges. -/
def EH {W H : ℕ} (S : Finset (GridV W H)) : ℕ := (crossingHorizEdges S).card

/-- `E_V`, the number of vertical (`V_alt`) crossing edges. -/
def EV {W H : ℕ} (S : Finset (GridV W H)) : ℕ := (crossingVertEdges S).card

/-- The crossing edges of `gAltEdges` are the horizontal ones together with the
vertical ones. -/
theorem crossingEdges_gAltEdges_eq {W H : ℕ} (S : Finset (GridV W H)) :
    cutCrossingEdges (gAltEdges W H) S = crossingHorizEdges S ∪ crossingVertEdges S := by
  rw [cutCrossingEdges, gAltEdges, Finset.filter_union]
  rfl

/-- The horizontal and vertical crossing edge sets are disjoint. -/
theorem disjoint_crossingHorizEdges_crossingVertEdges {W H : ℕ}
    (S : Finset (GridV W H)) : Disjoint (crossingHorizEdges S) (crossingVertEdges S) := by
  rw [Finset.disjoint_left]
  intro e he hf
  exact Finset.disjoint_left.mp (disjoint_gAltHorizEdges_gAltVertEdges W H)
    (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1

/-- **`E(S) = E_H + E_V`**: the crossing edges split into horizontal and vertical
ones. -/
theorem crossingEdges_gAltEdges_card {W H : ℕ} (S : Finset (GridV W H)) :
    (cutCrossingEdges (gAltEdges W H) S).card = EH S + EV S := by
  rw [crossingEdges_gAltEdges_eq,
    Finset.card_union_of_disjoint (disjoint_crossingHorizEdges_crossingVertEdges S)]
  rfl

/-- The **two endpoints of an oriented edge**. -/
def edgeEnds {W H : ℕ} (e : GridEdge W H) : Finset (GridV W H) := {e.1, e.2}

@[simp] lemma mem_edgeEnds {W H : ℕ} {e : GridEdge W H} {x : GridV W H} :
    x ∈ edgeEnds e ↔ x = e.1 ∨ x = e.2 := by
  simp [edgeEnds]

/-- **The endpoints of a horizontal edge lie in one row**: the row of its left
endpoint. -/
lemma row_eq_of_mem_edgeEnds_horiz {W H : ℕ} {e : GridEdge W H} {x : GridV W H}
    (he : e ∈ gAltHorizEdges W H) (hx : x ∈ edgeEnds e) : x.2 = e.1.2 := by
  have he' := mem_gAltHorizEdges.mp he
  rcases mem_edgeEnds.mp hx with h | h
  · rw [h]
  · rw [h, he'.1]

/-- **The columns of the endpoints of a horizontal edge** are the column of its
left endpoint and the next column. -/
lemma col_eq_or_succ_of_mem_edgeEnds_horiz {W H : ℕ} {e : GridEdge W H} {x : GridV W H}
    (he : e ∈ gAltHorizEdges W H) (hx : x ∈ edgeEnds e) :
    x.1.val = e.1.1.val ∨ x.1.val = e.1.1.val + 1 := by
  have he' := mem_gAltHorizEdges.mp he
  rcases mem_edgeEnds.mp hx with h | h
  · rw [h]
    exact Or.inl rfl
  · rw [h]
    exact Or.inr he'.2

/-- **The endpoints of a vertical edge lie in one column**: the column of its lower
endpoint. -/
lemma col_eq_of_mem_edgeEnds_vert {W H : ℕ} {e : GridEdge W H} {x : GridV W H}
    (he : e ∈ gAltVertEdges W H) (hx : x ∈ edgeEnds e) : x.1 = e.1.1 := by
  have he' := mem_gAltVertEdges.mp he
  rcases mem_edgeEnds.mp hx with h | h
  · rw [h]
  · rw [h, he'.1]

/-- **The rows of the endpoints of a vertical edge** are the row of its lower
endpoint and the next row. -/
lemma row_eq_or_succ_of_mem_edgeEnds_vert {W H : ℕ} {e : GridEdge W H} {x : GridV W H}
    (he : e ∈ gAltVertEdges W H) (hx : x ∈ edgeEnds e) :
    x.2.val = e.1.2.val ∨ x.2.val = e.1.2.val + 1 := by
  have he' := mem_gAltVertEdges.mp he
  rcases mem_edgeEnds.mp hx with h | h
  · rw [h]
    exact Or.inl rfl
  · rw [h]
    exact Or.inr he'.2.1

/-! ### Sets of pairwise induced edges

The endpoint-freeness and non-adjacency requirements of the source are packaged as a
predicate on a finite set of oriented edges. Since `gAltEdges` only stores each
undirected edge once, "no edge connects the endpoints of two edges of `M`" is
expressed by forbidding both orientations in the ambient edge set; for the ambient
set `gAltEdges` this is equivalent to `¬ (gAltGraph W H).Adj` by
`gAltGraph_adj_iff_mem_or_mem`. -/

/-- **`M` is an induced matching inside `∂S`.** Every edge of `M` crosses the cut,
distinct edges of `M` have disjoint endpoints, and no edge of the ambient edge set
`E` joins an endpoint of one edge of `M` to an endpoint of another. -/
def IsInducedMatching {W H : ℕ} (E : Finset (GridEdge W H)) (S : Finset (GridV W H))
    (M : Finset (GridEdge W H)) : Prop :=
  M ⊆ cutCrossingEdges E S ∧
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (edgeEnds e) (edgeEnds f) ∧
      ∀ x ∈ edgeEnds e, ∀ y ∈ edgeEnds f, (x, y) ∉ E ∧ (y, x) ∉ E

/-! ### Splitting a finite set into classes

Both halves of the extraction choose, among a finite family of candidate subsets, one
that is at least one `#classes`-th of the whole set. The counting lemma below is the
only pigeonhole step. -/

/-- **Pigeonhole for a class map.** Some class of the map `cls` on `T` has at least a
`1/#classes` fraction of `T`, in the exact form `#classes * |class| ≥ |T|`. -/
lemma exists_class_mul_card_ge {ι α : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [DecidableEq α] (T : Finset α) (cls : α → ι) :
    ∃ i, Fintype.card ι * (T.filter (fun a => cls a = i)).card ≥ T.card := by
  classical
  have hfib : T.card = ∑ i : ι, (T.filter (fun a => cls a = i)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := cls) (t := Finset.univ)
      (fun x _ => Finset.mem_univ (cls x))]
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun i => (T.filter (fun a => cls a = i)).card)
    ⟨Classical.arbitrary ι, Finset.mem_univ _⟩
  refine ⟨i, ?_⟩
  have hle : ∑ j : ι, (T.filter (fun a => cls a = j)).card ≤
      ∑ _j : ι, (T.filter (fun a => cls a = i)).card :=
    Finset.sum_le_sum (fun j _ => hi j (Finset.mem_univ j))
  have hconst : ∑ _j : ι, (T.filter (fun a => cls a = i)).card =
      Fintype.card ι * (T.filter (fun a => cls a = i)).card := by
    simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  omega

/-! ### The horizontal choice

Horizontal crossing edges are classified by the parity of their row and the residue
of their left column modulo three. Inside one class, two distinct edges in the same
row have left columns at distance at least three, hence disjoint endpoint sets and
no `G_alt` edge between them; two edges in rows of the same parity but different
rows have rows at distance at least two, so again nothing joins them. -/

/-- The row parity of a horizontal edge (the row common to its endpoints). -/
def rowParity {W H : ℕ} (e : GridEdge W H) : Fin 2 :=
  ⟨e.1.2.val % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The residue class of the left column of a horizontal edge modulo three. -/
def colModThree {W H : ℕ} (e : GridEdge W H) : Fin 3 :=
  ⟨e.1.1.val % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The column parity of a vertical edge (the column common to its endpoints). -/
def colParity {W H : ℕ} (e : GridEdge W H) : Fin 2 :=
  ⟨e.1.1.val % 2, Nat.mod_lt _ (by norm_num)⟩

/-- **One class of horizontal crossing edges**: row parity and left-column residue
modulo three. -/
def horizMatching {W H : ℕ} (S : Finset (GridV W H)) (i : Fin 2 × Fin 3) :
    Finset (GridEdge W H) :=
  (crossingHorizEdges S).filter (fun e => (rowParity e, colModThree e) = i)

/-- **One class of vertical crossing edges**: the parity of the column. -/
def vertMatching {W H : ℕ} (S : Finset (GridV W H)) (j : Fin 2) :
    Finset (GridEdge W H) :=
  (crossingVertEdges S).filter (fun e => colParity e = j)

/-- **Each class of horizontal crossing edges is an induced matching.** -/
theorem horizMatching_isInduced {W H : ℕ} (S : Finset (GridV W H))
    (i : Fin 2 × Fin 3) :
    IsInducedMatching (gAltEdges W H) S (horizMatching S i) := by
  constructor
  · intro e he
    have hec := (Finset.mem_filter.mp he).1
    have heH : e ∈ gAltHorizEdges W H := (Finset.mem_filter.mp hec).1
    have hcross := (Finset.mem_filter.mp hec).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inl heH), hcross⟩
  · intro e he f hf hne
    have hectx := (Finset.mem_filter.mp he).1
    have hfctx := (Finset.mem_filter.mp hf).1
    have heH : e ∈ gAltHorizEdges W H := (Finset.mem_filter.mp hectx).1
    have hfH : f ∈ gAltHorizEdges W H := (Finset.mem_filter.mp hfctx).1
    have hcls : (rowParity e, colModThree e) = (rowParity f, colModThree f) :=
      ((Finset.mem_filter.mp he).2).trans ((Finset.mem_filter.mp hf).2).symm
    have hrowpar : e.1.2.val % 2 = f.1.2.val % 2 :=
      congrArg Fin.val (congrArg Prod.fst hcls)
    have hcolmod : e.1.1.val % 3 = f.1.1.val % 3 :=
      congrArg Fin.val (congrArg Prod.snd hcls)
    by_cases hrow : e.1.2 = f.1.2
    · -- same row: left columns are far apart
      have hcolne : e.1.1 ≠ f.1.1 := by
        intro hcc
        exact hne (gAltHorizEdges_eq_of_fst heH hfH (Prod.ext hcc hrow))
      have hcolneval : e.1.1.val ≠ f.1.1.val := fun h => hcolne (Fin.ext h)
      have hfar : e.1.1.val + 3 ≤ f.1.1.val ∨ f.1.1.val + 3 ≤ e.1.1.val := by omega
      constructor
      · rw [Finset.disjoint_left]
        intro x hx hxf
        have hxcol := col_eq_or_succ_of_mem_edgeEnds_horiz heH hx
        have hfcol := col_eq_or_succ_of_mem_edgeEnds_horiz hfH hxf
        omega
      · intro x hx y hy
        have hxcol := col_eq_or_succ_of_mem_edgeEnds_horiz heH hx
        have hycol := col_eq_or_succ_of_mem_edgeEnds_horiz hfH hy
        have hxfar : x.1.val + 1 < y.1.val ∨ y.1.val + 1 < x.1.val := by
          rcases hfar with h | h <;> omega
        exact ⟨fun hxy => not_gAltAdj_of_col_far hxfar (gAltAdj_of_mem_gAltEdges hxy),
          fun hyx => not_gAltAdj_of_col_far hxfar.symm (gAltAdj_of_mem_gAltEdges hyx)⟩
    · -- different rows of the same parity: the rows are far apart
      have hrowneval : e.1.2.val ≠ f.1.2.val := fun h => hrow (Fin.ext h)
      have hfar : e.1.2.val + 2 ≤ f.1.2.val ∨ f.1.2.val + 2 ≤ e.1.2.val := by omega
      constructor
      · rw [Finset.disjoint_left]
        intro x hx hxf
        have hxr := row_eq_of_mem_edgeEnds_horiz heH hx
        have hfr := row_eq_of_mem_edgeEnds_horiz hfH hxf
        exact hrow (hxr.symm.trans hfr)
      · intro x hx y hy
        have hxr := congrArg Fin.val (row_eq_of_mem_edgeEnds_horiz heH hx)
        have hyr := congrArg Fin.val (row_eq_of_mem_edgeEnds_horiz hfH hy)
        have hxfar : x.2.val + 1 < y.2.val ∨ y.2.val + 1 < x.2.val := by
          rcases hfar with h | h <;> omega
        exact ⟨fun hxy => not_gAltAdj_of_row_far hxfar (gAltAdj_of_mem_gAltEdges hxy),
          fun hyx => not_gAltAdj_of_row_far hxfar.symm (gAltAdj_of_mem_gAltEdges hyx)⟩

/-- **Each class of vertical crossing edges is an induced matching.** Inside one
column consecutive `V_alt` edges sit two rows apart; the only vertex pair at distance
one between the endpoint sets of two such edges is the downward `V_alt` step, which
fails the parity condition. Columns of one parity differ by at least two and no
horizontal edge joins them. -/
theorem vertMatching_isInduced {W H : ℕ} (S : Finset (GridV W H)) (j : Fin 2) :
    IsInducedMatching (gAltEdges W H) S (vertMatching S j) := by
  constructor
  · intro e he
    have hec := (Finset.mem_filter.mp he).1
    have heV : e ∈ gAltVertEdges W H := (Finset.mem_filter.mp hec).1
    have hcross := (Finset.mem_filter.mp hec).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr heV), hcross⟩
  · intro e he f hf hne
    have hectx := (Finset.mem_filter.mp he).1
    have hfctx := (Finset.mem_filter.mp hf).1
    have heV : e ∈ gAltVertEdges W H := (Finset.mem_filter.mp hectx).1
    have hfV : f ∈ gAltVertEdges W H := (Finset.mem_filter.mp hfctx).1
    have he' := mem_gAltVertEdges.mp heV
    have hf' := mem_gAltVertEdges.mp hfV
    have hcls : colParity e = colParity f :=
      ((Finset.mem_filter.mp he).2).trans ((Finset.mem_filter.mp hf).2).symm
    have hcolpar : e.1.1.val % 2 = f.1.1.val % 2 := congrArg Fin.val hcls
    by_cases hcol : e.1.1 = f.1.1
    · -- same column: the two edges sit at least two rows apart
      have hcolval : e.1.1.val = f.1.1.val := congrArg Fin.val hcol
      have hrowne : e.1.2 ≠ f.1.2 := by
        intro hrr
        exact hne (gAltVertEdges_eq_of_fst heV hfV (Prod.ext hcol hrr))
      have hrowneval : e.1.2.val ≠ f.1.2.val := fun h => hrowne (Fin.ext h)
      have hpar : e.1.2.val % 2 = f.1.2.val % 2 := by omega
      have hfar : e.1.2.val + 2 ≤ f.1.2.val ∨ f.1.2.val + 2 ≤ e.1.2.val := by omega
      constructor
      · rw [Finset.disjoint_left]
        intro x hx hxf
        have hxr := row_eq_or_succ_of_mem_edgeEnds_vert heV hx
        have hfr := row_eq_or_succ_of_mem_edgeEnds_vert hfV hxf
        omega
      · intro x hx y hy
        have hxcolfin := col_eq_of_mem_edgeEnds_vert heV hx
        have hycolfin := col_eq_of_mem_edgeEnds_vert hfV hy
        have hxcolval : x.1.val = e.1.1.val := congrArg Fin.val hxcolfin
        have hycolval : y.1.val = f.1.1.val := congrArg Fin.val hycolfin
        have hxr := row_eq_or_succ_of_mem_edgeEnds_vert heV hx
        have hyr := row_eq_or_succ_of_mem_edgeEnds_vert hfV hy
        have hsamecol : x.1 = y.1 := by rw [hxcolfin, hycolfin, hcol]
        constructor
        · intro hxy
          have hadj : gAltAdj W H x y := gAltAdj_of_mem_gAltEdges hxy
          rcases hadj with h1 | h2 | h3
          · exact h1.2.2 (by rw [hsamecol])
          · obtain ⟨-, hstep, hxp⟩ := h2
            have hxp' : (e.1.1.val + x.2.val) % 2 = 0 := by
              simpa [hxcolval] using hxp
            have hodd : (e.1.1.val + x.2.val) % 2 = 1 := by omega
            omega
          · exact h3.2.2 (by rw [hsamecol])
        · intro hyx
          have hadj : gAltAdj W H y x := gAltAdj_of_mem_gAltEdges hyx
          rcases hadj with h1 | h2 | h3
          · exact h1.2.2 (by rw [hsamecol])
          · obtain ⟨-, hstep, hyp⟩ := h2
            have hyp' : (f.1.1.val + y.2.val) % 2 = 0 := by
              simpa [hycolval] using hyp
            have hodd : (f.1.1.val + y.2.val) % 2 = 1 := by omega
            omega
          · exact h3.2.2 (by rw [hsamecol])
    · -- different columns of the same parity: at distance at least two
      have hcolneval : e.1.1.val ≠ f.1.1.val := fun h => hcol (Fin.ext h)
      have hfar : e.1.1.val + 2 ≤ f.1.1.val ∨ f.1.1.val + 2 ≤ e.1.1.val := by omega
      constructor
      · rw [Finset.disjoint_left]
        intro x hx hxf
        have hxcolfin := col_eq_of_mem_edgeEnds_vert heV hx
        have hfcolfin := col_eq_of_mem_edgeEnds_vert hfV hxf
        exact hcol (hxcolfin.symm.trans hfcolfin)
      · intro x hx y hy
        have hxcolval : x.1.val = e.1.1.val :=
          congrArg Fin.val (col_eq_of_mem_edgeEnds_vert heV hx)
        have hycolval : y.1.val = f.1.1.val :=
          congrArg Fin.val (col_eq_of_mem_edgeEnds_vert hfV hy)
        have hxfar : x.1.val + 1 < y.1.val ∨ y.1.val + 1 < x.1.val := by
          rcases hfar with h | h <;> omega
        exact ⟨fun hxy => not_gAltAdj_of_col_far hxfar (gAltAdj_of_mem_gAltEdges hxy),
          fun hyx => not_gAltAdj_of_col_far hxfar.symm (gAltAdj_of_mem_gAltEdges hyx)⟩

/-! ### The size of the chosen matchings -/

/-- **Some horizontal class carries at least a sixth of the horizontal crossing
edges.** -/
theorem exists_horiz_matching_card {W H : ℕ} (S : Finset (GridV W H)) :
    ∃ i : Fin 2 × Fin 3, 6 * (horizMatching S i).card ≥ EH S := by
  obtain ⟨i, hi⟩ := exists_class_mul_card_ge (crossingHorizEdges S)
    (fun e => (rowParity e, colModThree e))
  refine ⟨i, ?_⟩
  have hc : Fintype.card (Fin 2 × Fin 3) = 6 := by simp
  rw [hc] at hi
  exact hi

/-- **Some vertical class carries at least half of the vertical crossing edges.** -/
theorem exists_vert_matching_card {W H : ℕ} (S : Finset (GridV W H)) :
    ∃ j : Fin 2, 2 * (vertMatching S j).card ≥ EV S := by
  obtain ⟨j, hj⟩ := exists_class_mul_card_ge (crossingVertEdges S) (fun e => colParity e)
  refine ⟨j, ?_⟩
  have hc : Fintype.card (Fin 2) = 2 := by simp
  rw [hc] at hj
  exact hj

/-- **The horizontal part of P9.82**: there is an induced matching of horizontal
crossing edges of size at least `E_H/6`. -/
theorem exists_horiz_matching {W H : ℕ} (S : Finset (GridV W H)) :
    ∃ i : Fin 2 × Fin 3,
      IsInducedMatching (gAltEdges W H) S (horizMatching S i) ∧
        6 * (horizMatching S i).card ≥ EH S := by
  obtain ⟨i, hi⟩ := exists_horiz_matching_card S
  exact ⟨i, horizMatching_isInduced S i, hi⟩

/-- **The vertical part of P9.82**: there is an induced matching of vertical
crossing edges of size at least `E_V/2`. -/
theorem exists_vert_matching {W H : ℕ} (S : Finset (GridV W H)) :
    ∃ j : Fin 2,
      IsInducedMatching (gAltEdges W H) S (vertMatching S j) ∧
        2 * (vertMatching S j).card ≥ EV S := by
  obtain ⟨j, hj⟩ := exists_vert_matching_card S
  exact ⟨j, vertMatching_isInduced S j, hj⟩

/-- **Lemma P9.82 (source document P26-3.1), induced matching extraction.** For every
vertex subset `S` of the `W × H` grid there is an induced matching `M` of `G_alt`
whose edges all cross the cut `S | Sᶜ` and whose size satisfies `12 |M| ≥ E(S)`,
where `E(S)` is the number of crossing edges.

The larger of the horizontal and the vertical construction is used: if `E_V ≥ E_H`
the vertical one gives `12 |M| ≥ 6 E_V ≥ E_H + E_V`, otherwise the horizontal one
gives `12 |M| ≥ 2 E_H ≥ E_H + E_V`. -/
theorem exists_induced_matching_ge_div_twelve (W H : ℕ) (S : Finset (GridV W H)) :
    ∃ M : Finset (GridEdge W H),
      IsInducedMatching (gAltEdges W H) S M ∧
        12 * M.card ≥ (cutCrossingEdges (gAltEdges W H) S).card := by
  obtain ⟨i, hi⟩ := exists_horiz_matching_card S
  obtain ⟨j, hj⟩ := exists_vert_matching_card S
  have hE := crossingEdges_gAltEdges_card S
  by_cases hle : EH S ≤ EV S
  · refine ⟨vertMatching S j, vertMatching_isInduced S j, ?_⟩
    omega
  · have hlt : EV S < EH S := by omega
    refine ⟨horizMatching S i, horizMatching_isInduced S i, ?_⟩
    omega

/-! ### Sanity checks on a small grid

On `2 × 2` with `S = {(0,0)}` the cut consists of the horizontal edge
`(0,0) — (1,0)` and the `V_alt` edge `(0,0) — (0,1)`, so `E = 2` and the bound
`12 |M| ≥ 2` is met by a single edge. -/

example : (cutCrossingEdges (gAltEdges 2 2) ({(0, 0)} : Finset (GridV 2 2))).card = 2 := by
  decide

example : EH ({(0, 0)} : Finset (GridV 2 2)) = 1 := by
  decide

example : EV ({(0, 0)} : Finset (GridV 2 2)) = 1 := by
  decide

/-- The extraction applies to every cut of a small grid. -/
example (S : Finset (GridV 3 3)) :
    ∃ M : Finset (GridEdge 3 3),
      IsInducedMatching (gAltEdges 3 3) S M ∧
        12 * M.card ≥ (cutCrossingEdges (gAltEdges 3 3) S).card :=
  exists_induced_matching_ge_div_twelve 3 3 S

end QuantumComplexityTheory.Shallow2DBoundary
