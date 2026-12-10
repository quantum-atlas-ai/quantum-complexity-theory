import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Relation
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.CutRankCounterexample

/-!

# shallow-2d formalization: cut-rank -- zero threshold, complement symmetry, submodularity

the research draft, §2.2, Proposition
P34-2 reads the rank-`≤ r` condition of the diagonal subfamily as a level set of
the graph **cut-rank** `ρ(S) = rk_{𝔽₂} Γ_eff[S, Sᶜ]` of the effective
`CZ`-edge graph. This file formalizes the **graph-theoretic** base point of that
reading, P34-2(2), for a general finite vertex type:

* `NoCrossing G S` — no edge of `G` crosses the partition `S | Sᶜ`, i.e. every
  listed edge has both endpoints on the same side;
* `GraphReach G u v` — reachability in the undirected graph `G`, the reflexive
  transitive closure of the symmetric adjacency `GraphAdj G`;
* `component G u = {v | GraphReach G u v}` — the connected component of `u`;
* `ComponentsUnion G S` — `S` is a union of connected components, written as the
  fixed-point condition `∀ v, v ∈ S ↔ ∃ u ∈ S, GraphReach G u v`.

Main results, in the order of the task:

* `graphCutRank_eq_zero_iff` — **`ρ(S) = 0 ↔ NoCrossing G S`**, via
  `cutMat_eq_zero_iff` (the cut matrix vanishes iff no edge crosses) and the
  auxiliary `matrix_eq_zero_of_rank_eq_zero`;
* `noCrossing_iff_union_components` — **`NoCrossing G S ↔ S` is a union of
  components**, in the `ComponentsUnion` form;
* `componentsUnion_iff_biUnion` and `noCrossing_iff_biUnion_components` — the
  same statement in the literal `S = ⋃ u ∈ S, component G u` form
  (`S.biUnion (component G) = S`);
* `graphCutRank_eq_zero_iff_biUnion_components` — the two halves combined:
  `ρ(S) = 0 ↔ S = ⋃ u ∈ S, component G u`.

Complementary facts:

* `noCrossing_component` — every connected component is a no-crossing set, hence
  the no-crossing sets are exactly the unions of components
  (`componentsUnion_component`);
* `noCrossing_empty`, `noCrossing_univ` — the two trivial members;
* `reach_twoEdge_zero_one` and `not_noCrossing_twoEdge_singleton_zero` — on the
  two-edge graph of `CutRankCounterexample.lean`, `{0}` is **not** a union of
  components, since `0` and `1` are joined by an edge; this is the graph-level
  counterpart of `graphCutRank_singleton_zero` (`ρ({0}) = 1`) there;
* `noCrossing_matchingGraph_iff` — on the general matching graph `G_k`, the
  no-crossing sets are exactly those that keep every edge entirely inside or
  entirely outside: `∀ i, (2i ∈ S ↔ 2i+1 ∈ S)`.

Symmetry under complementation (P34-2(1), supplement):

* `graphCutRank_compl` — **`ρ(S) = ρ(Sᶜ)`**, for the same `G`; the proof takes the
  transpose of the cut matrix (`cutMat_compl_reindex`, `Matrix.rank_transpose`) and
  reindexes along `Sᶜᶜ = S` (`complComplEquiv`, `Matrix.rank_reindex`). No
  symmetrization of `G` is needed: `GraphAdj` already reads `G` as an undirected
  graph (`graphAdj_comm`), which is exactly the symmetry the transpose argument
  consumes;
* `graphCutRank_compl_compl` — the derived `ρ(Sᶜᶜ) = ρ(S)`.

Submodularity (P34-2(1), supplement):

* `Submodular ρ` — the set-function inequality `ρ S + ρ T ≥ ρ (S ∩ T) + ρ (S ∪ T)`;
* `matchingCutEdges k S` — the set of edge indices of `G_k` whose endpoints are split
  by `S | Sᶜ`; `graphCutRank_matchingGraph` computes **`ρ(S)` as the number of
  crossing edges**, from an identity submatrix (`cutMat_matchingGraph_cut_submatrix`,
  lower bound) and a support bound on the nonzero rows
  (`Matrix.rank_le_card_of_support_subset`, upper bound);
* `submodular_graphCutRank_matchingGraph` — **`ρ` is submodular on every `G_k`**,
  reduced to the pointwise boolean inequality `x + y ≥ (x ∧ y) + (x ∨ y)` on the two
  endpoint bits of each edge (`card_matchingCutEdges_submodular`);
* `submodular_graphCutRank_twoEdgeGraph`, `submodular_graphCutRank_threeEdgeGraph` —
  the two concrete graphs, since `twoEdgeGraph = G_1` and `threeEdgeGraph = G_2`;
* `submodular_twoEdgeGraph_exhaustive`, `submodular_threeEdgeGraph_exhaustive` —
  independent exhaustive `decide` checks of the inequality on all `2^4 × 2^4 = 256`
  resp. `2^6 × 2^6 = 4096` pairs of cuts of the two concrete graphs, with `ρ` rewritten
  to the (computable) crossing-edge count;
* `finrank_sup_map_submodular` — the abstract linear-algebra lemma behind the general
  case: for an endomorphism `A` of a finite-dimensional vector space, the subspace
  function `W ↦ dim (W + AW)` is submodular;
* `graphCutRank_add_card_compl` — **`ρ(S) + |Sᶜ| = dim (A 𝔽₂^{Sᶜ} + 𝔽₂^{Sᶜ})`**, where
  `A` is the linear map of the adjacency matrix (`adjMat`); this is rank-nullity for
  the projection onto the `S`-coordinates restricted to `cutSup G S`, whose range is
  the column space of the cut matrix (`map_restrictMap_cutSup`, dimension `ρ(S)`) and
  whose kernel is `𝔽₂^{Sᶜ}` (`kerCompEquiv`, dimension `|Sᶜ|`);
* `graphCutRank_submodular` — **P34-2(1) for an arbitrary finite undirected graph**:
  `Submodular (fun S => graphCutRank G S)`. Since `(S ∩ T)ᶜ = Sᶜ ∪ Tᶜ`,
  `(S ∪ T)ᶜ = Sᶜ ∩ Tᶜ`, `𝔽₂^{Sᶜ} + 𝔽₂^{Tᶜ} = 𝔽₂^{Sᶜ ∪ Tᶜ}`,
  `𝔽₂^{Sᶜ} ∩ 𝔽₂^{Tᶜ} = 𝔽₂^{Sᶜ ∩ Tᶜ}` and `|Sᶜ| + |Tᶜ| = |(S ∩ T)ᶜ| + |(S ∪ T)ᶜ|`,
  the abstract lemma transfers to `ρ`.

Modeling notes. `G` is read as an undirected graph through `GraphAdj`, which
accepts either orientation, so a listed pair `(u,v)` is an edge regardless of
which direction is stored; `NoCrossing` quantifies over the **listed** pairs and
therefore also covers the reversed orientation. Both `S` and `Sᶜ` are `Finset`s
(`Sᶜ = univ \ S`), matching `cutMat` from `CutRankCounterexample.lean`. The
reachability relation is called `GraphReach` rather than `Reach` because
`EffectiveGraph.lean` already declares a `Reach` (its grid-specific reachability)
in the same namespace, and both modules are compiled in the same library.

Scope. This is the graph-level statement only. Nothing about state amplitudes or
`rank B_S = 2^{ρ(S)}` (P30-3) is claimed here, and the counterexample side of
P34-2(3) lives in `CutRankCounterexample.lean`. The complement symmetry
`graphCutRank_compl` is unconditional, and submodularity `graphCutRank_submodular`
now holds for an arbitrary finite undirected graph; the matching-graph computations
above remain as independent concrete instances. Still unproved on the graph side is
an arbitrary-graph characterisation of the level sets `ρ ≤ k`, and on the state side
the identity `rank B_S = 2^{ρ(S)}`; P34-2 as a whole is therefore not complete.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open Matrix
open Classical
open Module

noncomputable section

/-! ### No edge crosses the cut -/

section GraphBasics

variable {α : Type*}

/-- **No edge of `G` crosses the cut `S | Sᶜ`**: every listed pair has both
endpoints on the same side of the partition. Reading `G` as an undirected graph
(`GraphAdj` accepts either orientation), this is the graph-theoretic
"`S` crosses no edge" condition. -/
def NoCrossing (G : Finset (α × α)) (S : Finset α) : Prop :=
  ∀ e ∈ G, (e.1 ∈ S ↔ e.2 ∈ S)

/-- `v` is reachable from `u` in the undirected graph `G`: the reflexive
transitive closure of the symmetric adjacency `GraphAdj G`. -/
def GraphReach (G : Finset (α × α)) (u v : α) : Prop :=
  Relation.ReflTransGen (GraphAdj G) u v

/-- Every vertex is reachable from itself. -/
theorem reach_refl (G : Finset (α × α)) (u : α) : GraphReach G u u :=
  Relation.ReflTransGen.refl

/-- A single edge gives reachability. -/
theorem reach_of_graphAdj {G : Finset (α × α)} {u v : α} (h : GraphAdj G u v) :
    GraphReach G u v :=
  Relation.ReflTransGen.single h

/-- Reachability is preserved by adjoining one more edge. -/
theorem reach_tail {G : Finset (α × α)} {u a b : α} (h : GraphReach G u a)
    (hab : GraphAdj G a b) : GraphReach G u b :=
  Relation.ReflTransGen.tail h hab

/-- Reachability is transitive. -/
theorem reach_trans {G : Finset (α × α)} {u v w : α} (huv : GraphReach G u v)
    (hvw : GraphReach G v w) : GraphReach G u w :=
  Relation.ReflTransGen.trans huv hvw

/-- **`S` is a union of connected components**, written as a fixed-point
condition: every vertex of `S` is inside `S` together with all vertices reachable
from it. Equivalently, `S = ⋃ u ∈ S, component G u`. -/
def ComponentsUnion (G : Finset (α × α)) (S : Finset α) : Prop :=
  ∀ v, v ∈ S ↔ ∃ u ∈ S, GraphReach G u v

/-- Walking along an edge preserves membership in a no-crossing set. -/
theorem mem_of_reach_of_noCrossing {G : Finset (α × α)} {S : Finset α}
    (h : NoCrossing G S) {u v : α} (hu : u ∈ S) (hr : GraphReach G u v) : v ∈ S := by
  induction hr with
  | refl => exact hu
  | tail _ hbc ih =>
      rcases hbc with he | he
      · exact (h (_, _) he).mp ih
      · exact (h (_, _) he).symm.mp ih

/-- **A no-crossing set is a union of components**: everything reachable from a
vertex of `S` is itself in `S`. -/
theorem componentsUnion_of_noCrossing {G : Finset (α × α)} {S : Finset α}
    (h : NoCrossing G S) : ComponentsUnion G S := by
  intro v
  constructor
  · intro hv
    exact ⟨v, hv, reach_refl G v⟩
  · rintro ⟨u, hu, hreach⟩
    exact mem_of_reach_of_noCrossing h hu hreach

/-- **A union of components crosses no edge**: if `S` is closed under
reachability, then the two endpoints of any edge are on the same side. -/
theorem noCrossing_of_componentsUnion {G : Finset (α × α)} {S : Finset α}
    (h : ComponentsUnion G S) : NoCrossing G S := by
  intro e he
  constructor
  · intro h1
    exact (h e.2).mpr ⟨e.1, h1, reach_of_graphAdj (Or.inl he)⟩
  · intro h2
    exact (h e.1).mpr ⟨e.2, h2, reach_of_graphAdj (Or.inr he)⟩

/-- **P34-2(2), graph-level: `S` crosses no edge iff `S` is a union of connected
components.** -/
theorem noCrossing_iff_union_components (G : Finset (α × α)) (S : Finset α) :
    NoCrossing G S ↔ ComponentsUnion G S :=
  ⟨componentsUnion_of_noCrossing, noCrossing_of_componentsUnion⟩

/-- The empty cut crosses no edge. -/
theorem noCrossing_empty (G : Finset (α × α)) : NoCrossing G ∅ := by
  intro e he
  constructor <;> intro h <;> exact absurd h (Finset.notMem_empty _)

end GraphBasics

/-! ### The cut matrix vanishes exactly when no edge crosses -/

section MatrixZero

variable {m n : Type*} [Fintype m] [Fintype n]
variable {R : Type*} [Field R]

/-- A matrix over a field whose rank is zero is the zero matrix. This is the
contrapositive of `rank_pos_of_exists_ne` (from `CutRankCounterexample.lean`),
which says that a matrix with a nonzero entry has positive rank. -/
theorem matrix_eq_zero_of_rank_eq_zero {M : Matrix m n R} (h : M.rank = 0) :
    M = 0 := by
  by_contra hne
  have hex : ∃ i j, M i j ≠ 0 := by
    by_contra h'
    exact hne (by ext i j; exact not_not.mp fun hij => h' ⟨i, j, hij⟩)
  have hpos := rank_pos_of_exists_ne hex
  omega

end MatrixZero

section CutMatrix

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Entry formula for the cut matrix, as a `simp` lemma. -/
@[simp] lemma cutMat_apply (G : Finset (α × α)) (S : Finset α)
    (u : ↥S) (v : ↥Sᶜ) :
    cutMat G S u v = if GraphAdj G u.1 v.1 then 1 else 0 := rfl

/-- **The cut matrix vanishes iff no edge crosses the cut.** Each entry of
`cutMat G S` is `1` exactly at a crossing edge, so the matrix is zero precisely
when there are none. -/
theorem cutMat_eq_zero_iff (G : Finset (α × α)) (S : Finset α) :
    cutMat G S = 0 ↔ NoCrossing G S := by
  constructor
  · intro h e he
    constructor
    · intro h1
      by_contra h2
      have hmem : e.2 ∈ Sᶜ := Finset.mem_compl.mpr h2
      have hzero : cutMat G S ⟨e.1, h1⟩ ⟨e.2, hmem⟩ = 0 :=
        congrFun (congrFun h ⟨e.1, h1⟩) ⟨e.2, hmem⟩
      simp [cutMat, GraphAdj, he] at hzero
    · intro h2
      by_contra h1
      have hmem : e.1 ∈ Sᶜ := Finset.mem_compl.mpr h1
      have hzero : cutMat G S ⟨e.2, h2⟩ ⟨e.1, hmem⟩ = 0 :=
        congrFun (congrFun h ⟨e.2, h2⟩) ⟨e.1, hmem⟩
      simp [cutMat, GraphAdj, he] at hzero
  · intro h
    ext u v
    rw [Matrix.zero_apply, cutMat_apply]
    by_cases hadj : GraphAdj G u.1 v.1
    · rw [ite_eq_left hadj]
      rcases hadj with he | he
      · exact absurd ((h (u.1, v.1) he).mp u.2) (Finset.mem_compl.mp v.2)
      · exact absurd ((h (v.1, u.1) he).symm.mp u.2) (Finset.mem_compl.mp v.2)
    · rw [ite_eq_right hadj]

/-- **P34-2(2), graph-level, zero threshold: `ρ(S) = 0` iff no edge crosses the
cut `S | Sᶜ`.** -/
theorem graphCutRank_eq_zero_iff (G : Finset (α × α)) (S : Finset α) :
    graphCutRank G S = 0 ↔ NoCrossing G S := by
  constructor
  · intro h
    rw [← cutMat_eq_zero_iff]
    exact matrix_eq_zero_of_rank_eq_zero h
  · intro h
    rw [graphCutRank, (cutMat_eq_zero_iff G S).mpr h, Matrix.rank_zero]

/-- Positive cut-rank is the same as having a crossing edge. -/
theorem graphCutRank_pos_iff_not_noCrossing (G : Finset (α × α)) (S : Finset α) :
    0 < graphCutRank G S ↔ ¬ NoCrossing G S := by
  rw [Nat.pos_iff_ne_zero, ne_eq, graphCutRank_eq_zero_iff]

end CutMatrix

/-! ### Connected components -/

section Components

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The connected component of `u`**: the set of vertices reachable from `u`. -/
def component (G : Finset (α × α)) (u : α) : Finset α :=
  Finset.univ.filter (fun v => GraphReach G u v)

omit [DecidableEq α] in
lemma mem_component {G : Finset (α × α)} {u v : α} :
    v ∈ component G u ↔ GraphReach G u v := by
  simp [component]

omit [DecidableEq α] in
lemma component_self (G : Finset (α × α)) (u : α) : u ∈ component G u :=
  mem_component.mpr (reach_refl G u)

omit [DecidableEq α] in
/-- The full cut crosses no edge. -/
theorem noCrossing_univ (G : Finset (α × α)) : NoCrossing G Finset.univ := by
  intro e _
  simp

/-- `ComponentsUnion` is the same as the fixed-point equation
`S = ⋃ u ∈ S, component G u`. -/
theorem componentsUnion_iff_biUnion (G : Finset (α × α)) (S : Finset α) :
    ComponentsUnion G S ↔ S.biUnion (component G) = S := by
  constructor
  · intro h
    ext v
    rw [Finset.mem_biUnion]
    simp only [mem_component]
    exact (h v).symm
  · intro h v
    constructor
    · intro hv
      have hv' : v ∈ S.biUnion (component G) := by rw [h]; exact hv
      simpa only [mem_component] using Finset.mem_biUnion.mp hv'
    · intro hv
      have hv' : v ∈ S.biUnion (component G) :=
        Finset.mem_biUnion.mpr (by simpa only [mem_component] using hv)
      rwa [h] at hv'

/-- **`S` crosses no edge iff `S` is literally the union of the components of its
vertices**: `S = ⋃ u ∈ S, component G u`. -/
theorem noCrossing_iff_biUnion_components (G : Finset (α × α)) (S : Finset α) :
    NoCrossing G S ↔ S.biUnion (component G) = S :=
  (noCrossing_iff_union_components G S).trans (componentsUnion_iff_biUnion G S)

omit [DecidableEq α] in
/-- Each connected component crosses no edge. -/
theorem noCrossing_component (G : Finset (α × α)) (u : α) :
    NoCrossing G (component G u) := by
  intro e he
  constructor
  · intro h1
    exact mem_component.mpr (reach_tail (mem_component.mp h1) (Or.inl he))
  · intro h2
    exact mem_component.mpr (reach_tail (mem_component.mp h2) (Or.inr he))

omit [DecidableEq α] in
/-- Each connected component is a union of components. -/
theorem componentsUnion_component (G : Finset (α × α)) (u : α) :
    ComponentsUnion G (component G u) :=
  componentsUnion_of_noCrossing (noCrossing_component G u)

end Components

section CutRankComponents

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Combined form**: `ρ(S) = 0` iff `S` is the union of the components of its
vertices. -/
theorem graphCutRank_eq_zero_iff_biUnion_components (G : Finset (α × α))
    (S : Finset α) : graphCutRank G S = 0 ↔ S.biUnion (component G) = S :=
  (graphCutRank_eq_zero_iff G S).trans (noCrossing_iff_biUnion_components G S)

end CutRankComponents

/-! ### Concrete instances: the two-edge graph and the general matching graph -/

/-- On the two-edge graph, `0` reaches `1` in one step. -/
theorem reach_twoEdge_zero_one : GraphReach twoEdgeGraph (0 : Fin 4) 1 :=
  reach_of_graphAdj (Or.inl (by simp [twoEdgeGraph]))

/-- **`{0}` is not a union of components of the two-edge graph**: the component of
`0` also contains `1`, so no union of components can equal `{0}`. This is the
graph-level counterpart of `graphCutRank_singleton_zero` (`ρ({0}) = 1`) in
`CutRankCounterexample.lean`. -/
theorem not_noCrossing_twoEdge_singleton_zero :
    ¬ NoCrossing twoEdgeGraph ({0} : Finset (Fin 4)) := by
  rw [noCrossing_iff_union_components]
  intro h
  have h1 : (1 : Fin 4) ∈ ({0} : Finset (Fin 4)) :=
    (h 1).mpr ⟨0, by decide, reach_twoEdge_zero_one⟩
  exact absurd h1 (by decide)

/-- **The no-crossing sets of the matching graph are exactly the edge-complete
sets**: a set crosses no edge of `G_k` iff every edge `(2i, 2i+1)` has both
endpoints on the same side. -/
theorem noCrossing_matchingGraph_iff (k : ℕ) (S : Finset (Fin (2 * (k + 1)))) :
    NoCrossing (matchingGraph k) S ↔
      ∀ i : Fin (k + 1), (evenVertex k i ∈ S ↔ oddVertex k i ∈ S) := by
  constructor
  · intro h i
    exact h (evenVertex k i, oddVertex k i) (mem_matchingGraph.mpr ⟨i, rfl, rfl⟩)
  · intro h e he
    obtain ⟨i, h1, h2⟩ := mem_matchingGraph.mp he
    rw [← h1, ← h2]
    exact h i

/-- On the matching graph, `ρ(S) = 0` iff `S` is edge-complete. -/
theorem graphCutRank_matchingGraph_eq_zero_iff (k : ℕ)
    (S : Finset (Fin (2 * (k + 1)))) :
    graphCutRank (matchingGraph k) S = 0 ↔
      ∀ i : Fin (k + 1), (evenVertex k i ∈ S ↔ oddVertex k i ∈ S) :=
  (graphCutRank_eq_zero_iff _ _).trans (noCrossing_matchingGraph_iff k S)

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The double complement of a finset, read as an equivalence of vertex types. -/
def complComplEquiv (S : Finset α) : ↥S ≃ ↥(Sᶜᶜ) where
  toFun x := ⟨x.1, by simpa only [Finset.mem_compl, not_not] using x.2⟩
  invFun x := ⟨x.1, by simpa only [Finset.mem_compl, not_not] using x.2⟩
  left_inv x := rfl
  right_inv x := rfl

/-- The cut matrix of the complementary cut is the transpose of the cut matrix,
after reindexing along the identification `Sᶜᶜ = S`. -/
theorem cutMat_compl_reindex (G : Finset (α × α)) (S : Finset α) :
    cutMat G Sᶜ =
      (cutMat G S).transpose.reindex (Equiv.refl ↥(Sᶜ)) (complComplEquiv S) := by
  ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply, cutMat,
    Equiv.refl_symm, Equiv.coe_refl, id_eq, complComplEquiv]
  exact if_congr (graphAdj_comm G a.1 b.1) rfl rfl

/-- **The graph cut-rank is invariant under complementation.** -/
theorem graphCutRank_compl (G : Finset (α × α)) (S : Finset α) :
    graphCutRank G S = graphCutRank G Sᶜ := by
  unfold graphCutRank
  rw [cutMat_compl_reindex, Matrix.rank_reindex, Matrix.rank_transpose]

/-- Complementing twice returns the original cut-rank. -/
theorem graphCutRank_compl_compl (G : Finset (α × α)) (S : Finset α) :
    graphCutRank G Sᶜᶜ = graphCutRank G S :=
  (graphCutRank_compl G Sᶜ).symm.trans (graphCutRank_compl G S).symm

/-! ### Crossing edges of the matching graph -/

/-- `a` and `b` lie on opposite sides of the cut `S | Sᶜ`. -/
def CutCross (S : Finset α) (a b : α) : Prop :=
  (a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S)

variable {k : ℕ} {S : Finset (Fin (2 * (k + 1)))}

/-- The index set of the edges of the matching graph `G_k` that cross the cut. The
predicate is written out rather than routed through `CutCross` so that it comes with
a computable `Decidable` instance, which lets the concrete instances below be checked
by `decide`. -/
def matchingCutEdges (k : ℕ) (S : Finset (Fin (2 * (k + 1)))) : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun i =>
    (evenVertex k i ∈ S ∧ oddVertex k i ∉ S) ∨ (evenVertex k i ∉ S ∧ oddVertex k i ∈ S)

@[simp] lemma mem_matchingCutEdges {i : Fin (k + 1)} :
    i ∈ matchingCutEdges k S ↔ CutCross S (evenVertex k i) (oddVertex k i) := by
  simp [matchingCutEdges, CutCross]

/-- The `S`-side endpoint of the `i`-th edge, for a crossing edge. -/
def cutRow (k : ℕ) (S : Finset (Fin (2 * (k + 1)))) (i : ↥(matchingCutEdges k S)) : ↥S :=
  if h : evenVertex k i.1 ∈ S then ⟨evenVertex k i.1, h⟩
  else ⟨oddVertex k i.1, by
    rcases mem_matchingCutEdges.mp i.2 with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact absurd ha h
    · exact hb⟩

/-- The `Sᶜ`-side endpoint of the `i`-th edge, for a crossing edge. -/
def cutCol (k : ℕ) (S : Finset (Fin (2 * (k + 1)))) (i : ↥(matchingCutEdges k S)) : ↥Sᶜ :=
  if h : evenVertex k i.1 ∈ S then
    ⟨oddVertex k i.1, Finset.mem_compl.mpr (by
      rcases mem_matchingCutEdges.mp i.2 with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact hb
      · exact absurd h ha)⟩
  else ⟨evenVertex k i.1, Finset.mem_compl.mpr h⟩

lemma cutRow_val_of_mem {i : ↥(matchingCutEdges k S)} (h : evenVertex k i.1 ∈ S) :
    (cutRow k S i).1 = evenVertex k i.1 := by
  simp [cutRow, h]

lemma cutRow_val_of_notMem {i : ↥(matchingCutEdges k S)} (h : evenVertex k i.1 ∉ S) :
    (cutRow k S i).1 = oddVertex k i.1 := by
  simp [cutRow, h]

lemma cutCol_val_of_mem {i : ↥(matchingCutEdges k S)} (h : evenVertex k i.1 ∈ S) :
    (cutCol k S i).1 = oddVertex k i.1 := by
  simp [cutCol, h]

lemma cutCol_val_of_notMem {i : ↥(matchingCutEdges k S)} (h : evenVertex k i.1 ∉ S) :
    (cutCol k S i).1 = evenVertex k i.1 := by
  simp [cutCol, h]

/-! ### Adjacency in the matching graph -/

lemma graphAdj_matchingGraph_iff {u v : Fin (2 * (k + 1))} :
    GraphAdj (matchingGraph k) u v ↔
      ∃ i : Fin (k + 1), (u = evenVertex k i ∧ v = oddVertex k i) ∨
        (u = oddVertex k i ∧ v = evenVertex k i) := by
  constructor
  · rintro (h | h)
    · obtain ⟨i, h1, h2⟩ := mem_matchingGraph.mp h
      exact ⟨i, Or.inl ⟨h1.symm, h2.symm⟩⟩
    · obtain ⟨i, h1, h2⟩ := mem_matchingGraph.mp h
      exact ⟨i, Or.inr ⟨h2.symm, h1.symm⟩⟩
  · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl (by rw [h1, h2]; exact mem_matchingGraph.mpr ⟨i, rfl, rfl⟩)
    · exact Or.inr (by rw [h1, h2]; exact mem_matchingGraph.mpr ⟨i, rfl, rfl⟩)

lemma not_graphAdj_evenVertex_evenVertex (i j : Fin (k + 1)) :
    ¬ GraphAdj (matchingGraph k) (evenVertex k i) (evenVertex k j) := by
  rintro (h | h)
  · obtain ⟨t, _, h2⟩ := mem_matchingGraph.mp h
    exact evenVertex_ne_oddVertex k j t h2.symm
  · obtain ⟨t, _, h2⟩ := mem_matchingGraph.mp h
    exact evenVertex_ne_oddVertex k i t h2.symm

lemma not_graphAdj_oddVertex_oddVertex (i j : Fin (k + 1)) :
    ¬ GraphAdj (matchingGraph k) (oddVertex k i) (oddVertex k j) := by
  rintro (h | h)
  · obtain ⟨t, h1, _⟩ := mem_matchingGraph.mp h
    exact evenVertex_ne_oddVertex k t i h1
  · obtain ⟨t, h1, _⟩ := mem_matchingGraph.mp h
    exact evenVertex_ne_oddVertex k t j h1

lemma graphAdj_oddVertex_evenVertex (i j : Fin (k + 1)) :
    GraphAdj (matchingGraph k) (oddVertex k i) (evenVertex k j) ↔ i = j := by
  rw [graphAdj_comm, graphAdj_evenVertex_oddVertex, eq_comm]

/-! ### The cut-rank of a matching graph is the number of crossing edges -/

/-- Restricted to the two endpoints of each crossing edge and reindexed by the
edge index, the cut matrix of the matching graph is the identity. -/
theorem cutMat_matchingGraph_cut_submatrix (k : ℕ) (S : Finset (Fin (2 * (k + 1)))) :
    (cutMat (matchingGraph k) S).submatrix (cutRow k S) (cutCol k S) = 1 := by
  classical
  ext i j
  simp only [Matrix.submatrix_apply, cutMat, Matrix.one_apply]
  by_cases hi : evenVertex k i.1 ∈ S
  · by_cases hj : evenVertex k j.1 ∈ S
    · rw [cutRow_val_of_mem hi, cutCol_val_of_mem hj]
      exact if_congr ((graphAdj_evenVertex_oddVertex k i.1 j.1).trans Subtype.ext_iff.symm)
        rfl rfl
    · rw [cutRow_val_of_mem hi, cutCol_val_of_notMem hj,
        ite_eq_right (not_graphAdj_evenVertex_evenVertex i.1 j.1)]
      rw [ite_eq_right (fun hij : i = j => absurd (hij ▸ hi) hj)]
  · by_cases hj : evenVertex k j.1 ∈ S
    · rw [cutRow_val_of_notMem hi, cutCol_val_of_mem hj,
        ite_eq_right (not_graphAdj_oddVertex_oddVertex i.1 j.1)]
      rw [ite_eq_right (fun hij : i = j => (hij ▸ hi) hj)]
    · rw [cutRow_val_of_notMem hi, cutCol_val_of_notMem hj]
      exact if_congr ((graphAdj_oddVertex_evenVertex i.1 j.1).trans Subtype.ext_iff.symm)
        rfl rfl

/-- **Lower bound**: the crossing edges alone force the cut-rank. -/
theorem card_matchingCutEdges_le_graphCutRank (k : ℕ) (S : Finset (Fin (2 * (k + 1)))) :
    (matchingCutEdges k S).card ≤ graphCutRank (matchingGraph k) S := by
  classical
  calc (matchingCutEdges k S).card
      = (1 : Matrix ↥(matchingCutEdges k S) ↥(matchingCutEdges k S) (ZMod 2)).rank := by
        rw [Matrix.rank_one, Fintype.card_coe]
    _ = ((cutMat (matchingGraph k) S).submatrix (cutRow k S) (cutCol k S)).rank := by
        rw [cutMat_matchingGraph_cut_submatrix]
    _ ≤ (cutMat (matchingGraph k) S).rank := Matrix.rank_submatrix_le _ _ _
    _ = graphCutRank (matchingGraph k) S := rfl

/-- **Upper bound**: only the rows at crossing endpoints can be nonzero. -/
theorem graphCutRank_matchingGraph_le (k : ℕ) (S : Finset (Fin (2 * (k + 1)))) :
    graphCutRank (matchingGraph k) S ≤ (matchingCutEdges k S).card := by
  classical
  set s : Finset ↥S := (matchingCutEdges k S).attach.image (fun i => cutRow k S i) with hs
  have hsub : Function.support (cutMat (matchingGraph k) S).row ⊆ ↑s := by
    intro u hu
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hu
    simp only [Matrix.row_apply, cutMat] at hv
    have hadj : GraphAdj (matchingGraph k) u.1 v.1 := by
      by_contra h
      rw [ite_eq_right h] at hv
      exact hv rfl
    obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := graphAdj_matchingGraph_iff.mp hadj
    · have hi : i ∈ matchingCutEdges k S := by
        rw [mem_matchingCutEdges]
        exact Or.inl ⟨by rw [← h1]; exact u.2, by rw [← h2]; exact Finset.mem_compl.mp v.2⟩
      have hu' : cutRow k S ⟨i, hi⟩ = u := by
        apply Subtype.ext
        rw [cutRow_val_of_mem (by rw [← h1]; exact u.2)]
        exact h1.symm
      rw [Finset.mem_coe]
      exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, hu'⟩
    · have hi : i ∈ matchingCutEdges k S := by
        rw [mem_matchingCutEdges]
        exact Or.inr ⟨by rw [← h2]; exact Finset.mem_compl.mp v.2, by rw [← h1]; exact u.2⟩
      have hu' : cutRow k S ⟨i, hi⟩ = u := by
        apply Subtype.ext
        rw [cutRow_val_of_notMem (by rw [← h2]; exact Finset.mem_compl.mp v.2)]
        exact h1.symm
      rw [Finset.mem_coe]
      exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, hu'⟩
  calc graphCutRank (matchingGraph k) S = (cutMat (matchingGraph k) S).rank := rfl
    _ ≤ s.card := Matrix.rank_le_card_of_support_subset _ s hsub
    _ ≤ (matchingCutEdges k S).card := by
        rw [hs]
        calc ((matchingCutEdges k S).attach.image (fun i => cutRow k S i)).card
            ≤ (matchingCutEdges k S).attach.card := Finset.card_image_le
          _ = (matchingCutEdges k S).card := Finset.card_attach

/-- **The cut-rank of the matching graph is the number of crossing edges.** -/
theorem graphCutRank_matchingGraph (k : ℕ) (S : Finset (Fin (2 * (k + 1)))) :
    graphCutRank (matchingGraph k) S = (matchingCutEdges k S).card :=
  le_antisymm (graphCutRank_matchingGraph_le k S) (card_matchingCutEdges_le_graphCutRank k S)

/-! ### Submodularity of the cut-rank on matching graphs -/

/-- A set function `ρ : Finset α → ℕ` is **submodular** when
`ρ S + ρ T ≥ ρ (S ∩ T) + ρ (S ∪ T)` for all `S`, `T`. -/
def Submodular {α : Type*} [DecidableEq α] (ρ : Finset α → ℕ) : Prop :=
  ∀ S T : Finset α, ρ S + ρ T ≥ ρ (S ∩ T) + ρ (S ∪ T)

/-- **The crossing-edge count of a matching graph is submodular.** Each edge
contributes independently: for the two bits "is the even endpoint in the set" and
"is the odd endpoint in the set", the pointwise boolean inequality
`x + y ≥ (x ∧ y) + (x ∨ y)` for the crossing indicators holds, and the four
membership cases are discharged by `decide`-level case analysis. -/
theorem card_matchingCutEdges_submodular (k : ℕ) (S T : Finset (Fin (2 * (k + 1)))) :
    (matchingCutEdges k S).card + (matchingCutEdges k T).card ≥
      (matchingCutEdges k (S ∩ T)).card + (matchingCutEdges k (S ∪ T)).card := by
  classical
  simp only [matchingCutEdges]
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h1 : evenVertex k i ∈ S <;> by_cases h2 : oddVertex k i ∈ S
    <;> by_cases h3 : evenVertex k i ∈ T <;> by_cases h4 : oddVertex k i ∈ T
    <;> simp [h1, h2, h3, h4, Finset.mem_inter, Finset.mem_union]

/-- **The cut-rank is submodular on every matching graph `G_k`.** -/
theorem submodular_graphCutRank_matchingGraph (k : ℕ) :
    Submodular (fun S : Finset (Fin (2 * (k + 1))) => graphCutRank (matchingGraph k) S) := by
  intro S T
  simp only [graphCutRank_matchingGraph]
  exact card_matchingCutEdges_submodular k S T

/-- The four-vertex two-edge graph is `G_1`. -/
theorem twoEdgeGraph_eq_matchingGraph_one : twoEdgeGraph = matchingGraph 1 := by decide

/-- The six-vertex three-edge graph is `G_2`. -/
theorem threeEdgeGraph_eq_matchingGraph_two : threeEdgeGraph = matchingGraph 2 := by decide

/-- **Submodularity on the two-edge graph** (`G_1`). -/
theorem submodular_graphCutRank_twoEdgeGraph :
    Submodular (fun S : Finset (Fin 4) => graphCutRank twoEdgeGraph S) := by
  rw [twoEdgeGraph_eq_matchingGraph_one]
  exact submodular_graphCutRank_matchingGraph 1

/-- **Submodularity on the three-edge graph** (`G_2`). -/
theorem submodular_graphCutRank_threeEdgeGraph :
    Submodular (fun S : Finset (Fin 6) => graphCutRank threeEdgeGraph S) := by
  rw [threeEdgeGraph_eq_matchingGraph_two]
  exact submodular_graphCutRank_matchingGraph 2

/-- **Exhaustive check on the two-edge graph**: the submodularity inequality holds
for all `2^4 × 2^4 = 256` pairs of cuts, verified by `decide` after rewriting the
cut-rank to the crossing-edge count. -/
theorem submodular_twoEdgeGraph_exhaustive :
    ∀ S T : Finset (Fin 4),
      graphCutRank twoEdgeGraph S + graphCutRank twoEdgeGraph T ≥
        graphCutRank twoEdgeGraph (S ∩ T) + graphCutRank twoEdgeGraph (S ∪ T) := by
  have h : ∀ S : Finset (Fin 4), graphCutRank twoEdgeGraph S = (matchingCutEdges 1 S).card := by
    intro S
    rw [twoEdgeGraph_eq_matchingGraph_one]
    exact graphCutRank_matchingGraph 1 S
  simp only [h]
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- **Exhaustive check on the three-edge graph**: all `2^6 × 2^6 = 4096` pairs of
cuts. -/
theorem submodular_threeEdgeGraph_exhaustive :
    ∀ S T : Finset (Fin 6),
      graphCutRank threeEdgeGraph S + graphCutRank threeEdgeGraph T ≥
        graphCutRank threeEdgeGraph (S ∩ T) + graphCutRank threeEdgeGraph (S ∪ T) := by
  have h : ∀ S : Finset (Fin 6), graphCutRank threeEdgeGraph S = (matchingCutEdges 2 S).card := by
    intro S
    rw [threeEdgeGraph_eq_matchingGraph_two]
    exact graphCutRank_matchingGraph 2 S
  simp only [h]
  decide

/-! ### Submodularity of the cut-rank of an arbitrary graph

The remaining item of P34-2(1) is submodularity of `ρ` for an **arbitrary** finite
undirected graph, not only for the matching graphs `G_k`. The route is:

* `finrank_sup_map_submodular` — for any endomorphism `A` of a finite-dimensional
  vector space, the subspace function `W ↦ dim (W + AW)` is submodular. The proof is
  the short linear-algebra argument: with `X = U + AU` and `Y = U' + AU'` one has
  `dim X + dim Y = dim (X + Y) + dim (X ∩ Y)`, while `X + Y = (U + U') + A(U + U')`
  and `(U ∩ U') + A(U ∩ U') ≤ X ∩ Y`; monotonicity of `finrank` finishes.
* `graphCutRank_add_card_compl` — `ρ(S) + |Sᶜ| = dim (𝔽₂^{Sᶜ} + A 𝔽₂^{Sᶜ})`, where
  `A` is the linear map of the adjacency matrix `adjMat G`. This is rank-nullity for
  the projection onto the `S`-coordinates restricted to `𝔽₂^{Sᶜ} + A 𝔽₂^{Sᶜ}`: the
  range is the column space of `cutMat G S` (dimension `ρ(S)`) and the kernel is
  `𝔽₂^{Sᶜ}` (dimension `|Sᶜ|`).
* `graphCutRank_submodular` — **P34-2(1) for an arbitrary finite undirected graph**:
  `ρ(S) + ρ(T) ≥ ρ(S ∩ T) + ρ(S ∪ T)`. Indeed `(S ∩ T)ᶜ = Sᶜ ∪ Tᶜ` and
  `(S ∪ T)ᶜ = Sᶜ ∩ Tᶜ`, and `|Sᶜ| + |Tᶜ| = |(S ∩ T)ᶜ| + |(S ∪ T)ᶜ|`, so
  submodularity of `W ↦ dim (W + AW)` transfers to `ρ`.

Nothing about state amplitudes (`rank B_S = 2^{ρ(S)}`, P30-3) is claimed. -/

section SubmodularGeneral

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

omit [Fintype α] [DecidableEq α] in
/-- **`W ↦ finrank (W ⊔ A W)` is submodular.** For any endomorphism `A` of a
finite-dimensional vector space, the map `W ↦ dim (W + AW)` on subspaces is
submodular. The proof writes `X = U + AU`, `Y = U' + AU'`, uses
`dim X + dim Y = dim (X + Y) + dim (X ∩ Y)`, observes `X + Y = (U + U') + A(U + U')`
and `(U ∩ U') + A(U ∩ U') ≤ X ∩ Y`. -/
theorem finrank_sup_map_submodular [FiniteDimensional K V] (f : V →ₗ[K] V)
    (U U' : Submodule K V) :
    finrank K ↥(U ⊔ Submodule.map f U) + finrank K ↥(U' ⊔ Submodule.map f U') ≥
      finrank K ↥((U ⊔ U') ⊔ Submodule.map f (U ⊔ U')) +
        finrank K ↥((U ⊓ U') ⊔ Submodule.map f (U ⊓ U')) := by
  set X : Submodule K V := U ⊔ Submodule.map f U
  set Y : Submodule K V := U' ⊔ Submodule.map f U'
  have hXY : X ⊔ Y = (U ⊔ U') ⊔ Submodule.map f (U ⊔ U') := by
    rw [Submodule.map_sup]
    simp only [X, Y]
    ac_rfl
  have hle : (U ⊓ U') ⊔ Submodule.map f (U ⊓ U') ≤ X ⊓ Y := by
    refine sup_le ?_ ?_
    · exact le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left)
    · exact le_inf ((Submodule.map_mono inf_le_left).trans le_sup_right)
        ((Submodule.map_mono inf_le_right).trans le_sup_right)
  have h1 : finrank K ↥X + finrank K ↥Y = finrank K ↥(X ⊔ Y) + finrank K ↥(X ⊓ Y) :=
    (Submodule.finrank_sup_add_finrank_inf_eq X Y).symm
  have h2 : finrank K ↥((U ⊓ U') ⊔ Submodule.map f (U ⊓ U')) ≤ finrank K ↥(X ⊓ Y) :=
    Submodule.finrank_mono hle
  have h3 : finrank K ↥((U ⊔ U') ⊔ Submodule.map f (U ⊔ U')) = finrank K ↥(X ⊔ Y) := by
    rw [hXY]
  omega

end SubmodularGeneral

/-- The adjacency matrix of `G` over `𝔽₂`. Its `(u,v)` entry is `1` exactly when
`uv` is an edge of the undirected graph `G`. -/
def adjMat (G : Finset (α × α)) : Matrix α α (ZMod 2) := fun u v => if GraphAdj G u v then 1 else 0

/-- The cut matrix is the adjacency matrix restricted to the rows `S` and the
columns `Sᶜ`. -/
lemma cutMat_eq_submatrix_adjMat (G : Finset (α × α)) (S : Finset α) :
    cutMat G S = (adjMat G).submatrix (fun u : ↥S => u.1) (fun v : ↥Sᶜ => v.1) := rfl

/-- The linear map of the adjacency matrix sends the basis vector at `j` to the
`j`-th column of `adjMat G`. -/
lemma adjMat_mulVecLin_single (G : Finset (α × α)) (j : α) :
    (Matrix.mulVecLin (adjMat G)) (Pi.single j (1 : ZMod 2)) = fun i => adjMat G i j := by
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

/-- The coordinate subspace `𝔽₂^Z` of vectors supported in `Z ⊆ α`. -/
def coordSubmodule (Z : Finset α) : Submodule (ZMod 2) (α → ZMod 2) where
  carrier := {x | ∀ i, i ∉ Z → x i = 0}
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply, hx i hi, hy i hi, add_zero]
  zero_mem' := by intro i _; rfl
  smul_mem' := by
    intro c x hx i hi
    rw [Pi.smul_apply, hx i hi, smul_zero]

omit [Fintype α] [DecidableEq α] in
lemma mem_coordSubmodule {Z : Finset α} {x : α → ZMod 2} :
    x ∈ coordSubmodule Z ↔ ∀ i, i ∉ Z → x i = 0 := Iff.rfl

omit [Fintype α] in
/-- The coordinate subspace `𝔽₂^Z` is spanned by the single-coordinate vectors at
the coordinates of `Z`. -/
lemma coordSubmodule_eq_span (Z : Finset α) :
    coordSubmodule Z =
      Submodule.span (ZMod 2)
        (Set.range fun i : ↥Z => (Pi.single i.1 (1 : ZMod 2) : α → ZMod 2)) := by
  apply le_antisymm
  · intro x hx
    have hx0 : ∀ i, i ∉ Z → x i = 0 := hx
    have hxsum : x = ∑ i : ↥Z, x i.1 • (Pi.single i.1 (1 : ZMod 2) : α → ZMod 2) := by
      ext j
      rw [Finset.sum_apply]
      by_cases hj : j ∈ Z
      · rw [Finset.sum_eq_single (⟨j, hj⟩ : ↥Z)]
        · simp
        · intro b _ hb
          have hbj : (b : α) ≠ j := fun h => hb (Subtype.ext h)
          rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hbj), smul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hx0 j hj]
        rw [Finset.sum_eq_zero]
        intro i _
        have hne : ((i : α) ≠ j) := fun h => hj (h ▸ i.2)
        rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hne), smul_zero]
    rw [hxsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩ j hj
    have hne : ((i : α) ≠ j) := fun h => hj (h ▸ i.2)
    change (Pi.single (i : α) (1 : ZMod 2) : α → ZMod 2) j = 0
    rw [Pi.single_eq_of_ne (Ne.symm hne)]

/-- Reindexing the coordinate subspace `𝔽₂^Z` by the coordinates of `Z`. -/
def coordSubmoduleEquiv (Z : Finset α) : ↥(coordSubmodule Z) ≃ₗ[ZMod 2] (↥Z → ZMod 2) where
  toFun x := fun i => x.1 i.1
  invFun y :=
    ⟨fun i => if h : i ∈ Z then y ⟨i, h⟩ else 0, by
      intro i hi
      simp [hi]⟩
  map_add' := by intro x y; ext i; rfl
  map_smul' := by intro c x; ext i; rfl
  left_inv := by
    intro x
    ext i
    by_cases hi : i ∈ Z
    · simp [hi]
    · simp [hi, x.2 i hi]
  right_inv := by
    intro y
    ext i
    simp

omit [Fintype α] [DecidableEq α] in
/-- **`dim 𝔽₂^Z = |Z|`.** -/
lemma finrank_coordSubmodule (Z : Finset α) :
    finrank (ZMod 2) ↥(coordSubmodule Z) = Z.card := by
  rw [LinearEquiv.finrank_eq (coordSubmoduleEquiv Z), Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

/-- Projection onto the coordinates in `S`. -/
def restrictMap (S : Finset α) : (α → ZMod 2) →ₗ[ZMod 2] (↥S → ZMod 2) where
  toFun x := fun i => x i.1
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl

/-- The kernel of the projection onto the `S`-coordinates is `𝔽₂^{Sᶜ}`. -/
lemma ker_restrictMap (S : Finset α) : LinearMap.ker (restrictMap S) = coordSubmodule Sᶜ := by
  ext x
  rw [LinearMap.mem_ker, mem_coordSubmodule]
  constructor
  · intro h i hi
    exact congrFun h ⟨i, by simpa using hi⟩
  · intro h
    ext i
    exact h i.1 (by simp)

omit [Fintype α] in
/-- Coordinate subspaces add: `𝔽₂^Z + 𝔽₂^{Z'} = 𝔽₂^{Z ∪ Z'}`. -/
lemma coordSubmodule_sup (Z Z' : Finset α) :
    coordSubmodule Z ⊔ coordSubmodule Z' = coordSubmodule (Z ∪ Z') := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · intro x hx i hi
      exact hx i (fun h => hi (Finset.mem_union_left _ h))
    · intro x hx i hi
      exact hx i (fun h => hi (Finset.mem_union_right _ h))
  · intro x hx
    have hxdecomp : x = (fun i => if i ∈ Z then x i else 0) +
        (fun i => if i ∈ Z' ∧ i ∉ Z then x i else 0) := by
      ext i
      by_cases h : i ∈ Z
      · simp [h]
      · by_cases h' : i ∈ Z'
        · simp [h, h']
        · have h0 : x i = 0 := hx i (by simp [h, h'])
          simp [h, h', h0]
    rw [hxdecomp]
    exact Submodule.add_mem_sup (by intro i hi; simp [hi]) (by intro i hi; simp [hi])

omit [Fintype α] in
/-- Coordinate subspaces intersect: `𝔽₂^Z ∩ 𝔽₂^{Z'} = 𝔽₂^{Z ∩ Z'}`. -/
lemma coordSubmodule_inf (Z Z' : Finset α) :
    coordSubmodule Z ⊓ coordSubmodule Z' = coordSubmodule (Z ∩ Z') := by
  apply le_antisymm
  · intro x hx i hi
    by_cases hiZ : i ∈ Z
    · exact hx.2 i (fun h => hi (Finset.mem_inter_of_mem hiZ h))
    · exact hx.1 i hiZ
  · intro x hx
    exact ⟨fun i hi => hx i (by simp [Finset.mem_inter, hi]),
      fun i hi => hx i (by simp [Finset.mem_inter, hi])⟩

/-- The subspace `𝔽₂^{Sᶜ} + A · 𝔽₂^{Sᶜ}`, whose dimension exceeds `ρ(S)` by `|Sᶜ|`. -/
def cutSup (G : Finset (α × α)) (S : Finset α) : Submodule (ZMod 2) (α → ZMod 2) :=
  coordSubmodule Sᶜ ⊔ Submodule.map (Matrix.mulVecLin (adjMat G)) (coordSubmodule Sᶜ)

/-- The image of `𝔽₂^Z` under the adjacency map is spanned by the `Z`-columns of
`adjMat G`. -/
lemma map_coordSubmodule_adjMat (G : Finset (α × α)) (Z : Finset α) :
    Submodule.map (Matrix.mulVecLin (adjMat G)) (coordSubmodule Z) =
      Submodule.span (ZMod 2)
        (Set.range fun j : ↥Z => (fun i => adjMat G i j.1 : α → ZMod 2)) := by
  have hfun : (fun j : ↥Z => (fun i => adjMat G i j.1 : α → ZMod 2)) =
      (Matrix.mulVecLin (adjMat G)) ∘
        (fun j : ↥Z => (Pi.single j.1 (1 : ZMod 2) : α → ZMod 2)) := by
    funext j
    exact (adjMat_mulVecLin_single G j.1).symm
  rw [coordSubmodule_eq_span, Submodule.map_span, hfun, Set.range_comp]

/-- The projection onto the `S`-coordinates kills `𝔽₂^{Sᶜ}`. -/
lemma map_restrictMap_coordSubmodule_bot (S : Finset α) :
    Submodule.map (restrictMap S) (coordSubmodule Sᶜ) = ⊥ := by
  rw [eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot, ker_restrictMap]

/-- The projection onto the `S`-coordinates of `cutSup G S` is the column space of
the cut matrix. -/
lemma map_restrictMap_cutSup (G : Finset (α × α)) (S : Finset α) :
    Submodule.map (restrictMap S) (cutSup G S) =
      Submodule.span (ZMod 2) (Set.range (cutMat G S).col) := by
  rw [cutSup, Submodule.map_sup, map_coordSubmodule_adjMat, map_restrictMap_coordSubmodule_bot,
    bot_sup_eq, Submodule.map_span]
  have h : ((restrictMap S) '' Set.range (fun j : ↥Sᶜ => (fun i : α => adjMat G i j.1))) =
      Set.range (cutMat G S).col := by
    ext y
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨x, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, rfl⟩
  rw [h]

/-- The kernel of the projection onto the `S`-coordinates, restricted to
`cutSup G S`, is the coordinate subspace `𝔽₂^{Sᶜ}`. -/
def kerCompEquiv (G : Finset (α × α)) (S : Finset α) :
    ↥(LinearMap.ker ((restrictMap S).comp (Submodule.subtype (cutSup G S)))) ≃ₗ[ZMod 2]
      ↥(coordSubmodule Sᶜ) where
  toFun x :=
    ⟨x.1.1, by
      have hx : (restrictMap S) (x.1.1) = 0 := x.2
      rw [← ker_restrictMap S]
      exact LinearMap.mem_ker.mpr hx⟩
  invFun y :=
    ⟨⟨y.1, Submodule.mem_sup_left y.2⟩, by
      have hy : y.1 ∈ LinearMap.ker (restrictMap S) := by
        rw [ker_restrictMap S]; exact y.2
      exact LinearMap.mem_ker.mp hy⟩
  map_add' := by intro x y; ext i; rfl
  map_smul' := by intro c x; ext i; rfl
  left_inv := by intro x; ext i; rfl
  right_inv := by intro y; ext i; rfl

/-- The kernel in `graphCutRank_add_card_compl` has dimension `|Sᶜ|`. -/
lemma finrank_ker_comp (G : Finset (α × α)) (S : Finset α) :
    finrank (ZMod 2)
      ↥(LinearMap.ker ((restrictMap S).comp (Submodule.subtype (cutSup G S)))) =
      (Sᶜ).card := by
  rw [LinearEquiv.finrank_eq (kerCompEquiv G S), finrank_coordSubmodule]

/-- **`ρ(S) + |Sᶜ| = dim (𝔽₂^{Sᶜ} + A 𝔽₂^{Sᶜ})`.** Rank-nullity for the projection
onto the `S`-coordinates, restricted to `cutSup G S`: its range is the column space
of the cut matrix, of dimension `ρ(S)`, and its kernel is `𝔽₂^{Sᶜ}`, of dimension
`|Sᶜ|`. -/
theorem graphCutRank_add_card_compl (G : Finset (α × α)) (S : Finset α) :
    graphCutRank G S + (Sᶜ).card =
      finrank (ZMod 2)
        ↥(coordSubmodule Sᶜ ⊔
          Submodule.map (Matrix.mulVecLin (adjMat G)) (coordSubmodule Sᶜ)) := by
  show graphCutRank G S + (Sᶜ).card = finrank (ZMod 2) ↥(cutSup G S)
  set h := (restrictMap S).comp (Submodule.subtype (cutSup G S)) with hh
  have hrn := LinearMap.finrank_range_add_finrank_ker h
  have hrange : LinearMap.range h = Submodule.span (ZMod 2) (Set.range (cutMat G S).col) := by
    rw [hh, LinearMap.range_comp, Submodule.range_subtype]
    exact map_restrictMap_cutSup G S
  have hker : finrank (ZMod 2) ↥(LinearMap.ker h) = (Sᶜ).card := by
    rw [hh]
    exact finrank_ker_comp G S
  have hrank : finrank (ZMod 2) ↥(Submodule.span (ZMod 2) (Set.range (cutMat G S).col)) =
      graphCutRank G S := (Matrix.rank_eq_finrank_span_cols (cutMat G S)).symm
  rw [hrange, hker] at hrn
  omega

/-- **P34-2(1): the cut-rank is submodular on an arbitrary finite undirected
graph.** For every pair of vertex subsets `S`, `T`,
`ρ(S) + ρ(T) ≥ ρ(S ∩ T) + ρ(S ∪ T)`. -/
theorem graphCutRank_submodular (G : Finset (α × α)) :
    Submodular (fun S : Finset α => graphCutRank G S) := by
  intro S T
  have hsub := finrank_sup_map_submodular (Matrix.mulVecLin (adjMat G))
    (coordSubmodule Sᶜ) (coordSubmodule Tᶜ)
  have hsup : coordSubmodule Sᶜ ⊔ coordSubmodule Tᶜ = coordSubmodule ((S ∩ T)ᶜ) := by
    rw [Finset.compl_inter]
    exact coordSubmodule_sup Sᶜ Tᶜ
  have hinf : coordSubmodule Sᶜ ⊓ coordSubmodule Tᶜ = coordSubmodule ((S ∪ T)ᶜ) := by
    rw [Finset.compl_union]
    exact coordSubmodule_inf Sᶜ Tᶜ
  rw [hsup, hinf] at hsub
  have hS := graphCutRank_add_card_compl G S
  have hT := graphCutRank_add_card_compl G T
  have hI := graphCutRank_add_card_compl G (S ∩ T)
  have hU := graphCutRank_add_card_compl G (S ∪ T)
  have hcard : (Sᶜ).card + (Tᶜ).card = ((S ∩ T)ᶜ).card + ((S ∪ T)ᶜ).card := by
    rw [Finset.compl_inter, Finset.compl_union]
    have := Finset.card_union_add_card_inter (Sᶜ) (Tᶜ)
    omega
  have h1 : graphCutRank G S + graphCutRank G T + ((Sᶜ).card + (Tᶜ).card) =
      finrank (ZMod 2) ↥(coordSubmodule Sᶜ ⊔
          Submodule.map (Matrix.mulVecLin (adjMat G)) (coordSubmodule Sᶜ)) +
        finrank (ZMod 2) ↥(coordSubmodule Tᶜ ⊔
          Submodule.map (Matrix.mulVecLin (adjMat G)) (coordSubmodule Tᶜ)) := by
    rw [← hS, ← hT]
    ac_rfl
  have h2 : graphCutRank G (S ∩ T) + graphCutRank G (S ∪ T) +
        (((S ∩ T)ᶜ).card + ((S ∪ T)ᶜ).card) =
      finrank (ZMod 2) ↥(coordSubmodule ((S ∩ T)ᶜ) ⊔
          Submodule.map (Matrix.mulVecLin (adjMat G)) (coordSubmodule ((S ∩ T)ᶜ))) +
        finrank (ZMod 2) ↥(coordSubmodule ((S ∪ T)ᶜ) ⊔
          Submodule.map (Matrix.mulVecLin (adjMat G)) (coordSubmodule ((S ∪ T)ᶜ))) := by
    rw [← hI, ← hU]
    ac_rfl
  have key : graphCutRank G S + graphCutRank G T + ((Sᶜ).card + (Tᶜ).card) ≥
      graphCutRank G (S ∩ T) + graphCutRank G (S ∪ T) +
        (((S ∩ T)ᶜ).card + ((S ∪ T)ᶜ).card) := by
    rw [h1, h2]
    exact hsub
  rw [hcard] at key
  exact Nat.le_of_add_le_add_right key


end

end QuantumComplexityTheory.Shallow2DBoundary
