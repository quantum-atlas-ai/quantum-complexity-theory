import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Rank

/-!

# shallow-2d formalization: the graph cut-rank level set `F₁` is not union closed

the research draft, §2.2, Proposition
P34-2 reads the rank-`≤ r` condition of the diagonal subfamily as a level set of
the graph **cut-rank** `ρ(S) = rk_{𝔽₂} Γ_eff[S, Sᶜ]` of the effective
`CZ`-edge graph, and item 3 claims that for `r ≥ 2` the level set
`F_r = {S : ρ(S) ≤ log₂ r}` is in general not a Boolean subalgebra of `2^[n]`.

This file formalizes the **combinatorial** counterexample on the smallest graph
that can carry it: the two disjoint edges `{0,1}` and `{2,3}` on the vertex set
`Fin 4`.

Modeling choice. `ρ(S)` is the rank of the graph adjacency submatrix `Γ[S, Sᶜ]`,
so the two index types of `cutMat` are the **vertices** `↥S` and `↥Sᶜ`, exactly as
in P34-2. The state-level cut matrix `B_S` of `Basic.lean` is instead indexed by
the **assignments** `↥S → Bool` and `↥Sᶜ → Bool`; passing from `Γ[S, Sᶜ]` to `B_S`
is the P30-3 statement `rank B_S = 2^{ρ(S)}`, which is not formalized here.

* `GraphAdj G u v` reads a pair set `G` as an undirected graph (an edge is
  present when either orientation is listed);
* `cutMat G S : Matrix ↥S ↥Sᶜ (ZMod 2)` is the adjacency submatrix `Γ[S, Sᶜ]`,
  whose `(u,v)` entry is `1` exactly when `uv` is an edge of `G`;
* `graphCutRank G S` is its `𝔽₂`-rank `ρ(S)`;
* `rankLevel G r = {S : graphCutRank G S ≤ r}` is the level set `F_r`.

Proved here:

* `graphCutRank_singleton_zero`, `graphCutRank_singleton_two`: the two singleton cuts have
  cut-rank `1` (a single crossing edge);
* `graphCutRank_pair_zero_two`: the cut `{0,2}` has cut-rank `2` (two disjoint
  crossing edges, forming a `2 × 2` identity block);
* `pair_not_mem_rankLevel_one`: `{0,2} ∉ F_1`;
* `rankLevel_one_not_unionClosed`: `F_1 = {S : ρ(S) ≤ 1}` is **not** closed under
  union, since `{0}, {2} ∈ F_1` but `{0} ∪ {2} = {0,2} ∉ F_1`;
* `rankLevel_one_not_isBooleanCutFamily`: `F_1` therefore fails the union-closure
  law of `IsBooleanCutFamily` (phase 2c, `Rank.lean`), i.e. it is not a Boolean
  subalgebra of the cut lattice;
* `graphCutRank_le_two`, `rankLevel_two_eq_univ`: every cut of this graph has
  cut-rank at most two, so its `F_2` is the whole cut lattice;
* `threeEdgeGraph`: the three disjoint edges `{0,1}`, `{2,3}`, `{4,5}` on `Fin 6`,
  with `graphCutRank_threeEdge_singleton_zero/_two/_four` (`ρ = 1` for each
  singleton cut) and `graphCutRank_threeEdge_triple` (`ρ({0,2,4}) = 3`, a `3 × 3`
  identity block along the matching `0 ↦ 1`, `2 ↦ 3`, `4 ↦ 5`);
* `triple_not_mem_rankLevel_two_threeEdge`: `{0,2,4} ∉ F_2` on that graph;
* `rankLevel_two_threeEdge_not_unionClosed`: the level set
  `F_2 = {S : ρ(S) ≤ 2}` of the three-edge graph is **not** closed under union,
  since `{0,2}` and `{4}` lie in it while `{0,2} ∪ {4} = {0,2,4}` does not
  (iterating: `{0}`, `{2}`, `{4} ∈ F_2` with three-fold union outside);
* `rankLevel_two_threeEdge_not_isBooleanCutFamily`: hence this `F_2` is not a
  Boolean subalgebra of the cut lattice either.

General `k`. The two concrete graphs are the `k = 1` and `k = 2` instances of the
family `G_k` on `Fin (2 * (k + 1))` with the `k + 1` disjoint edges
`(2i, 2i + 1)`, `i : Fin (k + 1)` (`matchingGraph`). Writing
`S_k = {2i | i : Fin (k + 1)}` (`matchingSet`) for the even endpoints:

* `graphCutRank_matchingSet`: `ρ(S_k) = k + 1` — the two sides of the cut are in
  bijection along the matching `2i ↦ 2i + 1`, and reindexed by it the cut matrix
  is the identity (`cutMat_matchingSet_submatrix`);
* `graphCutRank_evenImage`: for any `T ⊆ Fin (k + 1)` the cut at the even
  endpoints `evenImage T` has `ρ = |T|` — each selected edge contributes exactly
  one independent crossing edge (`cutMat_evenImage_submatrix`);
* `evenImage_mem_rankLevel`: hence every cut with at most `k` selected edges lies
  in the graph-level level set `ρ ≤ k`, which by `rank B_S = 2^{ρ(S)}` is the
  state-level threshold `r = 2^k`;
* `matchingSet_not_mem_rankLevel`: `S_k` itself does not, since `k + 1 > k`;
* `rankLevel_matching_not_unionClosed`, `rankLevel_matching_not_isBooleanCutFamily`:
  the level set `ρ ≤ k` is not closed under union (for `k ≥ 1`), because it
  contains `evenImage (univ.erase ⟨k⟩)` and `evenImage {⟨k⟩}` but not their union
  `S_k`; so it is not a Boolean subalgebra of the cut lattice.

Scope. Three levels of granularity are formalized: the `r = 1` obstruction on the
four-vertex graph `twoEdgeGraph` (`F_1` fails union closure, while its `F_2` is
everything — `rankLevel_two_eq_univ`); the `ρ ≤ 2` obstruction on the six-vertex
graph `threeEdgeGraph`; and the general family `G_k`, where the level set `ρ ≤ k`
fails union closure for every `k ≥ 1`. In terms of P34-2's state-level threshold
`rank B_S ≤ r = 2^k`, the general statement is `ρ ≤ k`, **not** the graph-level
threshold `2^k`: since `ρ(S_k) = k + 1 ≤ 2^k`, the literal level set
`rankLevel G_k (2^k)` actually contains `S_k`
(`matchingSet_mem_rankLevel_pow_two`). Nothing about state amplitudes,
`rank B_S = 2^{ρ(S)}` (P30-3), submodularity of `ρ` or the symmetry
`ρ(S) = ρ(Sᶜ)` is claimed.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open Matrix

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `G` read as an undirected simple graph: the pair `(u,v)` is an edge when `G`
contains either orientation. For a symmetric pair set this is just `(u,v) ∈ G`. -/
def GraphAdj (G : Finset (α × α)) (u v : α) : Prop := (u, v) ∈ G ∨ (v, u) ∈ G

omit [Fintype α] [DecidableEq α] in
lemma graphAdj_comm (G : Finset (α × α)) (u v : α) :
    GraphAdj G u v ↔ GraphAdj G v u := or_comm

instance graphAdjDecidable (G : Finset (α × α)) (u v : α) : Decidable (GraphAdj G u v) :=
  inferInstanceAs (Decidable ((u, v) ∈ G ∨ (v, u) ∈ G))

/-- The cut matrix of the graph `G` at the boundary set `S`: the adjacency
submatrix `Γ[S, Sᶜ]` over `𝔽₂`. Its `(u,v)` entry is `1` exactly when `uv` is an
edge of `G` with `u ∈ S` and `v ∉ S`. -/
def cutMat (G : Finset (α × α)) (S : Finset α) : Matrix ↥S ↥Sᶜ (ZMod 2) :=
  fun u v => if GraphAdj G u.1 v.1 then 1 else 0

/-- The graph **cut-rank** `ρ(S) = rk_{𝔽₂} Γ[S, Sᶜ]`. -/
def graphCutRank (G : Finset (α × α)) (S : Finset α) : ℕ := (cutMat G S).rank

/-- The level set `F_r = {S : ρ(S) ≤ r}` of the cut-rank. -/
def rankLevel (G : Finset (α × α)) (r : ℕ) : Set (Finset α) := {S | graphCutRank G S ≤ r}

/-- A family of boundary sets is closed under union. -/
def UnionClosed (F : Set (Finset α)) : Prop :=
  ∀ S T : Finset α, S ∈ F → T ∈ F → S ∪ T ∈ F

variable {R : Type*} [Field R]

/-- A matrix with a nonzero entry has positive rank. -/
theorem rank_pos_of_exists_ne {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n R} (h : ∃ i j, M i j ≠ 0) : 0 < M.rank := by
  obtain ⟨i, j, hij⟩ := h
  rw [Matrix.rank_eq_finrank_span_cols, Module.finrank_pos_iff_exists_ne_zero]
  refine ⟨⟨M.col j, Submodule.subset_span ⟨j, rfl⟩⟩, ?_⟩
  intro hzero
  apply hij
  have h0 : M.col j i = 0 := congrFun (congrArg Subtype.val hzero) i
  simpa [Matrix.col_apply] using h0

/-- A nonzero matrix whose rank is at most one has rank exactly one. -/
theorem rank_eq_one_of_ne_zero_of_rank_le_one {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n R} (hne : M ≠ 0) (hle : M.rank ≤ 1) : M.rank = 1 := by
  have hne' : ∃ i j, M i j ≠ 0 := by
    by_contra h
    exact hne (by ext i j; exact not_not.mp fun hij => h ⟨i, j, hij⟩)
  have hpos : 0 < M.rank := rank_pos_of_exists_ne hne'
  omega

/-! ### The two-edge graph on four vertices -/

/-- The graph with the two disjoint edges `{0,1}` and `{2,3}` on `Fin 4`. -/
def twoEdgeGraph : Finset (Fin 4 × Fin 4) :=
  {((0 : Fin 4), (1 : Fin 4)), ((2 : Fin 4), (3 : Fin 4))}

lemma card_singleton_zero : Fintype.card ↥({0} : Finset (Fin 4)) = 1 := by simp

lemma card_singleton_two : Fintype.card ↥({2} : Finset (Fin 4)) = 1 := by simp

/-- The singleton cut `{0}` has cut-rank `1`: its only crossing edge is `{0,1}`. -/
theorem graphCutRank_singleton_zero : graphCutRank twoEdgeGraph ({0} : Finset (Fin 4)) = 1 := by
  apply rank_eq_one_of_ne_zero_of_rank_le_one
  · intro h
    have h1 := congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩
    simp [cutMat, GraphAdj, twoEdgeGraph] at h1
  · calc (cutMat twoEdgeGraph ({0} : Finset (Fin 4))).rank
        ≤ Fintype.card ↥({0} : Finset (Fin 4)) := Matrix.rank_le_card_height _
      _ = 1 := card_singleton_zero

/-- The singleton cut `{2}` has cut-rank `1`: its only crossing edge is `{2,3}`. -/
theorem graphCutRank_singleton_two : graphCutRank twoEdgeGraph ({2} : Finset (Fin 4)) = 1 := by
  apply rank_eq_one_of_ne_zero_of_rank_le_one
  · intro h
    have h1 := congrFun (congrFun h ⟨2, by decide⟩) ⟨3, by decide⟩
    simp [cutMat, GraphAdj, twoEdgeGraph] at h1
  · calc (cutMat twoEdgeGraph ({2} : Finset (Fin 4))).rank
        ≤ Fintype.card ↥({2} : Finset (Fin 4)) := Matrix.rank_le_card_height _
      _ = 1 := card_singleton_two

/-- The matching `0 ↦ 1`, `2 ↦ 3` between the two sides of the cut `{0,2}`. -/
def matchEquiv : ↥({0, 2} : Finset (Fin 4)) ≃ ↥(({0, 2} : Finset (Fin 4))ᶜ) where
  toFun x := if x.1 = 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
  invFun y := if y.1 = 1 then ⟨0, by decide⟩ else ⟨2, by decide⟩
  left_inv x := by
    obtain ⟨v, hv⟩ := x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp
  right_inv y := by
    obtain ⟨v, hv⟩ := y
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    obtain ⟨h0, h2⟩ := hv
    have hv' : v = 1 ∨ v = 3 := by
      fin_cases v <;> simp_all
    rcases hv' with rfl | rfl <;> simp

/-- The cut `{0,2}` has cut-rank `2`: restricted to the two sides and reindexed
along the matching `0 ↦ 1`, `2 ↦ 3`, its cut matrix is the `2 × 2` identity. -/
theorem graphCutRank_pair_zero_two : graphCutRank twoEdgeGraph ({0, 2} : Finset (Fin 4)) = 2 := by
  have hsquare : (cutMat twoEdgeGraph ({0, 2} : Finset (Fin 4))).submatrix
        (Equiv.refl _) matchEquiv
      = Matrix.diagonal (fun _ : ↥({0, 2} : Finset (Fin 4)) => (1 : ZMod 2)) := by
    ext i j
    obtain ⟨vi, hi⟩ := i
    obtain ⟨vj, hj⟩ := j
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [Matrix.submatrix_apply, Matrix.diagonal, cutMat, GraphAdj, twoEdgeGraph,
        matchEquiv]
  calc graphCutRank twoEdgeGraph ({0, 2} : Finset (Fin 4))
      = ((cutMat twoEdgeGraph ({0, 2} : Finset (Fin 4))).submatrix
          (Equiv.refl _) matchEquiv).rank := by
        rw [Matrix.rank_submatrix]
        rfl
    _ = (Matrix.diagonal (fun _ : ↥({0, 2} : Finset (Fin 4)) => (1 : ZMod 2))).rank := by
        rw [hsquare]
    _ = 2 := by
        rw [Matrix.rank_diagonal]
        simp only [ne_eq, one_ne_zero, not_false_eq_true, Fintype.card_subtype]
        decide

/-! ### The union-closure failure of `F_1` -/

theorem mem_rankLevel_one_zero : ({0} : Finset (Fin 4)) ∈ rankLevel twoEdgeGraph 1 := by
  simp only [rankLevel, Set.mem_ofPred_eq]
  rw [graphCutRank_singleton_zero]

theorem mem_rankLevel_one_two : ({2} : Finset (Fin 4)) ∈ rankLevel twoEdgeGraph 1 := by
  simp only [rankLevel, Set.mem_ofPred_eq]
  rw [graphCutRank_singleton_two]

/-- `{0,2}` is outside `F_1`, although it is the union of two members of `F_1`. -/
theorem pair_not_mem_rankLevel_one :
    ({0, 2} : Finset (Fin 4)) ∉ rankLevel twoEdgeGraph 1 := by
  simp only [rankLevel, Set.mem_ofPred_eq]
  rw [graphCutRank_pair_zero_two]
  omega

/-- `{0,2}` does belong to `F_2`, since `ρ({0,2}) = 2 ≤ 2`; the observed failure
is specific to the threshold `r = 1`. -/
theorem pair_mem_rankLevel_two : ({0, 2} : Finset (Fin 4)) ∈ rankLevel twoEdgeGraph 2 := by
  simp only [rankLevel, Set.mem_ofPred_eq]
  rw [graphCutRank_pair_zero_two]

/-- Every cut of the two-edge graph has cut-rank at most two. The cut matrix is
bounded both by its height `|S|` and by its width `|Sᶜ|`, and on four vertices one
of the two is at most two. -/
theorem graphCutRank_le_two (S : Finset (Fin 4)) : graphCutRank twoEdgeGraph S ≤ 2 := by
  by_cases h : S.card ≤ 2
  · calc graphCutRank twoEdgeGraph S = (cutMat twoEdgeGraph S).rank := rfl
      _ ≤ Fintype.card ↥S := Matrix.rank_le_card_height _
      _ = S.card := Fintype.card_coe S
      _ ≤ 2 := h
  · have hsum : S.card + Sᶜ.card = 4 := by
      have h := Finset.card_add_card_compl (α := Fin 4) S
      simp only [Fintype.card_fin] at h
      omega
    have hw : Sᶜ.card ≤ 2 := by omega
    calc graphCutRank twoEdgeGraph S = (cutMat twoEdgeGraph S).rank := rfl
      _ ≤ Fintype.card ↥Sᶜ := Matrix.rank_le_card_width _
      _ = Sᶜ.card := Fintype.card_coe Sᶜ
      _ ≤ 2 := hw

/-- On the two-edge graph `F_2` is the whole cut lattice: every cut has cut-rank
at most two. This graph therefore cannot witness the `r = 2` clause of P34-2(3);
a larger graph is needed. -/
theorem rankLevel_two_eq_univ : rankLevel twoEdgeGraph 2 = Set.univ := by
  ext S
  simp only [rankLevel, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact graphCutRank_le_two S

/-- **`F_1` is not closed under union**: `{0}` and `{2}` have cut-rank one, but
their union `{0,2}` has cut-rank two. -/
theorem rankLevel_one_not_unionClosed : ¬ UnionClosed (rankLevel twoEdgeGraph 1) := by
  intro h
  have hU := h {0} {2} mem_rankLevel_one_zero mem_rankLevel_one_two
  have hunion : ({0} : Finset (Fin 4)) ∪ {2} = {0, 2} := by decide
  rw [hunion] at hU
  exact pair_not_mem_rankLevel_one hU

/-- **`F_1` is not a Boolean cut family**: it violates the union-closure law of
`IsBooleanCutFamily` (phase 2c, `Rank.lean`). This is the `r = 1` instance of the
non-algebraicity phenomenon in P34-2(3). -/
theorem rankLevel_one_not_isBooleanCutFamily :
    ¬ IsBooleanCutFamily (rankLevel twoEdgeGraph 1) := by
  intro h
  exact rankLevel_one_not_unionClosed fun S T hS hT => h.union_mem hS hT

/-! ### The three-edge graph on six vertices: the level set `ρ ≤ 2`

The four-vertex two-edge graph above cannot witness the `r ≥ 2` clause of P34-2(3):
its `F_2` is the whole cut lattice (`rankLevel_two_eq_univ`). Three pairwise
disjoint edges already suffice, because the cut-rank is bounded by the number of
**disjoint** crossing edges: writing `S = {0}`, `T = {2}`, `U = {4}` on the three
disjoint edges `{0,1}`, `{2,3}`, `{4,5}`, each singleton cut crosses exactly one
edge (`ρ = 1 ≤ 2`), while the union `S ∪ T ∪ U = {0,2,4}` crosses all three edges
and its cut matrix, reindexed along the partner pairing, is the `3 × 3` identity
(`ρ = 3 > 2`).

This establishes the union-closure failure of the level set
`F_2 = {S : ρ(S) ≤ 2}` — in terms of P34-2's state-level threshold
`rank B_S ≤ r` this is the threshold `r = 2^2 = 4` (the `k = 2` case of
`r = 2^k`). It is still not the general `r` statement. -/

/-- The graph with the three disjoint edges `{0,1}`, `{2,3}` and `{4,5}` on `Fin 6`. -/
def threeEdgeGraph : Finset (Fin 6 × Fin 6) :=
  {((0 : Fin 6), (1 : Fin 6)), ((2 : Fin 6), (3 : Fin 6)), ((4 : Fin 6), (5 : Fin 6))}

/-- The cut-rank is at most the number of vertices on the `S` side: the cut matrix
is the adjacency submatrix `Γ[S, Sᶜ]`, with one row per vertex of `S`. -/
theorem graphCutRank_le_card (G : Finset (α × α)) (S : Finset α) :
    graphCutRank G S ≤ S.card := by
  calc graphCutRank G S = (cutMat G S).rank := rfl
    _ ≤ Fintype.card ↥S := Matrix.rank_le_card_height _
    _ = S.card := Fintype.card_coe S

/-- The singleton cut `{0}` of the three-edge graph has cut-rank `1`. -/
theorem graphCutRank_threeEdge_singleton_zero :
    graphCutRank threeEdgeGraph ({0} : Finset (Fin 6)) = 1 := by
  apply rank_eq_one_of_ne_zero_of_rank_le_one
  · intro h
    have h1 := congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩
    simp [cutMat, GraphAdj, threeEdgeGraph] at h1
  · calc graphCutRank threeEdgeGraph ({0} : Finset (Fin 6))
        ≤ ({0} : Finset (Fin 6)).card := graphCutRank_le_card _ _
      _ = 1 := by decide

/-- The singleton cut `{2}` of the three-edge graph has cut-rank `1`. -/
theorem graphCutRank_threeEdge_singleton_two :
    graphCutRank threeEdgeGraph ({2} : Finset (Fin 6)) = 1 := by
  apply rank_eq_one_of_ne_zero_of_rank_le_one
  · intro h
    have h1 := congrFun (congrFun h ⟨2, by decide⟩) ⟨3, by decide⟩
    simp [cutMat, GraphAdj, threeEdgeGraph] at h1
  · calc graphCutRank threeEdgeGraph ({2} : Finset (Fin 6))
        ≤ ({2} : Finset (Fin 6)).card := graphCutRank_le_card _ _
      _ = 1 := by decide

/-- The singleton cut `{4}` of the three-edge graph has cut-rank `1`. -/
theorem graphCutRank_threeEdge_singleton_four :
    graphCutRank threeEdgeGraph ({4} : Finset (Fin 6)) = 1 := by
  apply rank_eq_one_of_ne_zero_of_rank_le_one
  · intro h
    have h1 := congrFun (congrFun h ⟨4, by decide⟩) ⟨5, by decide⟩
    simp [cutMat, GraphAdj, threeEdgeGraph] at h1
  · calc graphCutRank threeEdgeGraph ({4} : Finset (Fin 6))
        ≤ ({4} : Finset (Fin 6)).card := graphCutRank_le_card _ _
      _ = 1 := by decide

/-- The matching `0 ↦ 1`, `2 ↦ 3`, `4 ↦ 5` between the two sides of the cut
`{0,2,4}`. -/
def tripleMatchEquiv : ↥({0, 2, 4} : Finset (Fin 6)) ≃ ↥(({0, 2, 4} : Finset (Fin 6))ᶜ) where
  toFun x :=
    if x.1 = 0 then ⟨1, by decide⟩ else if x.1 = 2 then ⟨3, by decide⟩ else ⟨5, by decide⟩
  invFun y :=
    if y.1 = 1 then ⟨0, by decide⟩ else if y.1 = 3 then ⟨2, by decide⟩ else ⟨4, by decide⟩
  left_inv x := by
    obtain ⟨v, hv⟩ := x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp
  right_inv y := by
    obtain ⟨v, hv⟩ := y
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    obtain ⟨h0, h2, h4⟩ := hv
    have hv' : v = 1 ∨ v = 3 ∨ v = 5 := by
      fin_cases v <;> simp_all
    rcases hv' with rfl | rfl | rfl <;> simp

/-- The cut `{0,2,4}` has cut-rank `3`: restricted to the two sides and reindexed
along the matching `0 ↦ 1`, `2 ↦ 3`, `4 ↦ 5`, its cut matrix is the `3 × 3`
identity. -/
theorem graphCutRank_threeEdge_triple :
    graphCutRank threeEdgeGraph ({0, 2, 4} : Finset (Fin 6)) = 3 := by
  have hsquare : (cutMat threeEdgeGraph ({0, 2, 4} : Finset (Fin 6))).submatrix
        (Equiv.refl _) tripleMatchEquiv
      = Matrix.diagonal (fun _ : ↥({0, 2, 4} : Finset (Fin 6)) => (1 : ZMod 2)) := by
    ext i j
    obtain ⟨vi, hi⟩ := i
    obtain ⟨vj, hj⟩ := j
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      simp [Matrix.submatrix_apply, Matrix.diagonal, cutMat, GraphAdj, threeEdgeGraph,
        tripleMatchEquiv]
  calc graphCutRank threeEdgeGraph ({0, 2, 4} : Finset (Fin 6))
      = ((cutMat threeEdgeGraph ({0, 2, 4} : Finset (Fin 6))).submatrix
          (Equiv.refl _) tripleMatchEquiv).rank := by
        rw [Matrix.rank_submatrix]
        rfl
    _ = (Matrix.diagonal (fun _ : ↥({0, 2, 4} : Finset (Fin 6)) => (1 : ZMod 2))).rank := by
        rw [hsquare]
    _ = 3 := by
        rw [Matrix.rank_diagonal]
        simp only [ne_eq, one_ne_zero, not_false_eq_true, Fintype.card_subtype]
        decide

/-! ### The union-closure failure of the level set `ρ ≤ 2` -/

theorem mem_rankLevel_two_threeEdge_zero :
    ({0} : Finset (Fin 6)) ∈ rankLevel threeEdgeGraph 2 := by
  simp only [rankLevel, Set.mem_ofPred_eq]
  rw [graphCutRank_threeEdge_singleton_zero]
  norm_num

theorem mem_rankLevel_two_threeEdge_two :
    ({2} : Finset (Fin 6)) ∈ rankLevel threeEdgeGraph 2 := by
  simp only [rankLevel, Set.mem_ofPred_eq]
  rw [graphCutRank_threeEdge_singleton_two]
  norm_num

theorem mem_rankLevel_two_threeEdge_four :
    ({4} : Finset (Fin 6)) ∈ rankLevel threeEdgeGraph 2 := by
  simp only [rankLevel, Set.mem_ofPred_eq]
  rw [graphCutRank_threeEdge_singleton_four]
  norm_num

/-- `{0,2}` lies in `F_2` as well: its cut-rank is at most its two vertices. This is
the intermediate set of the three-fold union `{0} ∪ {2} ∪ {4}`. -/
theorem mem_rankLevel_two_threeEdge_pair :
    ({0, 2} : Finset (Fin 6)) ∈ rankLevel threeEdgeGraph 2 := by
  simp only [rankLevel, Set.mem_ofPred_eq]
  have h := graphCutRank_le_card threeEdgeGraph ({0, 2} : Finset (Fin 6))
  have hc : ({0, 2} : Finset (Fin 6)).card = 2 := by decide
  omega

/-- `{0,2,4}` is outside `F_2`, although each of `{0}`, `{2}`, `{4}` and even the
intermediate union `{0,2}` lies inside it. -/
theorem triple_not_mem_rankLevel_two_threeEdge :
    ({0, 2, 4} : Finset (Fin 6)) ∉ rankLevel threeEdgeGraph 2 := by
  simp only [rankLevel, Set.mem_ofPred_eq]
  rw [graphCutRank_threeEdge_triple]
  omega

/-- **The level set `F_2 = {S : ρ(S) ≤ 2}` is not closed under union**: `{0,2}` and
`{4}` both have cut-rank at most two, but their union `{0,2,4}` has cut-rank three.
Iterating, `{0}`, `{2}` and `{4}` are pairwise-disjoint members of `F_2` whose
three-fold union is not in `F_2`. -/
theorem rankLevel_two_threeEdge_not_unionClosed :
    ¬ UnionClosed (rankLevel threeEdgeGraph 2) := by
  intro h
  have hU := h {0, 2} {4} mem_rankLevel_two_threeEdge_pair mem_rankLevel_two_threeEdge_four
  have hunion : ({0, 2} : Finset (Fin 6)) ∪ {4} = {0, 2, 4} := by decide
  rw [hunion] at hU
  exact triple_not_mem_rankLevel_two_threeEdge hU

/-- **`F_2` is not a Boolean cut family**: it violates the union-closure law of
`IsBooleanCutFamily` (phase 2c, `Rank.lean`). This is the `ρ ≤ 2` instance of the
non-algebraicity phenomenon in P34-2(3), i.e. the state-level threshold
`rank B_S ≤ 4`. -/
theorem rankLevel_two_threeEdge_not_isBooleanCutFamily :
    ¬ IsBooleanCutFamily (rankLevel threeEdgeGraph 2) := by
  intro h
  exact rankLevel_two_threeEdge_not_unionClosed fun S T hS hT => h.union_mem hS hT

/-! ### The general matching on `k + 1` disjoint edges

Both graphs above are instances of the family `G_k` on `Fin (2 * (k + 1))` whose
edge set is `{(2i, 2i + 1) | i : Fin (k + 1)}` (`matchingGraph`). The vertex set
splits into the even endpoints `S_k = {2i}` (`matchingSet`) and their odd
partners, and the matching `2i ↦ 2i + 1` is a bijection between the two sides of
the cut. Reindexed by it, the cut matrix at `S_k` is the identity, so
`ρ(S_k) = k + 1`. Restricting to a subfamily `T ⊆ Fin (k + 1)` of the edges, the
cut which keeps only the even endpoints crosses exactly the `|T|` corresponding
edges, one independent crossing edge per row, so it has cut-rank `|T|`.

In terms of P34-2's state-level threshold `rank B_S ≤ r`, the graph-level level
set `ρ ≤ k` corresponds to `r = 2^k`; the cut `S_k` lies outside it while it is
the union of `k + 1` singleton cuts that all lie inside. -/

/-- The even endpoint `2i` of the `i`-th edge. -/
def evenVertex (k : ℕ) (i : Fin (k + 1)) : Fin (2 * (k + 1)) :=
  ⟨2 * (i : ℕ), by have h := i.2; omega⟩

/-- The odd endpoint `2i + 1` of the `i`-th edge. -/
def oddVertex (k : ℕ) (i : Fin (k + 1)) : Fin (2 * (k + 1)) :=
  ⟨2 * (i : ℕ) + 1, by have h := i.2; omega⟩

@[simp] lemma evenVertex_val (k : ℕ) (i : Fin (k + 1)) :
    (evenVertex k i : ℕ) = 2 * (i : ℕ) := rfl

@[simp] lemma oddVertex_val (k : ℕ) (i : Fin (k + 1)) :
    (oddVertex k i : ℕ) = 2 * (i : ℕ) + 1 := rfl

lemma evenVertex_injective (k : ℕ) : Function.Injective (evenVertex k) := by
  intro i j h
  have h' : 2 * (i : ℕ) = 2 * (j : ℕ) := by simpa using congrArg Fin.val h
  exact Fin.ext (by omega)

lemma oddVertex_injective (k : ℕ) : Function.Injective (oddVertex k) := by
  intro i j h
  have h' : 2 * (i : ℕ) + 1 = 2 * (j : ℕ) + 1 := by simpa using congrArg Fin.val h
  exact Fin.ext (by omega)

lemma evenVertex_ne_oddVertex (k : ℕ) (i j : Fin (k + 1)) :
    evenVertex k i ≠ oddVertex k j := by
  intro h
  have h' : 2 * (i : ℕ) = 2 * (j : ℕ) + 1 := by simpa using congrArg Fin.val h
  omega

/-- The even endpoints `2i`, read as an embedding of the edge index set. -/
def evenEmb (k : ℕ) : Fin (k + 1) ↪ Fin (2 * (k + 1)) :=
  ⟨evenVertex k, evenVertex_injective k⟩

/-- The graph of the `k + 1` disjoint edges `{2i, 2i + 1}`. -/
def matchingGraph (k : ℕ) : Finset (Fin (2 * (k + 1)) × Fin (2 * (k + 1))) :=
  Finset.univ.image (fun i : Fin (k + 1) => (evenVertex k i, oddVertex k i))

/-- The set `S_k = {2i}` of even endpoints, one endpoint per edge. -/
def matchingSet (k : ℕ) : Finset (Fin (2 * (k + 1))) :=
  Finset.univ.map (evenEmb k)

/-- The even endpoints of the edges indexed by `T ⊆ Fin (k + 1)`. -/
def evenImage (k : ℕ) (T : Finset (Fin (k + 1))) : Finset (Fin (2 * (k + 1))) :=
  T.map (evenEmb k)

lemma evenImage_univ (k : ℕ) : evenImage k Finset.univ = matchingSet k := rfl

lemma mem_evenImage {k : ℕ} {T : Finset (Fin (k + 1))} {a : Fin (2 * (k + 1))} :
    a ∈ evenImage k T ↔ ∃ i ∈ T, evenVertex k i = a := by
  simp [evenImage, Finset.mem_map, evenEmb]

lemma evenVertex_mem_evenImage {k : ℕ} {T : Finset (Fin (k + 1))} {i : Fin (k + 1)}
    (hi : i ∈ T) : evenVertex k i ∈ evenImage k T :=
  mem_evenImage.mpr ⟨i, hi, rfl⟩

lemma evenVertex_mem_matchingSet (k : ℕ) (i : Fin (k + 1)) :
    evenVertex k i ∈ matchingSet k := by
  rw [← evenImage_univ]
  exact evenVertex_mem_evenImage (Finset.mem_univ i)

lemma oddVertex_notMem_evenImage (k : ℕ) (T : Finset (Fin (k + 1)))
    (i : Fin (k + 1)) : oddVertex k i ∉ evenImage k T := by
  intro h
  obtain ⟨j, _, hj⟩ := mem_evenImage.mp h
  exact evenVertex_ne_oddVertex k j i hj

lemma oddVertex_notMem_matchingSet (k : ℕ) (i : Fin (k + 1)) :
    oddVertex k i ∉ matchingSet k := by
  rw [← evenImage_univ]
  exact oddVertex_notMem_evenImage k _ i

lemma card_evenImage (k : ℕ) (T : Finset (Fin (k + 1))) :
    (evenImage k T).card = T.card := by
  simp [evenImage]

lemma card_matchingSet (k : ℕ) : (matchingSet k).card = k + 1 := by
  simp [matchingSet]

lemma card_compl_matchingSet (k : ℕ) : (matchingSet k)ᶜ.card = k + 1 := by
  have h := Finset.card_add_card_compl (matchingSet k)
  rw [card_matchingSet, Fintype.card_fin] at h
  omega

lemma mem_matchingGraph {k : ℕ} {a b : Fin (2 * (k + 1))} :
    (a, b) ∈ matchingGraph k ↔
    ∃ i : Fin (k + 1), evenVertex k i = a ∧ oddVertex k i = b := by
  simp only [matchingGraph, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]

/-- The only edge between the even endpoint `2i` and the odd endpoint `2j+1` is
the `i`-th edge itself: crossing one edge and landing on the partner of another
is impossible. -/
lemma graphAdj_evenVertex_oddVertex (k : ℕ) (i j : Fin (k + 1)) :
    GraphAdj (matchingGraph k) (evenVertex k i) (oddVertex k j) ↔ i = j := by
  constructor
  · rintro (h | h)
    · obtain ⟨t, ht, hbj⟩ := mem_matchingGraph.mp h
      have hti : t = i := evenVertex_injective k ht
      subst hti
      exact oddVertex_injective k hbj
    · obtain ⟨t, ht, _⟩ := mem_matchingGraph.mp h
      exact absurd ht (evenVertex_ne_oddVertex k t j)
  · rintro rfl
    exact Or.inl (mem_matchingGraph.mpr ⟨i, rfl, rfl⟩)

/-- The even endpoints reindex `Fin (k + 1)` by `S_k`. -/
def rowEquiv (k : ℕ) : Fin (k + 1) ≃ ↥(matchingSet k) :=
  Equiv.ofBijective
    (fun i => (⟨evenVertex k i, evenVertex_mem_matchingSet k i⟩ : ↥(matchingSet k)))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => evenVertex_injective k (congrArg Subtype.val h), by
        rw [Fintype.card_fin, Fintype.card_coe, card_matchingSet]⟩)

/-- The odd partners reindex `Fin (k + 1)` by the complement of `S_k`. -/
def colEquiv (k : ℕ) : Fin (k + 1) ≃ ↥((matchingSet k)ᶜ) :=
  Equiv.ofBijective
    (fun i => (⟨oddVertex k i,
      Finset.mem_compl.mpr (oddVertex_notMem_matchingSet k i)⟩ : ↥((matchingSet k)ᶜ)))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => oddVertex_injective k (congrArg Subtype.val h), by
        rw [Fintype.card_fin, Fintype.card_coe, card_compl_matchingSet]⟩)

/-- Reindexed along the matching `2i ↦ 2i + 1`, the cut matrix at `S_k` is the
identity: row `2i` meets exactly the column `2i + 1`. -/
theorem cutMat_matchingSet_submatrix (k : ℕ) :
    (cutMat (matchingGraph k) (matchingSet k)).submatrix (rowEquiv k) (colEquiv k)
      = 1 := by
  ext i j
  simp only [Matrix.submatrix_apply, cutMat, rowEquiv, colEquiv, Equiv.ofBijective_apply,
    Matrix.one_apply]
  by_cases h : GraphAdj (matchingGraph k) (evenVertex k i) (oddVertex k j)
  · rw [ite_eq_left h, ite_eq_left ((graphAdj_evenVertex_oddVertex k i j).mp h)]
  · rw [ite_eq_right h,
      ite_eq_right (fun hij => h ((graphAdj_evenVertex_oddVertex k i j).mpr hij))]

/-- **The cut at `S_k` has cut-rank `k + 1`.** -/
theorem graphCutRank_matchingSet (k : ℕ) :
    graphCutRank (matchingGraph k) (matchingSet k) = k + 1 := by
  calc graphCutRank (matchingGraph k) (matchingSet k)
      = ((cutMat (matchingGraph k) (matchingSet k)).submatrix
          (rowEquiv k) (colEquiv k)).rank := by
        rw [Matrix.rank_submatrix]
        rfl
    _ = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2)).rank := by
        rw [cutMat_matchingSet_submatrix]
    _ = k + 1 := by simp

/-- The even endpoints of `T` reindex `↥T` by `evenImage T`. -/
def evenImageRowEquiv (k : ℕ) (T : Finset (Fin (k + 1))) :
    ↥T ≃ ↥(evenImage k T) :=
  Equiv.ofBijective
    (fun i => (⟨evenVertex k i.1, evenVertex_mem_evenImage i.2⟩ : ↥(evenImage k T)))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => Subtype.ext (evenVertex_injective k (congrArg Subtype.val h)), by
        rw [Fintype.card_coe, Fintype.card_coe, card_evenImage]⟩)

/-- The odd partners of the edges in `T`, as vertices outside `evenImage T`. -/
def evenImageColMap (k : ℕ) (T : Finset (Fin (k + 1))) :
    ↥T → ↥((evenImage k T)ᶜ) :=
  fun i => ⟨oddVertex k i.1,
    Finset.mem_compl.mpr (oddVertex_notMem_evenImage k T i.1)⟩

/-- On the rows `↥T` and the paired columns, the cut matrix at `evenImage T` is
the identity. -/
theorem cutMat_evenImage_submatrix (k : ℕ) (T : Finset (Fin (k + 1))) :
    (cutMat (matchingGraph k) (evenImage k T)).submatrix
        (evenImageRowEquiv k T) (evenImageColMap k T) = 1 := by
  ext i j
  simp only [Matrix.submatrix_apply, cutMat, evenImageRowEquiv, evenImageColMap,
    Equiv.ofBijective_apply, Matrix.one_apply]
  by_cases h : GraphAdj (matchingGraph k) (evenVertex k i.1) (oddVertex k j.1)
  · have hij : i = j :=
      Subtype.ext ((graphAdj_evenVertex_oddVertex k i.1 j.1).mp h)
    rw [ite_eq_left h, ite_eq_left hij]
  · rw [ite_eq_right h,
      ite_eq_right (fun hij => h ((graphAdj_evenVertex_oddVertex k i.1 j.1).mpr
        (Subtype.ext_iff.mp hij)))]

/-- **A cut selecting a subfamily `T` of the edges has cut-rank `|T|`.** Each
selected edge contributes exactly one independent crossing edge. -/
theorem graphCutRank_evenImage (k : ℕ) (T : Finset (Fin (k + 1))) :
    graphCutRank (matchingGraph k) (evenImage k T) = T.card := by
  have hle : graphCutRank (matchingGraph k) (evenImage k T) ≤ T.card := by
    calc graphCutRank (matchingGraph k) (evenImage k T)
        = (cutMat (matchingGraph k) (evenImage k T)).rank := rfl
      _ ≤ Fintype.card ↥(evenImage k T) := Matrix.rank_le_card_height _
      _ = (evenImage k T).card := Fintype.card_coe _
      _ = T.card := card_evenImage k T
  have hge : T.card ≤ graphCutRank (matchingGraph k) (evenImage k T) := by
    calc T.card = (1 : Matrix ↥T ↥T (ZMod 2)).rank := by simp
      _ = ((cutMat (matchingGraph k) (evenImage k T)).submatrix
            (evenImageRowEquiv k T) (evenImageColMap k T)).rank := by
          rw [cutMat_evenImage_submatrix]
      _ ≤ (cutMat (matchingGraph k) (evenImage k T)).rank :=
          Matrix.rank_submatrix_le _ _ _
      _ = graphCutRank (matchingGraph k) (evenImage k T) := rfl
  exact le_antisymm hle hge

/-- Every cut with at most `k` selected edges lies in the graph-level level set
`ρ ≤ k`, i.e. the state-level threshold `r = 2^k` of P34-2. -/
theorem evenImage_mem_rankLevel (k : ℕ) {T : Finset (Fin (k + 1))}
    (h : T.card ≤ k) : evenImage k T ∈ rankLevel (matchingGraph k) k := by
  simp only [rankLevel, Set.mem_ofPred_eq]
  rw [graphCutRank_evenImage]
  exact h

/-- **`S_k` is outside `ρ ≤ k`**: its cut-rank is `k + 1`. -/
theorem matchingSet_not_mem_rankLevel (k : ℕ) :
    matchingSet k ∉ rankLevel (matchingGraph k) k := by
  simp only [rankLevel, Set.mem_ofPred_eq]
  rw [graphCutRank_matchingSet]
  omega

/-- **The level set `ρ ≤ k` is not closed under union** for `k ≥ 1`: the `k`
edges `Fin (k+1)` minus the last index and the single last edge both select cuts
of rank at most `k`, but their union is `S_k`, of rank `k + 1`. -/
theorem rankLevel_matching_not_unionClosed (k : ℕ) (hk : 1 ≤ k) :
    ¬ UnionClosed (rankLevel (matchingGraph k) k) := by
  intro hU
  set last : Fin (k + 1) := ⟨k, by omega⟩ with hlast
  have hcard : (Finset.univ.erase last).card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hmem1 : evenImage k (Finset.univ.erase last) ∈ rankLevel (matchingGraph k) k :=
    evenImage_mem_rankLevel k (by omega)
  have hmem2 : evenImage k ({last} : Finset (Fin (k + 1))) ∈
      rankLevel (matchingGraph k) k :=
    evenImage_mem_rankLevel k (by simpa using hk)
  have hset : Finset.univ.erase last ∪ ({last} : Finset (Fin (k + 1))) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, Finset.mem_univ]
    constructor
    · rintro _; trivial
    · intro _
      by_cases hi : i = last
      · exact Or.inr hi
      · exact Or.inl ⟨hi, trivial⟩
  have hunion : evenImage k (Finset.univ.erase last) ∪ evenImage k {last} =
      matchingSet k := by
    simp only [evenImage]
    rw [← Finset.map_union, hset]
    rfl
  have hU' := hU _ _ hmem1 hmem2
  rw [hunion] at hU'
  exact matchingSet_not_mem_rankLevel k hU'

/-- **The level set `ρ ≤ k` is not a Boolean cut family** for `k ≥ 1`: it fails
the union-closure law of `IsBooleanCutFamily`. -/
theorem rankLevel_matching_not_isBooleanCutFamily (k : ℕ) (hk : 1 ≤ k) :
    ¬ IsBooleanCutFamily (rankLevel (matchingGraph k) k) := by
  intro h
  exact rankLevel_matching_not_unionClosed k hk fun S T hS hT => h.union_mem hS hT

/-- The literal graph-level threshold `2^k` is not the threshold of P34-2: since
`ρ(S_k) = k + 1 ≤ 2^k`, `S_k` does lie in `rankLevel G_k (2^k)`. The state-level
threshold `r = 2^k` corresponds to `ρ ≤ k`, as used above. -/
theorem matchingSet_mem_rankLevel_pow_two (k : ℕ) :
    matchingSet k ∈ rankLevel (matchingGraph k) (2 ^ k) := by
  simp only [rankLevel, Set.mem_ofPred_eq]
  rw [graphCutRank_matchingSet]
  have h : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k))
  exact h

end

end QuantumComplexityTheory.Shallow2DBoundary
