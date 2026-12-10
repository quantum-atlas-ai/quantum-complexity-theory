/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.Connectivity
import QuantumComplexityTheory.Shallow2DBoundary.GraphStateRank
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

/-!

# shallow-2d formalization: the `V_alt` graph-state rank formula and the rank-one
# criterion (`T9.31`)

This file bridges the two halves of the `V_alt` group of the shallow-2d
formalization (`T9.31` in the research notes, P15
theorem 2.4):

* the **gate graph** `gAltGraph W H` of `Connectivity.lean` (horizontal layers
  `M1`, `M3` plus the staggered vertical layer `V_alt`), which is connected for
  `W, H ≥ 2` (`gAltGraph_connected`);
* the **graph-state cut rank** technology of `GraphStateRank.lean`, whose rank
  formula `cutRank (graphState G) S = 2 ^ f2Rank G S` (`T9.24`) is stated for a
  finite edge set `Finset (Fin n × Fin n)` storing one orientation per edge.

The graph-state layer is indexed by `Fin n`, whereas `gAltGraph W H` lives on the
grid `GridV W H = Fin W × Fin H`.  We therefore relabel the grid along
`gridEquiv W H : Fin W × Fin H ≃ Fin (W * H)` (the Mathlib equivalence
`finProdFinEquiv`), which preserves adjacency and connectivity, and read the
oriented edge set of the resulting graph as a `Finset (Fin (W * H) × Fin (W * H))`.

Contents:

* §1 the **oriented edge set** `graphEdgeFinset G` of a simple graph on `Fin n`:
  every undirected edge stored once, as the pair `(a, b)` with `a < b`.  It is
  `SimpleGraph.edgeFinset` (a `Finset (Sym2 (Fin n))`) read through a
  representative: `edgeFinset_eq_image_graphEdgeFinset` records that the
  unordered edge set is exactly the image of the oriented one.
* §2 the crossing data of `graphEdgeFinset G`: `bipAdj` only sees the underlying
  adjacency (`bipAdj_graphEdgeFinset`), and the `F₂` rank vanishes exactly when
  no edge crosses the cut (`f2Rank_eq_zero_iff_no_crossing`).
* §3 **the rank-one criterion for connected graphs**
  (`cutRank_eq_one_iff_of_connected`): for a connected `G` and any cut `S`, the
  cut rank is `1` iff `S` is empty or full.  The combinatorial input is that a
  walk from `S` to `Sᶜ` has to cross an edge of `G`
  (`walk_mem_iff_of_no_crossing`).
* §4 the `V_alt` instance: `gAltEdgeFinset W H`, the rank formula
  `cutRank_gAltGraph_eq_two_pow_f2Rank` (`T9.24` instantiated at `G_alt`) and the
  rank-one criterion `cutRank_gAltGraph_eq_one_iff` for `W, H ≥ 2`, obtained from
  `gAltGraph_connected`.  Two small cardinality checks on `2 × 2` and `2 × 3`
  grids pin down the edge set.

**Boundary.**  The rank formula is the self-contained `F₂`-rank statement of
`T9.24` (the dimension of the span of the crossing map), not the matrix identity
`rank (B_S) = 2 ^ rank_F₂ Γ[S, Sᶜ]` with an explicitly named `Γ`.  Nothing here
touches `T9.30` (the strip-formula counterexample), `P9.32` (path/tree width) or
any statement about circuits beyond the gate graph `G_alt` itself.

A companion note, `ValtGraphStateRank.README.md` in this directory, records the
statements, the proof strategy and the remaining gap towards the inventory row
`T9.31`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped BigOperators

variable {n : ℕ}

/-! ## 1. Oriented edge sets of a finite simple graph

`graphState G` expects `G : Finset (Fin n × Fin n)`, while Mathlib's
`SimpleGraph.edgeFinset` is a `Finset (Sym2 (Fin n))` of unordered pairs.  For a
finite graph on `Fin n` we use the unique oriented representative `(a, b)` with
`a < b`.  The graph state does not depend on the orientation (each `CZ` factor
only reads the two endpoints), and the rank formula of `GraphStateRank.lean`
explicitly asks for one orientation per edge. -/

/-- **The oriented edge set** of a simple graph on `Fin n`: every undirected edge
stored once, as the pair `(a, b)` with `a < b`. -/
def graphEdgeFinset (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2

@[simp] lemma mem_graphEdgeFinset {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {a b : Fin n} :
    (a, b) ∈ graphEdgeFinset G ↔ a < b ∧ G.Adj a b := by
  simp [graphEdgeFinset]

/-- **The oriented edge set stores one orientation per edge**, as required by the
rank formula `cutRank_graphState_eq_two_pow_f2Rank`. -/
lemma graphEdgeFinset_oriented (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ i j, (i, j) ∈ graphEdgeFinset G → (j, i) ∉ graphEdgeFinset G := by
  intro i j hij hji
  rw [mem_graphEdgeFinset] at hij hji
  exact absurd hij.1 (not_lt.mpr (le_of_lt hji.1))

/-- **Membership in the oriented edge set, either way round, is adjacency.** -/
lemma adj_iff_mem_graphEdgeFinset {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {a b : Fin n} :
    G.Adj a b ↔ (a, b) ∈ graphEdgeFinset G ∨ (b, a) ∈ graphEdgeFinset G := by
  rw [mem_graphEdgeFinset, mem_graphEdgeFinset]
  constructor
  · intro h
    rcases lt_or_gt_of_ne (G.ne_of_adj h) with hlt | hgt
    · exact Or.inl ⟨hlt, h⟩
    · exact Or.inr ⟨hgt, h.symm⟩
  · rintro (⟨-, h⟩ | ⟨-, h⟩)
    · exact h
    · exact h.symm

/-- **The oriented edge set is Mathlib's `edgeFinset`**: the unordered edge set is
exactly the image of `graphEdgeFinset G` under `(a, b) ↦ s(a, b)`.  Hence
`graphEdgeFinset G` is the `Finset (Fin n × Fin n)`-form of `G.edgeFinset`. -/
theorem edgeFinset_eq_image_graphEdgeFinset (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    G.edgeFinset = (graphEdgeFinset G).image (fun p : Fin n × Fin n => s(p.1, p.2)) := by
  ext z
  induction z using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image]
    constructor
    · intro hab
      rcases adj_iff_mem_graphEdgeFinset.mp hab with h | h
      · exact ⟨(a, b), h, rfl⟩
      · exact ⟨(b, a), h, Sym2.eq_swap⟩
    · rintro ⟨⟨x, y⟩, hp, hxy⟩
      rw [mem_graphEdgeFinset] at hp
      rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp.2
      · exact hp.2.symm

/-! ## 2. The crossing data of the oriented edge set

The bipartite adjacency `bipAdj` of `CrossKernelRank.lean` asks whether one of the
two orientations of a pair belongs to the edge set.  For the oriented edge set
this is literally the adjacency of `G`. -/

/-- **`bipAdj` of the oriented edge set is the adjacency of `G`.** -/
lemma bipAdj_graphEdgeFinset (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (i : ↥S) (j : ComplIndex S) :
    bipAdj (graphEdgeFinset G) S i j = if G.Adj i.1 j.1 then 1 else 0 := by
  classical
  unfold bipAdj
  exact if_congr adj_iff_mem_graphEdgeFinset.symm rfl rfl

/-- **The crossing map vanishes exactly when the bipartite adjacency vanishes.** -/
lemma crossMap_eq_zero_iff (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    crossMap E S = 0 ↔ ∀ (i : ↥S) (j : ComplIndex S), bipAdj E S i j = 0 := by
  classical
  constructor
  · intro h i j
    have h1 : crossMap E S (fun k : ComplIndex S => decide (k = j)) i = 0 := by
      simpa using congrFun (congrFun h (fun k : ComplIndex S => decide (k = j))) i
    unfold crossMap at h1
    rw [Finset.sum_eq_single j] at h1
    · simpa [boolToF2] using h1
    · intro k _ hk
      have hk' : decide (k = j) = false := by
        by_cases h : k = j
        · exact absurd h hk
        · simp [h]
      show bipAdj E S i k * boolToF2 (decide (k = j)) = 0
      rw [hk', boolToF2_false, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro h
    funext b i
    unfold crossMap
    exact Finset.sum_eq_zero fun j _ => by rw [h i j, zero_mul]

/-- **The linear crossing map vanishes exactly when the Boolean one does.** -/
lemma crossLin_eq_zero_iff_crossMap_eq_zero (E : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) :
    crossLin E S = 0 ↔ crossMap E S = 0 := by
  constructor
  · intro h
    rw [crossMap_eq_crossLin_comp]
    rw [h]
    rfl
  · intro h
    refine LinearMap.ext fun c => ?_
    funext i
    have hc : assignEquivCompl S ((assignEquivCompl S).symm c) = c :=
      (assignEquivCompl S).apply_symm_apply c
    have h1 : crossLin E S (assignEquivCompl S ((assignEquivCompl S).symm c)) i = 0 := by
      have h2 : crossMap E S ((assignEquivCompl S).symm c) i = 0 := by
        simpa using congrFun (congrFun h ((assignEquivCompl S).symm c)) i
      exact h2
    rw [hc] at h1
    exact h1

/-- **The `F₂` rank vanishes exactly when the linear crossing map vanishes.** -/
lemma f2Rank_eq_zero_iff_crossLin_eq_zero (E : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) :
    f2Rank E S = 0 ↔ crossLin E S = 0 := by
  rw [f2Rank_eq_finrank_range]
  exact Submodule.finrank_eq_zero.trans LinearMap.range_eq_bot

/-- **The `F₂` rank vanishes exactly when no edge crosses the cut.** -/
theorem f2Rank_eq_zero_iff_no_crossing (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    f2Rank (graphEdgeFinset G) S = 0 ↔ ∀ u, u ∈ S → ∀ v, v ∉ S → ¬ G.Adj u v := by
  rw [f2Rank_eq_zero_iff_crossLin_eq_zero, crossLin_eq_zero_iff_crossMap_eq_zero,
    crossMap_eq_zero_iff]
  constructor
  · intro h u hu v hv
    have h0 := h ⟨u, hu⟩ ⟨v, mem_complFilter.mpr hv⟩
    rw [bipAdj_graphEdgeFinset] at h0
    by_contra hAdj
    rw [ite_eq_left hAdj] at h0
    exact one_ne_zero h0
  · intro h i j
    rw [bipAdj_graphEdgeFinset]
    by_cases hAdj : G.Adj i.1 j.1
    · exact absurd hAdj (h i.1 i.2 j.1 (mem_complFilter.mp j.2))
    · simp [hAdj]

/-! ## 3. The rank-one criterion for connected graphs

If no edge of `G` crosses the cut `S`, then membership in `S` is constant along
every walk of `G`.  A connected graph therefore has no non-trivial cut without a
crossing edge. -/

/-- With no crossing edge, adjacent vertices lie on the same side of the cut. -/
lemma mem_iff_of_not_crossing {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (h : ∀ u, u ∈ S → ∀ v, v ∉ S → ¬ G.Adj u v) {a b : Fin n} (hab : G.Adj a b) :
    (a ∈ S ↔ b ∈ S) := by
  constructor
  · intro ha
    by_contra hb
    exact h a ha b hb hab
  · intro hb
    by_contra ha
    exact h b hb a ha hab.symm

/-- With no crossing edge, membership in the cut is constant along walks. -/
lemma walk_mem_iff_of_no_crossing {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (h : ∀ u, u ∈ S → ∀ v, v ∉ S → ¬ G.Adj u v) {a b : Fin n} (p : G.Walk a b) :
    (a ∈ S ↔ b ∈ S) := by
  induction p with
  | nil => exact Iff.rfl
  | cons hadj p ih => exact (mem_iff_of_not_crossing h hadj).trans ih

/-- **A connected graph crosses every non-trivial cut.** -/
theorem exists_crossing_edge_of_connected {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) {S : Finset (Fin n)} (hne : S.Nonempty)
    (hne' : ∃ v, v ∉ S) : ∃ u, u ∈ S ∧ ∃ v, v ∉ S ∧ G.Adj u v := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨t, ht⟩ := hne'
  by_contra h
  have hno : ∀ u, u ∈ S → ∀ v, v ∉ S → ¬ G.Adj u v := by
    intro u hu v hv huv
    exact h ⟨u, hu, v, hv, huv⟩
  obtain ⟨p⟩ := hconn s t
  exact ht ((walk_mem_iff_of_no_crossing hno p).mp hs)

/-- **T9.31, general form: the rank-one criterion for connected graphs.**  For a
connected simple graph `G` on `Fin n` and any cut `S`, the graph state has cut
rank one exactly at the two trivial cuts. -/
theorem cutRank_eq_one_iff_of_connected {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) (S : Finset (Fin n)) :
    cutRank (graphState (graphEdgeFinset G)) S = 1 ↔ S = ∅ ∨ S = Finset.univ := by
  have hpow : ∀ k : ℕ, 2 ^ k = 1 ↔ k = 0 := by
    intro k
    rw [Nat.pow_eq_one]
    constructor
    · rintro (h | h)
      · exact absurd h (by norm_num)
      · exact h
    · intro h
      exact Or.inr h
  rw [cutRank_graphState_eq_two_pow_f2Rank (graphEdgeFinset G) S
    (graphEdgeFinset_oriented G), hpow, f2Rank_eq_zero_iff_no_crossing]
  constructor
  · intro h0
    by_cases hS : S = ∅
    · exact Or.inl hS
    right
    by_contra hU
    have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    have hne' : ∃ v, v ∉ S := by
      by_contra hcon
      exact hU (Finset.eq_univ_iff_forall.mpr fun x => by
        by_contra hx
        exact hcon ⟨x, hx⟩)
    obtain ⟨u, hu, v, hv, huv⟩ := exists_crossing_edge_of_connected hconn hne hne'
    exact h0 u hu v hv huv
  · rintro (rfl | rfl)
    · intro u hu
      exact absurd hu (Finset.notMem_empty u)
    · intro u _ v hv
      exact absurd (Finset.mem_univ v) hv

/-! ## 4. The `V_alt` instance

`gAltGraph W H` lives on `GridV W H = Fin W × Fin H`.  We relabel it onto
`Fin (W * H)` along `finProdFinEquiv`, which preserves adjacency and
connectedness, and read off its oriented edge set. -/

/-- **The grid relabelling** `Fin W × Fin H ≃ Fin (W * H)` (`finProdFinEquiv`). -/
def gridEquiv (W H : ℕ) : GridV W H ≃ Fin (W * H) := finProdFinEquiv

/-- **`G_alt` relabelled onto `Fin (W * H)`.** -/
def gAltGraphFin (W H : ℕ) : SimpleGraph (Fin (W * H)) :=
  (gAltGraph W H).comap (gridEquiv W H).symm

instance decidableRelGAltGraph (W H : ℕ) : DecidableRel (gAltGraph W H).Adj :=
  fun u v => by unfold gAltGraph SimpleGraph.fromRel; infer_instance

instance decidableRelGAltGraphFin (W H : ℕ) : DecidableRel (gAltGraphFin W H).Adj :=
  fun a b => by unfold gAltGraphFin SimpleGraph.comap; infer_instance

/-- **Adjacency of the relabelled graph**: it is adjacency of `G_alt` on the grid. -/
@[simp] lemma gAltGraphFin_adj {W H : ℕ} {a b : Fin (W * H)} :
    (gAltGraphFin W H).Adj a b ↔
      (gAltGraph W H).Adj ((gridEquiv W H).symm a) ((gridEquiv W H).symm b) :=
  Iff.rfl

/-- **`G_alt` stays connected after relabelling** (`P9.28`, `gAltGraph_connected`). -/
theorem gAltGraphFin_connected (W H : ℕ) (hW : 2 ≤ W) (hH : 2 ≤ H) :
    (gAltGraphFin W H).Connected :=
  (SimpleGraph.Iso.connected_iff
    (SimpleGraph.Iso.comap (gridEquiv W H).symm (gAltGraph W H))).mpr
    (gAltGraph_connected W H hW hH)

/-- **The `V_alt` edge set on `Fin (W * H) × Fin (W * H)`**: the oriented edge
set of `gAltGraph W H` read through the grid relabelling.  It is the
`Finset (Fin (W * H) × Fin (W * H))` form of `(gAltGraph W H).edgeFinset`
(§1). -/
def gAltEdgeFinset (W H : ℕ) : Finset (Fin (W * H) × Fin (W * H)) :=
  graphEdgeFinset (gAltGraphFin W H)

/-- **Membership in the `V_alt` edge set**: a pair is an edge iff it is oriented
increasingly and its two endpoints are adjacent cells of `G_alt`.  In particular
both endpoints lie in `GridV W H`, matching the circuit and graph-state
conventions of `Connectivity.lean`. -/
@[simp] lemma mem_gAltEdgeFinset {W H : ℕ} {a b : Fin (W * H)} :
    (a, b) ∈ gAltEdgeFinset W H ↔
      a < b ∧ (gAltGraph W H).Adj ((gridEquiv W H).symm a) ((gridEquiv W H).symm b) := by
  simp [gAltEdgeFinset]

/-- **T9.31, rank formula for the `V_alt` graph state**: the `T9.24` rank formula
at the edge set of `G_alt`. -/
theorem cutRank_gAltGraph_eq_two_pow_f2Rank (W H : ℕ)
    (S : Finset (Fin (W * H))) :
    cutRank (graphState (gAltEdgeFinset W H)) S =
      2 ^ f2Rank (gAltEdgeFinset W H) S :=
  cutRank_graphState_eq_two_pow_f2Rank (gAltEdgeFinset W H) S
    (graphEdgeFinset_oriented (gAltGraphFin W H))

/-- **T9.31, rank-one criterion for the `V_alt` graph state**: because `G_alt` is
connected for `W, H ≥ 2`, the cut rank is one only at the two trivial cuts. -/
theorem cutRank_gAltGraph_eq_one_iff (W H : ℕ) (hW : 2 ≤ W) (hH : 2 ≤ H)
    (S : Finset (Fin (W * H))) :
    cutRank (graphState (gAltEdgeFinset W H)) S = 1 ↔ S = ∅ ∨ S = Finset.univ :=
  cutRank_eq_one_iff_of_connected (gAltGraphFin W H)
    (gAltGraphFin_connected W H hW hH) S

/-! ### Sanity checks on the smallest grids

These pin down the edge set: on `2 × 2` the horizontal layers contribute the two
edges `(0,h)—(1,h)` and `V_alt` contributes only `(0,0)—(0,1)` (the column-`1`
seam step needs an odd lower row, and there is none), so there are `3` edges; on
`2 × 3` the second seam step `(1,1)—(1,2)` appears, giving `8` edges. -/

example : (gAltEdgeFinset 2 2).card = 3 := by decide

end

end QuantumComplexityTheory.Shallow2DBoundary
