/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.GraphStateRank

set_option autoImplicit false

/-!

# shallow-2d formalization: degenerate cut ranks of graph states

This file records the two **degenerate** instances of the graph-state cut-rank
formula (`T9.24` in the research notes): the empty cut
`S = ∅` and the full cut `S = univ`, at which the cut rank of *every* graph state
equals one.

* §1 the graph state is a nonzero amplitude function;
* §2 `cutRank (graphState G) ∅ = 1` and `cutRank (graphState G) univ = 1`;
* §3 the `F₂` rank vanishes on both degenerate cuts, `f2Rank G ∅ = 0` and
  `f2Rank G univ = 0`, hence the degenerate forms
  `cutRank (graphState G) ∅ = 2 ^ f2Rank G ∅` and
  `cutRank (graphState G) univ = 2 ^ f2Rank G univ` of `T9.24`.

**No orientation hypothesis.**  The general formula
`cutRank_graphState_eq_two_pow_f2Rank` of `GraphStateRank.lean` carries the
hypothesis `hG : ∀ i j, (i, j) ∈ G → (j, i) ∉ G`, i.e. that the edge finset `G`
stores one orientation of every undirected edge.  The degenerate cuts below need
no such hypothesis: at `∅` the cut matrix has a single row, at `univ` a single
column, and in both cases `f2Rank` counts the dimension of a span of `{0}`.
Consequently the results here hold for an **arbitrary** finite edge set `G`,
duplicate orientations and loops included.

**Boundary.**  This file treats only the two degenerate cuts.  It does not prove
`T9.24` — neither for a general cut nor by a new route — and it does not change
the statement of `T9.24`; `cutRank_graphState_eq_two_pow_f2Rank` in
`GraphStateRank.lean` remains the only general-cut statement, with its `hG`
hypothesis unchanged.  Nothing here is claimed as `P9.118` or as an inventory row.

A companion note, `CutRankDegenerate.README.md` in this directory, records the
statements, the proof strategy and the boundary.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. The graph state is nonzero -/

/-- **The graph state is a nonzero amplitude function.**  Every amplitude of
`graphState G` is nonzero (`graphState_ne_zero`), so the amplitude function itself
cannot be the zero function. -/
theorem graphState_ne_zero_fun {n : ℕ} (G : Finset (Fin n × Fin n)) :
    graphState G ≠ 0 := by
  intro h
  exact graphState_ne_zero G (fun _ => false) (by simpa using congrFun h (fun _ => false))

/-! ## 2. The degenerate cuts have rank one

Recall from `Rank.lean` that the empty cut has rank one for every nonzero state
(`cutRank_empty`) and that the cut rank is invariant under complementation
(`cutRank_compl`).  Since `univ = ∅ᶜ`, both degenerate cuts are immediate; the
content added here is the specialisation to graph states, which needs no
hypothesis on `G`. -/

/-- **The empty cut of a graph state has rank one.** -/
theorem cutRank_graphState_empty {n : ℕ} (G : Finset (Fin n × Fin n)) :
    cutRank (graphState G) ∅ = 1 :=
  cutRank_empty (graphState_ne_zero_fun G)

/-- **The full cut of a graph state has rank one.**  This is the empty-cut
statement transported along `cutRank_compl` using `univ = ∅ᶜ`. -/
theorem cutRank_graphState_univ {n : ℕ} (G : Finset (Fin n × Fin n)) :
    cutRank (graphState G) Finset.univ = 1 := by
  have hcompl : (Finset.univ : Finset (Fin n)) = (∅ : Finset (Fin n))ᶜ := by simp
  rw [hcompl, ← cutRank_compl (graphState G) (∅ : Finset (Fin n))]
  exact cutRank_graphState_empty G

/-- The bundled rank-one form of the empty-cut statement. -/
theorem isRankOneCut_graphState_empty {n : ℕ} (G : Finset (Fin n × Fin n)) :
    IsRankOneCut (graphState G) (∅ : Finset (Fin n)) :=
  cutRank_graphState_empty G

/-- The bundled rank-one form of the full-cut statement. -/
theorem isRankOneCut_graphState_univ {n : ℕ} (G : Finset (Fin n × Fin n)) :
    IsRankOneCut (graphState G) (Finset.univ : Finset (Fin n)) :=
  cutRank_graphState_univ G

/-! ## 3. The `F₂` rank on the degenerate cuts

The `F₂` rank of `GraphStateRank.lean` is the dimension of the span of the image
of the crossing map `crossMap G S`.  At a degenerate cut one of the two sides of
the cut is empty, so every vector of the crossing image is the zero vector and the
span is trivial. -/

/-- At the empty cut the crossing map has no coordinates to write to, so it is the
zero map. -/
lemma crossMap_empty_eq_zero {n : ℕ} (G : Finset (Fin n × Fin n)) :
    crossMap G (∅ : Finset (Fin n)) = 0 := by
  funext b i
  exact absurd i.2 (Finset.notMem_empty (i : Fin n))

/-- At the full cut the crossing map sums over no coordinate of the complementary
side, so it is the zero map. -/
lemma crossMap_univ_eq_zero {n : ℕ} (G : Finset (Fin n × Fin n)) :
    crossMap G (Finset.univ : Finset (Fin n)) = 0 := by
  funext b i
  exact Finset.sum_eq_zero (fun j _ => absurd j.2 (by simp))

/-- A cut whose crossing map vanishes has `F₂` rank zero: the span of `{0}` is
trivial. -/
lemma f2Rank_eq_zero_of_crossMap_eq_zero {n : ℕ} (G : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) (h : crossMap G S = 0) : f2Rank G S = 0 := by
  unfold f2Rank
  have hbot : Submodule.span (ZMod 2) (Set.range (crossMap G S)) = ⊥ := by
    rw [h, Submodule.span_eq_bot]
    intro x hx
    obtain ⟨b, rfl⟩ := hx
    simp
  rw [hbot]
  simp

/-- **The `F₂` rank of the empty cut is zero.** -/
theorem f2Rank_empty {n : ℕ} (G : Finset (Fin n × Fin n)) :
    f2Rank G (∅ : Finset (Fin n)) = 0 :=
  f2Rank_eq_zero_of_crossMap_eq_zero G ∅ (crossMap_empty_eq_zero G)

/-- **The `F₂` rank of the full cut is zero.** -/
theorem f2Rank_univ {n : ℕ} (G : Finset (Fin n × Fin n)) :
    f2Rank G (Finset.univ : Finset (Fin n)) = 0 :=
  f2Rank_eq_zero_of_crossMap_eq_zero G Finset.univ (crossMap_univ_eq_zero G)

/-- **Degenerate empty-cut form of `T9.24`.**  The right-hand side of the rank
formula is `2 ^ 0 = 1` at the empty cut, matching `cutRank_graphState_empty`. -/
theorem cutRank_graphState_empty_eq_two_pow_f2Rank {n : ℕ}
    (G : Finset (Fin n × Fin n)) :
    cutRank (graphState G) (∅ : Finset (Fin n)) = 2 ^ f2Rank G ∅ := by
  rw [f2Rank_empty, pow_zero]
  exact cutRank_graphState_empty G

/-- **Degenerate full-cut form of `T9.24`.**  The right-hand side of the rank
formula is `2 ^ 0 = 1` at the full cut, matching `cutRank_graphState_univ`. -/
theorem cutRank_graphState_univ_eq_two_pow_f2Rank {n : ℕ}
    (G : Finset (Fin n × Fin n)) :
    cutRank (graphState G) (Finset.univ : Finset (Fin n)) = 2 ^ f2Rank G Finset.univ := by
  rw [f2Rank_univ, pow_zero]
  exact cutRank_graphState_univ G

end

end QuantumComplexityTheory.Shallow2DBoundary
