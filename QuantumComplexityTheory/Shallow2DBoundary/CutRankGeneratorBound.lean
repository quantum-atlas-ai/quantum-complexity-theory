import QuantumComplexityTheory.Shallow2DBoundary.BondByCrossing
import QuantumComplexityTheory.Shallow2DBoundary.GraphStateRank
import QuantumComplexityTheory.Shallow2DBoundary.CutRankBasic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!

# shallow-2d formalization: cut-rank generation bound and level sets (P38-2)

the research draft, §2.2, Lemma P38-2
has three parts for the cut rank `rank B_S` of an instance across the cut
`S | Sᶜ`:

1. **generation bound** `rank B_S(ψ(U)) ≤ 2 ^ w(S)` for an arbitrary instance,
   where `w(S)` is the number of crossing two-qubit gates of the whole circuit;
2. **graph/diagonal exact formula** `rank B_S = 2 ^ ρ(S)` in the graph-state
   subfamily, `ρ(S) = rk_{𝔽₂} Γ[S, Sᶜ]`;
3. **level set** `F_r = {S : rank B_S ≤ r} = {S : ρ(S) ≤ log₂ r}` in that
   subfamily, with `F_1` the unions of connected components of `Γ`.

The generation bound of item 1 is already the theorem
`cutRank_applyCircuit_allZero_le_two_pow_crossing2q` of `BondByCrossing.lean`
(product input `|0^n⟩`, exponent `crossing2q`, all two-qubit gates counted). The
present file restates it under the name `cutRank_le_two_pow_crossing2q` and then
supplies the two missing bridges:

* `f2Rank_eq_graphCutRank` — the `𝔽₂` rank `f2Rank` of `GraphStateRank.lean`
  (the dimension of the span of the image of the crossing map `crossMap`) **is**
  the rank of the graph cut matrix `Γ[S, Sᶜ]`, i.e. `graphCutRank`. This is the
  identification that `GraphStateRank.lean` explicitly leaves open
  ("it does not identify that dimension with the rank of an explicit adjacency
  submatrix `Γ[S, Sᶜ]`");
* `cutRank_graphState_eq_two_pow_graphCutRank` — the graph-state exact formula
  `cutRank (graphState G) S = 2 ^ graphCutRank G S`, obtained by rewriting
  `cutRank_graphState_eq_two_pow_f2Rank` with that bridge;
* `mem_rankLevelCut_iff_pow_le` and `mem_rankLevelCut_iff` — the two forms of the
  level set `F_r = {S : cutRank (graphState G) S ≤ r}`: the `2 ^ ρ ≤ r` form and
  the `ρ ≤ Nat.log2 r` form (`1 ≤ r`);
* `rankLevelCut_one_eq_components` — `F_1` is exactly the family of unions of
  connected components, `S ∈ F_1 ↔ ComponentsUnion G S`.

Scope (honest boundary). This file covers **Lemma P38-2 only**. It does not
formalize the support-rectangle lemma P38-1, the promise algorithm of P38-3, the
`I/4` family of P38-4, or any of P38-5–P38-11; in particular it says nothing
about `T9.19`/`T9.30`, about general `rank B_S ≤ r` for arbitrary (non-graph)
instances, or about complexity. No existing module is modified, and neither
`QuantumComplexityTheory.lean` nor the `verification/` aggregates are touched.
-/

set_option autoImplicit false

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped Matrix

variable {n : ℕ}

/-! ## 1. The generation bound (P38-2(1))

Arbitrary `Circuit` (arbitrary one-qubit gates, `CZ` and arbitrary-angle
`CPhase`), product input `|0^n⟩`, exponent the number of crossing two-qubit gate
occurrences of the whole circuit. This is the statement (2.1) of P38-2. -/

/-- **P38-2(1), generation bound.** For any circuit `C` and cut `S`,
`cutRank (applyCircuit C |0^n⟩) S ≤ 2 ^ crossing2q C S`: each crossing two-qubit
gate at most doubles the cut rank, and the all-zero product input has cut rank at
most one. -/
theorem cutRank_le_two_pow_crossing2q (C : Circuit n) (S : Finset (Fin n)) :
    cutRank (applyCircuit C (allZeroState n)) S ≤ 2 ^ crossing2q C S :=
  cutRank_applyCircuit_allZero_le_two_pow_crossing2q C S

/-! ## 2. The graph subfamily (P38-2(2))

The exact formula needs the identification `f2Rank = graphCutRank`, which is the
remaining step named in `GraphStateRank.lean`. It is proved here by comparing the
range of the crossing map with the range of the `𝔽₂` bipartite adjacency matrix:
`f2Rank` is, by definition, the dimension of the span of the image of `crossMap`,
and `Matrix.rank` is the dimension of the range of `mulVecLin`. -/

/-- The `Sᶜ`-column index type of `cutMat` is equivalent to the `ComplIndex S`
used by `crossMap` (the two finsets are propositionally, not definitionally,
equal). -/
def complIndexEquiv (S : Finset (Fin n)) : ↥(Sᶜ) ≃ ComplIndex S :=
  Finset.equivOfEq (compl_eq_filter_notMem S)

/-- The `𝔽₂` bipartite adjacency of `G` at the cut `S`, with the index types of
`cutMat`: `Matrix ↥S (ComplIndex S) (ZMod 2)`. It is `cutMat` reindexed along
`complIndexEquiv`. -/
def bipAdjMatrix (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    Matrix ↥S (ComplIndex S) (ZMod 2) :=
  Matrix.reindex (Equiv.refl ↥S) (complIndexEquiv S) (cutMat G S)

/-- Entry formula: `bipAdjMatrix` is the bipartite adjacency `bipAdj`. -/
lemma bipAdjMatrix_apply (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (i : ↥S) (j : ComplIndex S) :
    bipAdjMatrix G S i j = bipAdj G S i j := rfl

/-- **The crossing map is the matrix-vector product with `bipAdjMatrix`.** -/
lemma crossMap_eq_mulVec (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (b : ComplIndex S → Bool) :
    crossMap G S b = (bipAdjMatrix G S).mulVec (assignEquivCompl S b) := by
  funext i
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [bipAdjMatrix_apply, assignEquivCompl_apply]

/-- **`f2Rank` is the rank of the bipartite adjacency matrix.** The span of the
image of `crossMap` is the range of `mulVecLin` of that matrix: one inclusion is
`crossMap = mulVecLin ∘ assignEquivCompl`, the other uses that `assignEquivCompl`
is a bijection. -/
theorem f2Rank_eq_rank_bipAdjMatrix (G : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) :
    f2Rank G S = (bipAdjMatrix G S).rank := by
  have hspan : Submodule.span (ZMod 2) (Set.range (crossMap G S)) =
      LinearMap.range (Matrix.mulVecLin (bipAdjMatrix G S)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      exact ⟨assignEquivCompl S b, (crossMap_eq_mulVec G S b).symm⟩
    · intro x hx
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
      refine Submodule.subset_span ⟨(assignEquivCompl S).symm v, ?_⟩
      rw [crossMap_eq_mulVec, Equiv.apply_symm_apply, Matrix.mulVecLin_apply]
  unfold f2Rank Matrix.rank
  rw [hspan]

/-- **The `𝔽₂` rank of the crossing map is the graph cut-rank `ρ(S)`.** This is
the identification left open by `GraphStateRank.lean`: `f2Rank` is the dimension
of the span of the crossing image, and `graphCutRank` is the rank of the crossing
adjacency submatrix `Γ[S, Sᶜ]`; the two matrices differ only by the reindexing
`complIndexEquiv`, which preserves rank. -/
theorem f2Rank_eq_graphCutRank (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    f2Rank G S = graphCutRank G S := by
  rw [f2Rank_eq_rank_bipAdjMatrix]
  unfold graphCutRank bipAdjMatrix
  exact Matrix.rank_reindex _ _ _

/-- **P38-2(2), graph-state exact formula.** For a graph state of an edge set `G`
storing one orientation of every undirected edge, and any cut `S`,
`cutRank (graphState G) S = 2 ^ graphCutRank G S`. -/
theorem cutRank_graphState_eq_two_pow_graphCutRank (G : Finset (Fin n × Fin n))
    (hG : ∀ i j, (i, j) ∈ G → (j, i) ∉ G) (S : Finset (Fin n)) :
    cutRank (graphState G) S = 2 ^ graphCutRank G S := by
  rw [cutRank_graphState_eq_two_pow_f2Rank G S hG, f2Rank_eq_graphCutRank]

/-! ## 3. The level sets (P38-2(3))

`rankLevelCut G r` is the state-level level set `F_r = {S : cutRank (graphState G) S ≤ r}`.
The graph-level threshold `ρ ≤ Nat.log2 r` is the form displayed in P38-2(3). -/

/-- The state-level cut-rank level set `F_r = {S : cutRank (graphState G) S ≤ r}`
of the graph subfamily. -/
def rankLevelCut (G : Finset (Fin n × Fin n)) (r : ℕ) : Set (Finset (Fin n)) :=
  {S | cutRank (graphState G) S ≤ r}

/-- **The level set in `2 ^ ρ` form**: `S ∈ F_r ↔ 2 ^ graphCutRank G S ≤ r`. -/
theorem mem_rankLevelCut_iff_pow_le (G : Finset (Fin n × Fin n))
    (hG : ∀ i j, (i, j) ∈ G → (j, i) ∉ G) (r : ℕ) (S : Finset (Fin n)) :
    S ∈ rankLevelCut G r ↔ 2 ^ graphCutRank G S ≤ r := by
  simp only [rankLevelCut, Set.mem_ofPred_eq]
  rw [cutRank_graphState_eq_two_pow_graphCutRank G hG S]

/-- **P38-2(3), level set in `log₂` form.** For `1 ≤ r`,
`S ∈ F_r ↔ graphCutRank G S ≤ Nat.log2 r`. The hypothesis `1 ≤ r` supplies
`r ≠ 0`, which is what `Nat.le_log2` needs. -/
theorem mem_rankLevelCut_iff (G : Finset (Fin n × Fin n))
    (hG : ∀ i j, (i, j) ∈ G → (j, i) ∉ G) {r : ℕ} (hr : 1 ≤ r)
    (S : Finset (Fin n)) :
    S ∈ rankLevelCut G r ↔ graphCutRank G S ≤ Nat.log2 r := by
  rw [mem_rankLevelCut_iff_pow_le G hG r S]
  exact (Nat.le_log2 (by omega : r ≠ 0)).symm

/-- `2 ^ m ≤ 1` only for `m = 0`: used to collapse the level set `F_1` to `ρ = 0`. -/
lemma two_pow_le_one_iff {m : ℕ} : 2 ^ m ≤ 1 ↔ m = 0 := by
  constructor
  · intro hle
    by_contra hm
    have hpos : 0 < m := Nat.pos_of_ne_zero hm
    have h2 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hpos
    omega
  · rintro rfl
    norm_num

/-- **P38-2(3), zero level set.** `F_1` is the family of unions of connected
components: `S ∈ F_1 ↔ ComponentsUnion G S`. This combines the level-set rewrite
with `graphCutRank_eq_zero_iff` (`ρ = 0 ↔ NoCrossing`) and
`noCrossing_iff_union_components`. -/
theorem rankLevelCut_one_eq_components (G : Finset (Fin n × Fin n))
    (hG : ∀ i j, (i, j) ∈ G → (j, i) ∉ G) (S : Finset (Fin n)) :
    S ∈ rankLevelCut G 1 ↔ ComponentsUnion G S := by
  rw [mem_rankLevelCut_iff_pow_le G hG 1 S, two_pow_le_one_iff, graphCutRank_eq_zero_iff,
    noCrossing_iff_union_components]

end

end QuantumComplexityTheory.Shallow2DBoundary
