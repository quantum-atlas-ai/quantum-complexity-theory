/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.I4FamilyRank
import QuantumComplexityTheory.Shallow2DBoundary.FieldPhaseInvariance

set_option autoImplicit false

/-!

# The `I/4` family as a layered instance: rank one before the last layer, `2 ^ H` after

The analytic counterexample family of the source (`VALT-CLASS-P34.md`, Theorem P34-6 and the
obstacles of P34-7) is the `4 × H` instance `L₃ CZ₂ L₂ CZ₁ L₁ CZ₀ L₀ |0^n⟩` with
`L₀ = H^{⊗n}`, `L₁ = L₂ = I`, and `L₃` an arbitrary one-qubit layer. The three `CZ` layers are
the even horizontal matching `H₀`, the alternating vertical matching `V_alt`, and the odd
horizontal matching `H₁`. Across the cut between columns 1 and 2:

* neither `H₀` nor `V_alt` has an edge across the cut, so before the last layer the cut rank is 1;
* every edge of `H₁` crosses the cut, one per row, so after it the cut rank is `2 ^ H`
  (`I4FamilyRank.cutRank_i4Family`);
* the last one-qubit layer does not change the cut rank.

The rank after the last layer was proved on 2026-11-23. This module adds the "before" half.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-! ### Graph states without crossing edges -/

/-- **A graph state with no edge across the cut has cut rank one.** -/
theorem cutRank_graphState_eq_one_of_noCrossing {n : ℕ} (G : Finset (Fin n × Fin n))
    (hG : ∀ i j, (i, j) ∈ G → (j, i) ∉ G) (S : Finset (Fin n)) (h : NoCrossing G S) :
    cutRank (graphState G) S = 1 := by
  rw [cutRank_graphState_eq_two_pow_graphCutRank G hG S, (graphCutRank_eq_zero_iff G S).mpr h,
    pow_zero]

/-- **The `|+⟩^{⊗ n}` state has cut rank one across every cut.** It is a product state. -/
theorem cutRank_plusState {n : ℕ} (S : Finset (Fin n)) : cutRank (plusState n) S = 1 := by
  have hsqrt : ∀ k : ℕ, (Real.sqrt 2 : ℝ) ^ k = Real.sqrt ((2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ j hj =>
        rw [pow_succ, hj, ← Real.sqrt_mul (show (0 : ℝ) ≤ 2 ^ j by positivity), ← pow_succ]
  refine cutRank_eq_one_of_product (plusState n) S ⟨fun _ _ => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ?_⟩
    ⟨Classical.arbitrary (BitString n), plusState_ne_zero _⟩
  funext x
  simp only [plusState]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← Complex.ofReal_pow,
    hsqrt n]

/-- **Two disjoint `CZ` layers compose.** -/
lemma applyCZLayer_union_of_disjoint {n : ℕ} (A B : Finset (Fin n × Fin n))
    (h : Disjoint A B) (ψ : State n) :
    applyCZLayer (A ∪ B) ψ = applyCZLayer A (applyCZLayer B ψ) := by
  funext x
  show czPhase (A ∪ B) x * ψ x = czPhase A x * (czPhase B x * ψ x)
  rw [czPhase, czPhase, czPhase, Finset.prod_union h]
  ring

/-! ### The two first layers and the last layer of the `4 × H` instance -/

/-- The edges of the `4 × H` instance that do not cross the cut: the even horizontal matching
and the alternating vertical matching, i.e. the two first `CZ` layers. -/
def i4BeforeEdges (H : ℕ) : Finset (Fin (4 * H) × Fin (4 * H)) :=
  insideEdgeSet (i4Edges H) (i4Cut H) ∪ outsideEdgeSet (i4Edges H) (i4Cut H)

/-- The edges of the `4 × H` instance across the cut: the odd horizontal matching, i.e. the
last `CZ` layer. -/
def i4CrossingEdges (H : ℕ) : Finset (Fin (4 * H) × Fin (4 * H)) :=
  crossingEdgeSet (i4Edges H) (i4Cut H)

/-- **The instance is the two first layers followed by the last layer.** -/
theorem i4Edges_eq_before_union_crossing (H : ℕ) :
    i4Edges H = i4BeforeEdges H ∪ i4CrossingEdges H := by
  ext e
  by_cases h1 : e.1 ∈ i4Cut H <;> by_cases h2 : e.2 ∈ i4Cut H <;>
    simp [i4BeforeEdges, i4CrossingEdges, mem_insideEdgeSet, mem_outsideEdgeSet,
      mem_crossingEdgeSet, h1, h2]

theorem i4BeforeEdges_subset (H : ℕ) : i4BeforeEdges H ⊆ i4Edges H := by
  intro e he
  simp only [i4BeforeEdges, Finset.mem_union, mem_insideEdgeSet, mem_outsideEdgeSet] at he
  rcases he with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact h

theorem i4BeforeEdges_oriented (H : ℕ) :
    ∀ i j, (i, j) ∈ i4BeforeEdges H → (j, i) ∉ i4BeforeEdges H :=
  fun i j hij hji =>
    i4Edges_oriented H i j (i4BeforeEdges_subset H hij) (i4BeforeEdges_subset H hji)

/-- **No edge of the two first layers crosses the cut.** -/
theorem noCrossing_i4BeforeEdges (H : ℕ) : NoCrossing (i4BeforeEdges H) (i4Cut H) := by
  intro e he
  simp only [i4BeforeEdges, Finset.mem_union, mem_insideEdgeSet, mem_outsideEdgeSet] at he
  rcases he with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · exact ⟨fun hc => absurd hc h1, fun hc => absurd hc h2⟩

theorem disjoint_i4BeforeEdges_crossing (H : ℕ) :
    Disjoint (i4BeforeEdges H) (i4CrossingEdges H) := by
  rw [Finset.disjoint_left]
  intro e he hf
  simp only [i4BeforeEdges, i4CrossingEdges, Finset.mem_union, mem_insideEdgeSet,
    mem_outsideEdgeSet, mem_crossingEdgeSet] at he hf
  rcases he with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> rcases hf with ⟨_, h3 | h3⟩
  · exact h3.2 h2
  · exact h3.1 h1
  · exact h1 h3.1
  · exact h2 h3.2

/-- **Before the last layer the cut rank is one.** -/
theorem cutRank_i4BeforeEdges (H : ℕ) :
    cutRank (graphState (i4BeforeEdges H)) (i4Cut H) = 1 :=
  cutRank_graphState_eq_one_of_noCrossing _ (i4BeforeEdges_oriented H) _
    (noCrossing_i4BeforeEdges H)

/-- **The last `CZ` layer turns the state before it into the full instance.** -/
theorem graphState_i4_eq_applyCZLayer (H : ℕ) :
    graphState (i4Edges H) = applyCZLayer (i4CrossingEdges H) (graphState (i4BeforeEdges H)) := by
  unfold graphState
  rw [i4Edges_eq_before_union_crossing, Finset.union_comm]
  exact applyCZLayer_union_of_disjoint _ _
    ((disjoint_i4BeforeEdges_crossing H).symm) _

/-! ### `P9.137` -/

/-- **`P9.137`: rank one before the last layer, `2 ^ H` after it.** In the `4 × H` instance
`L₃ CZ₂ L₂ CZ₁ L₁ CZ₀ L₀ |0^n⟩` with `L₀ = H^{⊗n}` and `L₁ = L₂ = I`, the cut between
columns 1 and 2 has cut rank 1 before the last `CZ` layer and cut rank `2 ^ H` after it. -/
theorem p9_137_i4Family (H : ℕ) :
    cutRank (graphState (i4BeforeEdges H)) (i4Cut H) = 1 ∧
      cutRank (graphState (i4Edges H)) (i4Cut H) = 2 ^ H :=
  ⟨cutRank_i4BeforeEdges H, cutRank_i4Family H⟩

/-- **The arbitrary last one-qubit layer `L₃` does not change the cut rank.** -/
theorem cutRank_apply1qList_i4Family (H : ℕ) (L : List (Fin (4 * H) × Matrix2))
    (hL : ∀ p ∈ L, IsUnit p.2.det) :
    cutRank (apply1qList L (graphState (i4Edges H))) (i4Cut H) = 2 ^ H := by
  rw [cutRank_apply1qList_eq L _ _ hL, cutRank_i4Family]

/-- **Right after `L₀ = H^{⊗n}` the cut rank is one as well.** -/
theorem cutRank_plusState_i4Cut (H : ℕ) : cutRank (plusState (4 * H)) (i4Cut H) = 1 :=
  cutRank_plusState _

end

end QuantumComplexityTheory.Shallow2DBoundary
