import QuantumComplexityTheory.Shallow2DBoundary.GraphPauliExpectationClassify
import QuantumComplexityTheory.Shallow2DBoundary.GraphStabilizerMinWeight
import QuantumComplexityTheory.Shallow2DBoundary.SingleGateWitnessFinal
import QuantumComplexityTheory.Shallow2DBoundary.SingleCrossingFormula

/-!

# shallow-2d formalization: the single-edge instance of the stabilizer threshold

This file is the **single-edge instance** of the graph-state / stabilizer line around
`P9.116`.  It is *not* a general statement about `P9.116`, and it does not contain a
support classification for general graphs: the only graph treated here is the two-vertex
graph with the single edge `0–1`,

`singleEdgeGraph = {(0, 1)} : Finset (Fin 2 × Fin 2)`.

It combines three existing layers on that one example:

* `GraphStabilizerMinWeight.lean` defines the weight `stabilizerWeight G T` of the
  generator product over a vertex set `T`, and the minimum `minStabWeight G` over **all**
  vertex sets.  That minimum is always `0` (`minStabWeight_eq_zero`), because `T = ∅` is
  admissible and the empty product is the identity.  The mathematically meaningful
  quantity therefore has to exclude the identity, which is what §1 introduces;
* §1 the **minimum weight over nonempty vertex sets**, `minStabWeightNonempty G`: the
  minimum is taken over the same products, but only over `T ≠ ∅`.  This is the
  "`minwt` without the identity" that the single-edge instance is about;
* §2 on the single edge every nonempty vertex set gives weight `2`: the three products
  are `X₀Z₁`, `Z₀X₁` and their product `X₀X₁Z₀Z₁`, all of weight `2`.  Consequently
  `minStabWeightNonempty singleEdgeGraph = 2`, and no nonempty product has weight `≤ 1`.
  For the lower bound the file enumerates the three nonempty subsets of `Fin 2` (there are
  only three) rather than classifying all Pauli strings of weight `≤ 1`; this is complete
  and avoids a separate low-weight-string case analysis;
* §3 the **tensor witness** `t_×({0}) = 2` of the single-edge graph state:
  `graphState singleEdgeGraph = applyCZLayer {(0,1)} (plusState 2)`, and `plusState 2` is
  the product input with local vector `(√2)⁻¹` on each qubit.  The single-crossing rank
  formula then gives cut rank `2`, and `tx_eq_two_singleGate` turns that into
  `tx (graphState singleEdgeGraph) {0} = 2`;
* §4 sanity checks: the generator weight is `2`, the old minimum is `0`, and the
  weight-one string `X₀` is not in the stabilizer group (a consequence of
  `GraphPauliExpectationClassify.lean`), illustrating why a weight-one nonempty product
  cannot exist.

**Boundary.**  Only the single-edge graph.  Nothing here is a general `P9.116` statement,
there is no support classification, no general `minwt(G ∖ 𝔄𝔅)`, no independence or group
order of the stabilizer generators, and no claim about `P9.117`, `P9.118` or `P9.141`.
The equality `minStabWeightNonempty = 2` is proved by a four-element finite enumeration on
`Finset (Fin 2)`, not by a structural argument that would generalise.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. The minimum weight over nonempty vertex sets -/

/-- **The minimum weight of a nontrivial stabilizer element.**  Same range as
`minStabWeight` (`stabilizerWeight G T` over vertex sets `T`), but `T` is required to be
nonempty, so the identity product `T = ∅` is excluded.  For `n = 0` there is no nonempty
vertex set and the value is set to `0`.

The existing `minStabWeight` cannot serve here: `minStabWeight_eq_zero` shows that it is
identically zero, precisely because the identity is admissible. -/
def minStabWeightNonempty {n : ℕ} (G : Finset (Fin n × Fin n)) : ℕ :=
  if h : (Finset.univ.filter (fun T : Finset (Fin n) => T.Nonempty)).Nonempty
  then ((Finset.univ.filter (fun T : Finset (Fin n) => T.Nonempty)).image
    (fun T => stabilizerWeight G T)).min' (by
      obtain ⟨T, hT⟩ := h
      exact ⟨stabilizerWeight G T, Finset.mem_image.mpr ⟨T, hT, rfl⟩⟩)
  else 0

/-- **Every nontrivial element has weight at least the minimum**: the generic upper bound
on `minStabWeightNonempty`, for every nonempty vertex set `T`. -/
lemma minStabWeightNonempty_le {n : ℕ} (G : Finset (Fin n × Fin n)) {T : Finset (Fin n)}
    (hT : T.Nonempty) : minStabWeightNonempty G ≤ stabilizerWeight G T := by
  unfold minStabWeightNonempty
  have hmem : T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.Nonempty) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩
  have hne : (Finset.univ.filter (fun T : Finset (Fin n) => T.Nonempty)).Nonempty :=
    ⟨T, hmem⟩
  rw [dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨T, hmem, rfl⟩)

/-- **The old and the new minimum are ordered as expected**: dropping the empty vertex set
can only increase the minimum.  Since `minStabWeight G = 0` this is a weak statement; it is
recorded to make explicit that §1 changes the admissible range, not the weight function. -/
lemma minStabWeight_le_minStabWeightNonempty {n : ℕ} (G : Finset (Fin n × Fin n)) :
    minStabWeight G ≤ minStabWeightNonempty G := by
  unfold minStabWeightNonempty
  split_ifs with h
  · exact Finset.le_min' _ _ _ (fun y hy => by
      obtain ⟨T, -, hTeq⟩ := Finset.mem_image.mp hy
      rw [← hTeq]
      exact minStabWeight_le_stabilizerWeight G T)
  · rw [minStabWeight_eq_zero G]

/-! ## 2. The single edge: every nontrivial stabilizer element has weight two -/

/-- **Every nonempty vertex set has stabilizer weight `2` on the single edge.**  There are
only three nonempty subsets of `Fin 2` (`{0}`, `{1}`, `{0,1}`), and the corresponding
products are `X₀Z₁`, `Z₀X₁` and `X₀X₁Z₀Z₁`; each has weight `2`.  The proof is the
four-element finite enumeration of `Finset (Fin 2)`. -/
theorem stabilizerWeight_singleEdgeGraph_of_nonempty {T : Finset (Fin 2)}
    (hT : T.Nonempty) : stabilizerWeight singleEdgeGraph T = 2 := by
  have h : ∀ T : Finset (Fin 2), T.Nonempty → stabilizerWeight singleEdgeGraph T = 2 := by
    decide
  exact h T hT

/-- **The weight of the vertex-`0` generator is `2`**:
`pauliWeight (stabilizerPauli singleEdgeGraph 0) = |{0} ∪ {1}| = 2`. -/
theorem generator_weight_singleEdgeGraph_zero :
    pauliWeight (stabilizerPauli singleEdgeGraph 0) = 2 := by
  rw [pauliWeight_stabilizerPauli]
  decide

/-- **No nontrivial stabilizer element has weight at most one.**  Combined with §2's
weight computation this is the lower bound for the minimum: the three nonempty products
all have weight exactly `2`. -/
theorem no_stabilizerWeight_le_one_singleEdgeGraph :
    ¬ ∃ T : Finset (Fin 2), T.Nonempty ∧ stabilizerWeight singleEdgeGraph T ≤ 1 := by
  rintro ⟨T, hT, hle⟩
  rw [stabilizerWeight_singleEdgeGraph_of_nonempty hT] at hle
  omega

/-- **The single-edge stabilizer threshold is two**: the minimum weight over nonempty
vertex sets is `2`.  This is the `minwt` (without the identity) instance for the two-vertex
single-edge graph. -/
theorem minStabWeightNonempty_singleEdgeGraph : minStabWeightNonempty singleEdgeGraph = 2 := by
  have hne : (Finset.univ.filter (fun T : Finset (Fin 2) => T.Nonempty)).Nonempty :=
    ⟨({0} : Finset (Fin 2)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  unfold minStabWeightNonempty
  rw [dite_eq_left hne]
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_image.mpr
      ⟨({0} : Finset (Fin 2)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        stabilizerWeight_singleEdgeGraph_of_nonempty (by simp)⟩)
  · apply Finset.le_min'
    intro b hb
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hb
    rw [stabilizerWeight_singleEdgeGraph_of_nonempty (Finset.mem_filter.mp hT).2]

/-- **The threshold is bounded by the generator weight**, i.e. the upper-bound half of the
instance: `minStabWeightNonempty singleEdgeGraph ≤ pauliWeight (stabilizerPauli … 0)`. -/
theorem minStabWeightNonempty_singleEdgeGraph_le_generator :
    minStabWeightNonempty singleEdgeGraph ≤
      pauliWeight (stabilizerPauli singleEdgeGraph 0) := by
  rw [minStabWeightNonempty_singleEdgeGraph, pauliWeight_stabilizerPauli]
  decide

/-- **The original `minStabWeight` is zero on the single edge too**, consistent with
`minStabWeight_eq_zero`: the identity is admissible there.  This is the reason §1 uses
`minStabWeightNonempty` for the threshold statement. -/
theorem minStabWeight_singleEdgeGraph_eq_zero : minStabWeight singleEdgeGraph = 0 :=
  minStabWeight_eq_zero _

/-! ## 3. The tensor witness of the single-edge graph state is two -/

/-- **`plusState 2` is a product input** with local vector `(√2)⁻¹`: the product over the
two qubits is `((√2)⁻¹)² = 1/2`, which is also the uniform amplitude
`(√(2²))⁻¹`.  This is the bridge from the graph-state form to the product-input form used
by the single-crossing rank formula. -/
lemma plusState_two_eq_localProductState :
    plusState 2 =
      localProductState (fun (_ : Fin 2) (_ : Bool) => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  funext x
  simp [plusState, localProductState, h2]

/-- The local factor `(√2)⁻¹` is nonzero. -/
lemma sqrtTwoInv_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 := by
  refine inv_ne_zero (Complex.ofReal_ne_zero.mpr ?_)
  exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

/-- **The single-edge graph state as a single `CZ` layer on a product input**: by
definition `graphState G = applyCZLayer G (plusState 2)`, and `plusState 2` is the product
input of §3's first lemma. -/
lemma graphState_singleEdgeGraph_eq :
    graphState singleEdgeGraph =
      applyCZLayer ({(0, 1)} : Finset (Fin 2 × Fin 2))
        (localProductState (fun (_ : Fin 2) (_ : Bool) => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) := by
  unfold graphState
  rw [plusState_two_eq_localProductState]
  rfl

/-- **The unique edge crosses the cut `{0} | {0}ᶜ`**: `0 ∈ {0}` and `1 ∉ {0}`. -/
lemma singleEdgeGraph_cross :
    ∀ e ∈ ({(0, 1)} : Finset (Fin 2 × Fin 2)), e.1 ∈ ({0} : Finset (Fin 2)) ∧
      e.2 ∉ ({0} : Finset (Fin 2)) := by
  intro e he
  rw [Finset.mem_singleton] at he
  rw [he]
  norm_num

/-- **A single edge is a matching**: any two edges of the one-edge set coincide. -/
lemma singleEdgeGraph_matching : Matching ({(0, 1)} : Finset (Fin 2 × Fin 2)) := by
  intro e he f hf _
  rw [Finset.mem_singleton] at he hf
  rw [he, hf]

/-- **The cut rank of the single-edge graph state across `{0} | {0}ᶜ` is `2`.**  The edge
crosses the cut, its two endpoints have full local support `(√2)⁻¹ ≠ 0`, and the
full-support rank formula gives `2 ^ |{(0,1)}| = 2`. -/
theorem rank_cutMatrix_graphState_singleEdgeGraph :
    (cutMatrix (graphState singleEdgeGraph) ({0} : Finset (Fin 2))).rank = 2 := by
  rw [graphState_singleEdgeGraph_eq,
    rank_cutMatrix_applyCZLayer_localProduct_of_fullSupport ({0} : Finset (Fin 2))
      ({(0, 1)} : Finset (Fin 2 × Fin 2))
      (fun (_ : Fin 2) (_ : Bool) => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
      singleEdgeGraph_cross singleEdgeGraph_matching (fun _ _ => sqrtTwoInv_ne_zero)]
  have hc : ({(0, 1)} : Finset (Fin 2 × Fin 2)).card = 1 := rfl
  rw [hc]
  norm_num

/-- **The cut rank is `2`**, in the repository notation `cutRank`. -/
theorem cutRank_graphState_singleEdgeGraph :
    cutRank (graphState singleEdgeGraph) ({0} : Finset (Fin 2)) = 2 :=
  rank_cutMatrix_graphState_singleEdgeGraph

/-- **The single-edge graph state has tensor witness `t_×({0}) = 2`.**  The single-crossing
rank computation supplies the hypothesis `2 ≤ cutRank`, and `tx_eq_two_singleGate` gives
the exact value. -/
theorem tx_graphState_singleEdgeGraph :
    tx (graphState singleEdgeGraph) ({0} : Finset (Fin 2)) = 2 := by
  rw [graphState_singleEdgeGraph_eq]
  refine tx_eq_two_singleGate (u := (0 : Fin 2)) (v := (1 : Fin 2))
    (w := fun (_ : Fin 2) (_ : Bool) => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
    ⟨by norm_num, by norm_num⟩ ?_
  rw [← graphState_singleEdgeGraph_eq, cutRank_graphState_singleEdgeGraph]

/-! ## 4. Sanity check: a weight-one string is not a stabilizer element -/

/-- **The weight-one string `X₀` is not in the single-edge stabilizer group.**  Its weight is
`1` (`by decide`), and `not_inStabilizerGroup_singleEdgeGraph_X_zero` shows that it is not
a group element.  This is the concrete `X`-type check behind the lower bound: a nontrivial
product of weight at most one would be such a low-weight group element, which §2 excludes. -/
theorem weight_one_X_zero_not_inStabilizerGroup :
    pauliWeight (⟨{0}, ∅⟩ : PauliString 2) = 1 ∧
      ¬ InStabilizerGroup singleEdgeGraph (⟨{0}, ∅⟩ : PauliString 2) :=
  ⟨by decide, not_inStabilizerGroup_singleEdgeGraph_X_zero⟩

end

end QuantumComplexityTheory.Shallow2DBoundary
