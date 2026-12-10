/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.NonCrossingCut

set_option autoImplicit false

/-!

# Quantitative locality: cut rank ≤ 2^(crossing gates)

Every crossing `CPhase` at most doubles the cut rank, and every non-crossing gate
leaves it unchanged. Hence a layer with `c` crossing edges multiplies the cut rank
by at most `2^c`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

/-- The edges of `M` that cross the cut `S`. -/
def layerCrossingEdges {n : ℕ} (M : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  M.filter (fun e => ¬ (e.1 ∈ S ↔ e.2 ∈ S))

lemma layerCrossingEdges_insert_of_cross {n : ℕ} {M : Finset (Fin n × Fin n)}
    {e : Fin n × Fin n} (he : e ∉ M) {S : Finset (Fin n)}
    (hcross : ¬ (e.1 ∈ S ↔ e.2 ∈ S)) :
    layerCrossingEdges (insert e M) S = insert e (layerCrossingEdges M S) := by
  ext x
  by_cases hx : x = e
  · subst hx
    simp [layerCrossingEdges, hcross]
  · simp [layerCrossingEdges, Finset.mem_filter, he, hx]

lemma layerCrossingEdges_insert_of_nonCross {n : ℕ} {M : Finset (Fin n × Fin n)}
    {e : Fin n × Fin n} (he : e ∉ M) {S : Finset (Fin n)}
    (hcross : ¬ ¬ (e.1 ∈ S ↔ e.2 ∈ S)) :
    layerCrossingEdges (insert e M) S = layerCrossingEdges M S := by
  ext x
  by_cases hx : x = e
  · subst hx
    have hP : (x.1 ∈ S ↔ x.2 ∈ S) := not_not.mp hcross
    simp [layerCrossingEdges, he, hP]
  · simp [layerCrossingEdges, Finset.mem_filter, he, hx]

/-- **A layer with `c` crossing edges multiplies the cut rank by at most `2^c`.** -/
theorem cutRank_applyCPhaseLayerE_le_two_pow_crossing {n : ℕ}
    (M : Finset (Fin n × Fin n)) (θ : Fin n × Fin n → ℝ) (ψ : State n)
    (S : Finset (Fin n)) :
    cutRank (applyCPhaseLayerE M θ ψ) S ≤
      2 ^ (layerCrossingEdges M S).card * cutRank ψ S := by
  classical
  induction M using Finset.induction generalizing θ ψ S with
  | empty =>
      have hφ : cphaseLayerPhaseE (∅ : Finset (Fin n × Fin n)) θ = fun _ => 1 := by
        funext x
        simp [cphaseLayerPhaseE]
      rw [applyCPhaseLayerE, hφ]
      have hone : applyDiagonalLayer (fun _ => (1 : ℂ)) ψ = ψ := by
        funext x
        simp [applyDiagonalLayer]
      rw [hone]
      simp [layerCrossingEdges]
  | insert e M he ih =>
      rw [applyCPhaseLayerE_insert M e he]
      have hrec := ih θ (applyCPhase e.1 e.2 (θ e) ψ) S
      refine hrec.trans ?_
      by_cases hcross : ¬ (e.1 ∈ S ↔ e.2 ∈ S)
      · have hcard : (layerCrossingEdges (insert e M) S).card =
            (layerCrossingEdges M S).card + 1 := by
          rw [layerCrossingEdges_insert_of_cross he hcross, Finset.card_insert_of_notMem]
          simp [layerCrossingEdges, he]
        rw [hcard, pow_succ]
        have hsingle : cutRank (applyCPhase e.1 e.2 (θ e) ψ) S ≤ 2 * cutRank ψ S := by
          by_cases h1 : e.1 ∈ S
          · have h2 : e.2 ∉ S := by
              intro h2
              exact hcross (iff_of_true h1 h2)
            exact cutRank_applyCPhase_cross_le ψ S h1 h2 (θ e)
          · have h2 : e.2 ∈ S := by
              by_contra h2
              exact hcross (iff_of_false h1 h2)
            rw [applyCPhase_symm]
            exact cutRank_applyCPhase_cross_le ψ S h2 h1 (θ e)
        calc 2 ^ (layerCrossingEdges M S).card * cutRank (applyCPhase e.1 e.2 (θ e) ψ) S
            ≤ 2 ^ (layerCrossingEdges M S).card * (2 * cutRank ψ S) :=
                Nat.mul_le_mul_left _ hsingle
          _ = (2 ^ (layerCrossingEdges M S).card * 2) * cutRank ψ S := by ring
          _ = 2 ^ ((layerCrossingEdges M S).card + 1) * cutRank ψ S := by rw [pow_succ]
      · have hcard : (layerCrossingEdges (insert e M) S).card =
            (layerCrossingEdges M S).card := by
          rw [layerCrossingEdges_insert_of_nonCross he hcross]
        rw [hcard]
        have hsingle : cutRank (applyCPhase e.1 e.2 (θ e) ψ) S ≤ cutRank ψ S := by
          have hiff : (e.1 ∈ S) ↔ (e.2 ∈ S) := not_not.mp hcross
          by_cases h1 : e.1 ∈ S
          · have h2 : e.2 ∈ S := hiff.mp h1
            exact cutRank_applyCPhase_of_mem_mem_le ψ S h1 h2 (θ e)
          · have h2 : e.2 ∉ S := fun h => h1 (hiff.mpr h)
            exact cutRank_applyCPhase_of_not_mem_not_mem_le ψ S h1 h2 (θ e)
        exact Nat.mul_le_mul_left _ hsingle

/-- Iterating layers multiplies the rank by at most `2^(sum of crossing counts)`. -/
lemma cutRank_foldl_le_two_pow_crossing {n : ℕ}
    (ls : List (Finset (Fin n × Fin n) × (Fin n × Fin n → ℝ)))
    (ψ : State n) (S : Finset (Fin n)) :
    cutRank (ls.foldl (fun ψ p => applyCPhaseLayerE p.1 p.2 ψ) ψ) S ≤
      2 ^ (ls.map (fun p => (layerCrossingEdges p.1 S).card)).sum * cutRank ψ S := by
  induction ls generalizing ψ with
  | nil => simp
  | cons p rest ih =>
      have hrec := ih (applyCPhaseLayerE p.1 p.2 ψ)
      have hstep := cutRank_applyCPhaseLayerE_le_two_pow_crossing p.1 p.2 ψ S
      calc cutRank (List.foldl (fun ψ p => applyCPhaseLayerE p.1 p.2 ψ)
              (applyCPhaseLayerE p.1 p.2 ψ) rest) S
          ≤ 2 ^ (rest.map (fun p => (layerCrossingEdges p.1 S).card)).sum *
              cutRank (applyCPhaseLayerE p.1 p.2 ψ) S := hrec
        _ ≤ 2 ^ (rest.map (fun p => (layerCrossingEdges p.1 S).card)).sum *
              (2 ^ (layerCrossingEdges p.1 S).card * cutRank ψ S) :=
              Nat.mul_le_mul_left _ hstep
        _ = (2 ^ (rest.map (fun p => (layerCrossingEdges p.1 S).card)).sum *
              2 ^ (layerCrossingEdges p.1 S).card) * cutRank ψ S := by ring
        _ = 2 ^ ((rest.map (fun p => (layerCrossingEdges p.1 S).card)).sum +
              (layerCrossingEdges p.1 S).card) * cutRank ψ S := by rw [pow_add]
        _ = 2 ^ ((p :: rest).map (fun p => (layerCrossingEdges p.1 S).card)).sum *
              cutRank ψ S := by
              rw [List.map_cons, List.sum_cons, Nat.add_comm]

/-- The number of crossing gates of a shallow circuit. -/
def circuitCrossingCount (C : Shallow2DCircuit)
    (S : Finset (Fin (C.W * C.H))) : ℕ :=
  ∑ d : Fin C.D, (layerCrossingEdges (C.layers d) S).card

/-- **Quantitative locality: `cutRank ≤ 2^(crossing gates)`.** -/
theorem circuitCutRank_le_two_pow_crossing (C : Shallow2DCircuit)
    (S : Finset (Fin (C.W * C.H))) :
    circuitCutRank C S ≤ 2 ^ circuitCrossingCount C S := by
  classical
  unfold circuitCutRank circuitState applyShallow2DCircuit circuitCrossingCount
  have h := cutRank_foldl_le_two_pow_crossing
    (List.ofFn (fun d : Fin C.D => (C.layers d, C.angle d)))
    (zeroStateN (C.W * C.H)) S
  refine h.trans ?_
  rw [zeroStateN_eq_allZeroState, cutRank_allZero_eq_one]
  simp [List.map_ofFn, List.sum_ofFn]

/-- **A tensor witness forces at least one crossing gate.** -/
theorem crossingCount_pos_of_tx_ne_top (C : Shallow2DCircuit)
    (S : Finset (Fin (C.W * C.H))) (h : circuitTx C S ≠ ⊤) :
    0 < circuitCrossingCount C S := by
  by_contra hzero
  have hc : circuitCrossingCount C S = 0 := Nat.eq_zero_of_not_pos hzero
  have hrank := circuitCutRank_le_two_pow_crossing C S
  rw [hc, pow_zero] at hrank
  exact h (circuitTx_eq_top_of_cutRank_le_one C S (by simpa using hrank))

end QuantumComplexityTheory.Shallow2DBoundary
