/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.CausalCone
import QuantumComplexityTheory.Shallow2DBoundary.CircuitTx
import QuantumComplexityTheory.Shallow2DBoundary.IdentityMember
import QuantumComplexityTheory.Shallow2DBoundary.DiagonalCPhase

set_option autoImplicit false

/-!

# Non-crossing layers preserve the cut rank

If every edge of a `CPhase` layer lies entirely on one side of a cut, the layer
does not increase the cut rank. Iterating, a circuit with no crossing gate has
cut rank one and hence no tensor witness.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

/-- A `CPhase` with both qubits outside `S` never increases the cut rank. -/
theorem cutRank_applyCPhase_of_not_mem_not_mem_le {n : ℕ} (ψ : State n)
    (S : Finset (Fin n)) {i j : Fin n} (hi : i ∉ S) (hj : j ∉ S) (θ : ℝ) :
    cutRank (applyCPhase i j θ ψ) S ≤ cutRank ψ S := by
  have hi' : i ∈ Sᶜ := by simpa using hi
  have hj' : j ∈ Sᶜ := by simpa using hj
  have h := cutRank_applyCPhase_of_mem_mem_le ψ Sᶜ hi' hj' θ
  rwa [← cutRank_compl (applyCPhase i j θ ψ) S, ← cutRank_compl ψ S] at h

/-- **A non-crossing `CPhase` layer preserves the cut rank.** -/
theorem cutRank_applyCPhaseLayerE_le_of_nonCrossing {n : ℕ}
    (M : Finset (Fin n × Fin n)) (θ : Fin n × Fin n → ℝ) (ψ : State n)
    (S : Finset (Fin n)) (hM : ∀ e ∈ M, (e.1 ∈ S ↔ e.2 ∈ S)) :
    cutRank (applyCPhaseLayerE M θ ψ) S ≤ cutRank ψ S := by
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
  | insert e M he ih =>
      rw [applyCPhaseLayerE_insert M e he]
      have heS : e.1 ∈ S ↔ e.2 ∈ S := hM e (Finset.mem_insert_self ..)
      have hM' : ∀ e' ∈ M, (e'.1 ∈ S ↔ e'.2 ∈ S) :=
        fun e' he' => hM e' (Finset.mem_insert_of_mem he')
      have hsingle : cutRank (applyCPhase e.1 e.2 (θ e) ψ) S ≤ cutRank ψ S := by
        by_cases h1 : e.1 ∈ S
        · have h2 : e.2 ∈ S := heS.mp h1
          exact cutRank_applyCPhase_of_mem_mem_le ψ S h1 h2 (θ e)
        · have h2 : e.2 ∉ S := fun h => h1 (heS.mpr h)
          exact cutRank_applyCPhase_of_not_mem_not_mem_le ψ S h1 h2 (θ e)
      exact (ih θ (applyCPhase e.1 e.2 (θ e) ψ) S hM').trans hsingle

/-- Iterating non-crossing layers preserves the cut rank. -/
lemma cutRank_foldl_le_of_nonCrossing {n : ℕ}
    (ls : List (Finset (Fin n × Fin n) × (Fin n × Fin n → ℝ)))
    (ψ : State n) (S : Finset (Fin n))
    (h : ∀ p ∈ ls, ∀ e ∈ p.1, (e.1 ∈ S ↔ e.2 ∈ S)) :
    cutRank (ls.foldl (fun ψ p => applyCPhaseLayerE p.1 p.2 ψ) ψ) S ≤ cutRank ψ S := by
  induction ls generalizing ψ with
  | nil => simp
  | cons p rest ih =>
      have hp : ∀ e ∈ p.1, (e.1 ∈ S ↔ e.2 ∈ S) :=
        h p (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, ∀ e ∈ q.1, (e.1 ∈ S ↔ e.2 ∈ S) :=
        fun q hq e he => h q (List.mem_cons_of_mem _ hq) e he
      exact (ih (applyCPhaseLayerE p.1 p.2 ψ) hrest).trans
        (cutRank_applyCPhaseLayerE_le_of_nonCrossing p.1 p.2 ψ S hp)

/-- **A circuit with no crossing gate has cut rank one.** -/
theorem circuitCutRank_le_one_of_nonCrossing (C : Shallow2DCircuit)
    (S : Finset (Fin (C.W * C.H)))
    (hC : ∀ (d : Fin C.D) (e : Fin (C.W * C.H) × Fin (C.W * C.H)),
      e ∈ C.layers d → (e.1 ∈ S ↔ e.2 ∈ S)) :
    circuitCutRank C S ≤ 1 := by
  classical
  unfold circuitCutRank circuitState applyShallow2DCircuit
  have hfold := cutRank_foldl_le_of_nonCrossing
    (List.ofFn (fun d : Fin C.D => (C.layers d, C.angle d)))
    (zeroStateN (C.W * C.H)) S ?_
  · refine hfold.trans ?_
    rw [zeroStateN_eq_allZeroState]
    exact le_of_eq (cutRank_allZero_eq_one S)
  · intro p hp e he
    rw [List.mem_ofFn] at hp
    obtain ⟨d, rfl⟩ := hp
    exact hC d e he

/-- **No crossing gate ⇒ no tensor witness.** -/
theorem circuitTx_eq_top_of_nonCrossing (C : Shallow2DCircuit)
    (S : Finset (Fin (C.W * C.H)))
    (hC : ∀ (d : Fin C.D) (e : Fin (C.W * C.H) × Fin (C.W * C.H)),
      e ∈ C.layers d → (e.1 ∈ S ↔ e.2 ∈ S)) :
    circuitTx C S = ⊤ :=
  circuitTx_eq_top_of_cutRank_le_one C S
    (circuitCutRank_le_one_of_nonCrossing C S hC)

end QuantumComplexityTheory.Shallow2DBoundary
