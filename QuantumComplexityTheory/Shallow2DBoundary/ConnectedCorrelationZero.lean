/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.BackwardConeIndependence
import QuantumComplexityTheory.Shallow2DBoundary.ConeSeparation
import QuantumComplexityTheory.Shallow2DBoundary.CausalCone
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P40-2, connected correlations vanish: the conditional form

Source: `DELTA2D5-P40.md` §2.2 (inventory label P40-2). For the depth-3 `H,V,H` family with the
product input `|0…0⟩`, let `L = {columns ≤ c−1}` and `R = {columns ≥ c+3}`. The source's geometric
premise (lemma `P40-1L`) is that the **backward cones** of `L` and `R` are disjoint. Given that,
every connected correlation between operators supported on `L` and on `R` vanishes:

* the reduced state factorises: `ρ_{L ∪ R} = ρ_L ⊗ ρ_R` (after the canonical reindexing);
* the distribution factorises: `p(x_L, x_R) = p(x_L)·p(x_R)`;
* the mutual information vanishes: `I_p(L : R) = 0`.

**What is formalised.** For an arbitrary circuit `C` and sets `L, R`: *if* the backward cones
`bcone L C.flatten` and `bcone R C.flatten` are disjoint, the three conclusions above hold. This
follows from the general `P9.50` machinery (`rho_union_eq_kron_of_circuit_bcone_disjoint`,
`marginal_mul_of_circuit_bcone_disjoint`, `classicalCMI_zero_of_circuit_bcone_disjoint`) and is
packaged as `connected_correlation_zero`.

**Not formalised.** The geometric cone separation `P40-1L` itself (the parity argument specific to
the two-row `H,V,H` strip), and hence the unconditional statement for the P40 family. The
operator-expectation form `⟨O_L O_R⟩ = ⟨O_L⟩⟨O_R⟩` for arbitrary multi-site operators is the
matrix-trace reading of the factorised reduced state and is cited, not re-proved.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ConnectedCorrelationZero

open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.ConeSeparation
open Matrix

/-- **P40-2, the conditional form**: if the backward cones of `L` and `R` under the circuit are
disjoint, then the reduced state on `L ∪ R` factorises (`kron` form), the marginal distribution
factorises, and `I_p(L : R) = 0`. -/
theorem connected_correlation_zero {n : ℕ} (C : Circuit n) (L R : Finset (Fin n))
    (hb : Disjoint (bcone L C.flatten) (bcone R C.flatten)) :
    (kron (rho (applyCircuit C (allZeroState n)) L)
        (rho (applyCircuit C (allZeroState n)) R) =
      (rho (applyCircuit C (allZeroState n)) (L ∪ R)).submatrix
        (unionRhoRowEquiv (subset_refl L)
          (subset_complFinset_of_disjoint_right (disjoint_of_subset_bcone hb))
          (disjoint_of_subset_bcone hb)).symm
        (unionRhoRowEquiv (subset_refl L)
          (subset_complFinset_of_disjoint_right (disjoint_of_subset_bcone hb))
          (disjoint_of_subset_bcone hb)).symm) ∧
      (∀ a : ↥L → Bool, ∀ r : ↥R → Bool,
        marginal (genProb (applyCircuit C (allZeroState n))) (L ∪ R) (combine L R a r) =
          marginal (genProb (applyCircuit C (allZeroState n))) L a *
            marginal (genProb (applyCircuit C (allZeroState n))) R r) ∧
      classicalCMI (genProb (applyCircuit C (allZeroState n))) L ∅ R = 0 :=
  ⟨rho_union_eq_kron_of_circuit_bcone_disjoint C L R hb,
    fun a r => marginal_mul_of_circuit_bcone_disjoint C L R hb a r,
    classicalCMI_zero_of_circuit_bcone_disjoint C L R hb⟩

/-- **P40-2, the entry form** (the most usable shape): under disjoint backward cones, each entry of
the reduced state on `L ∪ R` factorises. -/
theorem connected_correlation_zero_apply {n : ℕ} (C : Circuit n) (L R : Finset (Fin n))
    (hb : Disjoint (bcone L C.flatten) (bcone R C.flatten))
    (a b : ↥L → Bool) (r s : ↥R → Bool) :
    rho (applyCircuit C (allZeroState n)) (L ∪ R) (combine L R a r) (combine L R b s) =
      rho (applyCircuit C (allZeroState n)) L a b *
        rho (applyCircuit C (allZeroState n)) R r s :=
  rho_combine_mul_of_circuit_bcone_disjoint C L R hb a b r s

/-- **P40-2, the summary**: the three equivalent formulations (matrix, entry, information) of the
vanishing of connected correlations, conditional on the geometric cone separation `P40-1L`
(not formalised here). -/
theorem connected_correlation_summary {n : ℕ} (C : Circuit n) (L R : Finset (Fin n))
    (hb : Disjoint (bcone L C.flatten) (bcone R C.flatten)) :
    (∀ a : ↥L → Bool, ∀ r : ↥R → Bool,
        marginal (genProb (applyCircuit C (allZeroState n))) (L ∪ R) (combine L R a r) =
          marginal (genProb (applyCircuit C (allZeroState n))) L a *
            marginal (genProb (applyCircuit C (allZeroState n))) R r) ∧
      classicalCMI (genProb (applyCircuit C (allZeroState n))) L ∅ R = 0 ∧
      (∀ a b : ↥L → Bool, ∀ r s : ↥R → Bool,
        rho (applyCircuit C (allZeroState n)) (L ∪ R) (combine L R a r) (combine L R b s) =
          rho (applyCircuit C (allZeroState n)) L a b *
            rho (applyCircuit C (allZeroState n)) R r s) :=
  ⟨fun a r => marginal_mul_of_circuit_bcone_disjoint C L R hb a r,
    classicalCMI_zero_of_circuit_bcone_disjoint C L R hb,
    fun a b r s => rho_combine_mul_of_circuit_bcone_disjoint C L R hb a b r s⟩

/-- **P40-2, the unconditional form**: for a gate list of the depth-3 `H,V,H` two-row strip
(`IsP40Gates`), the backward cones of `L = {columns ≤ c−1}` and `R = {columns ≥ c+3}` are disjoint by
`P40-1L` (`cone_separation`), so the reduced state on `L ∪ R` factorises, the marginal distribution
factorises and `I_p(L : R) = 0`. -/
theorem connected_correlation_zero_p40 {W c : ℕ} (gs : List (Gate (W * 2)))
    (hgs : IsP40Gates gs) :
    (kron (rho (applyGates gs (allZeroState (W * 2))) (leftRegion W c))
        (rho (applyGates gs (allZeroState (W * 2))) (rightRegion W c)) =
      (rho (applyGates gs (allZeroState (W * 2)))
        (leftRegion W c ∪ rightRegion W c)).submatrix
        (unionRhoRowEquiv (subset_refl (leftRegion W c))
          (subset_complFinset_of_disjoint_right
            (disjoint_of_subset_bcone (cone_separation W c gs hgs)))
          (disjoint_of_subset_bcone (cone_separation W c gs hgs))).symm
        (unionRhoRowEquiv (subset_refl (leftRegion W c))
          (subset_complFinset_of_disjoint_right
            (disjoint_of_subset_bcone (cone_separation W c gs hgs)))
          (disjoint_of_subset_bcone (cone_separation W c gs hgs))).symm) ∧
      (∀ a : ↥(leftRegion W c) → Bool, ∀ r : ↥(rightRegion W c) → Bool,
        marginal (genProb (applyGates gs (allZeroState (W * 2))))
            (leftRegion W c ∪ rightRegion W c) (combine _ _ a r) =
          marginal (genProb (applyGates gs (allZeroState (W * 2)))) (leftRegion W c) a *
            marginal (genProb (applyGates gs (allZeroState (W * 2)))) (rightRegion W c) r) ∧
      classicalCMI (genProb (applyGates gs (allZeroState (W * 2))))
        (leftRegion W c) ∅ (rightRegion W c) = 0 := by
  have hb : Disjoint (bcone (leftRegion W c) gs) (bcone (rightRegion W c) gs) :=
    cone_separation W c gs hgs
  exact ⟨rho_union_eq_kron_of_bcone_disjoint gs (leftRegion W c) (rightRegion W c) hb,
    fun a r => marginal_mul_of_bcone_disjoint gs (leftRegion W c) (rightRegion W c) hb a r,
    classicalCMI_zero_of_bcone_disjoint gs (leftRegion W c) (rightRegion W c) hb⟩

/-- **P40-2, the unconditional summary**: the three formulations together. -/
theorem connected_correlation_summary_p40 {W c : ℕ} (gs : List (Gate (W * 2)))
    (hgs : IsP40Gates gs) :
    (∀ a : ↥(leftRegion W c) → Bool, ∀ r : ↥(rightRegion W c) → Bool,
        marginal (genProb (applyGates gs (allZeroState (W * 2))))
            (leftRegion W c ∪ rightRegion W c) (combine _ _ a r) =
          marginal (genProb (applyGates gs (allZeroState (W * 2)))) (leftRegion W c) a *
            marginal (genProb (applyGates gs (allZeroState (W * 2)))) (rightRegion W c) r) ∧
      classicalCMI (genProb (applyGates gs (allZeroState (W * 2))))
        (leftRegion W c) ∅ (rightRegion W c) = 0 := by
  have hb : Disjoint (bcone (leftRegion W c) gs) (bcone (rightRegion W c) gs) :=
    cone_separation W c gs hgs
  exact ⟨fun a r => marginal_mul_of_bcone_disjoint gs _ _ hb a r,
    classicalCMI_zero_of_bcone_disjoint gs _ _ hb⟩

end QuantumComplexityTheory.Shallow2DBoundary.ConnectedCorrelationZero
