/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.CMIConditionalKL

set_option autoImplicit false

/-!

# Joint conditional KL form of the classical conditional mutual information

This recovers the form used in the fixed source. For each value of
the conditioning register, compare the joint conditional law with the product
of its two conditional marginals. The existing ordered-conditional formula
has the same summands, including at vanishing denominators.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

/-- The joint and ordered conditional divergence summands agree with totalized division. -/
private theorem jointKLTerm_eq (pB pAB pBC pABC : ℝ) :
    pB * ((pABC / pB) * Real.log ((pABC / pB) / ((pAB / pB) * (pBC / pB)))) =
      pAB * ((pABC / pAB) * Real.log ((pABC / pAB) / (pBC / pB))) := by
  by_cases hB : pB = 0
  · simp [hB]
  by_cases hAB : pAB = 0
  · simp [hAB]
  by_cases hBC : pBC = 0
  · simp [hBC]
  have hRatio : (pABC / pB) / ((pAB / pB) * (pBC / pB)) =
      (pABC / pAB) / (pBC / pB) := by
    field_simp
  rw [hRatio, ← mul_assoc, ← mul_assoc]
  congr 1
  field_simp

/-- Classical CMI is the conditioning-marginal average of the divergence from
the joint conditional law to the product of the two conditional marginals. -/
theorem classicalCMI_eq_average_joint_klDiv {n : ℕ} (p : Prob n) (hp : ∀ z, 0 ≤ p z)
    {A B C : Finset (Fin n)} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) :
    classicalCMI p A B C =
      ∑ b : ↥B → Bool, marginal p B b *
        klDiv
          (fun ac : (↥A → Bool) × (↥C → Bool) =>
            marginal p (A ∪ B ∪ C) (glue3 A B C ac.1 b ac.2) / marginal p B b)
          (fun ac =>
            (marginal p (A ∪ B) (combine A B ac.1 b) / marginal p B b) *
              (marginal p (B ∪ C) (combine B C b ac.2) / marginal p B b)) := by
  rw [classicalCMI_eq_average_klDiv p hp hAB hAC hBC]
  simp only [klDiv, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  refine Finset.sum_congr rfl (fun a _ => ?_)
  refine Finset.sum_congr rfl (fun c _ => ?_)
  exact (jointKLTerm_eq (marginal p B b)
    (marginal p (A ∪ B) (combine A B a b)) (marginal p (B ∪ C) (combine B C b c))
    (marginal p (A ∪ B ∪ C) (glue3 A B C a b c))).symm

end QuantumComplexityTheory.Shallow2DBoundary
