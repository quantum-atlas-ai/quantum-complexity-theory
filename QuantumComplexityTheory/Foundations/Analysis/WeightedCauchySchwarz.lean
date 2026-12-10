module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Finite weighted Cauchy–Schwarz bounds. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumComplexityTheory.Foundations.Analysis.WeightedCauchySchwarz

@[expose] public section

/-- Squared Cauchy–Schwarz for a finite weighted sum, allowing zero weights. -/
theorem sq_sum_weighted_le {α : Type} (s : Finset α) (w a : α → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * a i ^ 2 := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hw
  · intro i hi
    exact mul_nonneg (hw i hi) (sq_nonneg _)
  · intro i _
    exact le_of_eq (by ring)

end
end QuantumComplexityTheory.Foundations.Analysis.WeightedCauchySchwarz
