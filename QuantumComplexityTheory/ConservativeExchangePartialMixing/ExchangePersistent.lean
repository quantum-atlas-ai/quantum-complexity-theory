module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import QuantumComplexityTheory.Foundations.Analysis.WeightedCauchySchwarz
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!

Finite phase sum, one-failure contraction, and a transcript-tilting inequality.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumComplexityTheory.ConservativeExchangePartialMixing

open scoped BigOperators

@[expose] public section

/-- Coefficient of paths with exactly one failed exchange. A failure changes
velocity, so moving for (j) steps before it and (n-1-j) afterward uses
opposite phases. -/
def oneFailure (n : ℕ) (r δ z w : ℂ) : ℂ :=
  r ^ (n - 1) * δ * ∑ j ∈ Finset.range n, z ^ j * w ^ (n - 1 - j)

/-- The one-failure coefficient has the finite divided-difference formula
underlying the Fourier contraction in the persistent walk. -/
theorem oneFailure_mul_phase_gap (n : ℕ) (r δ z w : ℂ) :
    oneFailure n r δ z w * (z - w) =
      r ^ (n - 1) * δ * (z ^ n - w ^ n) := by
  rw [oneFailure, mul_assoc, geom_sum₂_mul]

/-- Splitting off the one-failure paths saves precisely their mass times
their loss of coherence in the row and column absolute-sum bound. -/
theorem oneFailure_contraction (residual turn : ℂ) (p ratio : ℝ)
    (hres : ‖residual‖ ≤ 1 - p) (hturn : ‖turn‖ ≤ p * ratio) :
    ‖residual + turn‖ ≤ 1 - p * (1 - ratio) := by
  calc
    ‖residual + turn‖ ≤ ‖residual‖ + ‖turn‖ := norm_add_le _ _
    _ ≤ 1 - p + p * ratio := add_le_add hres hturn
    _ = 1 - p * (1 - ratio) := by ring

/-- The unnormalised probability of a selected transcript event obeys the
three-point inequality for the unbiased, tilted and twice-tilted laws. -/
theorem transcript_tilt_logConvex {α : Type} (s : Finset α) (w a : α → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * a i ^ 2 :=
  QuantumComplexityTheory.Foundations.Analysis.WeightedCauchySchwarz.sq_sum_weighted_le s w a hw

end
end QuantumComplexityTheory.ConservativeExchangePartialMixing
