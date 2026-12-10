module

public import QuantumComplexityTheory.ConservativeExchangePartialMixing.ExchangePersistent
import QuantumComplexityTheory.Foundations.Analysis.WeightedCauchySchwarz

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

open scoped BigOperators

open QuantumComplexityTheory.ConservativeExchangePartialMixing

example (n : ℕ) (r δ z w : ℂ) :
    (r ^ (n - 1) * δ * ∑ j ∈ Finset.range n, z ^ j * w ^ (n - 1 - j)) * (z - w) =
      r ^ (n - 1) * δ * (z ^ n - w ^ n) :=
  oneFailure_mul_phase_gap n r δ z w

example (residual turn : ℂ) (p ratio : ℝ)
    (hres : ‖residual‖ ≤ 1 - p) (hturn : ‖turn‖ ≤ p * ratio) :
    ‖residual + turn‖ ≤ 1 - p * (1 - ratio) :=
  oneFailure_contraction residual turn p ratio hres hturn

example {α : Type} (s : Finset α) (w a : α → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * a i ^ 2 :=
  transcript_tilt_logConvex s w a hw

#print axioms QuantumComplexityTheory.ConservativeExchangePartialMixing.oneFailure
#print axioms QuantumComplexityTheory.ConservativeExchangePartialMixing.oneFailure_mul_phase_gap
#print axioms QuantumComplexityTheory.ConservativeExchangePartialMixing.oneFailure_contraction
#print axioms QuantumComplexityTheory.ConservativeExchangePartialMixing.transcript_tilt_logConvex
#print axioms QuantumComplexityTheory.Foundations.Analysis.WeightedCauchySchwarz.sq_sum_weighted_le

end
