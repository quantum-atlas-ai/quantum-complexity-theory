module

public import QuantumComplexityTheory.ConservativeExchangePartialMixing.Round3

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

open scoped BigOperators
open QuantumComplexityTheory.ConservativeExchangePartialMixing

example {ι : Type} (s : Finset ι) (w t : ι → ℝ) (a : ℝ)
    (hwt : ∀ i ∈ s, w i ≤ a ^ 2) (hunit : ∑ i ∈ s, (t i) ^ 2 = 6) :
    ∑ i ∈ s, w i * (t i) ^ 2 ≤ 6 * a ^ 2 :=
  exchange_diagonal s w t a hwt hunit

example (a A H diag penalty signal : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 100) (hA : a / 10 ≤ A)
    (hH : 0 ≤ H ∧ H ≤ a) (hd : diag ≤ 6 * a ^ 2)
    (hp : penalty ≤ 1 / 10) (hs : 6 * A ≤ signal) :
    a / 4 ≤ signal - diag - H * penalty :=
  exchange_score a A H diag penalty signal ha ha' hA hH hd hp hs

-- Feed the diagonal penalty computed from the same block coefficients into the score.
example {ι : Type} (s : Finset ι) (w t : ι → ℝ) (a A H penalty signal : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 100) (hA : a / 10 ≤ A)
    (hH : 0 ≤ H ∧ H ≤ a) (hwt : ∀ i ∈ s, w i ≤ a ^ 2)
    (hunit : ∑ i ∈ s, (t i) ^ 2 = 6)
    (hp : penalty ≤ 1 / 10) (hs : 6 * A ≤ signal) :
    a / 4 ≤ signal - (∑ i ∈ s, w i * (t i) ^ 2) - H * penalty :=
  exchange_score a A H _ penalty signal ha ha' hA hH
    (exchange_diagonal s w t a hwt hunit) hp hs

#print axioms QuantumComplexityTheory.ConservativeExchangePartialMixing.exchange_diagonal
#print axioms QuantumComplexityTheory.ConservativeExchangePartialMixing.exchange_score

end
