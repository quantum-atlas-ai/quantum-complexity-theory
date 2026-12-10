module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!

Diagonal and transcript penalties in the low-frequency cosine test.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumComplexityTheory.ConservativeExchangePartialMixing

open scoped BigOperators

@[expose] public section

/-- A bounded block weight controls the diagonal penalty in the cosine test. -/
theorem exchange_diagonal {ι : Type} (s : Finset ι) (w t : ι → ℝ) (a : ℝ)
    (hwt : ∀ i ∈ s, w i ≤ a ^ 2) (hunit : ∑ i ∈ s, (t i) ^ 2 = 6) :
    ∑ i ∈ s, w i * (t i) ^ 2 ≤ 6 * a ^ 2 := by
  calc
    ∑ i ∈ s, w i * (t i) ^ 2 ≤ ∑ i ∈ s, a ^ 2 * (t i) ^ 2 := by
      exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hwt i hi) (sq_nonneg _))
    _ = 6 * a ^ 2 := by rw [← Finset.mul_sum, hunit, mul_comm]

/-- The low-frequency block signal exceeds both diagonal and transcript penalties. -/
theorem exchange_score (a A H diag penalty signal : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 100) (hA : a / 10 ≤ A)
    (hH : 0 ≤ H ∧ H ≤ a) (hd : diag ≤ 6 * a ^ 2)
    (hp : penalty ≤ 1 / 10) (hs : 6 * A ≤ signal) :
    a / 4 ≤ signal - diag - H * penalty := by
  have hsquare : 6 * a ^ 2 ≤ 6 * (a / 100) := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
  have hpen : H * penalty ≤ a / 10 := by
    calc
      H * penalty ≤ H * (1 / 10) := mul_le_mul_of_nonneg_left hp hH.1
      _ ≤ a / 10 := by linarith [mul_le_mul_of_nonneg_right hH.2 (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  linarith

end

end QuantumComplexityTheory.ConservativeExchangePartialMixing
