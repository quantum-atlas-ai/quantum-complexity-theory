/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

import QuantumComplexityTheory.NPAdvantage.ClassicalScan.QualityThresholdDefs
import Qatlib.Concepts.MonteCarloMean.FinDistBounds.Estimator
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

set_option autoImplicit false

namespace QuantumComplexityTheory.NpAdvantage.ClassicalScan

/-- Quality success equals the probability mass of outcomes whose score meets the threshold. -/
theorem qualitySuccess_eq_event
    {X : Type*} [Fintype X] [DecidableEq X]
    (p : FinDist X) (score : X → ℝ) (threshold : ℝ) :
    qualitySuccess p score threshold =
      ∑ x ∈ Finset.univ.filter (fun x => threshold ≤ score x), p.prob x := by
  classical
  unfold qualitySuccess Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : threshold ≤ score x <;> simp [h]

/-- Quality success lies between zero and one. -/
theorem qualitySuccess_bounds
    {X : Type*} [Fintype X] [DecidableEq X]
    (p : FinDist X) (score : X → ℝ) (threshold : ℝ) :
    0 ≤ qualitySuccess p score threshold ∧
      qualitySuccess p score threshold ≤ 1 := by
  classical
  unfold qualitySuccess Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect
  constructor
  · apply Finset.sum_nonneg
    intro x _
    by_cases h : threshold ≤ score x <;> simp [h, p.nonneg x]
  · calc
      (∑ x, p.prob x * (if threshold ≤ score x then 1 else 0)) ≤
          ∑ x, p.prob x := by
        apply Finset.sum_le_sum
        intro x _
        by_cases h : threshold ≤ score x <;> simp [h, p.nonneg x]
      _ = 1 := p.sum_one

/-- For scores bounded above by one, expectation is at most the threshold plus the remaining
score range times quality success. -/
theorem expect_le_threshold_qualitySuccess
    {X : Type*} [Fintype X] [DecidableEq X]
    (p : FinDist X) (score : X → ℝ) (threshold : ℝ)
    (hscore : ∀ x, score x ≤ 1) :
    p.expect score ≤ threshold +
      (1 - threshold) * qualitySuccess p score threshold := by
  classical
  have hpoint : ∀ x : X, score x ≤
      threshold + (1 - threshold) * (if threshold ≤ score x then 1 else 0) := by
    intro x
    by_cases h : threshold ≤ score x
    · simp only [h, if_true, mul_one]
      linarith [hscore x]
    · simp only [h, if_false, mul_zero, add_zero]
      exact le_of_lt (lt_of_not_ge h)
  have hsplit : ∀ x : X,
      p.prob x * (threshold + (1 - threshold) *
        (if threshold ≤ score x then 1 else 0)) =
      threshold * p.prob x + (1 - threshold) *
        (p.prob x * (if threshold ≤ score x then 1 else 0)) := by
    intro x
    ring
  calc
    p.expect score ≤ ∑ x, p.prob x * (threshold + (1 - threshold) *
        (if threshold ≤ score x then 1 else 0)) := by
      unfold Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (hpoint x) (p.nonneg x)
    _ = threshold + (1 - threshold) * qualitySuccess p score threshold := by
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        p.sum_one, mul_one]
      rfl

/-- A lower bound on the mean score gives the stated lower bound on threshold success when the
threshold is below one. -/
theorem qualitySuccess_lower
    (X : Type*) [Fintype X] [DecidableEq X] (p : FinDist X)
    (score : X → ℝ) (mean threshold : ℝ)
    (hthreshold : threshold < 1) (hscore : ∀ x, score x ≤ 1)
    (hmean : mean ≤ p.expect score) :
    (mean - threshold) / (1 - threshold) ≤
      qualitySuccess p score threshold := by
  have hden : 0 < 1 - threshold := sub_pos.mpr hthreshold
  have hexpect := expect_le_threshold_qualitySuccess p score threshold hscore
  apply (div_le_iff₀ hden).2
  nlinarith

end QuantumComplexityTheory.NpAdvantage.ClassicalScan
