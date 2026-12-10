/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.CoverageDirection

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The correction of the coverage ledger of P28

Source: `C1ENUMI3-P33.md`, §4.3 (inventory label P33-5, P9.129). It corrects the reading of `C1ENUMI2-P28.md`,
§4.4 (the item P9.94) on three counts. The conclusion of P28 (not attainable by the original proof) stands;
the reason is the interval separation of P9.125.

1. **`η_max` is an upper bound on `η`.** The proof of the original covers every failure probability below
   `η_max` (`CoversUpTo`). The threshold `1 / 12` of the derivation of P28 is covered by the stated threshold
   `1 / 4` and by the effective one `1 / 2` (`one_twelfth_covered`). Reading `1 / 4 > 1 / 12` as "not enough"
   reverses the inequality (`reversed_reading`): for an upper bound, a larger value is weaker, not stronger.
2. **`1 / 12` is the heavy mass `h`, not a requirement on `η`.** The consumer's requirement is a bound on the
   success rate: below `h - 8 ε`, that is a failure rate above `1 - h + 8 ε = 23 / 24` (`requirement`). The
   reading of P28, "failure rate below `1 / 12`", is the complement with the wrong direction
   (`wrong_direction`): a failure probability of `1 / 48` satisfies it and is nowhere near what is needed.
3. **The corrected critical values of the heavy mass** are `h > 19 / 24` (with `1 / 4`) and `h > 13 / 24`
   (with `1 / 2`), not `11 / 12` (`critical_values`); `11 / 12` is a sufficient value only
   (`eleven_twelfths_sufficient`), and a heavy mass below the critical value gives no coverage
   (`below_critical_not_covered`).

The third point of the source (that "hard set meets heavy set" is not the composition of BMS) is the finite
counterexample of the item P9.128.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.CoverageLedgerCorrection

open scoped _root_.Matrix BigOperators

/-! ### 1. `η_max` is an upper bound -/

/-- The proof covers every failure probability strictly below `η_max`. -/
def CoversUpTo (ηmax : ℝ) : ℝ → Prop := fun η => η < ηmax

/-- The threshold `1 / 12` of the derivation of P28 is covered by the stated threshold `1 / 4` and by the
effective threshold `1 / 2`. -/
lemma one_twelfth_covered : CoversUpTo (1 / 4) (1 / 12) ∧ CoversUpTo (1 / 2) (1 / 12) := by
  unfold CoversUpTo
  norm_num

/-- Reading `1 / 4 > 1 / 12` as "not enough" reverses the inequality: for an upper bound on `η`, a larger
threshold covers more. -/
lemma reversed_reading (η : ℝ) (h1 : CoversUpTo (1 / 4) η) : CoversUpTo (1 / 2) η := by
  have h2 : ((1 : ℝ) / 4) < 1 / 2 := by norm_num
  unfold CoversUpTo at h1 ⊢
  linarith

/-! ### 2. `1 / 12` is the heavy mass, not a requirement on `η` -/

/-- The consumer's requirement: the success rate below `h - 8 ε`, that is a failure rate above `23 / 24`. -/
lemma requirement : ((1 : ℝ) - 1 / 12 + 8 * (1 / 192) = 23 / 24) := CoverageDirection.tv_zero

/-- The reading of P28 ("the failure rate below `1 / 12`") is not the consumer's requirement: it is the
complement with the wrong direction. -/
lemma wrong_direction : ¬ (∀ η : ℝ, η < 1 / 12 ↔ 23 / 24 < η) := by
  intro h
  have h1 : ((1 : ℝ) / 48) < 1 / 12 := by norm_num
  have h2 : ¬ (23 / 24 < (1 : ℝ) / 48) := by norm_num
  exact absurd ((h (1 / 48)).mp h1) h2

/-- Nor is "hard-set mass above `11 / 12`" the requirement: a hard-set mass of `23 / 24` is above `11 / 12`
but not above `23 / 24`. -/
lemma wrong_complement : ¬ (∀ m : ℝ, 11 / 12 < m ↔ 23 / 24 < m) := by
  intro h
  have h3 : ((23 : ℝ) / 24 < 23 / 24) := (h (23 / 24)).mp (by norm_num)
  exact lt_irrefl _ h3

/-! ### 3. The corrected critical values -/

/-- The critical values of the heavy mass are `19 / 24` (with `1 / 4`) and `13 / 24` (with `1 / 2`); `11 / 12`
is above both. -/
lemma critical_values : (((13 : ℝ) / 24 < 19 / 24)) ∧ (((19 : ℝ) / 24 < 11 / 12)) := by
  norm_num

/-- The critical values in the form of the coverage condition: with `h = 19 / 24` and `h = 13 / 24` the
condition is an equality (so just below them there is no coverage). -/
lemma critical_iff :
    ((19 : ℝ) / 24 - 8 * (1 / 192) = 1 - 1 / 4) ∧ ((13 : ℝ) / 24 - 8 * (1 / 192) = 1 - 1 / 2) := by
  norm_num

/-- `11 / 12` is sufficient: with `h = 11 / 12` coverage holds (no total-variation loss). -/
lemma eleven_twelfths_sufficient : ((11 : ℝ) / 12 - 8 * (1 / 192) > 1 - 1 / 4) := by
  norm_num

/-- A heavy mass below the critical value gives no coverage: `h = 3 / 4` with the stated threshold. -/
lemma below_critical_not_covered : ¬ (((3 : ℝ) / 4 - 8 * (1 / 192) > 1 - 1 / 4)) := by
  norm_num

end QuantumComplexityTheory.Shallow2DBoundary.CoverageLedgerCorrection
