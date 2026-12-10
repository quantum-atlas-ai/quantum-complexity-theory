/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.EtaThreshold

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The coverage direction: the two intervals do not overlap

Source: `C1ENUMI3-P33.md`, §4.2 (proposition P33-3 of the document; inventory label P33-1, P9.125).

**The two intervals.** The Krovi chain certifies, on the hardness side, an upper bound on the success rate of
any classical algorithm: `1 - η_max + tv`, where `η_max` is the largest failure probability the proof covers
(`1 / 4` as stated, `1 / 2` as effective) and `tv ≥ 0` is the total-variation loss of the additive step. The
consumer (L7 / BMS) needs the success rate to be below `h - 8 ε`, the mass of the set that is both heavy and
approximable. A contradiction can be produced exactly when

  `h - 8 ε > 1 - η_max + tv`, equivalently `η_max > 1 - h + 8 ε + tv`, equivalently `h > 1 - η_max + 8 ε + tv`

(`coverage_iff_tol`, `coverage_iff_heavy`).

**At the constants.** With `h = 1 / 12`, `ε = 1 / 192`, `8 ε = 1 / 24` (`constants`): the consumer needs the
success rate below `1 / 24`, that is a failure rate above `23 / 24` (`tv_zero`); equivalently a heavy mass above
`19 / 24` (with `1 / 4`) or `13 / 24` (with `1 / 2`) (`heavy_thresholds`). The slack is `-17 / 24` and
`-11 / 24` (`slack_inst`); there is no coverage for any `tv ≥ 0` (`not_covered`), and none even with `ε = 0`
(`slack_eps_zero`). The certified interval `[0, 1 / 2]` (the better of the two bounds) lies below the interval
`(23 / 24, 1]` the consumer needs, with a gap of `5 / 12` (`intervals_disjoint`, `certified_below_needs`).

**The table of the source** (`table`): the four rows at `h = 1 / 12` are not covered; the row `h = 11 / 12`
with `ε = 1 / 192`, `η_max = 1 / 4` is covered with slack `1 / 8`. The row with `h = e ^ (-(1 / 2))` (Haar
phase estimation) is checked numerically only.

**The remark on the "three times" of P28** (`ratio_inst`): by the corrected quantities the ratios are
`(11 / 12) / (1 / 4) = 11 / 3` and `(23 / 24) / (1 / 2) = 23 / 12`; the two ends belong to opposite
directions, so the ratio of P28 has no reading. The tolerance-compatibility hypothesis (T) of the source is
not provided by anything here and is not formalised.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.CoverageDirection

open scoped _root_.Matrix BigOperators

/-! ### 1. The coverage condition in three forms -/

/-- Coverage in terms of the largest covered failure probability. -/
lemma coverage_iff_tol (h ε η tv : ℝ) :
    h - 8 * ε > 1 - η + tv ↔ η > 1 - h + 8 * ε + tv := by
  constructor <;> intro h1 <;> linarith

/-- Coverage in terms of the heavy mass. -/
lemma coverage_iff_heavy (h ε η tv : ℝ) :
    h - 8 * ε > 1 - η + tv ↔ h > 1 - η + 8 * ε + tv := by
  constructor <;> intro h1 <;> linarith

/-- **`P9.125`, general form.** The slack `h - 8 ε + η - 1` is what decides coverage (for `tv = 0`). -/
lemma coverage_iff_slack (h ε η : ℝ) : h - 8 * ε > 1 - η ↔ 0 < h - 8 * ε + η - 1 := by
  constructor <;> intro h1 <;> linarith

/-! ### 2. The constants of the source -/

lemma constants : ((8 : ℝ) * (1 / 192) = 1 / 24) ∧ ((1 / 12 : ℝ) - 1 / 24 = 1 / 24) := by
  norm_num

/-- With no total-variation loss the consumer needs a failure rate above `23 / 24`. -/
lemma tv_zero : ((1 : ℝ) - 1 / 12 + 8 * (1 / 192) = 23 / 24) := by
  norm_num

/-- Equivalently, a heavy mass above `19 / 24` with the stated threshold `1 / 4`, above `13 / 24` with the
effective threshold `1 / 2`. -/
lemma heavy_thresholds :
    ((1 : ℝ) - 1 / 4 + 8 * (1 / 192) = 19 / 24) ∧ ((1 : ℝ) - 1 / 2 + 8 * (1 / 192) = 13 / 24) := by
  norm_num

/-! ### 3. No coverage at the constants -/

/-- The slack at the constants. -/
lemma slack_inst :
    ((1 / 12 : ℝ) - 1 / 24 + 1 / 4 - 1 = -(17 / 24)) ∧ ((1 / 12 : ℝ) - 1 / 24 + 1 / 2 - 1 = -(11 / 24)) := by
  norm_num

/-- **No coverage at the constants**, for any total-variation loss `tv ≥ 0`, with either threshold. -/
theorem not_covered (tv : ℝ) (htv : 0 ≤ tv) :
    ¬ ((1 / 12 : ℝ) - 8 * (1 / 192) > 1 - 1 / 4 + tv) ∧
      ¬ ((1 / 12 : ℝ) - 8 * (1 / 192) > 1 - 1 / 2 + tv) := by
  constructor
  · intro h1
    norm_num at h1
    linarith
  · intro h1
    norm_num at h1
    linarith

/-- Even with `ε = 0` (the zero-total-variation model of the source, `tv = 0`): the slack is `-2 / 3` and
`-5 / 12`. -/
lemma slack_eps_zero :
    ((1 / 12 : ℝ) + 1 / 4 - 1 = -(2 / 3)) ∧ ((1 / 12 : ℝ) + 1 / 2 - 1 = -(5 / 12)) := by
  norm_num

/-! ### 4. Interval separation -/

/-- The certified interval `[0, 1 / 2]` (the better of the two bounds) lies below the interval the consumer
needs, `(23 / 24, 1]`; the gap between the two is `11 / 12 - 1 / 2 = 5 / 12`. -/
lemma intervals_disjoint : ((1 : ℝ) / 2 < 23 / 24) ∧ ((11 : ℝ) / 12 - 1 / 2 = 5 / 12) := by
  norm_num

/-- Every failure probability that the method can certify (`η ≤ 1 / 2`) is below what the consumer needs
(`23 / 24 < η`). -/
theorem certified_below_needs (η : ℝ) (hη : η ≤ 1 / 2) : η < 23 / 24 := by
  have h1 : (1 : ℝ) / 2 < 23 / 24 := by norm_num
  linarith

/-! ### 5. The table of the source -/

/-- A row of the table: heavy mass `h`, error `ε`, largest covered failure probability `η`; the consumer's
success-set mass `h - 8 ε`, the certified bound `1 - η`, the slack, and whether coverage holds. -/
def row (h ε η : ℝ) : ℝ × ℝ × ℝ × Prop := (h - 8 * ε, 1 - η, (h - 8 * ε) + η - 1, h - 8 * ε > 1 - η)

/-- **The table of the source** (rational rows; the Haar row is checked numerically only). -/
lemma table :
    row (1 / 12 : ℝ) (1 / 192) (1 / 4) = (1 / 24, 3 / 4, -(17 / 24), False) ∧
      row (1 / 12 : ℝ) (1 / 192) (1 / 2) = (1 / 24, 1 / 2, -(11 / 24), False) ∧
      row (1 / 12 : ℝ) 0 (1 / 4) = (1 / 12, 3 / 4, -(2 / 3), False) ∧
      row (1 / 12 : ℝ) 0 (1 / 2) = (1 / 12, 1 / 2, -(5 / 12), False) ∧
      row (11 / 12 : ℝ) (1 / 192) (1 / 4) = (7 / 8, 3 / 4, 1 / 8, True) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [row] <;> norm_num

/-! ### 6. The remark on the "three times" of P28 -/

/-- By the corrected quantities the ratios are `11 / 3` (stated threshold) and `23 / 12` (effective
threshold); the two ends belong to opposite directions. -/
lemma ratio_inst : ((11 : ℝ) / 12 / (1 / 4) = 11 / 3) ∧ ((23 : ℝ) / 24 / (1 / 2) = 23 / 12) := by
  norm_num

end QuantumComplexityTheory.Shallow2DBoundary.CoverageDirection
