/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.CoverageLedgerCorrection

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The method-level no-go

Source: `C1ENUMI3-P33.md`, §5.1 (document proposition P33-5; inventory label P33-6, P9.130).

**The statement.** A worst-to-average theorem of the shape of Krovi Thm 17 certifies, for every failure
probability `η < η_max - tv`, a success rate below `1 - η` (`tv ≥ 0` the total-variation loss). Under the
tolerance-compatibility hypothesis (T) it covers a consumer who needs the success rate below `h - 8 ε`
exactly when `h > 1 - η_max + 8 ε + tv` (`coverage_iff_heavy`, `coverage_iff_tol`).

**At the constants of L7** (`h = 1 / 12`, `ε = 1 / 192`), for every `η_max ≤ 1 / 2` and every `tv ≥ 0`, there is
no coverage (`not_covered`): even with the effective threshold `1 / 2` and no loss, `1 / 12 < 13 / 24`
(`constants`); with the stated threshold `1 / 4` one would need `h > 19 / 24`.

**Which quantity can move.** The threshold on the heavy mass is `1 - η_max + 8 ε + tv` (`heavy_threshold`,
`coverage_iff_heavy'`); a smaller total-variation loss makes coverage easier, never harder (`mono_tv`), so
improving the total-variation constant goes the right way but cannot help while `η_max ≤ 1 / 2` and
`h = 1 / 12`. The bullet of the source saying that improving the total-variation constant "only makes
`η_max - tv` smaller, the opposite direction" has the direction reversed: by the formula of the source itself
a smaller `tv` makes `η_max - tv` larger.

**Not formalised.** The regression argument that the threshold cannot be pushed below `1 / 2` (the source
records it as reasoning and does not re-prove it); the tolerance-compatibility hypothesis (T), which is the
item P9.131; and the boundary: this is a statement about the shape of one chain, not about average-case
hardness.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.MethodNoGo

open scoped _root_.Matrix BigOperators

/-! ### 1. The coverage condition of a theorem of the shape of Thm 17 -/

/-- **Coverage in terms of the heavy mass.** -/
lemma coverage_iff_heavy (h ε η tv : ℝ) :
    h - 8 * ε > 1 - η + tv ↔ h > 1 - η + 8 * ε + tv := by
  constructor <;> intro h1 <;> linarith

/-- **Coverage in terms of the largest covered failure probability.** -/
lemma coverage_iff_tol (h ε η tv : ℝ) :
    h - 8 * ε > 1 - η + tv ↔ η - tv > 1 - h + 8 * ε := by
  constructor <;> intro h1 <;> linarith

/-- The heavy mass needed for coverage is exactly `1 - η_max + 8 ε + tv`: above it there is coverage, at it
and below there is none. -/
lemma heavy_threshold (ε η tv : ℝ) :
    ∀ h, (h - 8 * ε > 1 - η + tv) ↔ (1 - η + 8 * ε + tv < h) := by
  intro h
  exact coverage_iff_heavy h ε η tv

/-! ### 2. No coverage at the constants, for every `η_max ≤ 1 / 2` and every `tv ≥ 0` -/

/-- The numbers of the source: with the effective threshold `1 / 2` and no loss the heavy mass would have to
exceed `13 / 24`; with the stated threshold `1 / 4`, `19 / 24`; the heavy mass of L7 is `1 / 12`. -/
lemma constants :
    ((1 : ℝ) - 1 / 2 + 8 * (1 / 192) = 13 / 24) ∧ ((1 : ℝ) - 1 / 4 + 8 * (1 / 192) = 19 / 24) ∧
      (((1 : ℝ) / 12 < 13 / 24)) ∧ ((13 : ℝ) / 24 < 19 / 24) := by
  norm_num

/-- **No coverage at the constants.** For every `η_max ≤ 1 / 2` and every `tv ≥ 0`: the consumer's bound
`1 / 12 - 8 / 192 = 1 / 24` is not above the certified bound `1 - η_max + tv`. -/
theorem not_covered (η tv : ℝ) (hη : η ≤ 1 / 2) (htv : 0 ≤ tv) :
    ¬ ((1 / 12 : ℝ) - 8 * (1 / 192) > 1 - η + tv) := by
  have h1 : (1 : ℝ) / 2 ≤ 1 - η + tv := by linarith
  have h2 : ((1 : ℝ) / 12 - 8 * (1 / 192)) = 1 / 24 := by norm_num
  have h3 : ((1 : ℝ) / 24) < 1 / 2 := by norm_num
  linarith

/-- In terms of the heavy mass: for every `η_max ≤ 1 / 2` and `tv ≥ 0`, coverage at `ε = 1 / 192` needs
`h > 13 / 24`. -/
theorem needs_heavy_mass (η tv h : ℝ) (hη : η ≤ 1 / 2) (htv : 0 ≤ tv)
    (hcov : h - 8 * (1 / 192) > 1 - η + tv) : 13 / 24 < h := by
  have h1 : (1 : ℝ) - 1 / 2 + tv ≤ 1 - η + tv := by linarith
  have h2 : (1 : ℝ) / 2 + 8 * (1 / 192) = 13 / 24 := by norm_num
  have h3 := (coverage_iff_heavy h (1 / 192) η tv).mp hcov
  linarith

/-! ### 3. Which quantity can move -/

/-- **A smaller total-variation loss makes coverage easier, never harder.** -/
lemma mono_tv (h ε η tv tv' : ℝ) (h1 : h - 8 * ε > 1 - η + tv) (h2 : tv' ≤ tv) :
    h - 8 * ε > 1 - η + tv' := by
  linarith

/-- By the formula, a smaller loss makes `η_max - tv` larger (the certified range grows). -/
lemma mono_range (η tv tv' : ℝ) (h2 : tv' ≤ tv) : η - tv ≤ η - tv' := by
  linarith

/-- **Only the heavy mass can move the outcome.** For fixed `ε`, `η_max ≤ 1 / 2`, `tv ≥ 0`, coverage holds
exactly for the heavy masses above the threshold `1 - η_max + 8 ε + tv`, and that threshold is at least
`13 / 24` at `ε = 1 / 192`. -/
theorem only_h_moves (η tv : ℝ) (hη : η ≤ 1 / 2) (htv : 0 ≤ tv) :
    13 / 24 ≤ 1 - η + 8 * (1 / 192) + tv := by
  have h1 : (1 : ℝ) / 2 + 8 * (1 / 192) = 13 / 24 := by norm_num
  linarith

end QuantumComplexityTheory.Shallow2DBoundary.MethodNoGo
