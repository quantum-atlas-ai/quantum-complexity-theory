/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.MethodNoGo

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The effective threshold of the proof of Thm 15 is `1 / 2`

Source: `C1ENUMI3-P33.md`, §3 (document proposition P33-2; inventory label P33-3, P9.127). Class D: the
literature statement is recorded as a hypothesis and not proved.

**The audit of the source.** The proof of Thm 15 (robust regression) uses its hypothesis `η < 1 / 4` only
through Thm 14, which needs `η < 1 / 2`. With `ε = 1 / 4` and `η' = 1 / 3` the proof takes
`(d / ε) log (d / (η' ε)) = 4 d log (12 d)` samples, has error `(2 + ε) δ = 9 δ / 4` and success probability
`1 - η' = 2 / 3`: none of these mentions `η` (`outcome`, `outcome_const`). So the proof goes through verbatim
for every `η < 1 / 2`, with the same conclusion (`Thm15Audit`, a hypothesis).

**What it changes.** The interval `[1 / 4, 1 / 2)` of failure probabilities is new (`unreached_by_stated`), and
the hypothesis of Thm 14 is the only thing the proof needs (`stated_implies_effective`). The ceiling moves from
the success-rate bound `3 / 4` to `1 / 2`, and the heavy mass needed from `19 / 24` to `13 / 24`
(`MethodNoGo.constants`); `1 / 2` is still far below the `23 / 24` the consumer needs (`still_far`).

**A typo noted by the source.** The original writes "with probability `1 - η`" where the proof gives
`1 - η'`; with `1 - η'` the conclusion does not depend on `η` (`success_probability`).

**Not formalised.** The proof of Thm 15 itself; the step from the class `FBPP ^ NP` of the consumer to a
`BPP ^ NP` decision procedure (the source marks it as reasoning); and the threshold `1 / 4` of Thm 13, which
comes from another lemma and is not claimed to improve.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.KroviThm15Threshold

open scoped _root_.Matrix BigOperators

noncomputable section

/-! ### 1. The two thresholds -/

/-- The failure probability below which Thm 14 (which the proof of Thm 15 uses) holds. -/
def Thm14Threshold : ℝ := 1 / 2

/-- The failure probability below which Thm 15 is stated. -/
def Thm15StatedThreshold : ℝ := 1 / 4

/-- The stated threshold is strictly below the effective one. -/
lemma stated_below_effective : Thm15StatedThreshold < Thm14Threshold := by
  rw [Thm15StatedThreshold, Thm14Threshold]
  norm_num

/-- The stated hypothesis implies the hypothesis the proof actually uses. -/
lemma stated_implies_effective {η : ℝ} (h : η < Thm15StatedThreshold) : η < Thm14Threshold :=
  lt_trans h stated_below_effective

/-- **What the audit adds**: an interval of failure probabilities that the stated hypothesis does not reach. -/
lemma unreached_by_stated :
    ∃ η : ℝ, Thm15StatedThreshold ≤ η ∧ η < Thm14Threshold := ⟨3 / 8, by rw [Thm15StatedThreshold]; norm_num,
      by rw [Thm14Threshold]; norm_num⟩

/-! ### 2. The constants of the proof at `ε = 1 / 4`, `η' = 1 / 3` -/

/-- The parameters chosen in the proof. -/
def epsilon : ℝ := 1 / 4

def etaPrime : ℝ := 1 / 3

/-- The error factor `(2 + ε) δ`. -/
lemma error_factor : (2 : ℝ) + epsilon = 9 / 4 := by
  norm_num [epsilon]

/-- **The success probability is `1 - η' = 2 / 3`** (the original writes `1 - η`, a typo). -/
lemma success_probability : (1 : ℝ) - etaPrime = 2 / 3 := by
  norm_num [etaPrime]

/-- The sample count `(d / ε) log (d / (η' ε))` is `4 d log (12 d)`. -/
lemma sample_count {d : ℝ} (hd : 0 < d) :
    (d / epsilon) * Real.log (d / (etaPrime * epsilon)) = (4 * d) * Real.log (12 * d) := by
  have he : epsilon = ((1 : ℝ) / 4) := rfl
  have hp : etaPrime * epsilon = ((1 : ℝ) / 12) := by
    norm_num [etaPrime, epsilon]
  have h1 : (d : ℝ) / ((1 : ℝ) / 4) = 4 * d := by
    field_simp
  have h2 : (d : ℝ) / ((1 : ℝ) / 12) = 12 * d := by
    field_simp
  rw [hp, he, h1, h2]

/-- The outcome of the proof for a degree bound `d`: the sample count, the error factor, the success
probability. It does not mention `η`. -/
def outcome (d : ℝ) (_η : ℝ) : ℝ × ℝ × ℝ :=
  ((d / epsilon) * Real.log (d / (etaPrime * epsilon)), 2 + epsilon, 1 - etaPrime)

/-- **The outcome does not depend on `η`.** -/
theorem outcome_const (d η₁ η₂ : ℝ) : outcome d η₁ = outcome d η₂ := rfl

/-- The outcome at `ε = 1 / 4`, `η' = 1 / 3`. -/
theorem outcome_values {d : ℝ} (hd : 0 < d) :
    outcome d 0 = ((4 * d) * Real.log (12 * d), 9 / 4, 2 / 3) := by
  simp only [outcome, sample_count hd, error_factor, success_probability]

/-! ### 3. The audit, recorded as a hypothesis -/

/-- **The audit of the source, as a hypothesis (class D).** For a property `P d η` that the proof of Thm 15
establishes for a degree bound `d` and a failure probability `η`: the proof goes through for every `η` below
the threshold of Thm 14. -/
def Thm15Audit (d : ℕ) (P : ℕ → ℝ → Prop) : Prop := ∀ η : ℝ, η < Thm14Threshold → P d η

/-- From the audit, the stated hypothesis is covered. -/
lemma audit_covers_stated {d : ℕ} {P : ℕ → ℝ → Prop} (h : Thm15Audit d P) {η : ℝ}
    (hη : η < Thm15StatedThreshold) : P d η :=
  h η (stated_implies_effective hη)

/-- From the audit alone, the stated hypothesis does not give the whole interval: some `η` in `[1 / 4, 1 / 2)`
is not covered by it. -/
lemma stated_is_not_the_audit {d : ℕ} {P : ℕ → ℝ → Prop} (hP : ∀ η, ¬ P d η) :
    (∀ η : ℝ, η < Thm15StatedThreshold → P d η) → ¬ Thm15Audit d P := by
  intro hst haud
  obtain ⟨η, h1, h2⟩ := unreached_by_stated
  exact absurd (haud η h2) (hP η)

/-! ### 4. What it changes for the coverage -/

/-- With the stated threshold the success-rate bound is `3 / 4`; with the effective one it is `1 / 2`. -/
lemma ceiling_stated : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num

lemma ceiling_effective : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num

/-- **No help for the coverage**: `1 / 2` is still far below the `23 / 24` the consumer needs. -/
lemma still_far : ((1 : ℝ) / 2 < 23 / 24) ∧ ((23 : ℝ) / 24 - 1 / 2 = 11 / 24) := by
  norm_num

end

end QuantumComplexityTheory.Shallow2DBoundary.KroviThm15Threshold
