/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.MethodNoGo

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1200

/-!

# The explicit constant of the depth lower bound of DHJB, Theorem 4, at `q = 2`

Source: `DSTAR-P21.md`, §3.1 (inventory label P21 §2, P21-L). Class D: the literature theorem is recorded as
a hypothesis and not proved; this is a specialisation with explicit constants, not a new theorem.

**The hypothesis.** L1 (DHJB Theorem 4) at `q = 2`, `s = n d / 2`: `Z(d) ≥ (Z_H / 2) exp ((ln 2 / 3) n 5 ^ (-d))`
(`DHJB_L1`). A circuit is of AC quality when `Z(d) ≤ 2 Z_H` (`AC_quality`).

**The conclusion** (`depth_lower_bound`): then `n / 6 ≤ 5 ^ d`, that is `d ≥ log₅ (n / 6)`. The step:
`exp ((ln 2 / 3) n 5 ^ (-d)) ≤ 4` gives `(ln 2 / 3) n 5 ^ (-d) ≤ 2 ln 2`, and `(2 ln 2) / (ln 2 / 3) = 6`
(`constant_six`).

**The form with base-2 logarithms** (`base_two`): `log₅ (n / 6) = log₂ n / log₂ 5 - log₅ 6`. The constant
`log₅ 6` lies between `1.113` and `1.114` (`constant_value`), proved by comparing `5 ^ 1113`, `6 ^ 1000` and
`5 ^ 1114` as integers. For a layer covering only `g` gates with `2 g ≤ n` the bound weakens by the factor
`n / (2 g) ≥ 1` (`partial_matching`).

**Numeric only.** The table of the source: `n = 16, 64, 256, 1024, 4096, 10^4, 10^5, 10^6, 10^9` give
`0.61, 1.47, 2.33, 3.19, 4.06, 4.61, 6.04, 7.47, 11.76`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.DHJBACDepth

open scoped _root_.Matrix BigOperators Real

noncomputable section

/-- **L1 at `q = 2`, `s = n d / 2` (DHJB Theorem 4), recorded as a hypothesis (class D).** -/
def DHJB_L1 (Z Z_H : ℕ → ℝ) (n : ℝ) : Prop :=
  ∀ d : ℕ, Z_H d / 2 * Real.exp ((Real.log 2 / 3) * n * (5 : ℝ) ^ (-(d : ℤ))) ≤ Z d

/-- The circuit is of AC quality: `Z ≤ 2 Z_H`. -/
def AC_quality (Z Z_H : ℕ → ℝ) (d : ℕ) : Prop := Z d ≤ 2 * Z_H d

/-- `(2 ln 2) / (ln 2 / 3) = 6`. -/
lemma constant_six : (2 * Real.log 2) / (Real.log 2 / 3) = 6 := by
  field_simp
  norm_num

/-- **The explicit depth lower bound**: from L1 and AC quality, `n / 6 ≤ 5 ^ d`, that is `d ≥ log₅ (n / 6)`. -/
theorem depth_lower_bound (Z Z_H : ℕ → ℝ) {n : ℝ} (hl1 : DHJB_L1 Z Z_H n)
    {d : ℕ} (hH : 0 < Z_H d) (hac : AC_quality Z Z_H d) :
    n / 6 ≤ (5 : ℝ) ^ (d : ℤ) := by
  have h1 : Z_H d / 2 * Real.exp ((Real.log 2 / 3) * n * (5 : ℝ) ^ (-(d : ℤ))) ≤ 2 * Z_H d :=
    le_trans (hl1 d) hac
  have h2 : Real.exp ((Real.log 2 / 3) * n * (5 : ℝ) ^ (-(d : ℤ))) ≤ 4 := by
    by_contra hcon
    have hH2 : 0 < Z_H d / 2 := by positivity
    have h4 : 4 < Real.exp ((Real.log 2 / 3) * n * (5 : ℝ) ^ (-(d : ℤ))) := by linarith
    have h5 : Z_H d / 2 * 4 < Z_H d / 2 * Real.exp ((Real.log 2 / 3) * n * (5 : ℝ) ^ (-(d : ℤ))) := by nlinarith
    nlinarith
  have h6 := Real.log_le_log (by positivity : 0 < Real.exp ((Real.log 2 / 3) * n * (5 : ℝ) ^ (-(d : ℤ)))) h2
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_exp, hlog4] at h6
  have hx : 0 < (5 : ℝ) ^ (-(d : ℤ)) := zpow_pos (by norm_num) _
  have hc : 0 < Real.log 2 / 3 := by positivity
  have h11 : n * (5 : ℝ) ^ (-(d : ℤ)) ≤ (2 * Real.log 2) / (Real.log 2 / 3) :=
    (le_div_iff₀ hc).mpr (by nlinarith [h6])
  rw [constant_six] at h11
  have h12 : n * (5 : ℝ) ^ (-(d : ℤ)) ≤ 6 := by linarith
  have h13 : n ≤ 6 / (5 : ℝ) ^ (-(d : ℤ)) := (le_div_iff₀ hx).mpr h12
  have h14 : 6 / (5 : ℝ) ^ (-(d : ℤ)) = 6 * (5 : ℝ) ^ (d : ℤ) := by
    rw [zpow_neg (5 : ℝ) (d : ℤ), div_inv_eq_mul]
  rw [h14] at h13
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr (by rw [mul_comm]; exact h13)

/-- **In base-2 logarithms**: `log₅ (n / 6) = log₂ n / log₂ 5 - log₅ 6`. -/
lemma base_two {n : ℝ} (hn : 0 < n) :
    Real.log (n / 6) / Real.log 5 = Real.log n / Real.log 2 / (Real.log 5 / Real.log 2) -
      Real.log 6 / Real.log 5 := by
  rw [Real.log_div hn.ne' (by norm_num : (6 : ℝ) ≠ 0)]
  field_simp

/-- The integer comparisons behind the constant. -/
lemma int_cmp : ((5 : ℕ) ^ 1113 < (6 : ℕ) ^ 1000) ∧ ((6 : ℕ) ^ 1000 < (5 : ℕ) ^ 1114) := by
  constructor <;> decide

/-- `0 < log 5`. -/
lemma log_five_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num)

/-- **The constant `log₅ 6` lies between `1.113` and `1.114`.** -/
lemma constant_value :
    (1113 : ℝ) / 1000 < Real.log 6 / Real.log 5 ∧ Real.log 6 / Real.log 5 < (1114 : ℝ) / 1000 := by
  obtain ⟨hc1, hc2⟩ := int_cmp
  constructor
  · rw [lt_div_iff₀ log_five_pos]
    have h1 : ((5 : ℕ) ^ 1113 : ℝ) < ((6 : ℕ) ^ 1000 : ℝ) := by exact_mod_cast hc1
    have h2 : Real.log ((5 : ℕ) ^ 1113 : ℝ) < Real.log ((6 : ℕ) ^ 1000 : ℝ) :=
      Real.log_lt_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at h2
    simp only [Nat.cast_ofNat] at h2
    nlinarith
  · rw [div_lt_iff₀ log_five_pos]
    have h1 : ((6 : ℕ) ^ 1000 : ℝ) < ((5 : ℕ) ^ 1114 : ℝ) := by exact_mod_cast hc2
    have h2 : Real.log ((6 : ℕ) ^ 1000 : ℝ) < Real.log ((5 : ℕ) ^ 1114 : ℝ) :=
      Real.log_lt_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at h2
    simp only [Nat.cast_ofNat] at h2
    nlinarith

/-- **For a layer covering only `g` gates with `2 g ≤ n`** the bound weakens by the factor `n / (2 g) ≥ 1`. -/
lemma partial_matching {n g x : ℝ} (hg : 0 < 2 * g) (hgn : 2 * g ≤ n) (hx : 0 ≤ x) :
    x ≤ (n / (2 * g)) * x := by
  have h1 : (1 : ℝ) ≤ n / (2 * g) := (le_div_iff₀ hg).2 (by nlinarith)
  calc x = 1 * x := by ring
    _ ≤ (n / (2 * g)) * x := mul_le_mul_of_nonneg_right h1 hx

end

end QuantumComplexityTheory.Shallow2DBoundary.DHJBACDepth
