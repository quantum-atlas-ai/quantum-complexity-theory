/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.RestrictedChainBound

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# The instance-level conclusion of theorem P20-3′ for the `1 × 24` chain

The source states, for the two instances (family `F3`, seeds `921` and `922`) of the `1 × 24`
chain: the explicit law `q = p(x_0) p(x_1..22 | x_0) p(x_23 | x_1..22)` satisfies
`tvd p q ≤ sqrt (I / 2) = 3.94e-5 < 1 / 384` (seed 922), with an exact distance of `4.8e-7`.

The inequality `tvd p q ≤ sqrt (I / 2)` is `chain_1x24` of `RestrictedChainBound.lean`, for every
distribution. What is added here is the passage from a bound on the mutual information to the
threshold `1 / 384`, with explicit rational constants:

* `chain_1x24_of_cmi_le`: if `I ≤ c`, then `tvd p q ≤ sqrt (c / 2)`;
* `chain_1x24_passes_922`: if `I ≤ 3.12e-9`, then `tvd p q < 1 / 384` (and `tvd p q ≤ 3.95e-5`);
* `chain_1x24_passes_921`: if `I ≤ 4.68e-11`, then `tvd p q < 1 / 384` (and `tvd p q ≤ 4.84e-6`).

The hypotheses on `I` are numerical. They are discharged for the two instances by
an independent probe script, which recomputes the two distributions from the archived gates
without the generator's simulation: `I = 4.676002e-11` (seed 921) and `I = 3.110514e-9` (seed 922),
exact distances `3.3908e-8` and `4.8280e-7`. The source prints the seed 922 bound as `3.94e-5`.
For seed 921 the independent recomputation gives `sqrt (I / 2) = 4.835e-6`, whose third digit is one
above the `4.83e-6` of the source's table (the stored value was obtained as a difference of four
entropies and carries a floating-point error of `2e-14`); the constant `4.84e-6` is used above.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.RestrictedChainBoundInstance

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.RestrictedChainBound

noncomputable section

/-- **From a bound on the mutual information to a bound on the distance.** If
`I(x_23 : x_0 | x_1..22) ≤ c`, then the chain approximation `q` of the `1 × 24` chain is at
distance at most `sqrt (c / 2)` from `p`. -/
theorem chain_1x24_of_cmi_le (p : Prob 24) (hp : ∀ z, 0 ≤ p z) (hsum : (∑ z : BitString 24, p z) = 1)
    {c : ℝ} (h : classicalCMI p {0} (Finset.Icc 1 22) {23} ≤ c) :
    tvd (fun x => p x) (chainDist p {0} (Finset.Icc 1 22) {23}) ≤ Real.sqrt (c / 2) :=
  (chain_1x24 p hp hsum).trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h (by norm_num)))

/-- The constant of seed 922 is below the threshold: `sqrt (3.12e-9 / 2) < 1 / 384`. -/
lemma sqrt_c_le_922_lt {c : ℝ} (hc : c ≤ 312 / 10 ^ 11) : Real.sqrt (c / 2) < 1 / 384 := by
  refine lt_of_le_of_lt (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hc (by norm_num))) ?_
  exact (Real.sqrt_lt (by positivity) (by norm_num)).mpr (by norm_num)

/-- `sqrt (3.12e-9 / 2) ≤ 3.95e-5`. -/
lemma sqrt_c_le_922_le {c : ℝ} (hc : c ≤ 312 / 10 ^ 11) :
    Real.sqrt (c / 2) ≤ 395 / 10 ^ 7 := by
  refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hc (by norm_num))).trans ?_
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

/-- **The instance-level conclusion for seed 922.** If `I(x_23 : x_0 | x_1..22) ≤ 3.12e-9`
(the recomputed value is `3.110514e-9`), then `tvd p q < 1 / 384` and `tvd p q ≤ 3.95e-5`. -/
theorem chain_1x24_passes_922 (p : Prob 24) (hp : ∀ z, 0 ≤ p z) (hsum : (∑ z : BitString 24, p z) = 1)
    (h : classicalCMI p {0} (Finset.Icc 1 22) {23} ≤ 312 / 10 ^ 11) :
    tvd (fun x => p x) (chainDist p {0} (Finset.Icc 1 22) {23}) < 1 / 384
      ∧ tvd (fun x => p x) (chainDist p {0} (Finset.Icc 1 22) {23}) ≤ 395 / 10 ^ 7 := by
  have h1 := chain_1x24_of_cmi_le p hp hsum h
  exact ⟨h1.trans_lt (sqrt_c_le_922_lt (le_refl _)), h1.trans (sqrt_c_le_922_le (le_refl _))⟩

/-- The constant of seed 921 is below the threshold: `sqrt (4.68e-11 / 2) < 1 / 384`. -/
lemma sqrt_c_le_921_lt {c : ℝ} (hc : c ≤ 468 / 10 ^ 13) : Real.sqrt (c / 2) < 1 / 384 := by
  refine lt_of_le_of_lt (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hc (by norm_num))) ?_
  exact (Real.sqrt_lt (by positivity) (by norm_num)).mpr (by norm_num)

/-- `sqrt (4.68e-11 / 2) ≤ 4.84e-6`. -/
lemma sqrt_c_le_921_le {c : ℝ} (hc : c ≤ 468 / 10 ^ 13) :
    Real.sqrt (c / 2) ≤ 484 / 10 ^ 8 := by
  refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hc (by norm_num))).trans ?_
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

/-- **The instance-level conclusion for seed 921.** If `I(x_23 : x_0 | x_1..22) ≤ 4.68e-11`
(the recomputed value is `4.676002e-11`), then `tvd p q < 1 / 384` and `tvd p q ≤ 4.84e-6`. -/
theorem chain_1x24_passes_921 (p : Prob 24) (hp : ∀ z, 0 ≤ p z) (hsum : (∑ z : BitString 24, p z) = 1)
    (h : classicalCMI p {0} (Finset.Icc 1 22) {23} ≤ 468 / 10 ^ 13) :
    tvd (fun x => p x) (chainDist p {0} (Finset.Icc 1 22) {23}) < 1 / 384
      ∧ tvd (fun x => p x) (chainDist p {0} (Finset.Icc 1 22) {23}) ≤ 484 / 10 ^ 8 := by
  have h1 := chain_1x24_of_cmi_le p hp hsum h
  exact ⟨h1.trans_lt (sqrt_c_le_921_lt (le_refl _)), h1.trans (sqrt_c_le_921_le (le_refl _))⟩

end

end QuantumComplexityTheory.Shallow2DBoundary.RestrictedChainBoundInstance
