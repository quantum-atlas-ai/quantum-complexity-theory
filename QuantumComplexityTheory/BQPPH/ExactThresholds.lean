import QuantumComplexityTheory.BQPPH.ExplicitScore
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Qatlib.Concepts.WalshMoment.Forrelation

/-!
# Exact integer thresholds for explicit Forrelation

The numerator and score definitions are unchanged. These results identify their
normalization, eliminate square roots from the two promise thresholds, and count
the full double-sum enumeration. The list count is not a machine-time bound and
the finite identities do not assert any complexity-class inclusion or separation.
-/

namespace QuantumComplexityTheory.BQPPH

open scoped BigOperators


private theorem realSign_eq_cast_intSign (b : Bool) :
    realSign b = (intSign b : ℝ) := by
  cases b <;> simp [realSign, intSign]

/-- The paper score with the normalized Walsh kernel has the explicit integer
numerator, divided by `N * sqrt N`. -/
theorem score_eq_normalizedScore {n : ℕ} (f g : Bits n → Bool) :
    score walshKernel f g = normalizedScore f g := by
  classical
  have hnum :
      (∑ x, ∑ y, realSign (f x) * walshKernel x y * realSign (g y)) =
        (numerator f g : ℝ) / Real.sqrt (2 ^ n : ℝ) := by
    unfold numerator walshKernel
    push_cast
    simp_rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [realSign_eq_cast_intSign, realSign_eq_cast_intSign]
    ring
  unfold score normalizedScore
  rw [hnum]
  have hcard : Fintype.card (Bits n) = 2 ^ n := by simp [Bits]
  rw [hcard]
  push_cast
  rw [div_div]
  congr 1
  ring

private theorem denominator_pos (n : ℕ) :
    0 < (2 ^ n : ℝ) * Real.sqrt (2 ^ n : ℝ) := by
  positivity

private theorem denominator_sq (n : ℕ) :
    ((2 ^ n : ℝ) * Real.sqrt (2 ^ n : ℝ)) ^ 2 = (2 ^ n : ℝ) ^ 3 := by
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (2 ^ n : ℝ))]
  ring

/-- The positive high-score promise is exactly a signed integer square test.
The numerator sign is necessary: squaring alone would also accept negative
scores with large absolute value. -/
theorem high_threshold_iff {n : ℕ} (f g : Bits n → Bool) :
    (3 / 5 : ℝ) ≤ normalizedScore f g ↔
      0 ≤ numerator f g ∧
        9 * (2 ^ n : ℤ) ^ 3 ≤ 25 * numerator f g ^ 2 := by
  let S : ℝ := (numerator f g : ℝ)
  let D : ℝ := (2 ^ n : ℝ) * Real.sqrt (2 ^ n : ℝ)
  have hD : 0 < D := denominator_pos n
  have hDsq : D ^ 2 = (2 ^ n : ℝ) ^ 3 := denominator_sq n
  have hreal : (3 / 5 : ℝ) ≤ S / D ↔
      0 ≤ S ∧ 9 * (2 ^ n : ℝ) ^ 3 ≤ 25 * S ^ 2 := by
    constructor
    · intro h
      have hcross : 3 * D ≤ 5 * S := by
        have := (le_div_iff₀ hD).mp h
        linarith
      have hS : 0 ≤ S := by linarith
      have hsq : (3 * D) ^ 2 ≤ (5 * S) ^ 2 :=
        (sq_le_sq₀ (by positivity) (by positivity)).mpr hcross
      exact ⟨hS, by nlinarith [hsq, hDsq]⟩
    · rintro ⟨hS, hsq⟩
      have hsq' : (3 * D) ^ 2 ≤ (5 * S) ^ 2 := by nlinarith [hDsq]
      have hcross : 3 * D ≤ 5 * S :=
        (sq_le_sq₀ (by positivity) (by positivity)).mp hsq'
      apply (le_div_iff₀ hD).mpr
      linarith
  change (3 / 5 : ℝ) ≤ S / D ↔ _
  rw [hreal]
  dsimp only [S]
  constructor
  · rintro ⟨hS, hsq⟩
    constructor
    · exact_mod_cast hS
    · exact_mod_cast hsq
  · rintro ⟨hS, hsq⟩
    constructor
    · exact_mod_cast hS
    · exact_mod_cast hsq

/-- The low-score promise is an integer square comparison, including zero
and negative numerators. -/
theorem low_threshold_iff {n : ℕ} (f g : Bits n → Bool) :
    |normalizedScore f g| ≤ (1 / 100 : ℝ) ↔
      10000 * numerator f g ^ 2 ≤ (2 ^ n : ℤ) ^ 3 := by
  let S : ℝ := (numerator f g : ℝ)
  let D : ℝ := (2 ^ n : ℝ) * Real.sqrt (2 ^ n : ℝ)
  have hD : 0 < D := denominator_pos n
  have hDsq : D ^ 2 = (2 ^ n : ℝ) ^ 3 := denominator_sq n
  have hreal : |S / D| ≤ (1 / 100 : ℝ) ↔
      10000 * S ^ 2 ≤ (2 ^ n : ℝ) ^ 3 := by
    rw [abs_div, abs_of_pos hD]
    constructor
    · intro h
      have hcross : 100 * |S| ≤ D := by
        have := (div_le_iff₀ hD).mp h
        linarith
      have hsq : (100 * |S|) ^ 2 ≤ D ^ 2 :=
        (sq_le_sq₀ (by positivity) (le_of_lt hD)).mpr hcross
      nlinarith [hsq, hDsq, sq_abs S]
    · intro h
      have hsq : (100 * |S|) ^ 2 ≤ D ^ 2 := by
        nlinarith [hDsq, sq_abs S]
      have hcross : 100 * |S| ≤ D :=
        (sq_le_sq₀ (by positivity) (le_of_lt hD)).mp hsq
      apply (div_le_iff₀ hD).mpr
      linarith
  change |S / D| ≤ (1 / 100 : ℝ) ↔ _
  rw [hreal]
  dsimp only [S]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

/-- The full explicit list has exactly `N²` summands, including `n = 0`.
This records only list length; it does not certify an executable enumerator's
bit complexity. -/
theorem summands_length (n : ℕ) : (summands n).length = (2 ^ n) ^ 2 := by
  classical
  simp [summands, Bits, pow_two]

end QuantumComplexityTheory.BQPPH
