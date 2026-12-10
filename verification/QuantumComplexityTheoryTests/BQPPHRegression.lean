import Mathlib.Tactic.Linarith
import QuantumComplexityTheory.BQPPH.ExactThresholds
import QuantumComplexityTheory.BQPPH.PhaseElimination
import Qatlib.Concepts.WalshMoment.Forrelation.UniformMean
open Qatlib.Concepts.WalshMoment.Forrelation

/-! Exact contract types, the paper-to-explicit consumer, and sign/empty-index boundaries. -/
open scoped BigOperators
open QuantumComplexityTheory.BQPPH


-- Match the finite-table instance chosen inside the paper mean definition.
noncomputable local instance (n : ℕ) : DecidableEq (Bits n) := Classical.decEq _

example (n : ℕ) (f g : Bits n → Bool) :
    score walshKernel f g = normalizedScore f g := score_eq_normalizedScore f g

example (n : ℕ) (f g : Bits n → Bool) :
    (3 / 5 : ℝ) ≤ normalizedScore f g ↔
      0 ≤ numerator f g ∧ 9 * (2 ^ n : ℤ) ^ 3 ≤ 25 * numerator f g ^ 2 :=
  high_threshold_iff f g

example (n : ℕ) (f g : Bits n → Bool) :
    |normalizedScore f g| ≤ (1 / 100 : ℝ) ↔
      10000 * numerator f g ^ 2 ≤ (2 ^ n : ℤ) ^ 3 := low_threshold_iff f g

example (n : ℕ) : (summands n).length = (2 ^ n) ^ 2 := summands_length n

example (I : Type) [Fintype I] (H : I → I → ℝ) : uniformScoreMean H = 0 :=
  uniformScoreMean_eq_zero H

/-- The Claim 6.1 generalization actually consumes the explicit integer-score bridge. -/
example (n : ℕ) :
    (∑ f : Bits n → Bool, ∑ g : Bits n → Bool, normalizedScore f g) /
      (Fintype.card (Bits n → Bool) : ℝ) ^ 2 = 0 := by
  classical
  have hs : (∑ f : Bits n → Bool, ∑ g : Bits n → Bool,
      score walshKernel f g) =
      ∑ f : Bits n → Bool, ∑ g : Bits n → Bool, normalizedScore f g := by
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro g _
    exact score_eq_normalizedScore (n := n) f g
  have hz := uniformScoreMean_eq_zero (walshKernel (n := n))
  unfold uniformScoreMean at hz
  rw [hs] at hz
  exact hz

example : numerator (n := 0) (fun _ => false) (fun _ => true) = -1 := by
  simp [numerator, walshSign, intSign]

/-- Squaring a negative numerator cannot turn it into a positive high promise. -/
example : ¬ (3 / 5 : ℝ) ≤ normalizedScore (n := 0) (fun _ => false) (fun _ => true) := by
  rw [high_threshold_iff]
  simp [numerator, walshSign, intSign]

example (n : ℕ) (f g : Bits n → Bool)
    (hi : 0 ≤ numerator f g ∧ 9 * (2 ^ n : ℤ) ^ 3 ≤ 25 * numerator f g ^ 2)
    (lo : 10000 * numerator f g ^ 2 ≤ (2 ^ n : ℤ) ^ 3) : False := by
  have hh := (high_threshold_iff f g).mpr hi
  have hl := (low_threshold_iff f g).mpr lo
  have hs := le_abs_self (normalizedScore f g)
  linarith

example (l h r : Bool) :
    (∑ a : Bool, ∑ b : Bool,
      intSign ((a && b) ^^ ((a && l) ^^ ((b && h) ^^ r)))) =
        2 * intSign (r ^^ (l && h)) := quadratic_pair_elimination l h r

example (q r : Bool) :
    (∑ a : Bool, intSign ((a && q) ^^ r)) = if q then 0 else 2 * intSign r :=
  constrained_variable_elimination q r

example : (∑ a : Bool, intSign ((a && true) ^^ false)) = 0 :=
  constrained_variable_elimination true false

#print axioms score_eq_normalizedScore
#print axioms high_threshold_iff
#print axioms low_threshold_iff
#print axioms summands_length
#print axioms uniformScoreMean_eq_zero
#print axioms quadratic_pair_elimination
#print axioms constrained_variable_elimination
