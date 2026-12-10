/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.RandomProjectionTest
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.41, the `coRP` upper bound of `V_even`: the one-sided randomized test

Source: `DECIDE-COMPLEXITY-P18.md` §3/§5 (inventory label P9.41). The random projection test
(`T9.39`, `RandomProjectionTest`) detects a rank-`≥2` cut matrix with positive probability and never
detects a rank-one one:

* `rank_one : good.card = 0` when `rank B = 1`;
* `rank_ge_two : 0 < good.card` when `2 ≤ rank B`.

Under the uniform measure on pairs, the detection probability is `p = good.card / N²`. Hence the test
is **one-sided**: a rank-one instance is never rejected, while a rank-`≥2` instance is rejected with
probability `≥ 1/N²` per trial, so `2N²` independent trials reject it with error at most
`(1 - 1/N²)^{2N²} ≤ e^{-2} ≤ 1/3` — the `coRP` shape (one-sided error `< 1/3`, polynomial
repetitions).

**What is formalised.**
* `rank_one_never`: `p = 0` for `rank B = 1` — no false rejection;
* `rank_ge_two_prob`: `1/N² ≤ p` for `2 ≤ rank B`;
* `repetition_bound` / `corp_bound`: after `2N²` trials the failure probability is at most
  `e^{-2} ≤ 1/3`, using `Real.one_sub_le_exp_neg` and the repetition count.

**Not formalised.** The complexity-theoretic classes and the PH corollary: `V_even ∈ coRP` ⇒ a
`coNP`-hardness of `V_even` would imply `coNP ⊆ coRP`, hence `NP ⊆ P/poly` and `PH = Σ₂` — this is
standard complexity theory cited from the source, not re-proved here. The algorithmic part (3.2) of
the source (how to run the test in polynomial time) is also not formalised; the module only supplies
the one-sided error arithmetic of the test.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.EvenPHCorollary

open QuantumComplexityTheory.Shallow2DBoundary.RandomProjectionTest

variable {N M : ℕ}

/-- The number of ordered pairs of basis states: `N²`. -/
def pairCount (N : ℕ) : ℕ := N * N

/-- The detection probability of the random projection test under the uniform measure on pairs. -/
noncomputable def detectProb (B : Matrix (Fin N) (Fin M) ℂ) : ℝ :=
  ((good B).card : ℝ) / (N * N)

/-- **No false rejection**: a rank-one instance is never detected (`p = 0`). -/
theorem rank_one_never (B : Matrix (Fin N) (Fin M) ℂ) (h : B.rank = 1) :
    detectProb B = 0 := by
  unfold detectProb
  rw [rank_one B h]
  simp

/-- **Positive detection probability**: for a rank-`≥2` instance, `p ≥ 1/N²`. -/
theorem rank_ge_two_prob (B : Matrix (Fin N) (Fin M) ℂ) (h : 2 ≤ B.rank) (hN : 0 < N) :
    (1 : ℝ) / (N * N) ≤ detectProb B := by
  have hg : 0 < (good B).card := rank_ge_two B h
  have hg' : (1 : ℝ) ≤ ((good B).card : ℝ) := by exact_mod_cast hg
  unfold detectProb
  have hN2 : (0 : ℝ) < (N * N) := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  exact div_le_div_of_nonneg_right hg' hN2.le

/-- The detection probability is at most one (it is a probability). -/
theorem detectProb_le_one (B : Matrix (Fin N) (Fin M) ℂ) : detectProb B ≤ 1 := by
  unfold detectProb
  by_cases hN : N = 0
  · subst hN
    simp
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hN2 : (0 : ℝ) < (N : ℝ) * N := by positivity
    have hcard : ((good B).card : ℝ) ≤ (N : ℝ) * N := by
      have h1 : (good B).card ≤ Fintype.card (Fin N × Fin N) := Finset.card_le_univ _
      have h2 : Fintype.card (Fin N × Fin N) = N * N := by simp [Fintype.card_prod]
      rw [h2] at h1
      have h1' : ((good B).card : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast h1
      simpa using h1'
    calc ((good B).card : ℝ) / ((N : ℝ) * N)
        ≤ ((N : ℝ) * N) / ((N : ℝ) * N) := div_le_div_of_nonneg_right hcard hN2.le
      _ = 1 := by field_simp

/-- **One-sided acceptance**: a rank-one instance is accepted with probability `1`. -/
theorem rank_one_accept (B : Matrix (Fin N) (Fin M) ℂ) (h : B.rank = 1) :
    (1 : ℝ) - detectProb B = 1 := by
  rw [rank_one_never B h]
  norm_num

/-- **The repetition bound**: `K` independent trials fail with probability at most
`exp(-K/N²)` (`Real.one_sub_le_exp_neg`). -/
theorem repetition_bound (B : Matrix (Fin N) (Fin M) ℂ) (h : 2 ≤ B.rank) (hN : 0 < N)
    (K : ℕ) :
    (1 - detectProb B) ^ K ≤ Real.exp (-((K : ℝ) * (1 / (N * N)))) := by
  have hp : (1 : ℝ) / (N * N) ≤ detectProb B := rank_ge_two_prob B h hN
  have hp0 : (0 : ℝ) ≤ detectProb B := le_trans (by positivity) hp
  have hp1 : detectProb B ≤ 1 := detectProb_le_one B
  have hbase : (0 : ℝ) ≤ 1 - detectProb B := by linarith
  have hexp : (1 - detectProb B) ≤ Real.exp (-detectProb B) := Real.one_sub_le_exp_neg _
  calc (1 - detectProb B) ^ K ≤ (Real.exp (-detectProb B)) ^ K :=
        pow_le_pow_left₀ hbase hexp K
    _ = Real.exp (-detectProb B * K) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
    _ ≤ Real.exp (-((K : ℝ) * (1 / (N * N)))) := by
        apply Real.exp_le_exp.mpr
        have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        nlinarith [hp, hK]

/-- `e^{-2} ≤ 1/3`. -/
lemma exp_neg_two_le_third : Real.exp (-2) ≤ (1 / 3 : ℝ) := by
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp 2
    linarith
  have hpos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
  have hinv : (Real.exp 2)⁻¹ ≤ (3 : ℝ)⁻¹ := by
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) h3
  rw [Real.exp_neg]
  simpa [one_div] using hinv

/-- **The `coRP` bound**: with `2N²` trials a rank-`≥2` instance is rejected with probability at
least `2/3`, i.e. the failure probability is at most `1/3`. -/
theorem corp_bound (B : Matrix (Fin N) (Fin M) ℂ) (h : 2 ≤ B.rank) (hN : 0 < N) :
    (1 - detectProb B) ^ (2 * N * N) ≤ (1 / 3 : ℝ) := by
  calc (1 - detectProb B) ^ (2 * N * N)
      ≤ Real.exp (-(((2 * N * N : ℕ) : ℝ) * (1 / (N * N)))) :=
        repetition_bound B h hN (2 * N * N)
    _ = Real.exp (-2) := by
        congr 1
        have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
    _ ≤ 1 / 3 := exp_neg_two_le_third

/-- **P9.41, the summary**: the random projection test is one-sided (`rank_one_accept`: rank-one
instances are never rejected) and rejects rank-`≥2` instances with error at most `1/3` after `2N²`
trials (`corp_bound`, `detectProb ≥ 1/N²`). The complexity-theoretic `coRP`/PH corollary is cited
from the source, not formalised. -/
theorem corp_summary (B : Matrix (Fin N) (Fin M) ℂ) (hN : 0 < N) :
    (B.rank = 1 → (1 : ℝ) - detectProb B = 1) ∧
      (2 ≤ B.rank → (1 - detectProb B) ^ (2 * N * N) ≤ (1 / 3 : ℝ)) :=
  ⟨fun h => rank_one_accept B h, fun h => corp_bound B h hN⟩

end QuantumComplexityTheory.Shallow2DBoundary.EvenPHCorollary
