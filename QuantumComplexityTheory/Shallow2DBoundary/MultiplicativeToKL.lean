import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!

# `L9.45`: multiplicative closeness implies a KL bound

This file formalizes the single inventory row `L9.45` (source document P20-L1,
quoted in `DELTA-PROOF-P20.md` §2.1).  For finite distributions `q, q'` on a
finite type `α` with `q'` strictly positive, multiplicative closeness

  `q x ≤ (1 + δ) * q' x` for all `x`

implies

  `klDiv q q' = ∑ x, q x * log (q x / q' x) ≤ log (1 + δ) ≤ δ`.

As in Mathlib, `Real.log 0 = 0` and `0 / 0 = 0`, so there is no separate
`0 * log 0` convention to add: the term at a point with `q x = 0` is literally
`0`, and the proof splits on whether `q x` is zero or positive.

Scope: only the finite-distribution KL bound stated in `L9.45`.  It says
nothing about the conditional-KL identity `L9.46`, the averaged-deviation
bound `L9.47`, the conditional exponential bound `P9.48`, or the Birkhoff
condition `P9.49`; the source proves those on top of this lemma.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-- The Kullback–Leibler divergence `D(q ‖ q') = ∑ x, q x * log (q x / q' x)`
of two real-valued weight functions on a finite type.

No `0 * log 0` convention is needed: Mathlib sets `Real.log 0 = 0` and
`0 / 0 = 0`, so a point with `q x = 0` contributes the literal term `0`. -/
def klDiv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x, p x * Real.log (p x / q x)

/-- **`L9.45`, first inequality.**  If `q` is nonnegative, `q'` is strictly
positive, `q ≤ (1 + δ) q'` pointwise, and `q` sums to `1`, then
`D(q ‖ q') ≤ log (1 + δ)`.

The proof is the source's: each ratio `q x / q' x` is at most `1 + δ`, `log`
is monotone, multiply by `q x ≥ 0`, sum, and use `∑ q = 1`. -/
theorem klDiv_le_log_one_add {α : Type*} [Fintype α] {q q' : α → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hq0 : ∀ x, 0 ≤ q x) (hq' : ∀ x, 0 < q' x)
    (hle : ∀ x, q x ≤ (1 + δ) * q' x) (hsum : ∑ x, q x = 1) :
    klDiv q q' ≤ Real.log (1 + δ) := by
  unfold klDiv
  have h1δ : 0 < 1 + δ := by linarith
  have hterm : ∀ x, q x * Real.log (q x / q' x) ≤ q x * Real.log (1 + δ) := by
    intro x
    rcases (hq0 x).eq_or_lt with hx | hx
    · -- `q x = 0`: both terms are literally `0`.
      simp [← hx]
    · -- `q x > 0`: compare the ratios and use monotonicity of `log`.
      have hratio : q x / q' x ≤ 1 + δ :=
        (div_le_iff₀ (hq' x)).mpr (hle x)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hx (hq' x)) hratio)
        (le_of_lt hx)
  calc
    ∑ x, q x * Real.log (q x / q' x)
        ≤ ∑ x, q x * Real.log (1 + δ) := Finset.sum_le_sum (fun x _ => hterm x)
    _ = (∑ x, q x) * Real.log (1 + δ) := by rw [Finset.sum_mul]
    _ = Real.log (1 + δ) := by rw [hsum, one_mul]

/-- **`L9.45`, second inequality.**  For `δ ≥ 0`, `log (1 + δ) ≤ δ`
(the standard `log x ≤ x - 1` at `x = 1 + δ`). -/
theorem log_one_add_le_self {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.log (1 + δ) ≤ δ := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + δ by linarith)
  linarith

/-- **`L9.45`, combined form.**  Under multiplicative closeness
`q ≤ (1 + δ) q'` with `δ ≥ 0`, nonnegative `q`, strictly positive `q'`, and
`∑ q = 1`, one has `D(q ‖ q') ≤ δ`. -/
theorem klDiv_le_delta {α : Type*} [Fintype α] {q q' : α → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hq0 : ∀ x, 0 ≤ q x) (hq' : ∀ x, 0 < q' x)
    (hle : ∀ x, q x ≤ (1 + δ) * q' x) (hsum : ∑ x, q x = 1) :
    klDiv q q' ≤ δ :=
  (klDiv_le_log_one_add hδ hq0 hq' hle hsum).trans (log_one_add_le_self hδ)

end

end QuantumComplexityTheory.Shallow2DBoundary
