import QuantumComplexityTheory.Shallow2DBoundary.MultiplicativeToKL

set_option autoImplicit false

/-!

# `L9.45` with a merely nonnegative reference law

`MultiplicativeToKL.lean` proves the finite KL bound `L9.45` (source `P20-L1`) under
the hypothesis `∀ x, 0 < q' x` on the *reference* law `q'`.  The averaged-deviation
bound `L9.47` feeds that lemma the **conditional** laws

`q c = p(c|a,b)` and `q' c = p(c|b)`,

and the reference law `p(·|b)` is *not* strictly positive in general: a value `c`
that is impossible given `b` has `p(c|b) = 0`.  The multiplicative hypothesis
`q c ≤ (1 + δ) · q' c` forces `q c = 0` at such a point, so the KL term vanishes
there and the strict positivity hypothesis is unnecessary.  This file supplies the
version of `klDiv_le_log_one_add` that only asks the reference law to be
**nonnegative** (`0 ≤ q' x`), which is the form `L9.47` consumes.

* `klDiv_le_log_one_add_nonneg`: nonnegative `q'` version of `L9.45`, first inequality;
* `klDiv_le_delta_nonneg`: the combined `D(q ‖ q') ≤ δ` form.

The proof is the same as in `MultiplicativeToKL.lean`: at a point with `q x > 0` the
multiplicative bound forces `q' x > 0` (otherwise the bound would read `q x ≤ 0`),
so the ratio `q x / q' x` is meaningful and bounded by `1 + δ`; `Real.log_le_log`
then compares the logarithms, and summing uses `∑ q = 1`.  Points with `q x = 0`
contribute the literal term `0`.

Scope: only this zero-tolerant variant of `L9.45`.  Nothing here proves the
conditional-KL identity `L9.46`, the averaged-deviation bound `L9.47` itself, the
conditional exponential bound `P9.48`, or any part of the shallow-2d problem.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-- **`L9.45`, first inequality, zero-tolerant reference law.**  If `q` and `q'`
are nonnegative, `q ≤ (1 + δ) q'` pointwise, and `q` sums to `1`, then
`D(q ‖ q') ≤ log (1 + δ)`.

Only `q' ≥ 0` is assumed: at a point with `q x = 0` the KL term is literally `0`,
and at a point with `q x > 0` the pointwise bound forces `q' x > 0`, so the ratio
is well behaved. -/
theorem klDiv_le_log_one_add_nonneg {α : Type*} [Fintype α] {q q' : α → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hq0 : ∀ x, 0 ≤ q x) (_hq'0 : ∀ x, 0 ≤ q' x)
    (hle : ∀ x, q x ≤ (1 + δ) * q' x) (hsum : ∑ x, q x = 1) :
    klDiv q q' ≤ Real.log (1 + δ) := by
  unfold klDiv
  have h1δ : 0 < 1 + δ := by linarith
  have hterm : ∀ x, q x * Real.log (q x / q' x) ≤ q x * Real.log (1 + δ) := by
    intro x
    rcases (hq0 x).eq_or_lt with hx | hx
    · -- `q x = 0`: both terms are literally `0`.
      simp [← hx]
    · -- `q x > 0`: the pointwise bound forces `q' x > 0`.
      have hq'pos : 0 < q' x := by
        by_contra h
        have h' : q' x ≤ 0 := not_lt.mp h
        have hneg : (1 + δ) * q' x ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1δ) h'
        linarith [hle x]
      -- Compare the ratios and use monotonicity of `log`.
      have hratio : q x / q' x ≤ 1 + δ :=
        (div_le_iff₀ hq'pos).mpr (hle x)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hx hq'pos) hratio)
        (le_of_lt hx)
  calc
    ∑ x, q x * Real.log (q x / q' x)
        ≤ ∑ x, q x * Real.log (1 + δ) := Finset.sum_le_sum (fun x _ => hterm x)
    _ = (∑ x, q x) * Real.log (1 + δ) := by rw [Finset.sum_mul]
    _ = Real.log (1 + δ) := by rw [hsum, one_mul]

/-- **`L9.45`, combined form, zero-tolerant reference law.**  Under multiplicative
closeness `q ≤ (1 + δ) q'` with `δ ≥ 0`, nonnegative `q` and `q'`, and `∑ q = 1`,
one has `D(q ‖ q') ≤ δ`. -/
theorem klDiv_le_delta_nonneg {α : Type*} [Fintype α] {q q' : α → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hq0 : ∀ x, 0 ≤ q x) (hq'0 : ∀ x, 0 ≤ q' x)
    (hle : ∀ x, q x ≤ (1 + δ) * q' x) (hsum : ∑ x, q x = 1) :
    klDiv q q' ≤ δ :=
  (klDiv_le_log_one_add_nonneg hδ hq0 hq'0 hle hsum).trans (log_one_add_le_self hδ)

end

end QuantumComplexityTheory.Shallow2DBoundary
