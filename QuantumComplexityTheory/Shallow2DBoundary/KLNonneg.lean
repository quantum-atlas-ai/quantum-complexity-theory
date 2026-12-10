import QuantumComplexityTheory.Shallow2DBoundary.MultiplicativeToKL

set_option autoImplicit false

/-!

# Nonnegativity of the finite KL divergence (Gibbs' inequality)

`MultiplicativeToKL.lean` defines the Kullback–Leibler divergence of two real-valued
weight functions on a finite type,

`klDiv q r = ∑ x, q x * Real.log (q x / r x)`,

and uses it to compare two laws that are multiplicatively close.  The converse
qualitative fact — that a KL divergence between two probability laws is never
negative — is Gibbs' inequality, and it is the input that turns the exact
conditional-KL identity `L9.46` of `CMIConditionalKL.lean` into the nonnegativity of
the classical conditional mutual information.

## The statement and its unavoidable support hypothesis

Mathlib totalizes division by `0 / 0 = 0` and the logarithm by `Real.log 0 = 0`.
Under these conventions the literal four-hypothesis statement

`0 ≤ q x`, `0 ≤ r x`, `∑ q = 1`, `∑ r = 1` ⟹ `0 ≤ klDiv q r`

is **false**: see `klDiv_nonneg_four_hyps_false` below, where `q` is uniform on `Bool`
and `r` is concentrated on `true`.  At the point `false` the totalized ratio
`q false / r false = q false / 0` is `0`, so the term `q false * Real.log 0` contributes
`0` instead of the `+∞` the analytic divergence would have; the remaining term at
`true` is negative and nothing compensates it.

The classical Gibbs argument also shows exactly which hypothesis is needed: at a
point with `q x > 0` one divides the pointwise inequality by `q x`, so the reference
law must be positive there.  This file therefore proves the standard form

`(∀ x, q x ≠ 0 → 0 < r x) ⟹ 0 ≤ klDiv q r`,

i.e. **the support of `q` is contained in the support of `r`** (absolute continuity of
`q` with respect to `r`), and records the strict-positivity corollary
`klDiv_nonneg_of_pos`.  No normalization of the total masses beyond `∑ q = ∑ r = 1`
is used, and no other hypothesis is needed.

## The route

1. `sum_mul_log_div_le_zero`: the `Real.log_le_sub_one_of_pos` bound
   `log (r x / q x) ≤ r x / q x - 1` at the points where `q x > 0`, multiplied by
   `q x ≥ 0` and summed, gives `∑ x, q x * log (r x / q x) ≤ ∑ r - ∑ q = 0`.
   At `q x = 0` the term is literally `0 ≤ r x - 0`.
2. `klDiv_nonneg`: at `q x > 0` one has `log (q x / r x) = -log (r x / q x)` by
   `Real.log_div`, and at `q x = 0` both sides vanish, so
   `klDiv q r = -∑ x, q x * log (r x / q x) ≥ 0`.

Scope: only this inequality.  The conditional mutual information, its identity with an
average of conditional KL divergences `L9.46`, the averaged-deviation bound `L9.47`,
`P9.48`, `P9.49` and every statement about `δ_*` are outside this file; the consumer is
`CMINonneg.lean`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-! ### 1. The Gibbs sum `∑ q log (r/q)` is nonpositive -/

/-- **Gibbs' inequality, logarithm side.**  For nonnegative weights `q`, `r` with
`q` supported inside `r` (`q x ≠ 0 → 0 < r x`) and both summing to `1`,

`∑ x, q x * log (r x / q x) ≤ 0`.

At a point with `q x > 0` the bound `log y ≤ y - 1` is applied to `y = r x / q x`,
giving `q x * log (r x / q x) ≤ r x - q x`; at a point with `q x = 0` the left side is
`0` and the right side is `r x ≥ 0`.  Summing and using `∑ q = ∑ r = 1` finishes. -/
theorem sum_mul_log_div_le_zero {α : Type*} [Fintype α] {q r : α → ℝ}
    (hq0 : ∀ x, 0 ≤ q x) (hr0 : ∀ x, 0 ≤ r x)
    (hqr : ∀ x, q x ≠ 0 → 0 < r x)
    (hq1 : ∑ x, q x = 1) (hr1 : ∑ x, r x = 1) :
    ∑ x, q x * Real.log (r x / q x) ≤ 0 := by
  have hterm : ∀ x, q x * Real.log (r x / q x) ≤ r x - q x := by
    intro x
    rcases (hq0 x).eq_or_lt with hx | hx
    · -- `q x = 0`: the left term is `0`, and `r x - 0 = r x ≥ 0`.
      rw [← hx, zero_mul]
      linarith [hr0 x]
    · -- `q x > 0`: `log (r x / q x) ≤ r x / q x - 1`, multiplied by `q x > 0`.
      have hrx : 0 < r x := hqr x (ne_of_gt hx)
      have hlog : Real.log (r x / q x) ≤ r x / q x - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hrx hx)
      have hmul : q x * Real.log (r x / q x) ≤ q x * (r x / q x - 1) :=
        mul_le_mul_of_nonneg_left hlog (le_of_lt hx)
      refine hmul.trans_eq ?_
      field_simp
  calc ∑ x, q x * Real.log (r x / q x) ≤ ∑ x, (r x - q x) :=
        Finset.sum_le_sum (fun x _ => hterm x)
    _ = 0 := by
        rw [Finset.sum_sub_distrib, hq1, hr1]
        ring

/-! ### 2. Nonnegativity of the KL divergence -/

/-- **Gibbs' inequality for the finite KL divergence.**  If `q` and `r` are
nonnegative, both sum to `1`, and `q` is supported inside `r` (`q x ≠ 0 → 0 < r x`),
then `0 ≤ klDiv q r = ∑ x, q x * log (q x / r x)`.

The support hypothesis cannot be dropped with Mathlib's totalized division and
logarithm: see `klDiv_nonneg_four_hyps_false`. -/
theorem klDiv_nonneg {α : Type*} [Fintype α] {q r : α → ℝ}
    (hq0 : ∀ x, 0 ≤ q x) (hr0 : ∀ x, 0 ≤ r x)
    (hqr : ∀ x, q x ≠ 0 → 0 < r x)
    (hq1 : ∑ x, q x = 1) (hr1 : ∑ x, r x = 1) :
    0 ≤ klDiv q r := by
  have hneg : klDiv q r = -∑ x, q x * Real.log (r x / q x) := by
    unfold klDiv
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : q x = 0
    · -- `q x = 0`: both terms are literally `0`.
      simp [hx]
    · -- `q x > 0`: the logarithm of a quotient changes sign.
      have hqpos : 0 < q x := lt_of_le_of_ne (hq0 x) (Ne.symm hx)
      have hrx : 0 < r x := hqr x hx
      have hlog : Real.log (q x / r x) = -Real.log (r x / q x) := by
        rw [Real.log_div (ne_of_gt hqpos) (ne_of_gt hrx),
          Real.log_div (ne_of_gt hrx) (ne_of_gt hqpos)]
        ring
      rw [hlog, mul_neg]
  rw [hneg]
  have h := sum_mul_log_div_le_zero hq0 hr0 hqr hq1 hr1
  linarith

/-- **Strictly positive reference law.**  A special case of `klDiv_nonneg` in which
the support hypothesis is automatic: if `q` is nonnegative, `r` is pointwise
positive, and both sum to `1`, then `0 ≤ klDiv q r`. -/
theorem klDiv_nonneg_of_pos {α : Type*} [Fintype α] {q r : α → ℝ}
    (hq0 : ∀ x, 0 ≤ q x) (hr : ∀ x, 0 < r x)
    (hq1 : ∑ x, q x = 1) (hr1 : ∑ x, r x = 1) :
    0 ≤ klDiv q r :=
  klDiv_nonneg hq0 (fun x => le_of_lt (hr x)) (fun _ _ => hr _) hq1 hr1

/-! ### 3. The support hypothesis is necessary for this convention -/

/-- **The four-hypothesis statement is false.**  There are nonnegative laws `q`, `r` on
`Bool`, both summing to `1`, with `klDiv q r < 0`: take `q` uniform and `r`
concentrated on `true`.  The term at `false` is `q false * log (q false / 0) = 0` by
Mathlib's `Real.log 0 = 0`, while the term at `true` is `q true * log (q true / 1) < 0`.

This is why `klDiv_nonneg` carries the support hypothesis
`∀ x, q x ≠ 0 → 0 < r x`: without it the statement would not merely be hard, it
would be false. -/
theorem klDiv_nonneg_four_hyps_false :
    ∃ (q r : Bool → ℝ), (∀ x, 0 ≤ q x) ∧ (∀ x, 0 ≤ r x) ∧
      (∑ x, q x = 1) ∧ (∑ x, r x = 1) ∧ klDiv q r < 0 := by
  refine ⟨fun _ => 1 / 2, fun x => if x then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    norm_num
  · intro x
    cases x <;> norm_num
  · rw [Fintype.univ_bool]
    norm_num
  · rw [Fintype.univ_bool]
    norm_num
  · unfold klDiv
    rw [Fintype.univ_bool]
    norm_num
    have h : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith

end

end QuantumComplexityTheory.Shallow2DBoundary
