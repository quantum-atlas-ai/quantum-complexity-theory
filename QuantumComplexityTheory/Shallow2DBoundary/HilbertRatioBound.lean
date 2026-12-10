import QuantumComplexityTheory.Shallow2DBoundary.HilbertMetric

set_option autoImplicit false

/-!

# Ratio bounds from the Hilbert projective distance

`HilbertMetric.lean` defines, for a finite nonempty index type and positive
vectors `u v : ι → ℝ`,

```
maxRatio u v = max_i (u_i / v_i),
minRatio u v = min_i (u_i / v_i),
hilbertDist u v = log (maxRatio u v) - log (minRatio u v),
```

and proves the multiplicative bound

```
le_exp_hilbertDist_mul : u_i * v_j ≤ exp (hilbertDist u v) * (u_j * v_i).
```

This module rewrites that single multiplicative inequality in the two forms that
are actually quoted in the Birkhoff/Hilbert-metric literature and used in
`PAPER-STRUCTURED-v18.md` §9.26.4:

* `ratio_le_exp_hilbertDist` — the **upper** ratio bound
  `u_i / v_i ≤ exp d * (u_j / v_j)`;
* `exp_neg_hilbertDist_mul_ratio_le` — the **lower** ratio bound
  `exp (-d) * (u_j / v_j) ≤ u_i / v_i`, obtained by applying the multiplicative
  bound to the swapped pair `(v, u)` together with the symmetry
  `hilbertDist_comm`.

Both are pure division statements: dividing `u_i * v_j ≤ exp d * (u_j * v_i)`
by the positive product `v_i * v_j` gives the upper bound, and dividing the
swapped instance `v_j * u_i ≤ exp d * (v_i * u_j)` by the same product gives
`u_j / v_j ≤ exp d * (u_i / v_i)`, which after multiplying by `exp (-d)` and
using `exp (-d) * exp d = 1` is the lower bound.

The third statement, `abs_ratio_sub_one_le`, is the **distance-to-one** form
used when one vector is pinned at a coordinate: if `u j = v j`, then the ratio
at that coordinate is `1` and the ratio at any other coordinate satisfies

```
|u_i / v_i - 1| ≤ exp d - 1.
```

Its proof needs no extra hypothesis: `u j = v j` makes the upper and lower
ratio bounds read `u_i / v_i ≤ exp d` and `exp (-d) ≤ u_i / v_i`, and the two
cases `1 ≤ u_i / v_i` and `u_i / v_i ≤ 1` are closed with
`exp d + exp (-d) ≥ 2`.

Scope: this module only re-expresses the pointwise ratio information already
contained in `hilbertDist`.  It does **not** prove any Birkhoff contraction
estimate (`d_H (Tu, Tv) ≤ tanh (Δ/4) d_H (u, v)`), any bound on the projective
diameter, or anything about stochastic maps, transfer matrices, MPD tensors or
the shallow-2d simulation problem.  See `HilbertRatioBound.README.md` for the
precise statement of what is and is not covered.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ## 1. The two one-sided ratio bounds -/

/-- **Upper ratio bound.**  Dividing the pointwise multiplicative bound
`u i * v j ≤ exp (hilbertDist u v) * (u j * v i)` by the positive product
`v i * v j` gives `u i / v i ≤ exp (hilbertDist u v) * (u j / v j)`. -/
theorem ratio_le_exp_hilbertDist {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (i j : ι) :
    u i / v i ≤ Real.exp (hilbertDist u v) * (u j / v j) := by
  have h := le_exp_hilbertDist_mul hu hv i j
  have hc : 0 < v i * v j := mul_pos (hv i) (hv j)
  have h' : (u i * v j) * (v i * v j)⁻¹
      ≤ (Real.exp (hilbertDist u v) * (u j * v i)) * (v i * v j)⁻¹ :=
    mul_le_mul_of_nonneg_right h (inv_nonneg.2 (le_of_lt hc))
  have e1 : (u i * v j) * (v i * v j)⁻¹ = u i / v i := by
    field_simp [ne_of_gt (hv i), ne_of_gt (hv j)]
  have e2 : (Real.exp (hilbertDist u v) * (u j * v i)) * (v i * v j)⁻¹
      = Real.exp (hilbertDist u v) * (u j / v j) := by
    field_simp [ne_of_gt (hv i), ne_of_gt (hv j)]
  rwa [e1, e2] at h'

/-- **Lower ratio bound.**  Applying the multiplicative bound to the swapped
pair `(v, u)` and using `hilbertDist_comm` gives
`v i * u j ≤ exp (hilbertDist u v) * (v j * u i)`; dividing by the positive
product `u i * u j` gives `v i / u i ≤ exp d * (v j / u j)`, and taking
reciprocals (using `exp d * exp (-d) = 1`) yields
`exp (-d) * (u j / v j) ≤ u i / v i`. -/
theorem exp_neg_hilbertDist_mul_ratio_le {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (i j : ι) :
    Real.exp (-(hilbertDist u v)) * (u j / v j) ≤ u i / v i := by
  have h : v i * u j ≤ Real.exp (hilbertDist u v) * (v j * u i) := by
    have h0 := le_exp_hilbertDist_mul (u := v) (v := u) hv hu i j
    rwa [hilbertDist_comm (u := v) (v := u) hv hu] at h0
  -- divide both sides by the positive product `u i * u j`
  have hc : 0 < u i * u j := mul_pos (hu i) (hu j)
  have hdiv : v i / u i ≤ Real.exp (hilbertDist u v) * (v j / u j) := by
    have h' : (v i * u j) * (u i * u j)⁻¹
        ≤ (Real.exp (hilbertDist u v) * (v j * u i)) * (u i * u j)⁻¹ :=
      mul_le_mul_of_nonneg_right h (inv_nonneg.2 (le_of_lt hc))
    have e1 : (v i * u j) * (u i * u j)⁻¹ = v i / u i := by
      field_simp [ne_of_gt (hu i), ne_of_gt (hu j)]
    have e2 : (Real.exp (hilbertDist u v) * (v j * u i)) * (u i * u j)⁻¹
        = Real.exp (hilbertDist u v) * (v j / u j) := by
      field_simp [ne_of_gt (hu i), ne_of_gt (hu j)]
    rwa [e1, e2] at h'
  -- take reciprocals of the positive inequality
  have hleft : 0 < v i / u i := div_pos (hv i) (hu i)
  have hright : 0 < Real.exp (hilbertDist u v) * (v j / u j) :=
    mul_pos (Real.exp_pos _) (div_pos (hv j) (hu j))
  have hinv := (inv_le_inv₀ hright hleft).2 hdiv
  have e3 : (Real.exp (hilbertDist u v) * (v j / u j))⁻¹
      = Real.exp (-(hilbertDist u v)) * (u j / v j) := by
    rw [Real.exp_neg]
    field_simp
  have e4 : (v i / u i)⁻¹ = u i / v i := inv_div (v i) (u i)
  rwa [e3, e4] at hinv

/-! ## 2. The ratio at a pinned coordinate -/

/-- **Distance-to-one bound.**  If `u` and `v` agree at the coordinate `j`,
then the ratio there is `1` and every other ratio is within `exp d - 1` of
`1`, where `d = hilbertDist u v`.  This is the `[e^{-d}, e^{d}]` interval
around `1` that the Birkhoff condition quotes. -/
theorem abs_ratio_sub_one_le {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (i j : ι) (huj : u j = v j) :
    |u i / v i - 1| ≤ Real.exp (hilbertDist u v) - 1 := by
  have hrj : u j / v j = 1 := by rw [huj, div_self (ne_of_gt (hv j))]
  have hup : u i / v i ≤ Real.exp (hilbertDist u v) := by
    have h := ratio_le_exp_hilbertDist hu hv i j
    rwa [hrj, mul_one] at h
  have hlow : Real.exp (-(hilbertDist u v)) ≤ u i / v i := by
    have h := exp_neg_hilbertDist_mul_ratio_le hu hv i j
    rwa [hrj, mul_one] at h
  have hkey : 2 ≤ Real.exp (hilbertDist u v) + Real.exp (-(hilbertDist u v)) := by
    rw [Real.exp_neg]
    have hxpos : 0 < Real.exp (hilbertDist u v) := Real.exp_pos _
    have h2 : 2 * Real.exp (hilbertDist u v)
        ≤ (Real.exp (hilbertDist u v)) ^ 2 + 1 := by
      nlinarith [sq_nonneg (Real.exp (hilbertDist u v) - 1)]
    have h3 : 2 ≤ ((Real.exp (hilbertDist u v)) ^ 2 + 1) / Real.exp (hilbertDist u v) :=
      (le_div_iff₀ hxpos).2 h2
    have heq : ((Real.exp (hilbertDist u v)) ^ 2 + 1) / Real.exp (hilbertDist u v)
        = Real.exp (hilbertDist u v) + (Real.exp (hilbertDist u v))⁻¹ := by
      field_simp
    linarith
  rcases le_total 1 (u i / v i) with h1 | h1
  · rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonpos (by linarith)]
    linarith

end

end QuantumComplexityTheory.Shallow2DBoundary
