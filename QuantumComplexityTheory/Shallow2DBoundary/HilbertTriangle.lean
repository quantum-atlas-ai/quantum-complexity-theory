import QuantumComplexityTheory.Shallow2DBoundary.HilbertMetric

set_option autoImplicit false

/-!

# The triangle inequality for the Hilbert projective distance

`HilbertMetric.lean` defines, for a finite nonempty index type and positive
vectors `u v : ι → ℝ`,

```
maxRatio u v = max_i (u_i / v_i),
minRatio u v = min_i (u_i / v_i),
hilbertDist u v = log (maxRatio u v) - log (minRatio u v),
```

and proves nonnegativity, symmetry and the pointwise ratio bound.  This module
adds the remaining order-theoretic input for the metric axioms: the **triangle
inequality**

```
hilbertDist u w ≤ hilbertDist u v + hilbertDist v w.
```

The proof splits into the two multiplicative statements that make the extrema
behave well under composition:

* `maxRatio_comp_le` (**submultiplicativity**):
  `maxRatio u w ≤ maxRatio u v * maxRatio v w`;
* `minRatio_mul_le_comp` (**supermultiplicativity**):
  `minRatio u v * minRatio v w ≤ minRatio u w`.

Both follow pointwise from `u_i / w_i = (u_i / v_i) * (v_i / w_i)` together with
`Finset.sup'_le` / `Finset.le_inf'`.  Taking logarithms and using
`Real.log_le_log` and `Real.log_mul` (all ratios are positive) turns them into
the two additive inequalities whose difference is the triangle inequality.

Scope: this module only proves the triangle inequality for `hilbertDist` on
strictly positive vectors.  It does **not** package the distance as a
`PseudoMetricSpace` / `MetricSpace`, does not prove any Birkhoff contraction
estimate, and makes no claim about the shallow-2d simulation problem.  See
`HilbertTriangle.README.md` for the precise statement of what is covered.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ## 1. Multiplicativity of the ratio extrema along a chain `u → v → w` -/

/-- **Submultiplicativity of `maxRatio`.**  Every ratio `u i / w i` factors as
`(u i / v i) * (v i / w i)` and each factor is bounded by the corresponding
maximum, so the maximum over `i` is bounded by the product of the maxima. -/
theorem maxRatio_comp_le {u v w : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) :
    maxRatio u w ≤ maxRatio u v * maxRatio v w := by
  refine Finset.sup'_le Finset.univ_nonempty (fun i => u i / w i) (fun i _ => ?_)
  have h1 : u i / v i ≤ maxRatio u v :=
    Finset.le_sup' (s := Finset.univ) (f := fun i => u i / v i) (Finset.mem_univ i)
  have h2 : v i / w i ≤ maxRatio v w :=
    Finset.le_sup' (s := Finset.univ) (f := fun i => v i / w i) (Finset.mem_univ i)
  calc u i / w i = (u i / v i) * (v i / w i) := by
        field_simp [ne_of_gt (hv i), ne_of_gt (hw i)]
    _ ≤ maxRatio u v * maxRatio v w :=
        mul_le_mul h1 h2 (le_of_lt (div_pos (hv i) (hw i)))
          (le_of_lt (maxRatio_pos hu hv))

/-- **Supermultiplicativity of `minRatio`.**  Every ratio `u i / w i` is at least
the product of the two minima, so the minimum over `i` is at least that
product. -/
theorem minRatio_mul_le_comp {u v w : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) :
    minRatio u v * minRatio v w ≤ minRatio u w := by
  refine Finset.le_inf' Finset.univ_nonempty (fun i => u i / w i) (fun i _ => ?_)
  have h1 : minRatio u v ≤ u i / v i :=
    Finset.inf'_le (s := Finset.univ) (f := fun i => u i / v i) (Finset.mem_univ i)
  have h2 : minRatio v w ≤ v i / w i :=
    Finset.inf'_le (s := Finset.univ) (f := fun i => v i / w i) (Finset.mem_univ i)
  calc minRatio u v * minRatio v w ≤ (u i / v i) * (v i / w i) :=
        mul_le_mul h1 h2 (le_of_lt (minRatio_pos hv hw)) (le_of_lt (div_pos (hu i) (hv i)))
    _ = u i / w i := by
        field_simp [ne_of_gt (hv i), ne_of_gt (hw i)]

/-! ## 2. The triangle inequality -/

/-- **Triangle inequality for the Hilbert projective distance.**  For strictly
positive vectors `u`, `v`, `w` on a finite nonempty index type,

`hilbertDist u w ≤ hilbertDist u v + hilbertDist v w`.

The proof takes logarithms of the two multiplicative bounds and cancels the
minimum-ratio logarithms. -/
theorem hilbertDist_triangle {u v w : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) :
    hilbertDist u w ≤ hilbertDist u v + hilbertDist v w := by
  have hmaxUV := maxRatio_pos (u := u) (v := v) hu hv
  have hmaxVW := maxRatio_pos (u := v) (v := w) hv hw
  have hminUV := minRatio_pos (u := u) (v := v) hu hv
  have hminVW := minRatio_pos (u := v) (v := w) hv hw
  have hmaxUW := maxRatio_pos (u := u) (v := w) hu hw
  have hlogmax : Real.log (maxRatio u w)
      ≤ Real.log (maxRatio u v) + Real.log (maxRatio v w) := by
    calc Real.log (maxRatio u w)
        ≤ Real.log (maxRatio u v * maxRatio v w) :=
          Real.log_le_log hmaxUW (maxRatio_comp_le hu hv hw)
      _ = Real.log (maxRatio u v) + Real.log (maxRatio v w) :=
          Real.log_mul (ne_of_gt hmaxUV) (ne_of_gt hmaxVW)
  have hlogmin : Real.log (minRatio u v) + Real.log (minRatio v w)
      ≤ Real.log (minRatio u w) := by
    have h := Real.log_le_log (mul_pos hminUV hminVW) (minRatio_mul_le_comp hu hv hw)
    rwa [Real.log_mul (ne_of_gt hminUV) (ne_of_gt hminVW)] at h
  unfold hilbertDist
  linarith

end

end QuantumComplexityTheory.Shallow2DBoundary
