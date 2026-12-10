import QuantumComplexityTheory.Shallow2DBoundary.HilbertMetric

set_option autoImplicit false

/-!

# Projective invariance of the Hilbert distance under positive rescaling

`HilbertMetric.lean` defines, for a finite nonempty index type and positive
vectors `u v : ι → ℝ`,

```
maxRatio u v = max_i (u_i / v_i),
minRatio u v = min_i (u_i / v_i),
hilbertDist u v = log (maxRatio u v) - log (minRatio u v),
```

and proves nonnegativity, the diagonal, symmetry and the pointwise ratio bound.
`HilbertZero.lean`, `HilbertTriangle.lean` and `HilbertPseudoMetric.lean` add the
zero set, the triangle inequality and a `PseudoMetricSpace` packaging.

The Hilbert distance is the distance of **rays**, so it should be unchanged when
either argument is multiplied coordinatewise by a positive constant.  This
module proves exactly that:

```
hilbertDist (fun i => c * u i) (fun i => d * v i) = hilbertDist u v
```

for strictly positive `u v` and strictly positive `c d`.

The proof is a two-step computation.  Rescaling multiplies every coordinate
ratio by `c / d`, hence multiplies both extrema by `c / d`
(`maxRatio_smul_smul`, `minRatio_smul_smul`).  Taking logarithms then splits the
common factor `log (c / d)` off both terms, and it cancels.

Scope: this module only proves the invariance of the *defined* quantity under
positive rescaling.  It does **not** quotient the positive cone by scaling,
build a `MetricSpace` on rays, prove any Birkhoff contraction estimate, or say
anything about the shallow-2d simulation problem.  See `HilbertSmul.README.md`
for the precise statement of what is and is not covered.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

variable {ι : Type*}

/-! ## 1. Extrema of a positively rescaled ratio family -/

/-- **A positive constant factors out of a finite supremum.**  For a nonempty
finite index set, `sup'_i (k * f_i) = k * sup'_i f_i` when `k > 0`.  The
positivity of `k` is what makes multiplication an order isomorphism here. -/
theorem sup'_mul_pos (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) {k : ℝ} (hk : 0 < k) :
    s.sup' hs (fun i => k * f i) = k * s.sup' hs f := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le hs (f := fun i => k * f i) (a := k * s.sup' hs f) (fun i hi =>
      mul_le_mul_of_nonneg_left (Finset.le_sup' (f := f) hi) (le_of_lt hk))
  · have h : s.sup' hs f ≤ s.sup' hs (fun i => k * f i) / k :=
      Finset.sup'_le hs (f := f) (a := s.sup' hs (fun i => k * f i) / k) (fun i hi => by
        rw [le_div_iff₀ hk, mul_comm]
        exact Finset.le_sup' (f := fun i => k * f i) hi)
    calc k * s.sup' hs f ≤ k * (s.sup' hs (fun i => k * f i) / k) :=
          mul_le_mul_of_nonneg_left h (le_of_lt hk)
      _ = s.sup' hs (fun i => k * f i) := by field_simp

/-- **A positive constant factors out of a finite infimum.**  For a nonempty
finite index set, `inf'_i (k * f_i) = k * inf'_i f_i` when `k > 0`. -/
theorem inf'_mul_pos (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) {k : ℝ} (hk : 0 < k) :
    s.inf' hs (fun i => k * f i) = k * s.inf' hs f := by
  refine le_antisymm ?_ ?_
  · have hdiv : s.inf' hs (fun i => k * f i) / k ≤ s.inf' hs f :=
      Finset.le_inf' hs (f := f) (a := s.inf' hs (fun i => k * f i) / k) (fun i hi => by
        rw [div_le_iff₀ hk, mul_comm]
        exact Finset.inf'_le (f := fun i => k * f i) hi)
    calc s.inf' hs (fun i => k * f i) = k * (s.inf' hs (fun i => k * f i) / k) := by
          field_simp
      _ ≤ k * s.inf' hs f := mul_le_mul_of_nonneg_left hdiv (le_of_lt hk)
  · exact Finset.le_inf' hs (f := fun i => k * f i) (a := k * s.inf' hs f) (fun i hi =>
      mul_le_mul_of_nonneg_left (Finset.inf'_le (f := f) hi) (le_of_lt hk))

variable [Fintype ι] [Nonempty ι]

/-! ## 2. The extrema of a doubly rescaled pair -/

/-- **`maxRatio` under a positive rescaling of both arguments.**  Multiplying
the coordinates of `u` by `c > 0` and those of `v` by `d > 0` multiplies every
ratio `u_i / v_i` by `c / d`, so the maximum ratio is multiplied by `c / d`. -/
theorem maxRatio_smul_smul {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    maxRatio (fun i => c * u i) (fun i => d * v i) = (c / d) * maxRatio u v := by
  have hk : 0 < c / d := div_pos hc hd
  have hpoint : (fun i => (c * u i) / (d * v i)) = fun i => (c / d) * (u i / v i) := by
    funext i
    field_simp [ne_of_gt (hu i), ne_of_gt (hv i)]
  rw [maxRatio, hpoint, sup'_mul_pos _ _ _ hk, maxRatio]

/-- **`minRatio` under a positive rescaling of both arguments.**  Multiplying
the coordinates of `u` by `c > 0` and those of `v` by `d > 0` multiplies every
ratio `u_i / v_i` by `c / d`, so the minimum ratio is multiplied by `c / d`. -/
theorem minRatio_smul_smul {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    minRatio (fun i => c * u i) (fun i => d * v i) = (c / d) * minRatio u v := by
  have hk : 0 < c / d := div_pos hc hd
  have hpoint : (fun i => (c * u i) / (d * v i)) = fun i => (c / d) * (u i / v i) := by
    funext i
    field_simp [ne_of_gt (hu i), ne_of_gt (hv i)]
  rw [minRatio, hpoint, inf'_mul_pos _ _ _ hk, minRatio]

/-! ## 3. Projective invariance -/

/-- **Projective invariance of the Hilbert distance.**  Multiplying `u` and `v`
coordinatewise by positive constants `c` and `d` leaves the Hilbert projective
distance unchanged.  Both extrema of the ratio family are multiplied by the
common positive factor `c / d`, and its logarithm cancels between the two
terms of `hilbertDist`. -/
theorem hilbertDist_smul_smul {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    hilbertDist (fun i => c * u i) (fun i => d * v i) = hilbertDist u v := by
  have hk : 0 < c / d := div_pos hc hd
  have hM := maxRatio_pos (u := u) (v := v) hu hv
  have hm := minRatio_pos (u := u) (v := v) hu hv
  unfold hilbertDist
  rw [maxRatio_smul_smul hu hv hc hd, minRatio_smul_smul hu hv hc hd,
    Real.log_mul (ne_of_gt hk) (ne_of_gt hM),
    Real.log_mul (ne_of_gt hk) (ne_of_gt hm)]
  ring

/-- **Invariance under rescaling the first argument only.**  This is the
`d = 1` instance of `hilbertDist_smul_smul`. -/
theorem hilbertDist_smul_left {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    {c : ℝ} (hc : 0 < c) :
    hilbertDist (fun i => c * u i) v = hilbertDist u v := by
  have h := hilbertDist_smul_smul hu hv hc one_pos
  simpa using h

/-- **Invariance under rescaling the second argument only.**  This is the
`c = 1` instance of `hilbertDist_smul_smul`. -/
theorem hilbertDist_smul_right {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    {d : ℝ} (hd : 0 < d) :
    hilbertDist u (fun i => d * v i) = hilbertDist u v := by
  have h := hilbertDist_smul_smul hu hv one_pos hd
  simpa using h

end

end QuantumComplexityTheory.Shallow2DBoundary
