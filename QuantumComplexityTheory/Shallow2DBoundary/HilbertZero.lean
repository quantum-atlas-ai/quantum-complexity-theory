import QuantumComplexityTheory.Shallow2DBoundary.HilbertMetric

set_option autoImplicit false

/-!

# The zero set of the Hilbert projective distance

`HilbertMetric.lean` defines, for a finite nonempty index type and positive
vectors `u v : ι → ℝ`,

```
maxRatio u v = max_i (u_i / v_i),
minRatio u v = min_i (u_i / v_i),
hilbertDist u v = log (maxRatio u v) - log (minRatio u v),
```

and proves nonnegativity, the diagonal, symmetry and the pointwise ratio bound.
`HilbertTriangle.lean` adds the triangle inequality.  This module supplies the
remaining **separation** statement for the projective distance: it vanishes
exactly on pairs of proportional positive vectors,

```
hilbertDist u v = 0 ↔ ∃ c : ℝ, 0 < c ∧ u = fun i => c * v i.
```

The proof has two halves.

* **Vanishing forces equal extrema.**  `hilbertDist u v` is the difference of
  the two logarithms, and `Real.exp` is injective, so `hilbertDist u v = 0`
  gives `maxRatio u v = minRatio u v` (`maxRatio` and `minRatio` are positive
  by `maxRatio_pos` / `minRatio_pos`).
* **Equal extrema force a constant ratio.**  Every coordinate ratio
  `u_i / v_i` lies between `minRatio u v` and `maxRatio u v`; if the two
  extrema coincide, each ratio equals that common value `c`, which is positive
  and satisfies `u_i = c * v_i` pointwise.

Conversely a constant rescaling `u = c • v` with `c > 0` makes every ratio
equal to `c`, so both extrema are `c` and the difference of the logarithms is
`0`.

Scope: this module only characterises the zero set of `hilbertDist` on strictly
positive vectors.  It does **not** package the distance as a `PseudoMetricSpace`
/ `MetricSpace`, does not develop any Birkhoff contraction estimate, and says
nothing about the shallow-2d simulation problem.  See `HilbertZero.README.md`
for the precise statement of what is and is not covered.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ## 1. Vanishing of the distance is equality of the two extrema -/

/-- **A vanishing Hilbert distance means equal extrema.**  Since
`hilbertDist u v = log (maxRatio u v) - log (minRatio u v)` and both extrema
are positive, the difference of the logarithms is zero exactly when the two
logarithms agree, and `Real.exp` is injective. -/
theorem hilbertDist_eq_zero_iff_maxRatio_eq_minRatio {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    hilbertDist u v = 0 ↔ maxRatio u v = minRatio u v := by
  constructor
  · intro h
    have hmax := maxRatio_pos (u := u) (v := v) hu hv
    have hmin := minRatio_pos (u := u) (v := v) hu hv
    have hlog : Real.log (maxRatio u v) = Real.log (minRatio u v) := by
      unfold hilbertDist at h
      linarith
    have hexp : Real.exp (Real.log (maxRatio u v)) = Real.exp (Real.log (minRatio u v)) := by
      rw [hlog]
    rwa [Real.exp_log hmax, Real.exp_log hmin] at hexp
  · intro h
    unfold hilbertDist
    rw [h, sub_self]

/-- The forward half of `hilbertDist_eq_zero_iff_maxRatio_eq_minRatio`. -/
theorem maxRatio_eq_minRatio_of_hilbertDist_eq_zero {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (h : hilbertDist u v = 0) :
    maxRatio u v = minRatio u v :=
  (hilbertDist_eq_zero_iff_maxRatio_eq_minRatio hu hv).1 h

/-- The backward half of `hilbertDist_eq_zero_iff_maxRatio_eq_minRatio`.  No
positivity assumption is needed: equal extrema make the two logarithms
literally equal. -/
theorem hilbertDist_eq_zero_of_maxRatio_eq_minRatio {u v : ι → ℝ}
    (h : maxRatio u v = minRatio u v) : hilbertDist u v = 0 := by
  unfold hilbertDist
  rw [h, sub_self]

/-! ## 2. Equal extrema force a constant ratio -/

/-- **Equal extrema make all ratios equal.**  If `maxRatio u v = minRatio u v`
then every coordinate ratio `u i / v i` is squeezed between the two extrema and
hence equals their common value `maxRatio u v`, which is positive.  This yields
the proportionality `u = c • v` with `c = maxRatio u v`. -/
theorem exists_pos_mul_of_maxRatio_eq_minRatio {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (h : maxRatio u v = minRatio u v) :
    ∃ c : ℝ, 0 < c ∧ u = fun i => c * v i := by
  refine ⟨maxRatio u v, maxRatio_pos (u := u) (v := v) hu hv, ?_⟩
  funext i
  have hle : u i / v i ≤ maxRatio u v :=
    Finset.le_sup' (s := Finset.univ) (f := fun i => u i / v i) (Finset.mem_univ i)
  have hge : maxRatio u v ≤ u i / v i := by
    have hinf : minRatio u v ≤ u i / v i :=
      Finset.inf'_le (s := Finset.univ) (f := fun i => u i / v i) (Finset.mem_univ i)
    rwa [← h] at hinf
  exact (div_eq_iff (ne_of_gt (hv i))).1 (le_antisymm hle hge)

/-! ## 3. A constant rescaling has zero distance -/

/-- **`maxRatio` of a constant rescaling.**  If `u i = c * v i` for every `i`
then every ratio `u i / v i` equals `c`, so the maximum ratio is `c`. -/
theorem maxRatio_smul {v : ι → ℝ} (hv : ∀ i, 0 < v i) (c : ℝ) :
    maxRatio (fun i => c * v i) v = c := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le Finset.univ_nonempty _ (fun i _ => by
      rw [mul_div_cancel_right₀ c (ne_of_gt (hv i))])
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have h := Finset.le_sup' (s := Finset.univ)
      (f := fun i => c * v i / v i) (Finset.mem_univ i)
    rwa [mul_div_cancel_right₀ c (ne_of_gt (hv i))] at h

/-- **`minRatio` of a constant rescaling.**  If `u i = c * v i` for every `i`
then every ratio `u i / v i` equals `c`, so the minimum ratio is `c`. -/
theorem minRatio_smul {v : ι → ℝ} (hv : ∀ i, 0 < v i) (c : ℝ) :
    minRatio (fun i => c * v i) v = c := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have h := Finset.inf'_le (s := Finset.univ)
      (f := fun i => c * v i / v i) (Finset.mem_univ i)
    rwa [mul_div_cancel_right₀ c (ne_of_gt (hv i))] at h
  · exact Finset.le_inf' Finset.univ_nonempty _ (fun i _ => by
      rw [mul_div_cancel_right₀ c (ne_of_gt (hv i))])

/-- **A positive constant rescaling has zero Hilbert distance.**  If
`u i = c * v i` with `c > 0`, both extrema of the ratios equal `c`, so the log
difference vanishes. -/
theorem hilbertDist_eq_zero_of_mul {u v : ι → ℝ} (hv : ∀ i, 0 < v i) {c : ℝ}
    (h : u = fun i => c * v i) : hilbertDist u v = 0 := by
  subst h
  rw [hilbertDist, maxRatio_smul hv c, minRatio_smul hv c, sub_self]

/-! ## 4. The characterisation of the zero set -/

/-- **Vanishing of the Hilbert distance characterises proportional vectors.**
For strictly positive `u v : ι → ℝ` on a finite nonempty index type,

`hilbertDist u v = 0 ↔ ∃ c : ℝ, 0 < c ∧ u = fun i => c * v i`.

This is the separation statement for the projective distance: it vanishes
exactly when the two positive vectors lie on the same ray. -/
theorem hilbertDist_eq_zero_iff {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    hilbertDist u v = 0 ↔ ∃ c : ℝ, 0 < c ∧ u = fun i => c * v i := by
  constructor
  · intro h
    exact exists_pos_mul_of_maxRatio_eq_minRatio hu hv
      (maxRatio_eq_minRatio_of_hilbertDist_eq_zero hu hv h)
  · rintro ⟨c, _hc, rfl⟩
    exact hilbertDist_eq_zero_of_mul hv rfl

/-- **The scaling constant is unique.**  For positive vectors the constant `c`
in `u = c • v` is determined by any single coordinate. -/
theorem existsUnique_pos_mul_of_hilbertDist_eq_zero {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (h : hilbertDist u v = 0) :
    ∃! c : ℝ, 0 < c ∧ u = fun i => c * v i := by
  obtain ⟨c, hc, hu_eq⟩ := (hilbertDist_eq_zero_iff hu hv).1 h
  refine ⟨c, ⟨hc, hu_eq⟩, ?_⟩
  rintro c' ⟨-, hc'⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h1 : u i = c * v i := by rw [hu_eq]
  have h2 : u i = c' * v i := by rw [hc']
  exact mul_right_cancel₀ (ne_of_gt (hv i)) (by rw [← h1, h2])

end

end QuantumComplexityTheory.Shallow2DBoundary
