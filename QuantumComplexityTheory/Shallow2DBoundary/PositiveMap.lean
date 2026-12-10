import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.HilbertMetric

set_option autoImplicit false

/-!

# Positive matrices do not increase the Hilbert projective distance

`HilbertMetric.lean` defines, for a finite nonempty index type and positive
vectors `u v : ι → ℝ`, the ratio extrema `maxRatio u v`, `minRatio u v` and the
Hilbert projective distance

```
hilbertDist u v = log (maxRatio u v) - log (minRatio u v).
```

This module applies such a positive matrix to the two vectors and shows that the
Hilbert distance cannot increase.  For a strictly positive matrix
`A : Matrix (Fin n) (Fin n) ℝ` (`∀ i j, 0 < A i j`) and positive vectors
`u v : Fin n → ℝ`, matrix–vector multiplication

```
mulVec A u = fun i => ∑ j, A i j * u j
```

again produces positive vectors (`mulVec_pos`), and the coordinatewise ratios of
the images are squeezed between the original ratio extrema:

* `mulVec_ratio_ge_minRatio` — `minRatio u v ≤ mulVec A u i / mulVec A v i`;
* `mulVec_ratio_le_maxRatio` — `mulVec A u i / mulVec A v i ≤ maxRatio u v`.

The two bounds follow from the pointwise inequalities
`minRatio u v * v j ≤ u j` and `u j ≤ maxRatio u v * v j` by multiplying each
term `u j` by the positive entry `A i j`, summing over `j`, and pulling the
constant `minRatio u v` / `maxRatio u v` out of the sum
(`Finset.mul_sum`, `Finset.sum_le_sum`).  Taking logarithms of the resulting
extrema bounds gives the **non-expansiveness** statement

```
hilbertDist_mulVec_le : hilbertDist (mulVec A u) (mulVec A v) ≤ hilbertDist u v.
```

Scope: this module only proves positivity of the image vectors, the ratio
bounds and the non-expansiveness of `hilbertDist` under a positive matrix.  It
does **not** prove any strict Birkhoff contraction
(`d_H (A u, A v) ≤ tanh (Δ / 4) d_H (u, v)`), any bound on the projective
diameter `Δ`, or anything about stochastic maps, transfer matrices, MPD tensors
or the shallow-2d simulation problem.  See `PositiveMap.README.md` for the
precise statement of what is and is not covered.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

variable {n : ℕ}

/-! ## 1. Matrix–vector multiplication -/

/-- **Positive matrix–vector multiplication.**  The vector whose `i`-th
coordinate is `∑ j, A i j * u j`. -/
def mulVec (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, A i j * u j

/-! ## 2. Positivity of the image -/

/-- **Positivity of the image vector.**  A positive matrix sends a positive
vector to a positive vector: every summand `A i j * u j` is positive and the
finite sum is nonempty. -/
theorem mulVec_pos {A : Matrix (Fin n) (Fin n) ℝ} {u : Fin n → ℝ}
    (hA : ∀ i j, 0 < A i j) (hu : ∀ j, 0 < u j) (i : Fin n) :
    0 < mulVec A u i := by
  unfold mulVec
  exact Finset.sum_pos (fun j _ => mul_pos (hA i j) (hu j)) ⟨i, Finset.mem_univ i⟩

/-! ## 3. The ratio bounds -/

section Ratio

variable [Nonempty (Fin n)]

/-- **Lower ratio bound.**  The ratio of the images of `u` and `v` at any
coordinate is at least `minRatio u v`.  Indeed `minRatio u v * v j ≤ u j` for
every `j`; multiplying by the positive entry `A i j` and summing gives
`minRatio u v * mulVec A v i ≤ mulVec A u i`, which is the claim after dividing
by the positive number `mulVec A v i`. -/
theorem mulVec_ratio_ge_minRatio {A : Matrix (Fin n) (Fin n) ℝ} {u v : Fin n → ℝ}
    (hA : ∀ i j, 0 < A i j) (_hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) (i : Fin n) :
    minRatio u v ≤ mulVec A u i / mulVec A v i := by
  have hmin : ∀ j, minRatio u v * v j ≤ u j := fun j =>
    (le_div_iff₀ (hv j)).1
      (Finset.inf'_le (s := Finset.univ) (f := fun k => u k / v k) (Finset.mem_univ j))
  have hsum : minRatio u v * mulVec A v i ≤ mulVec A u i := by
    unfold mulVec
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    calc minRatio u v * (A i j * v j) = A i j * (minRatio u v * v j) := by ring
      _ ≤ A i j * u j := mul_le_mul_of_nonneg_left (hmin j) (le_of_lt (hA i j))
  have hpos : 0 < mulVec A v i := mulVec_pos hA hv i
  exact (le_div_iff₀ hpos).2 hsum

/-- **Upper ratio bound.**  The ratio of the images of `u` and `v` at any
coordinate is at most `maxRatio u v`.  Indeed `u j ≤ maxRatio u v * v j` for
every `j`; multiplying by the positive entry `A i j` and summing gives
`mulVec A u i ≤ maxRatio u v * mulVec A v i`, which is the claim after dividing
by the positive number `mulVec A v i`. -/
theorem mulVec_ratio_le_maxRatio {A : Matrix (Fin n) (Fin n) ℝ} {u v : Fin n → ℝ}
    (hA : ∀ i j, 0 < A i j) (_hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) (i : Fin n) :
    mulVec A u i / mulVec A v i ≤ maxRatio u v := by
  have hmax : ∀ j, u j ≤ maxRatio u v * v j := fun j =>
    (div_le_iff₀ (hv j)).1
      (Finset.le_sup' (s := Finset.univ) (f := fun k => u k / v k) (Finset.mem_univ j))
  have hsum : mulVec A u i ≤ maxRatio u v * mulVec A v i := by
    unfold mulVec
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    calc A i j * u j ≤ A i j * (maxRatio u v * v j) :=
          mul_le_mul_of_nonneg_left (hmax j) (le_of_lt (hA i j))
      _ = maxRatio u v * (A i j * v j) := by ring
  have hpos : 0 < mulVec A v i := mulVec_pos hA hv i
  exact (div_le_iff₀ hpos).2 hsum

/-! ## 4. Non-expansiveness of the Hilbert distance -/

/-- **Positive matrices do not increase the Hilbert distance.**  Since every
ratio of the images lies between `minRatio u v` and `maxRatio u v`, both extrema
of the image pair are bounded by the corresponding extrema of the original pair
(`hmax_le`, `hmin_le`).  Taking logarithms and subtracting yields the claim. -/
theorem hilbertDist_mulVec_le {A : Matrix (Fin n) (Fin n) ℝ} {u v : Fin n → ℝ}
    (hA : ∀ i j, 0 < A i j) (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) :
    hilbertDist (mulVec A u) (mulVec A v) ≤ hilbertDist u v := by
  have hu' : ∀ i, 0 < mulVec A u i := fun i => mulVec_pos hA hu i
  have hv' : ∀ i, 0 < mulVec A v i := fun i => mulVec_pos hA hv i
  have hmax_le : maxRatio (mulVec A u) (mulVec A v) ≤ maxRatio u v := by
    rw [maxRatio, maxRatio]
    exact Finset.sup'_le Finset.univ_nonempty _
      (fun i _ => mulVec_ratio_le_maxRatio hA hu hv i)
  have hmin_le : minRatio u v ≤ minRatio (mulVec A u) (mulVec A v) := by
    rw [minRatio, minRatio]
    exact Finset.le_inf' Finset.univ_nonempty _
      (fun i _ => mulVec_ratio_ge_minRatio hA hu hv i)
  have hlogmax : Real.log (maxRatio (mulVec A u) (mulVec A v))
      ≤ Real.log (maxRatio u v) :=
    Real.log_le_log (maxRatio_pos hu' hv') hmax_le
  have hlogmin : Real.log (minRatio u v)
      ≤ Real.log (minRatio (mulVec A u) (mulVec A v)) :=
    Real.log_le_log (minRatio_pos hu hv) hmin_le
  unfold hilbertDist
  linarith

end Ratio

end

end QuantumComplexityTheory.Shallow2DBoundary
