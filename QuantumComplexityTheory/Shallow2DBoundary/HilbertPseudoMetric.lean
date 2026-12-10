import QuantumComplexityTheory.Shallow2DBoundary.HilbertMetric
import QuantumComplexityTheory.Shallow2DBoundary.HilbertTriangle
import QuantumComplexityTheory.Shallow2DBoundary.HilbertZero

set_option autoImplicit false

/-!

# Packaging the Hilbert projective distance as a `PseudoMetricSpace`

`HilbertMetric.lean` defines the Hilbert projective distance

```
hilbertDist u v = log (maxRatio u v) - log (minRatio u v)
```

on positive vectors `u v : ι → ℝ` and proves nonnegativity, the diagonal and
symmetry; `HilbertTriangle.lean` proves the triangle inequality
`hilbertDist u w ≤ hilbertDist u v + hilbertDist v w`; and `HilbertZero.lean`
characterises its zero set as the pairs of proportional vectors.

This module only **packages** those existing results.  It introduces the
subtype of strictly positive vectors

```
PosVec ι = {u : ι → ℝ // ∀ i, 0 < u i}
```

and registers a `PseudoMetricSpace (PosVec ι)` instance whose distance is
`hilbertDist` on the underlying vectors.  Nothing new is proved about the
distance itself: `dist_self`, `dist_comm` and `dist_triangle` are the
transcriptions of `hilbertDist_self`, `hilbertDist_comm` and
`hilbertDist_triangle`, using the positivity proof carried by the subtype.

Because the instance forgets the positive scaling, the result is only a
*pseudo*metric space: distinct points (rays) can be at distance zero.  The
separation statement is exposed separately as
`posVec_dist_eq_zero_iff`.

Scope: this module adds no mathematics beyond a type-class wrapper.  It does
**not** quotient by scaling (so it does not construct a genuine `MetricSpace`
on rays), does **not** prove any Birkhoff contraction estimate
(`d_H(Tu, Tv) ≤ tanh(Δ/4) d_H(u, v)` or otherwise), and makes no claim about
the shallow-2d simulation problem.  See `HilbertPseudoMetric.README.md` for the
precise statement of what is and is not covered.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ## 1. The subtype of strictly positive vectors -/

/-- **Strictly positive real vectors.**  A vector `ι → ℝ` together with a proof
that every coordinate is strictly positive.  This is the domain on which
`hilbertDist` satisfies the pseudo-metric axioms. -/
def PosVec (ι : Type*) [Fintype ι] [Nonempty ι] : Type _ :=
  {u : ι → ℝ // ∀ i, 0 < u i}

/-- **The packaged distance.**  `dist` on `PosVec ι` is the Hilbert projective
distance of the underlying vectors. -/
noncomputable instance posVecPseudoMetricSpace : PseudoMetricSpace (PosVec ι) where
  dist u v := hilbertDist u.1 v.1
  dist_self u := hilbertDist_self u.2
  dist_comm u v := hilbertDist_comm u.2 v.2
  dist_triangle u v w := hilbertDist_triangle u.2 v.2 w.2

/-! ## 2. Bridges between `dist` and `hilbertDist` -/

/-- **The instance computes `hilbertDist`.**  By definition, the distance of two
points of `PosVec ι` is the Hilbert distance of their underlying vectors. -/
theorem posVec_dist_eq (u v : PosVec ι) : dist u v = hilbertDist u.1 v.1 := rfl

/-- **The zero set of the packaged distance.**  Two points of `PosVec ι` are at
distance zero exactly when their underlying vectors are positive rescalings of
one another.  This is `hilbertDist_eq_zero_iff` transported along
`posVec_dist_eq`. -/
theorem posVec_dist_eq_zero_iff (u v : PosVec ι) :
    dist u v = 0 ↔ ∃ c : ℝ, 0 < c ∧ u.1 = fun i => c * v.1 i := by
  rw [posVec_dist_eq]
  exact hilbertDist_eq_zero_iff u.2 v.2

end

end QuantumComplexityTheory.Shallow2DBoundary
