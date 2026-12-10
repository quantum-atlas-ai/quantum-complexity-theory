import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

set_option autoImplicit false

/-!

# The Hilbert projective distance on positive real vectors

`PAPER-STRUCTURED-v18.md` §9.26.4 (proposition P9.49, source document P20-2) records
the Birkhoff sufficient condition in terms of the **Hilbert projective distance** of
the belief vectors: for strictly positive real tensors the multiplicative comparison
constant is controlled by the projective diameter of the initial belief vector, and the
pointwise ratio relation `u_i / v_i ∈ [e^{-d_H}, e^{d_H}]` is the only analytic input
used there.  This module formalizes the first, purely definitional and elementary step
of that programme: the ratio extrema, the Hilbert distance built from them, and the
pointwise ratio bound.

For a finite index type `ι` and positive vectors `u v : ι → ℝ` we define

```
maxRatio u v = max_i (u_i / v_i),
minRatio u v = min_i (u_i / v_i),
hilbertDist u v = log (maxRatio u v) - log (minRatio u v),
```

and prove that the ratio extrema are positive, that the distance is a nonnegative
symmetric function that vanishes on the diagonal, and that it controls the pointwise
ratios: if `d = hilbertDist u v` then `u_i * v_j ≤ exp d * (u_j * v_i)` for all `i j`.

The symmetry rests on the order-reversing identity `minRatio u v = (maxRatio v u)⁻¹`
for positive vectors, proved here as `minRatio_eq_inv_maxRatio`.

Scope: this module only provides the `def`s and the elementary properties listed
above.  It does **not** prove the triangle inequality (the metric axioms beyond
nonnegativity, symmetry and the diagonal), any contraction or Birkhoff-type estimate
for stochastic maps, or the multiplicity / `(H3-unif)` statements of P9.49; in
particular it makes no claim about the shallow-2d simulation problem.  See
`HilbertMetric.README.md` for the precise statement of what is and is not covered.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

variable {ι : Type*}

/-! ## 1. Definitions -/

/-- **Maximum ratio.**  The largest coordinatewise ratio `u i / v i`, computed with
`Finset.sup'` over the (nonempty) finite index type. -/
def maxRatio [Fintype ι] [Nonempty ι] (u v : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => u i / v i)

/-- **Minimum ratio.**  The smallest coordinatewise ratio `u i / v i`, computed with
`Finset.inf'` over the (nonempty) finite index type. -/
def minRatio [Fintype ι] [Nonempty ι] (u v : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => u i / v i)

/-- **Hilbert projective distance.**  `log` of the maximum ratio minus `log` of the
minimum ratio; this is the logarithm of the multiplicative diameter of the
coordinatewise ratios `u i / v i`. -/
def hilbertDist [Fintype ι] [Nonempty ι] (u v : ι → ℝ) : ℝ :=
  Real.log (maxRatio u v) - Real.log (minRatio u v)

/-! ## 2. The order-reversing reciprocal identity for the extrema -/

/-- **Reciprocal identity for the extrema.**  For a nonempty finite set of positive
reals `g`, the inverse of the supremum is the infimum of the inverses:
`(sup'_i g_i)⁻¹ = inf'_i (g_i)⁻¹`.  This is the lattice anti-isomorphism
`x ↦ x⁻¹` on the positive reals; it is used below to relate `minRatio u v` and
`maxRatio v u`. -/
theorem inv_sup'_eq_inf'_inv (s : Finset ι) (H : s.Nonempty) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 < g i) :
    (s.sup' H g)⁻¹ = s.inf' H (fun i => (g i)⁻¹) := by
  have hsup_pos : 0 < s.sup' H g := by
    obtain ⟨i, hi⟩ := H
    exact lt_of_lt_of_le (hg i hi) (Finset.le_sup' (f := g) hi)
  have hinf_pos : 0 < s.inf' H (fun i => (g i)⁻¹) := by
    rw [Finset.lt_inf'_iff]
    exact fun i hi => inv_pos.2 (hg i hi)
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' H (fun i => (g i)⁻¹) (fun i hi => ?_)
    exact (inv_le_inv₀ hsup_pos (hg i hi)).2 (Finset.le_sup' (f := g) hi)
  · have hkey : s.sup' H g ≤ (s.inf' H (fun i => (g i)⁻¹))⁻¹ := by
      refine Finset.sup'_le H g (fun i hi => ?_)
      have hle : s.inf' H (fun i => (g i)⁻¹) ≤ (g i)⁻¹ :=
        Finset.inf'_le (f := fun i => (g i)⁻¹) hi
      have hbound : g i * s.inf' H (fun i => (g i)⁻¹) ≤ 1 := by
        calc g i * s.inf' H (fun i => (g i)⁻¹)
            ≤ g i * (g i)⁻¹ := mul_le_mul_of_nonneg_left hle (le_of_lt (hg i hi))
          _ = 1 := mul_inv_cancel₀ (ne_of_gt (hg i hi))
      rw [← one_div]
      exact (le_div_iff₀ hinf_pos).2 hbound
    rw [← inv_inv (s.inf' H (fun i => (g i)⁻¹))]
    exact (inv_le_inv₀ (inv_pos.2 hinf_pos) hsup_pos).2 hkey

/-! ## 3. Positivity of the ratio extrema and basic properties -/

section Ratio

variable [Fintype ι] [Nonempty ι] {u v : ι → ℝ}

/-- For positive `u` and `v` the maximum ratio `max_i (u_i / v_i)` is positive. -/
theorem maxRatio_pos (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    0 < maxRatio u v := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact lt_of_lt_of_le (div_pos (hu i) (hv i))
    (Finset.le_sup' (s := Finset.univ) (f := fun i => u i / v i) (Finset.mem_univ i))

/-- For positive `u` and `v` the minimum ratio `min_i (u_i / v_i)` is positive. -/
theorem minRatio_pos (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    0 < minRatio u v := by
  rw [minRatio]
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).2
    (fun i _ => div_pos (hu i) (hv i))

/-- The minimum ratio is at most the maximum ratio: pick any index and use
`inf'_le ≤ (·) ≤ le_sup'`. -/
theorem minRatio_le_maxRatio (u v : ι → ℝ) : minRatio u v ≤ maxRatio u v := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact le_trans
    (Finset.inf'_le (s := Finset.univ) (f := fun i => u i / v i) (Finset.mem_univ i))
    (Finset.le_sup' (s := Finset.univ) (f := fun i => u i / v i) (Finset.mem_univ i))

/-! ## 4. Basic properties of the Hilbert distance -/

/-- **Nonnegativity.**  For positive vectors the Hilbert distance is `≥ 0`, because
`minRatio ≤ maxRatio` and `log` is monotone on the positive reals. -/
theorem hilbertDist_nonneg (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    0 ≤ hilbertDist u v := by
  unfold hilbertDist
  have hmax := maxRatio_pos (u := u) (v := v) hu hv
  have hmin := minRatio_pos (u := u) (v := v) hu hv
  have hle := minRatio_le_maxRatio u v
  have hlog := Real.log_le_log hmin hle
  linarith

/-- The maximum ratio of a positive vector against itself is `1`. -/
theorem maxRatio_self (hu : ∀ i, 0 < u i) : maxRatio u u = 1 := by
  rw [maxRatio]
  exact Finset.sup'_eq_of_forall Finset.univ_nonempty (fun i => u i / u i)
    (fun i _ => div_self (ne_of_gt (hu i)))

/-- The minimum ratio of a positive vector against itself is `1`. -/
theorem minRatio_self (hu : ∀ i, 0 < u i) : minRatio u u = 1 := by
  rw [minRatio]
  exact Finset.inf'_eq_of_forall Finset.univ_nonempty (fun i => u i / u i)
    (fun i _ => div_self (ne_of_gt (hu i)))

/-- **Diagonal.**  The Hilbert distance of a positive vector from itself is `0`. -/
theorem hilbertDist_self (hu : ∀ i, 0 < u i) : hilbertDist u u = 0 := by
  unfold hilbertDist
  rw [maxRatio_self hu, minRatio_self hu, Real.log_one, sub_self]

/-! ## 5. The Hilbert distance is symmetric -/

/-- **`minRatio` is the inverse of the swapped `maxRatio`.**  For positive `u` and `v`,
`minRatio u v = (maxRatio v u)⁻¹`, since `u_i / v_i = (v_i / u_i)⁻¹`. -/
theorem minRatio_eq_inv_maxRatio (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    minRatio u v = (maxRatio v u)⁻¹ := by
  have h := inv_sup'_eq_inf'_inv (s := Finset.univ) (H := Finset.univ_nonempty)
    (g := fun i => v i / u i) (fun i _ => div_pos (hv i) (hu i))
  rw [minRatio, maxRatio, h]
  simp only [inv_div]

/-- **Symmetry.**  The Hilbert distance is symmetric in its two arguments. -/
theorem hilbertDist_comm (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    hilbertDist u v = hilbertDist v u := by
  unfold hilbertDist
  rw [minRatio_eq_inv_maxRatio hu hv, minRatio_eq_inv_maxRatio hv hu,
    Real.log_inv, Real.log_inv]
  ring

/-! ## 6. The pointwise ratio bound -/

/-- **Pointwise ratio bound.**  If `d = hilbertDist u v`, then every pair of
coordinates satisfies `u_i * v_j ≤ exp d * (u_j * v_i)`.  Equivalently
`u_i / v_i ≤ exp d * (u_j / v_j)`; this is the `[e^{-d}, e^{d}]` ratio relation used
in the Hilbert-metric route to the Birkhoff condition. -/
theorem le_exp_hilbertDist_mul (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (i j : ι) :
    u i * v j ≤ Real.exp (hilbertDist u v) * (u j * v i) := by
  have hmax_pos := maxRatio_pos (u := u) (v := v) hu hv
  have hmin_pos := minRatio_pos (u := u) (v := v) hu hv
  have hmax : u i / v i ≤ maxRatio u v :=
    Finset.le_sup' (s := Finset.univ) (f := fun i => u i / v i) (Finset.mem_univ i)
  have hmin : minRatio u v ≤ u j / v j :=
    Finset.inf'_le (s := Finset.univ) (f := fun i => u i / v i) (Finset.mem_univ j)
  have hb_pos : 0 < u j / v j := div_pos (hu j) (hv j)
  have hdiv : (u i / v i) / (u j / v j) ≤ maxRatio u v / minRatio u v := by
    have hb_inv : (u j / v j)⁻¹ ≤ (minRatio u v)⁻¹ :=
      (inv_le_inv₀ hb_pos hmin_pos).2 hmin
    calc (u i / v i) / (u j / v j)
        = (u i / v i) * (u j / v j)⁻¹ := div_eq_mul_inv _ _
      _ ≤ maxRatio u v * (minRatio u v)⁻¹ :=
          mul_le_mul hmax hb_inv (inv_nonneg.2 (le_of_lt hb_pos)) (le_of_lt hmax_pos)
      _ = maxRatio u v / minRatio u v := (div_eq_mul_inv _ _).symm
  have hexp : Real.exp (hilbertDist u v) = maxRatio u v / minRatio u v := by
    unfold hilbertDist
    rw [← Real.log_div (ne_of_gt hmax_pos) (ne_of_gt hmin_pos),
      Real.exp_log (div_pos hmax_pos hmin_pos)]
  have hratio : (u i * v j) / (u j * v i) ≤ Real.exp (hilbertDist u v) := by
    rw [hexp]
    have heq : (u i * v j) / (u j * v i) = (u i / v i) / (u j / v j) := by
      field_simp [ne_of_gt (hu i), ne_of_gt (hv i), ne_of_gt (hu j), ne_of_gt (hv j)]
    rw [heq]
    exact hdiv
  have hden : 0 < u j * v i := mul_pos (hu j) (hv i)
  exact (div_le_iff₀ hden).1 hratio

end Ratio

end

end QuantumComplexityTheory.Shallow2DBoundary
