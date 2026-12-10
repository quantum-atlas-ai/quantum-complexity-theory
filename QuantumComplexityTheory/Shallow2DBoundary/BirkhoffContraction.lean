import QuantumComplexityTheory.Shallow2DBoundary.BirkhoffProjective
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false

/-!

# Birkhoff's contraction theorem for the Hilbert projective distance

`BirkhoffProjective.lean` defines the projective diameter `projDiam A` and proves
the scalar estimate

```
|∑ i, (p i - q i) * h i| ≤ tanh (hilbertDist p q / 4) * (max h - min h)
```

for positive probability vectors `p q`.  This module turns that estimate into
**Birkhoff's contraction theorem** for a strictly positive matrix
`A : Matrix ι ι ℝ`:

```
hilbertDist (A u) (A v) ≤ tanh (projDiam A / 4) * hilbertDist u v.
```

The proof follows Birkhoff's path argument.  Put
`h k = log (u k) - log (v k)`, `z(t) k = v k * exp (t * h k)` (so `z 0 = v` and
`z 1 = u`), and let `F_a(t) = log (∑ k, A a k * z(t) k)`.  For every `t`, the
normalised weights `p^{a,t}_k = A a k * z(t) k / F_a-exponential` are a
probability vector, and the Hilbert distance between `p^{a,t}` and `p^{b,t}` is
at most `projDiam A`.  Applying the scalar estimate to `p^{a,t}`, `p^{b,t}` and
`h` bounds `|F_a'(t) - F_b'(t)|` by `tanh (projDiam A / 4) * (max h - min h)`;
the mean-value estimate on `[0,1]` then gives the contraction.  Since
`max h - min h = hilbertDist u v`, taking the supremum over `a b` yields the
theorem.

Scope: this module proves the contraction theorem for positive real matrices
and positive real vectors.  It does **not** prove the `(H3-unif)` statement of
P9.49, does not treat stochastic maps, transfer matrices, MPD tensors or the
shallow-2d simulation problem itself, and does not claim P9.49.  See
`BirkhoffContraction.README.md` for the precise statement of what is covered.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

namespace Birkhoff

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ## 1. The exponential path and the normalised weights -/

/-- **Logarithmic ratio of two positive vectors.** -/
def logRatio (u v : ι → ℝ) : ι → ℝ := fun k => Real.log (u k) - Real.log (v k)

/-- **Exponential interpolation** from `v` to `u`: `z(t) k = v k * exp (t * h k)`. -/
def pathVec (v h : ι → ℝ) (t : ℝ) : ι → ℝ :=
  fun k => v k * Real.exp (t * h k)

/-- **Weighted row sum** `∑ k, A a k * z(t) k`. -/
def rowSum (A : Matrix ι ι ℝ) (v h : ι → ℝ) (t : ℝ) (a : ι) : ℝ :=
  ∑ k, A a k * pathVec v h t k

/-- **Normalised row weights** `A a k * z(t) k / ∑ j, A a j * z(t) j`. -/
def rowProb (A : Matrix ι ι ℝ) (v h : ι → ℝ) (t : ℝ) (a : ι) : ι → ℝ :=
  fun k => A a k * pathVec v h t k / rowSum A v h t a

omit [Fintype ι] [Nonempty ι] in
/-- The path starts at `v`. -/
@[simp] theorem pathVec_zero (v h : ι → ℝ) : pathVec v h 0 = v := by
  funext k; simp [pathVec]

omit [Fintype ι] [Nonempty ι] in
/-- The path ends at `u` when `h` is the logarithmic ratio. -/
theorem pathVec_one {u v : ι → ℝ} (hu : ∀ k, 0 < u k) (hv : ∀ k, 0 < v k) :
    pathVec v (logRatio u v) 1 = u := by
  funext k
  have huk : 0 < u k := hu k
  have hvk : 0 < v k := hv k
  have hlog : Real.exp (Real.log (u k) - Real.log (v k)) = u k / v k := by
    rw [Real.exp_sub, Real.exp_log huk, Real.exp_log hvk]
  simp only [pathVec, logRatio, one_mul, hlog]
  field_simp [ne_of_gt hvk]

omit [Fintype ι] [Nonempty ι] in
/-- Positivity of the path. -/
theorem pathVec_pos {v h : ι → ℝ} (hv : ∀ k, 0 < v k) (t : ℝ) (k : ι) :
    0 < pathVec v h t k :=
  mul_pos (hv k) (Real.exp_pos _)

/-- Positivity of the weighted row sum. -/
theorem rowSum_pos {A : Matrix ι ι ℝ} {v h : ι → ℝ} (hA : ∀ i j, 0 < A i j)
    (hv : ∀ k, 0 < v k) (t : ℝ) (a : ι) : 0 < rowSum A v h t a :=
  Finset.sum_pos (fun k _ => mul_pos (hA a k) (pathVec_pos hv t k)) Finset.univ_nonempty

omit [Nonempty ι] in
/-- The weighted row sum at `t = 0` is `A v`. -/
theorem rowSum_zero (A : Matrix ι ι ℝ) (v h : ι → ℝ) (a : ι) :
    rowSum A v h 0 a = mulVec A v a := by
  simp [rowSum, pathVec, mulVec]

omit [Nonempty ι] in
/-- The weighted row sum at `t = 1` is `A u`. -/
theorem rowSum_one {A : Matrix ι ι ℝ} {u v h : ι → ℝ}
    (hu : ∀ k, 0 < u k) (hv : ∀ k, 0 < v k)
    (hh : h = logRatio u v) (a : ι) :
    rowSum A v h 1 a = mulVec A u a := by
  subst hh
  rw [rowSum, mulVec, pathVec_one hu hv]

/-- The normalised weights form a probability vector. -/
theorem rowProb_sum_one {A : Matrix ι ι ℝ} {v h : ι → ℝ} (hA : ∀ i j, 0 < A i j)
    (hv : ∀ k, 0 < v k) (t : ℝ) (a : ι) : ∑ k, rowProb A v h t a k = 1 := by
  have hS : 0 < rowSum A v h t a := rowSum_pos (A := A) (v := v) (h := h) hA hv t a
  change (∑ k, A a k * pathVec v h t k / rowSum A v h t a) = 1
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt hS)

/-- The normalised weights are positive. -/
theorem rowProb_pos {A : Matrix ι ι ℝ} {v h : ι → ℝ} (hA : ∀ i j, 0 < A i j)
    (hv : ∀ k, 0 < v k) (t : ℝ) (a k : ι) : 0 < rowProb A v h t a k :=
  div_pos (mul_pos (hA a k) (pathVec_pos hv t k)) (rowSum_pos hA hv t a)

/-- **The Hilbert distance of the normalised weights is bounded by the
projective diameter.** -/
theorem rowProb_hilbertDist_le {A : Matrix ι ι ℝ} {v h : ι → ℝ}
    (hA : ∀ i j, 0 < A i j) (hv : ∀ k, 0 < v k) (t : ℝ) (a b : ι) :
    hilbertDist (rowProb A v h t a) (rowProb A v h t b) ≤ projDiam A := by
  unfold rowProb
  simpa only [rowSum] using
    (hilbertDist_normalized_le_projDiam (A := A) hA (pathVec v h t)
      (fun k => pathVec_pos hv t k) a b)

/-! ## 2. Derivative of the logarithmic row sum -/

omit [Fintype ι] [Nonempty ι] in
/-- Derivative of the exponential path. -/
theorem hasDerivAt_pathVec (v h : ι → ℝ) (t : ℝ) (k : ι) :
    HasDerivAt (fun t => pathVec v h t k) (pathVec v h t k * h k) t := by
  have hk : HasDerivAt (fun t : ℝ => t * h k) (h k) t := by
    simpa using (hasDerivAt_id t).mul_const (h k)
  have he := (hasDerivAt_exp (𝕂 := ℝ) (x := t * h k)).comp t hk
  have he' : HasDerivAt (fun t : ℝ => Real.exp (t * h k))
      (Real.exp (t * h k) * h k) t := by
    simpa only [Real.exp_eq_exp_ℝ, Function.comp_def] using he
  convert he'.const_mul (v k) using 1
  · funext y; simp [pathVec]
  · simp only [pathVec]; ring_nf

omit [Nonempty ι] in
/-- Derivative of the weighted row sum. -/
theorem hasDerivAt_rowSum (A : Matrix ι ι ℝ) (v h : ι → ℝ) (t : ℝ) (a : ι) :
    HasDerivAt (fun t => rowSum A v h t a)
      (∑ k, A a k * pathVec v h t k * h k) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun k t => A a k * pathVec v h t k)
    (A' := fun k => A a k * (pathVec v h t k * h k)) (x := t)
    (fun k _ => (hasDerivAt_pathVec v h t k).const_mul (A a k))
  simpa [rowSum, mul_assoc] using hsum

/-- **Derivative of `log (rowSum)`.**  It is the weighted average of `h` under
the normalised weights `rowProb`. -/
theorem hasDerivAt_logRowSum {A : Matrix ι ι ℝ} {v h : ι → ℝ}
    (hA : ∀ i j, 0 < A i j) (hv : ∀ k, 0 < v k) (t : ℝ) (a : ι) :
    HasDerivAt (fun t => Real.log (rowSum A v h t a))
      (∑ k, rowProb A v h t a k * h k) t := by
  have hS : 0 < rowSum A v h t a := rowSum_pos (A := A) (v := v) (h := h) hA hv t a
  have hd := (hasDerivAt_rowSum A v h t a).log (ne_of_gt hS)
  have hrhs : ∑ k, rowProb A v h t a k * h k
      = (∑ k, A a k * pathVec v h t k * h k) / rowSum A v h t a := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    unfold rowProb
    ring
  convert hd using 1

/-! ## 3. The range of the logarithmic ratio -/

/-- The supremum of `log (u i / v i)` is the logarithm of `maxRatio u v`. -/
theorem sup'_logRatio {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    Finset.univ.sup' Finset.univ_nonempty (logRatio u v) = Real.log (maxRatio u v) := by
  have hMpos := maxRatio_pos (u := u) (v := v) hu hv
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ (fun k _ => ?_)
    have hr : u k / v k ≤ maxRatio u v :=
      Finset.le_sup' (s := Finset.univ) (f := fun i => u i / v i) (Finset.mem_univ k)
    have hrpos : 0 < u k / v k := div_pos (hu k) (hv k)
    have hlog : Real.log (u k / v k) ≤ Real.log (maxRatio u v) :=
      Real.log_le_log hrpos hr
    rw [logRatio]
    rw [show Real.log (u k) - Real.log (v k) = Real.log (u k / v k) by
      rw [Real.log_div (ne_of_gt (hu k)) (ne_of_gt (hv k))]]
    exact hlog
  · obtain ⟨k0, _, hk0⟩ := Finset.exists_mem_eq_sup'
      (s := Finset.univ) (H := Finset.univ_nonempty) (f := fun i => u i / v i)
    have hlog : Real.log (maxRatio u v) = logRatio u v k0 := by
      rw [maxRatio, hk0, logRatio]
      rw [Real.log_div (ne_of_gt (hu k0)) (ne_of_gt (hv k0))]
    rw [hlog]
    exact Finset.le_sup' (s := Finset.univ) (f := logRatio u v) (Finset.mem_univ k0)

/-- The infimum of `log (u i / v i)` is the logarithm of `minRatio u v`. -/
theorem inf'_logRatio {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    Finset.univ.inf' Finset.univ_nonempty (logRatio u v) = Real.log (minRatio u v) := by
  have hmpos := minRatio_pos (u := u) (v := v) hu hv
  refine le_antisymm ?_ ?_
  · obtain ⟨k0, _, hk0⟩ := Finset.exists_mem_eq_inf'
      (s := Finset.univ) (H := Finset.univ_nonempty) (f := fun i => u i / v i)
    have hlog : Real.log (minRatio u v) = logRatio u v k0 := by
      rw [minRatio, hk0, logRatio]
      rw [Real.log_div (ne_of_gt (hu k0)) (ne_of_gt (hv k0))]
    rw [hlog]
    exact Finset.inf'_le (s := Finset.univ) (f := logRatio u v) (Finset.mem_univ k0)
  · refine Finset.le_inf' Finset.univ_nonempty _ (fun k _ => ?_)
    have hr : minRatio u v ≤ u k / v k :=
      Finset.inf'_le (s := Finset.univ) (f := fun i => u i / v i) (Finset.mem_univ k)
    have hrpos : 0 < u k / v k := div_pos (hu k) (hv k)
    have hlog : Real.log (minRatio u v) ≤ Real.log (u k / v k) :=
      Real.log_le_log hmpos hr
    rw [logRatio]
    rw [show Real.log (u k) - Real.log (v k) = Real.log (u k / v k) by
      rw [Real.log_div (ne_of_gt (hu k)) (ne_of_gt (hv k))]]
    exact hlog

/-- **The range of the logarithmic ratio is the Hilbert distance.** -/
theorem range_logRatio {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    Finset.univ.sup' Finset.univ_nonempty (logRatio u v) -
        Finset.univ.inf' Finset.univ_nonempty (logRatio u v) = hilbertDist u v := by
  rw [sup'_logRatio hu hv, inf'_logRatio hu hv]
  unfold hilbertDist
  ring

/-! ## 4. Monotonicity of `tanh` on the range needed below -/

/-- `tanh` in terms of `exp (2 x)`. -/
theorem tanh_eq_exp (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq]
  have hx : 0 < Real.exp x := Real.exp_pos x
  have h2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [show 2 * x = x + x by ring, Real.exp_add]
  rw [h2]
  rw [Real.exp_neg]
  field_simp [ne_of_gt hx]

/-- `tanh` is monotone. -/
theorem tanh_le_tanh {a b : ℝ} (hab : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  rw [tanh_eq_exp, tanh_eq_exp]
  have hu : 0 < Real.exp (2 * a) + 1 := by positivity
  have hv : 0 < Real.exp (2 * b) + 1 := by positivity
  rw [div_le_div_iff₀ hu hv]
  have hle : Real.exp (2 * a) ≤ Real.exp (2 * b) := by
    apply Real.exp_le_exp.2; linarith
  nlinarith

/-! ## 5. The path estimate and Birkhoff's contraction theorem -/

/-- **Path estimate.**  For every `t ∈ [0,1]` and rows `a b`, the difference of
the logarithmic row sums has derivative bounded by
`tanh (projDiam A / 4) * (max h - min h)`. -/
theorem deriv_bound {A : Matrix ι ι ℝ} {v h : ι → ℝ}
    (hA : ∀ i j, 0 < A i j) (hv : ∀ k, 0 < v k) (t : ℝ) (a b : ι) :
    |∑ k, rowProb A v h t a k * h k - ∑ k, rowProb A v h t b k * h k| ≤
      Real.tanh (projDiam A / 4) *
        (Finset.univ.sup' Finset.univ_nonempty h -
          Finset.univ.inf' Finset.univ_nonempty h) := by
  have hsum : ∑ k, rowProb A v h t a k * h k - ∑ k, rowProb A v h t b k * h k
      = ∑ k, (rowProb A v h t a k - rowProb A v h t b k) * h k := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _; ring
  rw [hsum]
  have hscalar := abs_sum_sub_mul_le_tanh
    (p := rowProb A v h t a) (q := rowProb A v h t b) (h := h)
    (fun k => rowProb_pos hA hv t a k) (fun k => rowProb_pos hA hv t b k)
    (rowProb_sum_one hA hv t a) (rowProb_sum_one hA hv t b)
  have hδ := rowProb_hilbertDist_le (A := A) (v := v) (h := h) hA hv t a b
  have hδ0 : 0 ≤ hilbertDist (rowProb A v h t a) (rowProb A v h t b) :=
    hilbertDist_nonneg (fun k => rowProb_pos hA hv t a k) (fun k => rowProb_pos hA hv t b k)
  have htanh : Real.tanh (hilbertDist (rowProb A v h t a) (rowProb A v h t b) / 4)
      ≤ Real.tanh (projDiam A / 4) :=
    tanh_le_tanh (by linarith)
  have hrange0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty h -
      Finset.univ.inf' Finset.univ_nonempty h := by
    have := Finset.inf'_le (s := Finset.univ) (f := h) (Finset.mem_univ (Classical.arbitrary ι))
    have := Finset.le_sup' (s := Finset.univ) (f := h) (Finset.mem_univ (Classical.arbitrary ι))
    linarith
  exact le_trans hscalar (mul_le_mul_of_nonneg_right htanh hrange0)

/-- **Gradient estimate for the logarithmic row sums.**  The difference
`t ↦ log (rowSum a) - log (rowSum b)` has derivative of absolute value at most
`tanh (projDiam A / 4) * (max h - min h)` on `[0,1]`. -/
theorem abs_deriv_rowLog_le {A : Matrix ι ι ℝ} {v h : ι → ℝ}
    (hA : ∀ i j, 0 < A i j) (hv : ∀ k, 0 < v k) (t : ℝ) (a b : ι) :
    |∑ k, rowProb A v h t a k * h k - ∑ k, rowProb A v h t b k * h k| ≤
      Real.tanh (projDiam A / 4) *
        (Finset.univ.sup' Finset.univ_nonempty h -
          Finset.univ.inf' Finset.univ_nonempty h) :=
  deriv_bound hA hv t a b

/-- **Birkhoff contraction theorem.**  A strictly positive matrix contracts the
Hilbert projective distance by the factor `tanh (projDiam A / 4)`. -/
theorem birkhoff_contraction (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 < A i j)
    (u v : ι → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    hilbertDist (mulVec A u) (mulVec A v) ≤
      Real.tanh (projDiam A / 4) * hilbertDist u v := by
  set h : ι → ℝ := logRatio u v with hh
  set R : ℝ := Finset.univ.sup' Finset.univ_nonempty h -
    Finset.univ.inf' Finset.univ_nonempty h with hR
  set C : ℝ := Real.tanh (projDiam A / 4) * R with hC
  have hR_eq : R = hilbertDist u v := by
    rw [hR, hh]
    exact range_logRatio hu hv
  -- mean-value estimate on `[0,1]`
  have hseg : ∀ a b : ι,
      |(Real.log (rowSum A v h 1 a) - Real.log (rowSum A v h 0 a))
       - (Real.log (rowSum A v h 1 b) - Real.log (rowSum A v h 0 b))| ≤ C := by
    intro a b
    have hf : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt
          (fun t => Real.log (rowSum A v h t a) - Real.log (rowSum A v h t b))
          ((∑ k, rowProb A v h t a k * h k) - (∑ k, rowProb A v h t b k * h k))
          (Set.Icc (0 : ℝ) 1) t := by
      intro t _
      exact ((hasDerivAt_logRowSum hA hv t a).sub
        (hasDerivAt_logRowSum hA hv t b)).hasDerivWithinAt
    have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        ‖((∑ k, rowProb A v h t a k * h k) - (∑ k, rowProb A v h t b k * h k))‖ ≤ C := by
      intro t _
      rw [Real.norm_eq_abs]
      simpa only [hC, hR] using deriv_bound (A := A) (v := v) (h := h) hA hv t a b
    have hmain := norm_image_sub_le_of_norm_deriv_le_segment_01' hf hbound
    rw [Real.norm_eq_abs] at hmain
    convert hmain using 1
    ring_nf
  -- rewrite the rows at the endpoints `t = 0, 1`
  have hlog : ∀ a b : ι,
      |Real.log (mulVec A u a) - Real.log (mulVec A v a)
       - (Real.log (mulVec A u b) - Real.log (mulVec A v b))| ≤ C := by
    intro a b
    have := hseg a b
    rwa [rowSum_one hu hv hh a, rowSum_one hu hv hh b, rowSum_zero, rowSum_zero] at this
  -- convert the additive bound into a bound on ratios
  have hratio : ∀ a b : ι,
      (mulVec A u a / mulVec A v a) / (mulVec A u b / mulVec A v b) ≤ Real.exp C := by
    intro a b
    have hposA : 0 < mulVec A u a / mulVec A v a :=
      div_pos (mulVec_pos hA hu a) (mulVec_pos hA hv a)
    have hposB : 0 < mulVec A u b / mulVec A v b :=
      div_pos (mulVec_pos hA hu b) (mulVec_pos hA hv b)
    have hlog' : Real.log ((mulVec A u a / mulVec A v a) /
        (mulVec A u b / mulVec A v b)) ≤ C := by
      rw [Real.log_div (ne_of_gt hposA) (ne_of_gt hposB)]
      rw [Real.log_div (ne_of_gt (mulVec_pos hA hu a)) (ne_of_gt (mulVec_pos hA hv a))]
      rw [Real.log_div (ne_of_gt (mulVec_pos hA hu b)) (ne_of_gt (mulVec_pos hA hv b))]
      exact (abs_le.1 (hlog a b)).2
    exact (Real.log_le_iff_le_exp (div_pos hposA hposB)).1 hlog'
  -- supremum / infimum comparison
  have hmax : maxRatio (mulVec A u) (mulVec A v) ≤
      Real.exp C * minRatio (mulVec A u) (mulVec A v) := by
    obtain ⟨b0, _, hb0⟩ := Finset.exists_mem_eq_inf'
      (s := Finset.univ) (H := Finset.univ_nonempty)
      (f := fun b => mulVec A u b / mulVec A v b)
    rw [maxRatio]
    refine Finset.sup'_le Finset.univ_nonempty _ (fun a _ => ?_)
    have hbpos : 0 < mulVec A u b0 / mulVec A v b0 :=
      div_pos (mulVec_pos hA hu b0) (mulVec_pos hA hv b0)
    have hle := hratio a b0
    rw [minRatio, hb0]
    exact (div_le_iff₀ hbpos).1 hle
  have hexp : Real.exp (hilbertDist (mulVec A u) (mulVec A v)) ≤ Real.exp C := by
    rw [exp_hilbertDist_eq (fun i => mulVec_pos hA hu i) (fun i => mulVec_pos hA hv i)]
    rw [div_le_iff₀ (minRatio_pos (fun i => mulVec_pos hA hu i) (fun i => mulVec_pos hA hv i))]
    exact hmax
  have hdist : hilbertDist (mulVec A u) (mulVec A v) ≤ C := Real.exp_le_exp.1 hexp
  rw [hC, hR_eq] at hdist
  exact hdist

end Birkhoff
