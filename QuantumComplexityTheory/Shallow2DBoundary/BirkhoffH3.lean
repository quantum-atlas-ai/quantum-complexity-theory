import QuantumComplexityTheory.Shallow2DBoundary.BirkhoffContraction
import QuantumComplexityTheory.Shallow2DBoundary.HilbertRatioBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!

# Birkhoff's condition applied to conditional beliefs

`BirkhoffContraction.lean` proves Birkhoff's contraction theorem

```
hilbertDist (A u) (A v) ≤ tanh (projDiam A / 4) * hilbertDist u v
```

for a strictly positive real matrix `A` and positive vectors `u v`.  This module
turns that estimate into the *application-level* statement used in the Birkhoff
route to `(H3-unif)` of proposition P9.49 of the shallow-2d paper: the deviation
between two **conditional distributions** obtained by updating two belief
vectors with the same positive matrix.

For a strictly positive matrix `A : Matrix ι ι ℝ` and a positive belief vector
`u : ι → ℝ` we define

```
beliefCond A u i c = A i c * u c / (∑ j, A i j * u j),
```

the conditional distribution of the symbol `c` given the observation `i`.
The module proves:

* `beliefCond_pos`, `beliefCond_sum_one`: each `beliefCond A u i` is a
  probability vector;
* `beliefCond_ratio`: the pointwise ratio of two such conditional
  distributions factors as a ratio of the belief ratio and the row ratio,
  ```
  beliefCond A u i c / beliefCond A v i c
    = (u c / v c) / ((A u) i / (A v) i);
  ```
* `abs_beliefCond_ratio_sub_one_le`: the ratio lies in
  `[exp (-d₀), exp d₀]` with `d₀ = hilbertDist u v`, hence
  `|ratio - 1| ≤ exp d₀ - 1`;
* `dev_le_exp_two`: consequently `|ratio - 1| ≤ exp (2 d₀) - 1`, the
  deviation bound quoted in P9.49;
* `birkhoff_contraction_iterate`: the `l`-fold contraction
  ```
  hilbertDist ((A)^[l] u) ((A)^[l] v) ≤ tanh (projDiam A / 4)^l * hilbertDist u v;
  ```
* `h3_unif_of_projDiam_le`: combining the two, if `projDiam A ≤ Δmax` then
  ```
  |beliefCond A (A^l u) i c / beliefCond A (A^l v) i c - 1|
    ≤ exp (2 * tanh (Δmax / 4)^l * d₀) - 1,
  ```
  which is the `A₀`/`ρ` shape of `(H3-unif)` with `ρ = tanh (Δmax / 4)`.

## Scope and honesty boundary

This module deliberately **abstracts away the MPD tensor semantics**: the
positive tensors `N_j(x)` of the source are replaced by one abstract strictly
positive matrix `A`, and the belief vectors `u v` are abstract positive real
vectors.  Nothing here is about a concrete circuit family.

In particular:

* it does **not** claim that P9.49 is completely formalised; the source paper
  treats positive tensors built from MPD data, while this module only proves the
  matrix/belief-vector statement;
* it does **not** touch the transfer-matrix or spectral-gap hypotheses (H1) and
  (H2) of the conditional exponential bound, nor the complex Haar families
  `F3`/`B` that P9.49 explicitly does not cover;
* the deviation bound `exp (2 d₀) - 1` is *not* the sharp constant available
  here: the proof below actually gives `exp d₀ - 1`, because the row ratio
  `(A u) i / (A v) i` is a convex combination of the coordinate ratios
  `u c / v c`.  The weaker `exp (2 d₀) - 1` stated in `dev_le_exp_two` is kept
  to match the P9.49 interface, and the contraction factor `tanh (Δmax / 4)` is
  what makes the iterated bound uniform in `l`.

See `BirkhoffH3.README.md` for the precise statement of what is covered.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

namespace Birkhoff

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ## 1. Conditional distributions induced by a positive matrix -/

/-- **Conditional distribution induced by a positive matrix.**  Given a matrix
`A` (transition kernel) and a belief vector `u` over the columns, the `c`-th
entry of the conditional distribution given the observation `i` is
`A i c * u c / (A u) i`.  It is the Bayes update of the prior `u` by the row
`i` of `A`. -/
def beliefCond (A : Matrix ι ι ℝ) (u : ι → ℝ) (i c : ι) : ℝ :=
  A i c * u c / mulVec A u i

/-- **Positivity of the conditional distribution.** -/
theorem beliefCond_pos {A : Matrix ι ι ℝ} {u : ι → ℝ}
    (hA : ∀ i j, 0 < A i j) (hu : ∀ j, 0 < u j) (i c : ι) :
    0 < beliefCond A u i c :=
  div_pos (mul_pos (hA i c) (hu c)) (mulVec_pos hA hu i)

/-- **The conditional distribution is normalised.** -/
theorem beliefCond_sum_one {A : Matrix ι ι ℝ} {u : ι → ℝ}
    (hA : ∀ i j, 0 < A i j) (hu : ∀ j, 0 < u j) (i : ι) :
    ∑ c, beliefCond A u i c = 1 := by
  have hpos : 0 < mulVec A u i := mulVec_pos hA hu i
  unfold beliefCond
  rw [← Finset.sum_div]
  have hsum : ∑ c, A i c * u c = mulVec A u i := rfl
  rw [hsum]
  exact div_self (ne_of_gt hpos)

/-! ## 2. The ratio decomposition -/

/-- **Ratio decomposition.**  The ratio of two conditional distributions
factorises into the ratio of the beliefs over the columns and the ratio of the
two row sums. -/
theorem beliefCond_ratio {A : Matrix ι ι ℝ} {u v : ι → ℝ}
    (hA : ∀ i j, 0 < A i j) (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j)
    (i c : ι) :
    beliefCond A u i c / beliefCond A v i c =
      (u c / v c) / (mulVec A u i / mulVec A v i) := by
  have hAu : 0 < mulVec A u i := mulVec_pos hA hu i
  have hAv : 0 < mulVec A v i := mulVec_pos hA hv i
  have hAc : 0 < A i c := hA i c
  have hvc : 0 < v c := hv c
  unfold beliefCond
  field_simp

/-! ## 3. The row ratio is a weighted average of the belief ratios -/

/-- **Upper bound on the row ratio.**  The ratio `(A u) a / (A v) a` of the two
updated row sums is a convex combination of the coordinate ratios `u c / v c`,
hence at most `maxRatio u v`. -/
theorem mulVec_ratio_le_maxRatio {A : Matrix ι ι ℝ} {u v : ι → ℝ}
    (hA : ∀ i j, 0 < A i j) (hv : ∀ i, 0 < v i) (a : ι) :
    mulVec A u a / mulVec A v a ≤ maxRatio u v := by
  have hS : 0 < mulVec A v a := mulVec_pos hA hv a
  rw [div_le_iff₀ hS]
  have hAu : mulVec A u a = ∑ c, (A a c * v c) * (u c / v c) := by
    rw [mulVec]
    apply Finset.sum_congr rfl
    intro c _
    have hvc : v c ≠ 0 := ne_of_gt (hv c)
    field_simp
  have hle : ∑ c, (A a c * v c) * (u c / v c) ≤
      ∑ c, (A a c * v c) * maxRatio u v := by
    apply Finset.sum_le_sum
    intro c _
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (s := Finset.univ) (f := fun c => u c / v c) (Finset.mem_univ c))
      (le_of_lt (mul_pos (hA a c) (hv c)))
  calc mulVec A u a = ∑ c, (A a c * v c) * (u c / v c) := hAu
    _ ≤ ∑ c, (A a c * v c) * maxRatio u v := hle
    _ = maxRatio u v * mulVec A v a := by
        rw [mulVec, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        ring

/-- **Lower bound on the row ratio.**  The ratio `(A u) a / (A v) a` is at least
`minRatio u v`. -/
theorem minRatio_le_mulVec_ratio {A : Matrix ι ι ℝ} {u v : ι → ℝ}
    (hA : ∀ i j, 0 < A i j) (hv : ∀ i, 0 < v i) (a : ι) :
    minRatio u v ≤ mulVec A u a / mulVec A v a := by
  have hS : 0 < mulVec A v a := mulVec_pos hA hv a
  rw [le_div_iff₀ hS]
  have hAu : mulVec A u a = ∑ c, (A a c * v c) * (u c / v c) := by
    rw [mulVec]
    apply Finset.sum_congr rfl
    intro c _
    have hvc : v c ≠ 0 := ne_of_gt (hv c)
    field_simp
  have hle : ∑ c, (A a c * v c) * minRatio u v ≤
      ∑ c, (A a c * v c) * (u c / v c) := by
    apply Finset.sum_le_sum
    intro c _
    exact mul_le_mul_of_nonneg_left
      (Finset.inf'_le (s := Finset.univ) (f := fun c => u c / v c) (Finset.mem_univ c))
      (le_of_lt (mul_pos (hA a c) (hv c)))
  calc minRatio u v * mulVec A v a = ∑ c, (A a c * v c) * minRatio u v := by
        rw [mulVec, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        ring
    _ ≤ ∑ c, (A a c * v c) * (u c / v c) := hle
    _ = mulVec A u a := hAu.symm

/-! ## 4. An elementary distance-to-one estimate -/

/-- **Distance to one from an interval whose endpoints are reciprocal.**
If `x ∈ [lo, hi]`, `1 ≤ hi` and `lo * hi = 1`, then `|x - 1| ≤ hi - 1`.  This
is the elementary fact used to turn the two-sided ratio bound
`ratio ∈ [exp (-d), exp d]` into a bound on `|ratio - 1|`.  Positivity of `lo`
is automatic (`lo = hi⁻¹` with `hi > 0`) and is not assumed. -/
theorem abs_sub_one_le_of_mem_Icc {x lo hi : ℝ} (hlox : lo ≤ x) (hxhi : x ≤ hi)
    (hhi : 1 ≤ hi) (hprod : lo * hi = 1) :
    |x - 1| ≤ hi - 1 := by
  have hhi0 : 0 < hi := lt_of_lt_of_le one_pos hhi
  -- `hi⁻¹ = lo`, hence `2 - hi ≤ lo` because `(hi - 1)^2 ≥ 0`.
  have hkey : 2 - hi ≤ lo := by
    have hmul : (2 - hi) * hi ≤ lo * hi := by
      rw [hprod]
      nlinarith [sq_nonneg (hi - 1)]
    exact le_of_mul_le_mul_right hmul hhi0
  rcases le_total 1 x with hx1 | hx1
  · rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonpos (by linarith)]
    linarith

/-! ## 5. The two-sided ratio bound for conditional beliefs -/

/-- **The conditional belief ratio lies between `exp (-d)` and `exp d`.**
Writing `d = hilbertDist u v`, the ratio
`beliefCond A u i c / beliefCond A v i c` is bounded above by `exp d` and below
by `exp (-d)`.  The proof uses the factorisation of the ratio, the pointwise
Hilbert ratio bounds for `u / v`, and the fact that the row ratio
`(A u) i / (A v) i` lies between `minRatio u v` and `maxRatio u v`. -/
theorem beliefCond_ratio_mem_Icc {A : Matrix ι ι ℝ} {u v : ι → ℝ}
    (hA : ∀ i j, 0 < A i j) (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) (i c : ι) :
    Real.exp (-(hilbertDist u v)) ≤ beliefCond A u i c / beliefCond A v i c ∧
      beliefCond A u i c / beliefCond A v i c ≤ Real.exp (hilbertDist u v) := by
  have hDpos : 0 < mulVec A u i / mulVec A v i :=
    div_pos (mulVec_pos hA hu i) (mulVec_pos hA hv i)
  rw [beliefCond_ratio hA hu hv i c]
  constructor
  · -- lower bound: `exp (-d) * maxRatio ≤ u c / v c` and row ratio `≤ maxRatio`
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup'
      (s := Finset.univ) (H := Finset.univ_nonempty) (f := fun c => u c / v c)
    have hj' : maxRatio u v = u j / v j := by simpa [maxRatio] using hj
    have hw : Real.exp (-(hilbertDist u v)) * maxRatio u v ≤ u c / v c := by
      have h := exp_neg_hilbertDist_mul_ratio_le hu hv c j
      rw [← hj'] at h
      exact h
    rw [le_div_iff₀ hDpos]
    calc Real.exp (-(hilbertDist u v)) * (mulVec A u i / mulVec A v i)
        ≤ Real.exp (-(hilbertDist u v)) * maxRatio u v :=
          mul_le_mul_of_nonneg_left (mulVec_ratio_le_maxRatio hA hv i)
            (le_of_lt (Real.exp_pos _))
      _ ≤ u c / v c := hw
  · -- upper bound: `u c / v c ≤ exp d * minRatio` and row ratio `≥ minRatio`
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
      (s := Finset.univ) (H := Finset.univ_nonempty) (f := fun c => u c / v c)
    have hj' : minRatio u v = u j / v j := by simpa [minRatio] using hj
    have hw : u c / v c ≤ Real.exp (hilbertDist u v) * minRatio u v := by
      have h := ratio_le_exp_hilbertDist hu hv c j
      rw [← hj'] at h
      exact h
    rw [div_le_iff₀ hDpos]
    calc u c / v c ≤ Real.exp (hilbertDist u v) * minRatio u v := hw
      _ ≤ Real.exp (hilbertDist u v) * (mulVec A u i / mulVec A v i) :=
          mul_le_mul_of_nonneg_left (minRatio_le_mulVec_ratio hA hv i)
            (le_of_lt (Real.exp_pos _))

/-- **Distance-to-one bound for conditional beliefs.**  With `d = hilbertDist u v`,
`|beliefCond A u i c / beliefCond A v i c - 1| ≤ exp d - 1`. -/
theorem abs_beliefCond_ratio_sub_one_le {A : Matrix ι ι ℝ} {u v : ι → ℝ}
    (hA : ∀ i j, 0 < A i j) (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) (i c : ι) :
    |beliefCond A u i c / beliefCond A v i c - 1| ≤ Real.exp (hilbertDist u v) - 1 := by
  obtain ⟨hlow, hhigh⟩ := beliefCond_ratio_mem_Icc hA hu hv i c
  have hprod : Real.exp (-(hilbertDist u v)) * Real.exp (hilbertDist u v) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hhi : 1 ≤ Real.exp (hilbertDist u v) := Real.one_le_exp (hilbertDist_nonneg hu hv)
  exact abs_sub_one_le_of_mem_Icc hlow hhigh hhi hprod

/-- **Deviation bound `exp (2 d) - 1`.**  The two-sided bound of
`beliefCond_ratio_mem_Icc` gives the deviation estimate quoted in P9.49,
`|ratio - 1| ≤ exp (2 * hilbertDist u v) - 1`.

The proof is sharper than the statement: `abs_beliefCond_ratio_sub_one_le`
already yields `exp d - 1`, and `exp d ≤ exp (2 d)` for `d ≥ 0`.  The hypothesis
`projDiam A ≤ Δmax` is part of the P9.49 interface; the estimate itself only
needs positivity, the projective diameter enters the iterated statement
`h3_unif_of_projDiam_le`. -/
theorem dev_le_exp_two (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 < A i j)
    (Δmax : ℝ) (_hΔ : projDiam A ≤ Δmax)
    (u v : ι → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (i c : ι) :
    |beliefCond A u i c / beliefCond A v i c - 1| ≤
      Real.exp (2 * hilbertDist u v) - 1 := by
  have hsharp := abs_beliefCond_ratio_sub_one_le (A := A) hA hu hv i c
  have hd0 : 0 ≤ hilbertDist u v := hilbertDist_nonneg hu hv
  have hexp_le : Real.exp (hilbertDist u v) ≤ Real.exp (2 * hilbertDist u v) :=
    Real.exp_le_exp.2 (by linarith)
  linarith

/-! ## 6. Nonnegativity of the projective diameter and of `tanh` -/

/-- **The projective diameter of a strictly positive matrix is nonnegative.**
The diagonal cross ratio `A i i * A i i / (A i i * A i i)` equals `1`, so the
supremum of the cross ratios is at least `1`. -/
theorem projDiam_nonneg {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j) :
    0 ≤ projDiam A := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hc : crossRatio A i i i i = 1 := by
    unfold crossRatio
    exact div_self (ne_of_gt (mul_pos (hA i i) (hA i i)))
  have hsup : 1 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun q : ι × ι × ι × ι => crossRatio A q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    have h := Finset.le_sup' (s := Finset.univ)
      (f := fun q : ι × ι × ι × ι => crossRatio A q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Finset.mem_univ (i, i, i, i))
    rwa [hc] at h
  rw [projDiam]
  exact Real.log_nonneg hsup

/-- **`tanh` is nonnegative on `[0, ∞)`.**  Written through the exponential
formula proved in `BirkhoffContraction.lean`. -/
theorem tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [tanh_eq_exp]
  have hnum : 0 ≤ Real.exp (2 * x) - 1 := by
    have h1 : 1 ≤ Real.exp (2 * x) := Real.one_le_exp (by linarith)
    linarith
  have hden : 0 < Real.exp (2 * x) + 1 := by positivity
  exact div_nonneg hnum (le_of_lt hden)

/-! ## 7. Iterated contraction -/

/-- **Positive vectors stay positive under iteration.** -/
theorem iterate_mulVec_pos {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) (l : ℕ) :
    ∀ i, 0 < ((mulVec A)^[l]) u i := by
  induction l with
  | zero => simpa using hu
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun i => mulVec_pos hA ih i

/-- **Iterated Birkhoff contraction.**  Applying a strictly positive matrix `l`
times contracts the Hilbert projective distance by the `l`-th power of the
one-step factor `tanh (projDiam A / 4)`. -/
theorem birkhoff_contraction_iterate (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 < A i j)
    (u v : ι → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (l : ℕ) :
    hilbertDist ((mulVec A)^[l] u) ((mulVec A)^[l] v) ≤
      (Real.tanh (projDiam A / 4))^l * hilbertDist u v := by
  induction l with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hu' := iterate_mulVec_pos hA hu n
      have hv' := iterate_mulVec_pos hA hv n
      have hcontr := birkhoff_contraction A hA ((mulVec A)^[n] u) ((mulVec A)^[n] v) hu' hv'
      have hρ : 0 ≤ Real.tanh (projDiam A / 4) :=
        tanh_nonneg (by linarith [projDiam_nonneg hA])
      have hstep :
          Real.tanh (projDiam A / 4) *
              hilbertDist ((mulVec A)^[n] u) ((mulVec A)^[n] v) ≤
            Real.tanh (projDiam A / 4) *
              ((Real.tanh (projDiam A / 4))^n * hilbertDist u v) :=
        mul_le_mul_of_nonneg_left ih hρ
      calc hilbertDist (mulVec A ((mulVec A)^[n] u)) (mulVec A ((mulVec A)^[n] v))
          ≤ Real.tanh (projDiam A / 4) *
              hilbertDist ((mulVec A)^[n] u) ((mulVec A)^[n] v) := hcontr
        _ ≤ Real.tanh (projDiam A / 4) *
              ((Real.tanh (projDiam A / 4))^n * hilbertDist u v) := hstep
        _ = (Real.tanh (projDiam A / 4))^(n + 1) * hilbertDist u v := by ring

/-! ## 8. The `(H3-unif)` shape -/

/-- **`(H3-unif)` from a projective-diameter bound.**  If `projDiam A ≤ Δmax`,
then the deviation between the two `l`-step conditional beliefs is at most
`exp (2 * tanh (Δmax / 4)^l * d₀) - 1`, where `d₀ = hilbertDist u v` is the
Hilbert diameter of the initial beliefs.  This is the `A₀ ρ^l` shape of
`(H3-unif)` with `ρ = tanh (Δmax / 4)`.

The bound is stated with the weaker constant `2` from P9.49 so that it matches
`dev_le_exp_two`; the sharp estimate would have `1` in place of `2`. -/
theorem h3_unif_of_projDiam_le (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 < A i j)
    (Δmax : ℝ) (hΔ : projDiam A ≤ Δmax)
    (u v : ι → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (l : ℕ) (i c : ι) :
    |beliefCond A ((mulVec A)^[l] u) i c /
        beliefCond A ((mulVec A)^[l] v) i c - 1| ≤
      Real.exp (2 * (Real.tanh (Δmax / 4))^l * hilbertDist u v) - 1 := by
  set ρ := Real.tanh (Δmax / 4) with hρdef
  have hΔ0 : 0 ≤ Δmax := le_trans (projDiam_nonneg hA) hΔ
  have hd0 : 0 ≤ hilbertDist u v := hilbertDist_nonneg hu hv
  have hρ : 0 ≤ ρ := tanh_nonneg (by linarith)
  have hsharp := abs_beliefCond_ratio_sub_one_le (A := A) hA
    (iterate_mulVec_pos hA hu l) (iterate_mulVec_pos hA hv l) i c
  have hiter := birkhoff_contraction_iterate A hA u v hu hv l
  have hpow : (Real.tanh (projDiam A / 4))^l ≤ ρ^l :=
    pow_le_pow_left₀ (tanh_nonneg (by linarith [projDiam_nonneg hA]))
      (tanh_le_tanh (by linarith)) l
  have hdl : hilbertDist ((mulVec A)^[l] u) ((mulVec A)^[l] v) ≤ ρ^l * hilbertDist u v :=
    le_trans hiter (mul_le_mul_of_nonneg_right hpow hd0)
  have hmono1 : Real.exp (hilbertDist ((mulVec A)^[l] u) ((mulVec A)^[l] v)) ≤
      Real.exp (ρ^l * hilbertDist u v) := Real.exp_le_exp.2 hdl
  have hnonneg : 0 ≤ ρ^l * hilbertDist u v := mul_nonneg (pow_nonneg hρ l) hd0
  have hmono2 : Real.exp (ρ^l * hilbertDist u v) ≤
      Real.exp (2 * ρ^l * hilbertDist u v) := Real.exp_le_exp.2 (by linarith)
  linarith

end Birkhoff

end

end QuantumComplexityTheory.Shallow2DBoundary
