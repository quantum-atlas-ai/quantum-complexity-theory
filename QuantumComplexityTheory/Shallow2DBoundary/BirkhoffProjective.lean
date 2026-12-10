import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.HilbertMetric

set_option autoImplicit false

/-!

# Birkhoff's projective diameter and the scalar Hilbert contraction estimate

`HilbertMetric.lean` defines the ratio extrema `maxRatio`, `minRatio` and the
Hilbert projective distance `hilbertDist` on positive real vectors.  This module
adds the two analytic ingredients of Birkhoff's contraction theorem for a
strictly positive matrix `A : Matrix ι ι ℝ`:

* `projDiam A`, the **projective diameter**
  `log max_{i,j,k,l} A i k * A j l / (A i l * A j k)`;
* the **scalar contraction estimate** `abs_sum_sub_mul_le_tanh`: for two
  positive probability vectors `p q` and any real vector `h`,
  `|∑ i, (p i - q i) * h i| ≤ tanh (hilbertDist p q / 4) * (max h - min h)`.

The estimate is the `L¹`/total-variation bound
`½ ∑ |p i - q i| ≤ tanh (hilbertDist p q / 4)` applied to the midpoint shift
`h - (max h + min h) / 2`.  The total-variation bound is proved by the secant
line estimate for the convex function `x ↦ |x - 1|` on the interval
`[minRatio p q, maxRatio p q]`, followed by the algebraic inequality
`(M - 1) (1 - m) / (M - m) ≤ tanh (log (M / m) / 4)`.

Scope: this module only provides the scalar estimate and the projective
diameter.  The passage from it to the matrix contraction theorem
`hilbertDist (A u) (A v) ≤ tanh (projDiam A / 4) * hilbertDist u v`
is in `BirkhoffContraction.lean`; nothing here claims the shallow-2d simulation
problem or the `(H3-unif)` statement of P9.49.  See
`BirkhoffProjective.README.md` for the precise statement of what is covered.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

variable {ι : Type*}

/-! ## 1. Matrix–vector multiplication and the projective diameter -/

/-- **Positive matrix–vector multiplication.**  The `i`-th coordinate is
`∑ j, A i j * u j`.  This is the general-index version of `PositiveMap.mulVec`;
it lives in the `Birkhoff` namespace below to avoid a name clash. -/
def Birkhoff.mulVec [Fintype ι] (A : Matrix ι ι ℝ) (u : ι → ℝ) : ι → ℝ :=
  fun i => ∑ j, A i j * u j

/-- **Cross ratio.**  For a matrix `A` and indices `i j k l`,
`A i k * A j l / (A i l * A j k)`. -/
def Birkhoff.crossRatio (A : Matrix ι ι ℝ) (i j k l : ι) : ℝ :=
  A i k * A j l / (A i l * A j k)

/-- **Projective diameter.**  The logarithm of the maximal cross ratio
`A i k * A j l / (A i l * A j k)` over all quadruples of indices.  We encode the
quadruple as a nested pair `(i, (j, (k, l)))` so that a single `Finset.sup'`
over the finite type `ι × ι × ι × ι` computes the maximum. -/
def Birkhoff.projDiam [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) : ℝ :=
  Real.log (Finset.univ.sup' Finset.univ_nonempty
    (fun q : ι × ι × ι × ι => Birkhoff.crossRatio A q.1 q.2.1 q.2.2.1 q.2.2.2))

namespace Birkhoff

variable [Fintype ι] [Nonempty ι]

/-- **Positivity of the image vector.**  A strictly positive matrix sends a
positive vector to a positive vector. -/
theorem mulVec_pos {A : Matrix ι ι ℝ} {u : ι → ℝ}
    (hA : ∀ i j, 0 < A i j) (hu : ∀ j, 0 < u j) (i : ι) :
    0 < mulVec A u i :=
  Finset.sum_pos (fun j _ => mul_pos (hA i j) (hu j)) Finset.univ_nonempty

/-- **Cross-ratio bound.**  Every cross ratio of a strictly positive matrix is
at most `exp (projDiam A)`. -/
theorem crossRatio_le_exp_projDiam {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j)
    (i j k l : ι) :
    crossRatio A i j k l ≤ Real.exp (projDiam A) := by
  have hterm : 0 < crossRatio A i j k l := by
    unfold crossRatio
    exact div_pos (mul_pos (hA i k) (hA j l)) (mul_pos (hA i l) (hA j k))
  have hsup : 0 < Finset.univ.sup' Finset.univ_nonempty
      (fun q : ι × ι × ι × ι => crossRatio A q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    lt_of_lt_of_le hterm
      (Finset.le_sup' (s := Finset.univ)
        (f := fun q : ι × ι × ι × ι => crossRatio A q.1 q.2.1 q.2.2.1 q.2.2.2)
        (Finset.mem_univ (i, j, k, l)))
  rw [projDiam, Real.exp_log hsup]
  exact Finset.le_sup' (s := Finset.univ)
    (f := fun q : ι × ι × ι × ι => crossRatio A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (Finset.mem_univ (i, j, k, l))

/-- **Exponential form of the Hilbert distance.** -/
theorem exp_hilbertDist_eq {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    Real.exp (hilbertDist u v) = maxRatio u v / minRatio u v := by
  have hM := maxRatio_pos (u := u) (v := v) hu hv
  have hm := minRatio_pos (u := u) (v := v) hu hv
  unfold hilbertDist
  rw [← Real.log_div (ne_of_gt hM) (ne_of_gt hm),
    Real.exp_log (div_pos hM hm)]

/-- **Hilbert distance of two rows.**  For any two rows of a strictly positive
matrix, the Hilbert distance of the row vectors is at most the projective
diameter. -/
theorem hilbertDist_rows_le_projDiam {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j)
    (a b : ι) :
    hilbertDist (fun k => A a k) (fun k => A b k) ≤ projDiam A := by
  set M := maxRatio (fun k => A a k) (fun k => A b k) with hMdef
  set m := minRatio (fun k => A a k) (fun k => A b k) with hmdef
  have hMpos : 0 < M := maxRatio_pos (fun k => hA a k) (fun k => hA b k)
  have hmpos : 0 < m := minRatio_pos (fun k => hA a k) (fun k => hA b k)
  have hexpΔ : 0 < Real.exp (projDiam A) := Real.exp_pos _
  -- pointwise comparison at the row level
  have hcmp : ∀ k l, A a k / A b k ≤ Real.exp (projDiam A) * (A a l / A b l) := by
    intro k l
    have hcr := crossRatio_le_exp_projDiam hA a b k l
    unfold crossRatio at hcr
    have hden : 0 < A a l * A b k := mul_pos (hA a l) (hA b k)
    have hb : 0 < A b l * A b k := mul_pos (hA b l) (hA b k)
    -- `A a k * A b l / (A a l * A b k) ≤ exp Δ`
    have hcross : (A a k / A b k) / (A a l / A b l) ≤ Real.exp (projDiam A) := by
      have heq : (A a k / A b k) / (A a l / A b l)
          = A a k * A b l / (A a l * A b k) := by
        field_simp [ne_of_gt (hA a l), ne_of_gt (hA b k), ne_of_gt (hA b l)]
      rwa [heq]
    exact (div_le_iff₀ (div_pos (hA a l) (hA b l))).1 hcross
  -- Take the supremum on the left and the infimum on the right.
  have hsup_le : M ≤ Real.exp (projDiam A) * m := by
    obtain ⟨l0, _, hl0⟩ := Finset.exists_mem_eq_inf'
      (s := Finset.univ) (H := Finset.univ_nonempty) (f := fun l => A a l / A b l)
    rw [hMdef, maxRatio]
    refine Finset.sup'_le Finset.univ_nonempty _ (fun k _ => ?_)
    have hk := hcmp k l0
    rw [hmdef, minRatio, hl0]
    exact hk
  have hexp : Real.exp (hilbertDist (fun k => A a k) (fun k => A b k))
      ≤ Real.exp (projDiam A) := by
    rw [exp_hilbertDist_eq (fun k => hA a k) (fun k => hA b k)]
    rw [div_le_iff₀ hmpos]
    exact hsup_le
  exact (Real.exp_le_exp.1 hexp)

/-- **Hilbert distance after normalising two rows by a positive vector.**  For
positive `z`, the normalised vectors `k ↦ A a k * z k / ∑ j, A a j * z j` and
the similarly normalised row `b` have Hilbert distance at most `projDiam A`.
The common factor `z k` cancels from the coordinatewise ratio, so this is the
row estimate in disguise. -/
theorem hilbertDist_normalized_le_projDiam {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 < A i j) (z : ι → ℝ) (hz : ∀ k, 0 < z k) (a b : ι) :
    hilbertDist
      (fun k => A a k * z k / (∑ j, A a j * z j))
      (fun k => A b k * z k / (∑ j, A b j * z j)) ≤ projDiam A := by
  set Sa := ∑ j, A a j * z j with hSa
  set Sb := ∑ j, A b j * z j with hSb
  have hSa_pos : 0 < Sa := Finset.sum_pos (fun j _ => mul_pos (hA a j) (hz j))
    Finset.univ_nonempty
  have hSb_pos : 0 < Sb := Finset.sum_pos (fun j _ => mul_pos (hA b j) (hz j))
    Finset.univ_nonempty
  set p : ι → ℝ := fun k => A a k * z k / Sa with hp
  set q : ι → ℝ := fun k => A b k * z k / Sb with hq
  have hp_pos : ∀ k, 0 < p k := by
    intro k; exact div_pos (mul_pos (hA a k) (hz k)) hSa_pos
  have hq_pos : ∀ k, 0 < q k := by
    intro k; exact div_pos (mul_pos (hA b k) (hz k)) hSb_pos
  -- pointwise comparison of the ratios
  have hcmp : ∀ k l, p k / q k ≤ Real.exp (projDiam A) * (p l / q l) := by
    intro k l
    have hcr := crossRatio_le_exp_projDiam hA a b k l
    have heq : (p k / q k) / (p l / q l) = crossRatio A a b k l := by
      unfold crossRatio
      simp only [hp, hq]
      field_simp [ne_of_gt hSa_pos, ne_of_gt hSb_pos, ne_of_gt (hz k), ne_of_gt (hz l),
        ne_of_gt (hA a k), ne_of_gt (hA a l), ne_of_gt (hA b k), ne_of_gt (hA b l)]
    have hratio : (p k / q k) / (p l / q l) ≤ Real.exp (projDiam A) := by
      rw [heq]; exact hcr
    exact (div_le_iff₀ (div_pos (hp_pos l) (hq_pos l))).1 hratio
  set M := maxRatio p q with hMdef
  set m := minRatio p q with hmdef
  have hMpos : 0 < M := maxRatio_pos hp_pos hq_pos
  have hmpos : 0 < m := minRatio_pos hp_pos hq_pos
  have hsup_le : M ≤ Real.exp (projDiam A) * m := by
    obtain ⟨l0, _, hl0⟩ := Finset.exists_mem_eq_inf'
      (s := Finset.univ) (H := Finset.univ_nonempty) (f := fun l => p l / q l)
    rw [hMdef, maxRatio]
    refine Finset.sup'_le Finset.univ_nonempty _ (fun k _ => ?_)
    have hk := hcmp k l0
    rw [hmdef, minRatio, hl0]
    exact hk
  have hexp : Real.exp (hilbertDist p q) ≤ Real.exp (projDiam A) := by
    rw [exp_hilbertDist_eq hp_pos hq_pos, div_le_iff₀ hmpos]
    exact hsup_le
  exact (Real.exp_le_exp.1 hexp)

/-! ## 2. The scalar total-variation estimate -/

/-- **Algebraic core of the total-variation bound.**  For `0 < m < M`,
`(M - 1) (1 - m) / (M - m) ≤ tanh (log (M / m) / 4)`.  Writing
`s = exp (log (M / m) / 2)` and using `tanh (x / 2) = (e^x - 1)/(e^x + 1)`,
the inequality is equivalent to `(m s - 1)² ≥ 0`. -/
theorem tanh_algebra {M m : ℝ} (hm : 0 < m) (hlt : m < M) :
    (M - 1) * (1 - m) / (M - m) ≤
      Real.tanh ((Real.log M - Real.log m) / 4) := by
  set a : ℝ := (Real.log M - Real.log m) / 2 with ha
  set s : ℝ := Real.exp a with hs
  have hMpos : 0 < M := lt_trans hm hlt
  have hlogdiv : Real.log M - Real.log m = Real.log (M / m) :=
    (Real.log_div (ne_of_gt hMpos) (ne_of_gt hm)).symm
  have hs_sq : s ^ 2 = M / m := by
    rw [hs, ha]
    have h2 : Real.exp ((Real.log M - Real.log m) / 2) ^ 2
        = Real.exp (2 * ((Real.log M - Real.log m) / 2)) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [h2]
    have h3 : 2 * ((Real.log M - Real.log m) / 2) = Real.log M - Real.log m := by ring
    rw [h3, hlogdiv, Real.exp_log (div_pos hMpos hm)]
  have hM_eq : M = m * s ^ 2 := by
    rw [hs_sq]
    field_simp [ne_of_gt hm]
  have htanh : Real.tanh ((Real.log M - Real.log m) / 4) = (s - 1) / (s + 1) := by
    have hx : (Real.log M - Real.log m) / 4 = a / 2 := by rw [ha]; ring
    rw [hx, Real.tanh_eq]
    set u : ℝ := Real.exp (a / 2) with hu
    have hu_pos : 0 < u := Real.exp_pos _
    have hu_sq : u ^ 2 = s := by
      rw [hu, hs, sq, ← Real.exp_add]
      congr 1
      ring
    rw [show Real.exp (-(a / 2)) = u⁻¹ by rw [hu, Real.exp_neg]]
    rw [← hu_sq]
    field_simp [ne_of_gt hu_pos]
  rw [htanh]
  have hden : 0 < M - m := sub_pos.2 hlt
  have hsp1 : 0 < s + 1 := by positivity
  rw [div_le_div_iff₀ hden hsp1]
  rw [hM_eq]
  nlinarith [sq_nonneg (m * s - 1)]

/-- **The minimum ratio is at most one** for two positive probability vectors. -/
theorem minRatio_le_one {p q : ι → ℝ} (hq : ∀ i, 0 < q i)
    (hsp : ∑ i, p i = 1) (hsq : ∑ i, q i = 1) :
    minRatio p q ≤ 1 := by
  have hle : ∀ i, minRatio p q * q i ≤ p i := by
    intro i
    have h := Finset.inf'_le (s := Finset.univ) (f := fun k => p k / q k) (Finset.mem_univ i)
    rw [minRatio]
    exact (le_div_iff₀ (hq i)).1 h
  calc minRatio p q = minRatio p q * 1 := by ring
    _ = minRatio p q * ∑ i, q i := by rw [hsq]
    _ = ∑ i, minRatio p q * q i := by rw [Finset.mul_sum]
    _ ≤ ∑ i, p i := Finset.sum_le_sum (fun i _ => hle i)
    _ = 1 := hsp

/-- **The maximum ratio is at least one** for two positive probability vectors. -/
theorem one_le_maxRatio {p q : ι → ℝ} (hq : ∀ i, 0 < q i)
    (hsp : ∑ i, p i = 1) (hsq : ∑ i, q i = 1) :
    1 ≤ maxRatio p q := by
  have hge : ∀ i, p i ≤ maxRatio p q * q i := by
    intro i
    have h := Finset.le_sup' (s := Finset.univ) (f := fun k => p k / q k) (Finset.mem_univ i)
    rw [maxRatio]
    exact (div_le_iff₀ (hq i)).1 h
  calc (1 : ℝ) = ∑ i, p i := hsp.symm
    _ ≤ ∑ i, maxRatio p q * q i := Finset.sum_le_sum (fun i _ => hge i)
    _ = maxRatio p q * ∑ i, q i := (Finset.mul_sum _ _ _).symm
    _ = maxRatio p q := by rw [hsq, mul_one]

/-- **Total-variation bound.**  For positive probability vectors `p q`,
`½ ∑ |p i - q i| ≤ tanh (hilbertDist p q / 4)`. -/
theorem half_l1_le_tanh {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i, p i = 1) (hsq : ∑ i, q i = 1) :
    (∑ i, |p i - q i|) / 2 ≤ Real.tanh (hilbertDist p q / 4) := by
  set M := maxRatio p q with hMdef
  set m := minRatio p q with hmdef
  have hMpos : 0 < M := maxRatio_pos hp hq
  have hmpos : 0 < m := minRatio_pos hp hq
  have hm1 : m ≤ 1 := minRatio_le_one hq hsp hsq
  have hM1 : 1 ≤ M := one_le_maxRatio hq hsp hsq
  rcases lt_or_eq_of_le (minRatio_le_maxRatio p q) with hlt | heq
  · -- `m < M`: the secant-line estimate
    have hsum_le : (∑ i, |p i - q i|) ≤ 2 * (M - 1) * (1 - m) / (M - m) := by
      have hpoint : ∀ i, |p i - q i| ≤
          q i * ((M - 1) * (p i / q i - m) + (1 - m) * (M - p i / q i)) / (M - m) := by
        intro i
        have hRlow : m ≤ p i / q i := by
          rw [hmdef, minRatio]
          exact Finset.inf'_le (s := Finset.univ) (f := fun k => p k / q k) (Finset.mem_univ i)
        have hRup : p i / q i ≤ M := by
          rw [hMdef, maxRatio]
          exact Finset.le_sup' (s := Finset.univ) (f := fun k => p k / q k) (Finset.mem_univ i)
        have hR1 : p i / q i ≤ M := hRup
        have hD : 0 < M - m := sub_pos.2 hlt
        have heq1 : (M - 1) * (p i / q i - m) + (1 - m) * (M - p i / q i)
            - (p i / q i - 1) * (M - m) = 2 * (1 - m) * (M - p i / q i) := by ring
        have heq2 : (M - 1) * (p i / q i - m) + (1 - m) * (M - p i / q i)
            - (1 - p i / q i) * (M - m) = 2 * (M - 1) * (p i / q i - m) := by ring
        have hE1 : 0 ≤ 2 * (1 - m) * (M - p i / q i) := by
          have : 0 ≤ M - p i / q i := by linarith
          positivity
        have hE2 : 0 ≤ 2 * (M - 1) * (p i / q i - m) := by
          have : 0 ≤ p i / q i - m := by linarith
          positivity
        have hup : p i / q i - 1 ≤
            ((M - 1) * (p i / q i - m) + (1 - m) * (M - p i / q i)) / (M - m) := by
          rw [le_div_iff₀ hD]
          linarith
        have hlow : 1 - p i / q i ≤
            ((M - 1) * (p i / q i - m) + (1 - m) * (M - p i / q i)) / (M - m) := by
          rw [le_div_iff₀ hD]
          linarith
        have habs : |p i / q i - 1| ≤
            ((M - 1) * (p i / q i - m) + (1 - m) * (M - p i / q i)) / (M - m) := by
          rw [abs_le]
          exact ⟨by linarith, by linarith⟩
        calc |p i - q i| = q i * |p i / q i - 1| := by
              rw [show p i - q i = q i * (p i / q i - 1) by field_simp [ne_of_gt (hq i)]]
              rw [abs_mul, abs_of_pos (hq i)]
          _ ≤ q i * (((M - 1) * (p i / q i - m) + (1 - m) * (M - p i / q i)) / (M - m)) :=
              mul_le_mul_of_nonneg_left habs (le_of_lt (hq i))
          _ = q i * ((M - 1) * (p i / q i - m) + (1 - m) * (M - p i / q i)) / (M - m) := by ring
      calc (∑ i, |p i - q i|)
          ≤ ∑ i, q i * ((M - 1) * (p i / q i - m) + (1 - m) * (M - p i / q i)) / (M - m) :=
            Finset.sum_le_sum (fun i _ => hpoint i)
        _ = ((M - 1) * (∑ i, q i * (p i / q i - m))
              + (1 - m) * (∑ i, q i * (M - p i / q i))) / (M - m) := by
            rw [← Finset.sum_div]
            congr 1
            calc ∑ i, q i * ((M - 1) * (p i / q i - m) + (1 - m) * (M - p i / q i))
                = ∑ i, (q i * ((M - 1) * (p i / q i - m))
                    + q i * ((1 - m) * (M - p i / q i))) := by
                  apply Finset.sum_congr rfl
                  intro i _; ring
              _ = ∑ i, q i * ((M - 1) * (p i / q i - m))
                    + ∑ i, q i * ((1 - m) * (M - p i / q i)) := Finset.sum_add_distrib
              _ = ∑ i, (M - 1) * (q i * (p i / q i - m))
                    + ∑ i, (1 - m) * (q i * (M - p i / q i)) := by
                  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
              _ = (M - 1) * ∑ i, q i * (p i / q i - m)
                    + (1 - m) * ∑ i, q i * (M - p i / q i) := by
                  rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ = 2 * (M - 1) * (1 - m) / (M - m) := by
            have h1 : ∑ i, q i * (p i / q i - m) = 1 - m := by
              have : ∀ i, q i * (p i / q i - m) = p i - m * q i := by
                intro i; field_simp [ne_of_gt (hq i)]
              calc ∑ i, q i * (p i / q i - m)
                  = ∑ i, (p i - m * q i) := by
                    apply Finset.sum_congr rfl
                    intro i _; exact this i
                _ = ∑ i, p i - ∑ i, m * q i := by
                    simpa only using (Finset.sum_sub_distrib (s := Finset.univ)
                      (f := fun i => p i) (g := fun i => m * q i))
                _ = 1 - m := by rw [hsp, ← Finset.mul_sum, hsq, mul_one]
            have h2 : ∑ i, q i * (M - p i / q i) = M - 1 := by
              have : ∀ i, q i * (M - p i / q i) = M * q i - p i := by
                intro i; field_simp [ne_of_gt (hq i)]
              calc ∑ i, q i * (M - p i / q i)
                  = ∑ i, (M * q i - p i) := by
                    apply Finset.sum_congr rfl
                    intro i _; exact this i
                _ = ∑ i, M * q i - ∑ i, p i := by
                    simpa only using (Finset.sum_sub_distrib (s := Finset.univ)
                      (f := fun i => M * q i) (g := fun i => p i))
                _ = M - 1 := by rw [hsp, ← Finset.mul_sum, hsq, mul_one]
            rw [h1, h2]; ring
    have htv : (∑ i, |p i - q i|) / 2 ≤ (M - 1) * (1 - m) / (M - m) := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      calc (∑ i, |p i - q i|) ≤ 2 * (M - 1) * (1 - m) / (M - m) := hsum_le
        _ = ((M - 1) * (1 - m) / (M - m)) * 2 := by ring
    have htanh : (M - 1) * (1 - m) / (M - m) ≤ Real.tanh (hilbertDist p q / 4) := by
      rw [hMdef, hmdef]
      have hδ : hilbertDist p q = Real.log M - Real.log m := by
        unfold hilbertDist; rw [hMdef, hmdef]
      rw [hδ]
      exact tanh_algebra hmpos hlt
    exact le_trans htv htanh
  · -- `m = M`: then `p = q`
    have hratio : ∀ i, p i / q i = M := by
      intro i
      have hlow : m ≤ p i / q i := by
        rw [hmdef, minRatio]
        exact Finset.inf'_le (s := Finset.univ) (f := fun k => p k / q k) (Finset.mem_univ i)
      have hup : p i / q i ≤ M := by
        rw [hMdef, maxRatio]
        exact Finset.le_sup' (s := Finset.univ) (f := fun k => p k / q k) (Finset.mem_univ i)
      have hMm : M = m := by rw [hMdef, hmdef]; exact heq.symm
      exact le_antisymm hup (by rw [hMm]; exact hlow)
    have hMone : M = 1 := by
      have hsum : ∑ i, p i = ∑ i, M * q i := by
        apply Finset.sum_congr rfl
        intro i _
        have := hratio i
        field_simp [ne_of_gt (hq i)] at this ⊢
        linarith
      have : (1 : ℝ) = M := by
        rw [← hsp, hsum, ← Finset.mul_sum, hsq, mul_one]
      linarith
    have hpq : p = q := by
      funext i
      have hpi : p i = M * q i :=
        (div_eq_iff (ne_of_gt (hq i))).1 (hratio i)
      rw [hMone, one_mul] at hpi
      exact hpi
    have hzero : (∑ i, |p i - q i|) / 2 = 0 := by
      rw [hpq]
      simp
    rw [hzero, hpq, hilbertDist_self hq]
    simp

/-- **Scalar contraction estimate.**  For positive probability vectors `p q`
and any real vector `h`,
`|∑ i, (p i - q i) * h i| ≤ tanh (hilbertDist p q / 4) * (max h - min h)`.
The proof shifts `h` by the midpoint of its range, applies the
total-variation bound and uses `|h i - c| ≤ (max h - min h)/2`. -/
theorem abs_sum_sub_mul_le_tanh {p q h : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i, p i = 1) (hsq : ∑ i, q i = 1) :
    |∑ i, (p i - q i) * h i| ≤
      Real.tanh (hilbertDist p q / 4) *
        (Finset.univ.sup' Finset.univ_nonempty h - Finset.univ.inf' Finset.univ_nonempty h) := by
  set Hmax := Finset.univ.sup' Finset.univ_nonempty h with hHmax
  set Hmin := Finset.univ.inf' Finset.univ_nonempty h with hHmin
  have hle : ∀ i, Hmin ≤ h i := by
    intro i; rw [hHmin]
    exact Finset.inf'_le (s := Finset.univ) (f := h) (Finset.mem_univ i)
  have hge : ∀ i, h i ≤ Hmax := by
    intro i; rw [hHmax]
    exact Finset.le_sup' (s := Finset.univ) (f := h) (Finset.mem_univ i)
  set c : ℝ := (Hmax + Hmin) / 2 with hc
  have hsum0 : ∑ i, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hsp, hsq, sub_self]
  have hshift : ∑ i, (p i - q i) * h i = ∑ i, (p i - q i) * (h i - c) := by
    have hcalc : ∑ i, (p i - q i) * (h i - c)
        = ∑ i, (p i - q i) * h i - c * ∑ i, (p i - q i) := by
      calc ∑ i, (p i - q i) * (h i - c)
          = ∑ i, ((p i - q i) * h i - (p i - q i) * c) := by
              apply Finset.sum_congr rfl
              intro i _; ring
        _ = ∑ i, (p i - q i) * h i - ∑ i, (p i - q i) * c := by
              simpa only using (Finset.sum_sub_distrib (s := Finset.univ)
                (f := fun i => (p i - q i) * h i) (g := fun i => (p i - q i) * c))
        _ = ∑ i, (p i - q i) * h i - c * ∑ i, (p i - q i) := by
              rw [← Finset.sum_mul, mul_comm]
    rw [hcalc, hsum0, mul_zero, sub_zero]
  have hpoint : ∀ i, |h i - c| ≤ (Hmax - Hmin) / 2 := by
    intro i
    rw [abs_le]
    constructor <;> linarith [hge i, hle i]
  have hstep : |∑ i, (p i - q i) * (h i - c)| ≤
      ((Hmax - Hmin) / 2) * ∑ i, |p i - q i| := by
    calc |∑ i, (p i - q i) * (h i - c)|
        ≤ ∑ i, |(p i - q i) * (h i - c)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |p i - q i| * ((Hmax - Hmin) / 2) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hpoint i) (abs_nonneg _)
      _ = ((Hmax - Hmin) / 2) * ∑ i, |p i - q i| := by
          rw [← Finset.sum_mul, mul_comm]
  have hrange_nonneg : 0 ≤ Hmax - Hmin := by linarith [hge (Classical.arbitrary ι), hle (Classical.arbitrary ι)]
  have htv := half_l1_le_tanh hp hq hsp hsq
  calc |∑ i, (p i - q i) * h i|
      = |∑ i, (p i - q i) * (h i - c)| := by rw [hshift]
    _ ≤ ((Hmax - Hmin) / 2) * ∑ i, |p i - q i| := hstep
    _ = (Hmax - Hmin) * ((∑ i, |p i - q i|) / 2) := by ring
    _ ≤ (Hmax - Hmin) * Real.tanh (hilbertDist p q / 4) :=
        mul_le_mul_of_nonneg_left htv hrange_nonneg
    _ = Real.tanh (hilbertDist p q / 4) * (Hmax - Hmin) := by ring

end Birkhoff

end

end QuantumComplexityTheory.Shallow2DBoundary
