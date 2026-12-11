/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.KLNonneg
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# Pinsker's inequality for finite real distributions

**Pinsker's inequality (`pinsker`).** If `p` and `q` are nonnegative real functions on a finite
type, both sum to `1`, and `p` is supported inside `q`, then
`2 * tvd p q ^ 2 ≤ klDiv p q`, with `tvd p q = (1 / 2) ∑ x, |p x - q x|` (`Basic.lean`) and
`klDiv p q = ∑ x, p x * log (p x / q x)` (`MultiplicativeToKL.lean`).

**Method.**

* The two-point case (`pinskerGap_nonneg`). For `0 < v < 1` and `0 ≤ u ≤ 1`, the gap
  `D (u ‖ v) - 2 (u - v) ^ 2` of the two-point laws `(u, 1 - u)` and `(v, 1 - v)` is `0` at
  `u = v`. Its derivative is increasing on `(0, 1)`, because the derivative of that derivative is
  `(2x - 1) ^ 2 / (x (1 - x)) ≥ 0`; and the derivative vanishes at `u = v`. So the gap decreases on
  `(0, v]` and increases on `[v, 1)`, and is at least `0` everywhere on `[0, 1]`.
* Coarsening (`pinsker`). Split the type into `E = {x | q x < p x}` and its complement. On each
  block, the log-sum inequality (`klDiv_block_ge`, which follows from `klDiv_nonneg`) gives
  `P log (P / Q) ≤ ∑_{x ∈ E} p x log (p x / q x)`. The two-block law `(P, 1 - P)`, `(Q, 1 - Q)`
  has total variation distance `P - Q = tvd p q`.

The instance numbers of item P9.54 (the conditional mutual information of the `1 × 24` chain) are
not computed here; they are recomputed by a probe script.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.FinitePinsker

open scoped BigOperators
open Set

noncomputable section

variable {ι : Type*} [Fintype ι]

/-! ### The two-point case -/

/-- The gap `D (u ‖ v) - 2 (u - v) ^ 2` of the two-point Pinsker inequality, as a function of `u`.
With Mathlib's convention `log 0 = 0`, the values at `u = 0` and `u = 1` are the limits of the
interior. -/
noncomputable def pinskerGap (v u : ℝ) : ℝ :=
  u * Real.log u - u * Real.log v + ((1 - u) * Real.log (1 - u) - (1 - u) * Real.log (1 - v))
    - 2 * (u - v) ^ 2

/-- The derivative of `pinskerGap v`. -/
noncomputable def pinskerGapDeriv (v u : ℝ) : ℝ :=
  Real.log u - Real.log v - Real.log (1 - u) + Real.log (1 - v) - 4 * (u - v)

lemma pinskerGap_self (v : ℝ) : pinskerGap v v = 0 := by
  simp [pinskerGap]

lemma pinskerGapDeriv_self (v : ℝ) : pinskerGapDeriv v v = 0 := by
  simp [pinskerGapDeriv]

/-- The gap at `u = 0` is the gap at `u = 1` for the reflected point `1 - v`. -/
lemma pinskerGap_zero (v : ℝ) : pinskerGap v 0 = pinskerGap (1 - v) 1 := by
  simp [pinskerGap]

/-- The derivative of `u ↦ (1 - u) * log (1 - u)` is `-(log (1 - u) + 1)`. -/
lemma hasDerivAt_one_sub_mul_log {x : ℝ} (hx : 1 - x ≠ 0) :
    HasDerivAt (fun y => (1 - y) * Real.log (1 - y)) (-(Real.log (1 - x) + 1)) x := by
  have hc : HasDerivAt (fun y => 1 - y) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  refine HasDerivAt.congr_deriv ((Real.hasDerivAt_mul_log hx).comp x hc) ?_
  ring

/-- The derivative of `u ↦ log (1 - u)` is `-(1 - u)⁻¹`. -/
lemma hasDerivAt_one_sub_log {x : ℝ} (hx : 1 - x ≠ 0) :
    HasDerivAt (fun y => Real.log (1 - y)) (-((1 - x)⁻¹)) x := by
  have hc : HasDerivAt (fun y => 1 - y) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  refine HasDerivAt.congr_deriv ((Real.hasDerivAt_log hx).comp x hc) ?_
  ring

lemma continuous_pinskerGap (v : ℝ) : Continuous (pinskerGap v) := by
  unfold pinskerGap
  exact (((Real.continuous_mul_log.sub (continuous_id.mul continuous_const)).add
    ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).sub
      ((continuous_const.sub continuous_id).mul continuous_const))).sub
    (((continuous_id.sub continuous_const).pow 2).const_mul 2))

lemma hasDerivAt_pinskerGap {v x : ℝ} (hx : x ≠ 0) (hx1 : 1 - x ≠ 0) :
    HasDerivAt (pinskerGap v) (pinskerGapDeriv v x) x := by
  have h1 : HasDerivAt (fun y => y * Real.log y) (Real.log x + 1) x := Real.hasDerivAt_mul_log hx
  have h3 := (hasDerivAt_id x).mul_const (Real.log v)
  have hc : HasDerivAt (fun y => 1 - y) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have h4 := hc.mul_const (Real.log (1 - v))
  have h5 := (((hasDerivAt_id x).sub (hasDerivAt_const x v)).pow 2).const_mul 2
  have hcomp := (((h1.sub h3).add ((hasDerivAt_one_sub_mul_log hx1).sub h4)).sub h5)
  refine HasDerivAt.congr_deriv hcomp ?_
  show _ = pinskerGapDeriv v x
  simp only [pinskerGapDeriv, Pi.sub_apply, id_eq]
  ring

lemma hasDerivAt_pinskerGapDeriv {v x : ℝ} (hx : x ≠ 0) (hx1 : 1 - x ≠ 0) :
    HasDerivAt (pinskerGapDeriv v) (x⁻¹ + (1 - x)⁻¹ - 4) x := by
  have h1 : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log hx
  have h3 := ((hasDerivAt_id x).sub (hasDerivAt_const x v)).const_mul 4
  have hcomp := (((h1.sub (hasDerivAt_const x (Real.log v))).sub (hasDerivAt_one_sub_log hx1)).add
      (hasDerivAt_const x (Real.log (1 - v)))).sub h3
  refine HasDerivAt.congr_deriv hcomp ?_
  ring

lemma deriv_pinskerGap_eq {v x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    deriv (pinskerGap v) x = pinskerGapDeriv v x :=
  (hasDerivAt_pinskerGap (ne_of_gt hx0) (sub_ne_zero.mpr hx1.ne')).deriv

lemma deriv_pinskerGapDeriv_eq {v x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    deriv (pinskerGapDeriv v) x = x⁻¹ + (1 - x)⁻¹ - 4 :=
  (hasDerivAt_pinskerGapDeriv (ne_of_gt hx0) (sub_ne_zero.mpr hx1.ne')).deriv

/-- The second derivative of the gap is a square divided by `x (1 - x)`. -/
lemma second_deriv_nonneg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 ≤ x⁻¹ + (1 - x)⁻¹ - 4 := by
  have h : (x:ℝ)⁻¹ + (1 - x)⁻¹ - 4 = (2 * x - 1) ^ 2 / (x * (1 - x)) := by
    field_simp
    ring
  rw [h]
  positivity

/-- The derivative of the gap is increasing on `(0, 1)`. -/
lemma monotoneOn_pinskerGapDeriv (v : ℝ) : MonotoneOn (pinskerGapDeriv v) (Ioo 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
  · show ContinuousOn
      (fun x => Real.log x - Real.log v - Real.log (1 - x) + Real.log (1 - v) - 4 * (x - v))
      (Ioo 0 1)
    intro x hx
    have h1 : ContinuousAt (fun y => Real.log y) x := Real.continuousAt_log (ne_of_gt hx.1)
    have h2 : ContinuousAt (fun y => Real.log (1 - y)) x :=
      (Real.continuousAt_log (sub_ne_zero.mpr hx.2.ne')).comp
        ((continuousAt_const (x := x) (y := (1 : ℝ))).sub continuousAt_id)
    exact (((h1.sub (continuousAt_const (x := x) (y := Real.log v))).sub h2).add
      (continuousAt_const (x := x) (y := Real.log (1 - v)))).continuousWithinAt.sub
      ((continuousAt_id.sub (continuousAt_const (x := x) (y := v))).const_mul 4).continuousWithinAt
  · show DifferentiableOn ℝ
      (fun x => Real.log x - Real.log v - Real.log (1 - x) + Real.log (1 - v) - 4 * (x - v))
      (interior (Ioo 0 1))
    rw [interior_Ioo]
    intro x hx
    have h1 : DifferentiableAt ℝ (fun y => Real.log y) x := Real.differentiableAt_log (ne_of_gt hx.1)
    have h2 : DifferentiableAt ℝ (fun y => Real.log (1 - y)) x :=
      (Real.differentiableAt_log (sub_ne_zero.mpr hx.2.ne')).comp x
        ((differentiableAt_const (x := x) (1 : ℝ)).sub differentiableAt_id)
    exact (((h1.sub (differentiableAt_const (x := x) (Real.log v))).sub h2).add
      (differentiableAt_const (x := x) (Real.log (1 - v)))).sub
      ((differentiableAt_id.sub (differentiableAt_const (x := x) v)).const_mul 4) |>.differentiableWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [deriv_pinskerGapDeriv_eq hx.1 hx.2]
    exact second_deriv_nonneg hx.1 hx.2

/-- On `[v, 1]` the gap is increasing, so it is at least its value `0` at `v`. -/
lemma pinskerGap_nonneg_of_le {v u : ℝ} (hv0 : 0 < v) (hv1 : v < 1) (hvu : v ≤ u) (hu1 : u ≤ 1) :
    0 ≤ pinskerGap v u := by
  have hmono : MonotoneOn (pinskerGap v) (Icc v 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc v 1) (continuous_pinskerGap v).continuousOn ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hmem := mem_Ioo.mp hx
      exact (hasDerivAt_pinskerGap (ne_of_gt (lt_trans hv0 hmem.1)) (sub_ne_zero.mpr hmem.2.ne')).differentiableAt
        |>.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hmem := mem_Ioo.mp hx
      rw [deriv_pinskerGap_eq (lt_trans hv0 hmem.1) hmem.2]
      have h2 := monotoneOn_pinskerGapDeriv v (mem_Ioo.mpr ⟨hv0, hv1⟩)
        (mem_Ioo.mpr ⟨lt_trans hv0 hmem.1, hmem.2⟩)
        hmem.1.le
      rw [pinskerGapDeriv_self] at h2
      exact h2
  have h := hmono (mem_Icc.mpr ⟨le_refl v, le_of_lt hv1⟩) (mem_Icc.mpr ⟨hvu, hu1⟩) hvu
  rw [pinskerGap_self] at h
  exact h

/-- **The two-point Pinsker inequality.** -/
lemma pinskerGap_nonneg {v u : ℝ} (hv0 : 0 < v) (hv1 : v < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ pinskerGap v u := by
  rcases lt_or_ge u v with h | h
  · have hanti : AntitoneOn (pinskerGap v) (Ioc 0 v) := by
      have hmono : MonotoneOn (fun x => -pinskerGap v x) (Ioc 0 v) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 v)
          (continuous_pinskerGap v).neg.continuousOn ?_ ?_
        · intro x hx
          rw [interior_Ioc] at hx
          have hmem := mem_Ioo.mp hx
          exact (hasDerivAt_pinskerGap (ne_of_gt hmem.1)
            (sub_ne_zero.mpr (lt_of_lt_of_le hmem.2 hv1.le).ne')).neg
            |>.differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ioc] at hx
          have hmem := mem_Ioo.mp hx
          have hder : HasDerivAt (fun y => -pinskerGap v y) (-(pinskerGapDeriv v x)) x :=
            (hasDerivAt_pinskerGap (ne_of_gt hmem.1)
              (sub_ne_zero.mpr (lt_of_lt_of_le hmem.2 hv1.le).ne')).neg
          rw [hder.deriv]
          have h2 := monotoneOn_pinskerGapDeriv v (mem_Ioo.mpr ⟨hmem.1, lt_of_lt_of_le hmem.2 hv1.le⟩)
            (mem_Ioo.mpr ⟨hv0, hv1⟩) hmem.2.le
          rw [pinskerGapDeriv_self] at h2
          exact neg_nonneg.mpr h2
      intro a ha b hb hab
      exact neg_le_neg_iff.mp (hmono ha hb hab)
    by_cases huv : u = v
    · rw [huv, pinskerGap_self]
    · by_cases hu0' : 0 < u
      · have hres := hanti (mem_Ioc.mpr ⟨hu0', h.le⟩) (mem_Ioc.mpr ⟨hv0, le_refl v⟩) h.le
        rw [pinskerGap_self] at hres
        exact hres
      · have hu : u = 0 := le_antisymm (not_lt.mp hu0') hu0
        rw [hu, pinskerGap_zero]
        exact pinskerGap_nonneg_of_le (by linarith) (by linarith) (by linarith) (le_refl 1)
  · exact pinskerGap_nonneg_of_le hv0 hv1 h hu1

/-! ### The two-point laws -/

/-- The two-point law that gives `true` with probability `u`. -/
def bern (u : ℝ) : Bool → ℝ := fun b => if b then u else 1 - u

lemma klDiv_bern {u v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    klDiv (bern u) (bern v) = pinskerGap v u + 2 * (u - v) ^ 2 := by
  unfold klDiv bern pinskerGap
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
  rcases eq_or_lt_of_le hu0 with h | h
  · subst h
    simp
  · rcases eq_or_lt_of_le hu1 with h1 | h1
    · subst h1
      simp
    · rw [Real.log_div (ne_of_gt h) hv0.ne',
        Real.log_div (sub_ne_zero.mpr (by linarith)) (sub_ne_zero.mpr hv1.ne')]
      ring

/-- `klDiv` of the two-point laws, through the gap. -/
lemma two_mul_sq_le_klDiv_bern {u v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    2 * (u - v) ^ 2 ≤ klDiv (bern u) (bern v) := by
  rw [klDiv_bern hv0 hv1 hu0 hu1]
  linarith [pinskerGap_nonneg hv0 hv1 hu0 hu1]

/-! ### Coarsening -/

/-- **The log-sum inequality for one block.** On a finite block `s`, with `a` supported inside
`b` on `s`, the relative entropy of the block sums is at most the relative entropy of the block. -/
lemma klDiv_block_ge {a b : ι → ℝ} (s : Finset ι) (ha : ∀ x ∈ s, 0 ≤ a x)
    (hb : ∀ x ∈ s, 0 ≤ b x) (hsup : ∀ x ∈ s, a x ≠ 0 → 0 < b x) :
    (∑ x ∈ s, a x) * Real.log ((∑ x ∈ s, a x) / (∑ x ∈ s, b x)) ≤
      ∑ x ∈ s, a x * Real.log (a x / b x) := by
  classical
  by_cases hA : ∑ x ∈ s, a x = 0
  · have hz : ∀ x ∈ s, a x = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg ha] at hA
      exact hA
    have hz' : ∀ x ∈ s, a x * Real.log (a x / b x) = 0 := fun x hx => by rw [hz x hx]; simp
    rw [hA, Finset.sum_congr rfl hz']
    simp
  · set A := ∑ x ∈ s, a x with hAdef
    set B := ∑ x ∈ s, b x with hBdef
    have hAne : A ≠ 0 := fun h => hA h
    have hA0 : 0 < A := lt_of_le_of_ne (Finset.sum_nonneg ha) (Ne.symm hAne)
    obtain ⟨x₀, hx₀0, hx₀⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (show ∑ x ∈ s, a x ≠ 0 from hA)
    have hb0 : 0 < b x₀ := hsup x₀ hx₀0 hx₀
    have hB0 : 0 < B := by
      refine lt_of_le_of_ne (Finset.sum_nonneg hb) ?_
      intro h0
      have h0' : (∑ x ∈ s, b x) = 0 := h0.symm
      have hb0' : b x₀ = 0 := (Finset.sum_eq_zero_iff_of_nonneg hb).mp h0' x₀ hx₀0
      exact hb0.ne' hb0'
    -- the normalised block laws
    have hsA : (∑ x ∈ s, a x / A) = 1 := by
      rw [← Finset.sum_div, div_self hAne]
    have hsB : (∑ x ∈ s, b x / B) = 1 := by
      rw [← Finset.sum_div, div_self hB0.ne']
    have hsA' : (∑ x, if x ∈ s then a x / A else 0) = 1 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact hsA
    have hsB' : (∑ x, if x ∈ s then b x / B else 0) = 1 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact hsB
    have hnnA : ∀ x, 0 ≤ if x ∈ s then a x / A else 0 := by
      intro x
      by_cases hx : x ∈ s
      · rw [ite_eq_left hx]
        exact div_nonneg (ha x hx) hA0.le
      · rw [ite_eq_right hx]
    have hnnB : ∀ x, 0 ≤ if x ∈ s then b x / B else 0 := by
      intro x
      by_cases hx : x ∈ s
      · rw [ite_eq_left hx]
        exact div_nonneg (hb x hx) hB0.le
      · rw [ite_eq_right hx]
    have hsup' : ∀ x, (if x ∈ s then a x / A else 0) ≠ 0 →
        0 < if x ∈ s then b x / B else 0 := by
      intro x hx
      by_cases hx' : x ∈ s
      · rw [ite_eq_left hx'] at hx ⊢
        have hxa : a x ≠ 0 := by
          intro h0
          rw [h0] at hx
          exact hx (by simp)
        exact div_pos (hsup x hx' hxa) hB0
      · exact (hx (ite_eq_right hx')).elim
    have hkl := klDiv_nonneg hnnA hnnB hsup' hsA' hsB'
    -- the summands of the normalised divergence
    have hterm : ∀ x ∈ s, (a x / A) * Real.log ((a x / A) / (b x / B))
        = (a x / A) * (Real.log (a x / b x) - Real.log (A / B)) := by
      intro x hx
      by_cases hxa : a x = 0
      · simp [hxa]
      · have hbpos : b x ≠ 0 := ne_of_gt (hsup x hx hxa)
        have hratio : (a x / A) / (b x / B) = (a x / b x) / (A / B) := by
          field_simp
        rw [hratio, Real.log_div (div_ne_zero hxa hbpos) (div_ne_zero hAne hB0.ne')]
    have hstep : ∀ x, (if x ∈ s then a x / A else 0)
          * Real.log ((if x ∈ s then a x / A else 0) / (if x ∈ s then b x / B else 0))
        = if x ∈ s then (a x / A) * Real.log ((a x / A) / (b x / B)) else 0 := by
      intro x
      by_cases hx : x ∈ s <;> simp [hx]
    have hcalc : (∑ x ∈ s, (a x / A) * (Real.log (a x / b x) - Real.log (A / B)))
        = (∑ x ∈ s, a x * Real.log (a x / b x)) / A - Real.log (A / B) := by
      rw [Finset.sum_congr rfl (fun x _ => mul_sub (a x / A) _ _), Finset.sum_sub_distrib,
        Finset.sum_congr rfl (fun x _ => div_mul_eq_mul_div (a x) A _), ← Finset.sum_div,
        ← Finset.sum_mul, hsA, one_mul]
    rw [klDiv] at hkl
    rw [Finset.sum_congr rfl (fun x _ => hstep x), Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_congr rfl hterm, hcalc] at hkl
    have h2 : A * Real.log (A / B) ≤ A * ((∑ x ∈ s, a x * Real.log (a x / b x)) / A) :=
      mul_le_mul_of_nonneg_left (by linarith) hA0.le
    have hcancel : A * ((∑ x ∈ s, a x * Real.log (a x / b x)) / A) = ∑ x ∈ s, a x * Real.log (a x / b x) := by
      field_simp
    rw [hcancel] at h2
    exact h2

/-- **Pinsker's inequality for finite real distributions.** If `p`, `q` are nonnegative, both sum
to `1`, and `p` is supported inside `q`, then `2 * tvd p q ^ 2 ≤ klDiv p q`. -/
theorem pinsker {p q : ι → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hsup : ∀ x, p x ≠ 0 → 0 < q x) (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    2 * tvd p q ^ 2 ≤ klDiv p q := by
  classical
  set E := Finset.univ.filter (fun x => q x < p x) with hEdef
  set Ec := Finset.univ.filter (fun x => ¬ q x < p x) with hEcdef
  have hsplit : ∀ f : ι → ℝ, ((∑ x ∈ E, f x) + ∑ x ∈ Ec, f x) = ∑ x, f x :=
    fun f => Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => q x < p x) f
  have hE : ∀ x ∈ E, 0 ≤ p x - q x := fun x hx => sub_nonneg.mpr (Finset.mem_filter.mp hx).2.le
  have hEc : ∀ x ∈ Ec, 0 ≤ q x - p x := fun x hx => sub_nonneg.mpr (not_lt.mp (Finset.mem_filter.mp hx).2)
  have hzero : (∑ x ∈ E, (p x - q x)) + (∑ x ∈ Ec, (p x - q x)) = 0 := by
    rw [hsplit, Finset.sum_sub_distrib, hp1, hq1, sub_self]
  set d := ∑ x ∈ E, (p x - q x) with hddef
  have hdEc : ∑ x ∈ Ec, (p x - q x) = -d := by linarith
  have hd0 : 0 ≤ d := Finset.sum_nonneg hE
  -- the total variation distance is `d`
  have htvd : tvd p q = d := by
    unfold tvd
    have h1 : ∑ x ∈ E, |p x - q x| = d := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      exact abs_of_nonneg (hE x hx)
    have h2 : ∑ x ∈ Ec, |p x - q x| = d := by
      have hs : ∑ x ∈ Ec, |p x - q x| = ∑ x ∈ Ec, -(p x - q x) := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [abs_sub_comm, neg_sub]
        exact abs_of_nonneg (hEc x hx)
      rw [hs, Finset.sum_neg_distrib, hdEc, neg_neg]
    rw [← hsplit (fun x => |p x - q x|), h1, h2]
    ring
  by_cases hEne : E.Nonempty
  · rcases hEne with ⟨x₀, hx₀⟩
    have hx₀lt : q x₀ < p x₀ := (Finset.mem_filter.mp hx₀).2
    have hdpos : 0 < d := Finset.sum_pos' hE ⟨x₀, hx₀, sub_pos.mpr hx₀lt⟩
    set P := ∑ x ∈ E, p x with hPdef
    set Q := ∑ x ∈ E, q x with hQdef
    set Pc := ∑ x ∈ Ec, p x with hPcdef
    set Qc := ∑ x ∈ Ec, q x with hQcdef
    have hPQ : P - Q = d := by
      rw [← Finset.sum_sub_distrib]
    have hP1 : P + Pc = 1 := by rw [hPdef, hPcdef, hsplit (fun x => p x), hp1]
    have hQ1 : Q + Qc = 1 := by rw [hQdef, hQcdef, hsplit (fun x => q x), hq1]
    have hQ0 : 0 < Q := by
      by_contra hQn
      have hQ0' : Q = 0 := le_antisymm (not_lt.mp hQn) (Finset.sum_nonneg (fun x _ => hq0 x))
      have hqx : q x₀ = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x (_ : x ∈ E) => hq0 x)).mp
        (show ∑ x ∈ E, q x = 0 from hQ0') x₀ hx₀
      have hpx : p x₀ ≠ 0 := by
        intro h
        rw [h, hqx] at hx₀lt
        exact lt_irrefl 0 hx₀lt
      have hcontra := hsup x₀ hpx
      rw [hqx] at hcontra
      simp at hcontra
    have hP1' : P ≤ 1 := by
      have hsub : (∑ x ∈ E, p x) ≤ ∑ x, p x :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun x _ => Finset.mem_univ x) (fun x _ _ => hp0 x)
      rw [hp1] at hsub
      exact hsub
    have hQlt : Q < 1 := by linarith
    have hbE := klDiv_block_ge E (fun x hx => hp0 x) (fun x hx => hq0 x) (fun x hx => hsup x)
    have hbEc := klDiv_block_ge Ec (fun x hx => hp0 x) (fun x hx => hq0 x) (fun x hx => hsup x)
    have hbern : klDiv (bern P) (bern Q) ≤ klDiv p q := by
      unfold klDiv bern
      simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
      have hPc : 1 - P = Pc := by linarith
      have hQc : 1 - Q = Qc := by linarith
      rw [hPc, hQc, ← hsplit (fun x => p x * Real.log (p x / q x))]
      linarith
    have htwo := two_mul_sq_le_klDiv_bern hQ0 hQlt (Finset.sum_nonneg (fun x _ => hp0 x)) hP1'
    rw [htvd, ← hPQ]
    linarith
  · have hd0' : d = 0 := by
      rw [hddef, Finset.not_nonempty_iff_eq_empty.mp hEne, Finset.sum_empty]
    rw [htvd, hd0']
    refine le_trans (by simp) (klDiv_nonneg hp0 hq0 hsup hp1 hq1)

end

end QuantumComplexityTheory.Shallow2DBoundary.FinitePinsker
