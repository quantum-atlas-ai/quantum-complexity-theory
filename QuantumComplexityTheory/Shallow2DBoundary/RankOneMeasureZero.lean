/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.MinorCriterion
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Basic

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!

# P9.81, the rank-one parameter set is a proper algebraic subset with empty interior (partial)

Source: `RANK1-COMPLEXITY-P23.md` §6 (proposition P26-6.1; inventory: P9.81). For a fixed cut `S`
with `0 < |S| < n`, the set of gate parameters on which the cut matrix has rank one is a **proper
real algebraic subset** of the parameter space, hence has empty interior (and, by the standard
theorem, Lebesgue measure zero).

**What is formalised (minimal model).** The parameter space is `ℝ^m` and the entries of the cut
matrix are multivariate polynomials `M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ)` evaluated
at a parameter point. Then:

* `poly_zero_on_ball`: a multivariate polynomial that vanishes on a nonempty open ball vanishes
  everywhere (the analytic input; a polynomial restricted to a line has infinitely many roots);
* `rank_le_one_iff_minors_eval`: on the evaluated matrix, `rank ≤ 1` is equivalent to the vanishing
  of all `2 × 2` minors (quoted from the complete P9.60 module);
* `minorSet`: the set where all minors vanish is the real algebraic subset defined by the minor
  polynomials; `minorSet_proper` shows it is proper as soon as some parameter point has rank `≥ 2`;
* `minorSet_interior_empty`: under the same hypothesis its interior is empty;
* `rankOne_emptyInterior_and_properAlgebraic`: the genuine rank-one parameter set (rank `= 1`) has
  empty interior and is contained in the proper algebraic set.

**Not formalised.** The Lebesgue-measure-zero statement (the standard consequence of being a proper
algebraic subset), so the item is recorded as **partial**.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.RankOneMeasureZero

open scoped Matrix BigOperators
open MvPolynomial

noncomputable section

variable {m a b : ℕ}

/-- Evaluation of a complex multivariate polynomial at a real parameter point. -/
def evalAt (p : Fin m → ℝ) (f : MvPolynomial (Fin m) ℂ) : ℂ :=
  MvPolynomial.eval (fun i => (p i : ℂ)) f

/-- The evaluated cut matrix at a parameter point. -/
def polyMat (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ)) (p : Fin m → ℝ) :
    Matrix (Fin a) (Fin b) ℂ :=
  M.map (evalAt p)

/-- The `2 × 2` minor of a polynomial matrix on rows `i, k` and columns `j, l`. -/
def minor (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (i k : Fin a) (j l : Fin b) : MvPolynomial (Fin m) ℂ :=
  M i j * M k l - M i l * M k j

/-- Composition of a multivariate polynomial with a family of univariate polynomials, evaluated at
`t`, is the evaluation at the parameter point `t ↦ g i t`. -/
lemma eval_poly_comp (t : ℂ) (g : Fin m → Polynomial ℂ) (f : MvPolynomial (Fin m) ℂ) :
    Polynomial.eval t (MvPolynomial.eval₂ Polynomial.C g f) =
      MvPolynomial.eval (fun i => Polynomial.eval t (g i)) f := by
  have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) (Polynomial.C) g f
  have hcomp : (Polynomial.evalRingHom t).comp (Polynomial.C) = RingHom.id ℂ := by
    ext r
    simp
  rw [hcomp] at h
  rw [MvPolynomial.eval₂_id] at h
  exact h

/-- **A polynomial vanishing on an open ball vanishes everywhere.** -/
lemma poly_zero_on_ball {f : MvPolynomial (Fin m) ℂ} {u : Fin m → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hball : ∀ p : Fin m → ℝ, dist p u < ε → evalAt p f = 0) :
    ∀ p : Fin m → ℝ, evalAt p f = 0 := by
  intro v
  set g : Fin m → Polynomial ℂ := fun i =>
    Polynomial.C ((u i : ℂ)) + Polynomial.X * Polynomial.C (((v i : ℂ)) - ((u i : ℂ))) with hg
  set q : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C g f with hq
  set δ : ℝ := ε / (2 * (‖v - u‖ + 1)) with hδdef
  have hden : (0 : ℝ) < 2 * (‖v - u‖ + 1) := by positivity
  have hδ : 0 < δ := by
    rw [hδdef]
    exact div_pos hε hden
  have hline : ∀ t : ℝ, (fun i => u i + t * (v i - u i)) - u = t • (v - u) := by
    intro t
    funext i
    show u i + t * (v i - u i) - u i = t * (v i - u i)
    ring
  have hnear : ∀ t : ℝ, |t| < δ →
      dist (fun i => u i + t * (v i - u i)) u < ε := by
    intro t ht
    have hnorm : dist (fun i => u i + t * (v i - u i)) u = |t| * ‖v - u‖ := by
      rw [dist_eq_norm, hline, norm_smul, Real.norm_eq_abs]
    have h2 : δ * (‖v - u‖ + 1) = ε / 2 := by
      rw [hδdef]
      field_simp
    have hbound : |t| * ‖v - u‖ < ε := by
      calc |t| * ‖v - u‖ ≤ |t| * (‖v - u‖ + 1) := by
            exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
        _ < δ * (‖v - u‖ + 1) := by
            exact mul_lt_mul_of_pos_right ht (by linarith : (0 : ℝ) < ‖v - u‖ + 1)
        _ = ε / 2 := h2
        _ < ε := by linarith
    rw [hnorm]
    exact hbound
  have hroot : ∀ t : ℝ, |t| < δ → q.IsRoot (t : ℂ) := by
    intro t ht
    rw [Polynomial.IsRoot, hq, eval_poly_comp]
    have hgval : (fun i => Polynomial.eval (t : ℂ) (g i)) =
        fun i => (((u i + t * (v i - u i) : ℝ)) : ℂ) := by
      funext i
      simp [hg]
    rw [hgval]
    exact hball _ (hnear t ht)
  have hinf : Set.Infinite {x : ℂ | q.IsRoot x} := by
    have himg : Set.Infinite ((fun t : ℝ => (t : ℂ)) '' Set.Ioo (-δ) δ) :=
      (Set.infinite_image_iff (fun x _ y _ hxy => by exact_mod_cast hxy)).2
        (Set.Ioo_infinite (by linarith : -δ < δ))
    refine himg.mono ?_
    rintro x ⟨t, ht, rfl⟩
    exact hroot t (by
      rw [Set.mem_Ioo] at ht
      exact abs_lt.mpr ht)
  have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q hinf
  have heval : Polynomial.eval (1 : ℂ) q = evalAt v f := by
    rw [hq, eval_poly_comp]
    have hgval : (fun i => Polynomial.eval (1 : ℂ) (g i)) = fun i => (v i : ℂ) := by
      funext i
      simp [hg]
    rw [hgval]
    rfl
  rw [hq0] at heval
  simpa using heval.symm

/-- **The minor criterion on the evaluated matrix**: `rank ≤ 1` iff all `2 × 2` minors vanish. -/
theorem rank_le_one_iff_minors_eval (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (p : Fin m → ℝ) :
    (polyMat M p).rank ≤ 1 ↔ ∀ i k j l, evalAt p (minor M i k j l) = 0 := by
  rw [QuantumComplexityTheory.Shallow2DBoundary.rank_le_one_iff_minors]
  constructor
  · intro h i k j l
    have hh := h i j k l
    have hh' : evalAt p (M i j) * evalAt p (M k l) =
        evalAt p (M i l) * evalAt p (M k j) := by
      simpa only [polyMat, Matrix.map_apply] using hh
    have h1 : evalAt p (minor M i k j l) =
        evalAt p (M i j) * evalAt p (M k l) - evalAt p (M i l) * evalAt p (M k j) := by
      simp [minor, evalAt, MvPolynomial.eval_sub, MvPolynomial.eval_mul]
    rw [h1, hh', sub_self]
  · intro h i j k l
    have hh := h i k j l
    have h1 : evalAt p (minor M i k j l) =
        evalAt p (M i j) * evalAt p (M k l) - evalAt p (M i l) * evalAt p (M k j) := by
      simp [minor, evalAt, MvPolynomial.eval_sub, MvPolynomial.eval_mul]
    rw [h1] at hh
    have h2 : evalAt p (M i j) * evalAt p (M k l) = evalAt p (M i l) * evalAt p (M k j) :=
      sub_eq_zero.mp hh
    simpa only [polyMat, Matrix.map_apply] using h2

/-- The algebraic subset on which all minors vanish. -/
def minorSet (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ)) : Set (Fin m → ℝ) :=
  fun p => ∀ i k j l, evalAt p (minor M i k j l) = 0

/-- The rank-one parameter set. -/
def rankOneSet (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ)) : Set (Fin m → ℝ) :=
  fun p => (polyMat M p).rank = 1

/-- The rank-one parameter set is contained in the algebraic minor set. -/
theorem rankOne_subset_minorSet (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ)) :
    rankOneSet M ⊆ minorSet M := by
  intro p hp
  show ∀ i k j l, evalAt p (minor M i k j l) = 0
  exact (rank_le_one_iff_minors_eval M p).mp (le_of_eq hp)

/-- **Properness**: if some parameter point has rank at least two, the minor set is not everything. -/
theorem minorSet_proper (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (h : ∃ p : Fin m → ℝ, 2 ≤ (polyMat M p).rank) : minorSet M ≠ Set.univ := by
  obtain ⟨p₀, hp₀⟩ := h
  intro huniv
  have hzero : ∀ i k j l, evalAt p₀ (minor M i k j l) = 0 := by
    intro i k j l
    have : p₀ ∈ minorSet M := by rw [huniv]; exact Set.mem_univ p₀
    exact this i k j l
  have hle : (polyMat M p₀).rank ≤ 1 := (rank_le_one_iff_minors_eval M p₀).mpr hzero
  omega

/-- **Empty interior of the minor set**: if some parameter point has rank at least two, the
interior of the minor set is empty. -/
theorem minorSet_interior_empty (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (h : ∃ p : Fin m → ℝ, 2 ≤ (polyMat M p).rank) :
    interior (minorSet M) = ∅ := by
  obtain ⟨p₀, hp₀⟩ := h
  ext u
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hu
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
  have hzero : ∀ p : Fin m → ℝ, p ∈ minorSet M := by
    intro p i k j l
    refine poly_zero_on_ball (u := u) (f := minor M i k j l) hε ?_ p
    intro q hq
    exact interior_subset (hball hq) i k j l
  have hle : (polyMat M p₀).rank ≤ 1 := (rank_le_one_iff_minors_eval M p₀).mpr (hzero p₀)
  omega

/-- **P9.81 (partial)**: if the cut matrix takes a value of rank at least two somewhere, then the
rank-one parameter set has empty interior and lies in a proper real algebraic subset (defined by the
`2 × 2` minor polynomials). The Lebesgue-measure-zero statement is not formalised here. -/
theorem rankOne_emptyInterior_and_properAlgebraic
    (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin m) ℂ))
    (h : ∃ p : Fin m → ℝ, 2 ≤ (polyMat M p).rank) :
    interior (rankOneSet M) = ∅ ∧ minorSet M ≠ Set.univ ∧ rankOneSet M ⊆ minorSet M := by
  refine ⟨?_, minorSet_proper M h, rankOne_subset_minorSet M⟩
  ext u
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hu
  have hmem : u ∈ interior (minorSet M) :=
    interior_mono (rankOne_subset_minorSet M) hu
  rw [minorSet_interior_empty M h] at hmem
  exact hmem

end

end QuantumComplexityTheory.Shallow2DBoundary.RankOneMeasureZero
