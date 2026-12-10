/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.RV17RankBound

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The rank bound along a cut of a matrix-product decomposition

Source: `DELTA2D-P25.md`, §2.1, lemma P25-1′ (inventory label P25-1′, P9.75).

**The claim of the source.** Let `p` have an exact matrix-product decomposition with bond dimension `D`, and let `A`,
`B`, `C` be disjoint sets of sites with `max A < min C` in the linear order. Then for every fixed observation
`b = x_B` the conditional joint matrix `P_b(x_A, x_C) = p(x_A, x_C | b)` has rank at most `D`, and
`I(A : C | B) ≤ log D`.

**What is formalised.** After the observation `b` is fixed, the decomposition reads
`p(x_A, x_C, b) = ∑ s, u s x_A x_左 v s x_C x_右`, where `u` depends only on the sites left of the cut and `v` only
on the sites right of it. Marginalising the other sites gives the matrix `marginal u v` (`∑ dl, ∑ dr`), which
factors as `∑ s, U s x_A * V s x_C` (`marginal_eq`): a sum of `D` matrices of rank one. Hence:

* `rank (marginal u v) ≤ D` (`rank_marginal_le`), and the same after dividing by the mass `Z` of the observation
  (`rank_conditional_le`): conditioning does not raise the rank.
* The conditional matrix is a joint distribution (`conditionalJoint`), so by the rank bound of RV17 (the hypothesis
  `RV17Gen`, the item P9.74) its mutual information is at most `log D` (`mi_conditional_le`).
* Averaging over the observations with any weights gives `I(A : C | B) ≤ log D` (`cmi_le`).

**The hypothesis.** `RV17Gen` is the rank bound of Riazanov–Vyalyi for arbitrary finite index types. The item P9.74
states it for `Fin m × Fin n`; the two forms are equivalent through a bijection with `Fin`, which is not
formalised here.

**Not formalised.** The decomposition of a probability as a matrix-product form over the sites (the existence of
`u`, `v` with a cut between `A` and `C`), the site bookkeeping (which sets of sites are left or right of the cut),
and the remark of the source on qubit subsets and column-level decompositions.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.MPDCutRank

open scoped _root_.Matrix BigOperators
open RV17RankBound (Joint H MI rank_sum_rank_one_le)

noncomputable section

variable {D : ℕ} {A L R C : Type} [Fintype A] [Fintype L] [Fintype R] [Fintype C] [DecidableEq A]
  [DecidableEq C]

/-- **The rank bound of Riazanov–Vyalyi for arbitrary finite index types (a hypothesis, class D).** -/
def RV17Gen : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] (J : Joint m n), MI J.P ≤ Real.log (Matrix.rank J.P)

/-- The joint probabilities of `x_A` and `x_C` for a fixed observation: the decomposition summed over the other
sites left (`L`) and right (`R`) of the cut. -/
def marginal (u : Fin D → A → L → ℝ) (v : Fin D → C → R → ℝ) : A → C → ℝ :=
  fun a c => ∑ s, ∑ dl, ∑ dr, u s a dl * v s c dr

omit [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C] in
/-- **The marginal is a sum of `D` matrices of rank one**: the sums over the left and the right sites factor. -/
lemma marginal_eq (u : Fin D → A → L → ℝ) (v : Fin D → C → R → ℝ) (a : A) (c : C) :
    marginal u v a c = ∑ s, (∑ dl, u s a dl) * (∑ dr, v s c dr) := by
  simp only [marginal, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun dl _ => (Finset.mul_sum _ _ _).symm

omit [DecidableEq A] [DecidableEq C] in
/-- **The rank of the marginal is at most the bond dimension.** -/
theorem rank_marginal_le (u : Fin D → A → L → ℝ) (v : Fin D → C → R → ℝ) :
    (Matrix.of (marginal u v)).rank ≤ D := by
  have h : (Matrix.of (marginal u v)) = Matrix.of fun a c => ∑ s, (∑ dl, u s a dl) * (∑ dr, v s c dr) := by
    ext a c
    exact marginal_eq u v a c
  rw [h]
  exact rank_sum_rank_one_le D (fun s a => ∑ dl, u s a dl) (fun s c => ∑ dr, v s c dr)

/-- The conditional joint matrix: the marginal divided by the mass `Z` of the observation. -/
def conditional (u : Fin D → A → L → ℝ) (v : Fin D → C → R → ℝ) (Z : ℝ) : Matrix A C ℝ :=
  Z⁻¹ • Matrix.of (marginal u v)

omit [DecidableEq A] [DecidableEq C] in
/-- **Conditioning does not raise the rank.** -/
theorem rank_conditional_le (u : Fin D → A → L → ℝ) (v : Fin D → C → R → ℝ) {Z : ℝ} (_hZ : Z ≠ 0) :
    (conditional u v Z).rank ≤ D := by
  have h : conditional u v Z = Matrix.of fun a c => ∑ s, (Z⁻¹ * ∑ dl, u s a dl) * (∑ dr, v s c dr) := by
    ext a c
    show Z⁻¹ * marginal u v a c = _
    rw [marginal_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [h]
  exact rank_sum_rank_one_le D (fun s a => Z⁻¹ * ∑ dl, u s a dl) (fun s c => ∑ dr, v s c dr)

/-- **The conditional matrix is a joint distribution** when the factors are nonnegative and `Z` is the mass of
the observation. -/
def conditionalJoint (u : Fin D → A → L → ℝ) (v : Fin D → C → R → ℝ) (hu : ∀ s a dl, 0 ≤ u s a dl)
    (hv : ∀ s c dr, 0 ≤ v s c dr) {Z : ℝ} (hZ0 : 0 < Z) (hZ : ∑ a, ∑ c, marginal u v a c = Z) :
    Joint A C where
  P := conditional u v Z
  nonneg a c := by
    simp only [conditional, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, marginal_eq, Finset.sum_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_nonneg
    intro s _
    apply mul_nonneg (inv_pos.2 hZ0).le
    apply Finset.sum_nonneg
    intro dl _
    exact mul_nonneg (hu s a dl) (Finset.sum_nonneg fun dr _ => hv s c dr)
  sum_one := by
    simp only [conditional, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, ← Finset.mul_sum, hZ]
    exact inv_mul_cancel₀ (ne_of_gt hZ0)

omit [DecidableEq A] in
/-- **By the rank bound of RV17, the conditional mutual information is at most `log D`.** -/
theorem mi_conditional_le (hrv : RV17Gen) (u : Fin D → A → L → ℝ) (v : Fin D → C → R → ℝ)
    (hu : ∀ s a dl, 0 ≤ u s a dl) (hv : ∀ s c dr, 0 ≤ v s c dr) {Z : ℝ} (hZ0 : 0 < Z)
    (hZ : ∑ a, ∑ c, marginal u v a c = Z) :
    MI (conditional u v Z) ≤ Real.log (D : ℝ) := by
  have h1 := hrv A C (conditionalJoint u v hu hv hZ0 hZ)
  rw [show (conditionalJoint u v hu hv hZ0 hZ : Joint A C).P = conditional u v Z from rfl] at h1
  exact le_trans h1
    (Real.log_le_log (Nat.cast_pos.2 (RV17RankBound.rank_pos (conditionalJoint u v hu hv hZ0 hZ)))
      (by exact_mod_cast rank_conditional_le u v hZ0.ne'))

omit [DecidableEq A] in
/-- **Averaging over the observations**: if for every observation `b` of positive weight the conditional matrix
`Pb b` is a joint distribution of rank at most `D`, then the conditional mutual information
`∑ b, w b * MI (Pb b)` is at most `log D`. -/
theorem cmi_le (hrv : RV17Gen) {β : Type} [Fintype β] [DecidableEq β] (w : β → ℝ) (hw0 : ∀ b, 0 ≤ w b)
    (hw1 : ∑ b, w b = 1) (Pb : β → Matrix A C ℝ)
    (hPb : ∀ b, w b ≠ 0 → ∃ J : Joint A C, J.P = Pb b ∧ (Pb b).rank ≤ D) :
    (∑ b, w b * MI (Pb b)) ≤ Real.log (D : ℝ) := by
  have hterm : ∀ b, w b * MI (Pb b) ≤ w b * Real.log (D : ℝ) := by
    intro b
    by_cases hb : w b = 0
    · rw [hb]
      simp
    · obtain ⟨J, hJP, hrank⟩ := hPb b hb
      have h1 := hrv A C J
      rw [hJP] at h1
      have hpos : 0 < ((Pb b) : Matrix A C ℝ).rank := by
        rw [← hJP]
        exact RV17RankBound.rank_pos J
      have h2 : MI (Pb b) ≤ Real.log (D : ℝ) :=
        le_trans h1 (Real.log_le_log (Nat.cast_pos.2 hpos) (by exact_mod_cast hrank))
      exact mul_le_mul_of_nonneg_left h2 (hw0 b)
  calc (∑ b, w b * MI (Pb b)) ≤ ∑ b, w b * Real.log (D : ℝ) :=
        Finset.sum_le_sum fun b _ => hterm b
    _ = (∑ b, w b) * Real.log (D : ℝ) := by rw [Finset.sum_mul]
    _ = Real.log (D : ℝ) := by rw [hw1, one_mul]

end

end QuantumComplexityTheory.Shallow2DBoundary.MPDCutRank
