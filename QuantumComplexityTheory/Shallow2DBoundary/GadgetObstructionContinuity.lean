/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.CutRankCounterexample
import QuantumComplexityTheory.Shallow2DBoundary.Density

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P27-10, the branch gadget: `rank1` becomes "the two branches are proportional"

Source: `RANK1-VERIFY-P27.md` §3.3, proposition P27-10 (inventory `P27-10`). The inventory's one-line
description of this row ("连续参数不能承载布尔结构") does not match the source proposition; what is
formalised here is the source proposition.

**Minimal model.** A state with a control qubit `c` and two branches `|φ₀⟩`, `|φ₁⟩` on the other qubits:
`ψ = α |0⟩_c |φ₀⟩ + β |1⟩_c |φ₁⟩`, written `branchState c α β φ₀ φ₁`. The cut is the single qubit `c`.

**What is proved.** `cutRank_branchState`: for `α ≠ 0`, `β ≠ 0` and a nonzero branch,
`cutRank ψ {c} = 1` if and only if the two branches are proportional (`Proportional φ₀ φ₁`: one is a
scalar multiple of the other). For normalised branches the factor is a phase (`cutRank_branchState'`):
`φ₁ = e^{iθ} φ₀` or `φ₀ = e^{iθ} φ₁`. So a "branch" or "reference-state" gadget can turn the rank-one
condition only into the equality of two circuit states up to phase, never into a condition on one
amplitude.

**How.** The cut matrix of `{c}` is the two-row matrix with rows `α φ₀` and `β φ₁`
(`cutMatrix_branchState`), read up to the reindexing of its row type by `Bool` (`Matrix.rank_submatrix`).
A two-row matrix has rank one exactly when its rows are proportional (`rank_twoRows`): one direction is
the outer-product form of a rank-one matrix (`exists_vecMulVec_of_rank_eq_one`, `rank_vecMulVec_eq_one`
of `Basic.lean`).

**Not formalised.** The reading of the source that follows the proposition: in the class, the difference
of the two branches is confined to the causal cone of `c` (this is P27-9), so proportionality is a
constant-size condition. That a controlled gadget makes rank ≥ 2 the generic case is P27-11.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.GadgetObstructionContinuity

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-- **A state with a control qubit**: `α |0⟩_c |φ₀⟩ + β |1⟩_c |φ₁⟩`, the branches living on the
other qubits. -/
def branchState {n : ℕ} (c : Fin n) (α β : ℂ) (φ₀ φ₁ : ComplAssign ({c} : Finset (Fin n)) → ℂ) :
    State n :=
  fun x => if x c = true then β * φ₁ (fun q => x q.1) else α * φ₀ (fun q => x q.1)

/-- **Two vectors are proportional**: one is a scalar multiple of the other. -/
def Proportional {ι : Type*} (u v : ι → ℂ) : Prop :=
  (∃ r : ℂ, v = r • u) ∨ (∃ r : ℂ, u = r • v)

lemma ne_zero_of_apply {ι : Type*} (u : ι → ℂ) (i : ι) (h : u i ≠ 0) : u ≠ 0 := by
  intro hc
  apply h
  rw [hc]
  simp

/-- A complex number of norm one is a phase. -/
lemma exists_exp_of_norm_one {r : ℂ} (h : ‖r‖ = 1) : ∃ θ : ℝ, r = Complex.exp (θ * Complex.I) := by
  refine ⟨Complex.arg r, ?_⟩
  have hexp := Complex.norm_mul_exp_arg_mul_I r
  rw [h] at hexp
  norm_num at hexp
  exact hexp.symm

/-- **The cut matrix of the control qubit is the two-row matrix** with rows `α φ₀` and `β φ₁`. -/
lemma cutMatrix_branchState {n : ℕ} (c : Fin n) (α β : ℂ)
    (φ₀ φ₁ : ComplAssign ({c} : Finset (Fin n)) → ℂ) (a : ↥({c} : Finset (Fin n)) → Bool)
    (b : ComplAssign ({c} : Finset (Fin n))) :
    cutMatrix (branchState c α β φ₀ φ₁) {c} a b
      = if a ⟨c, by simp⟩ then β * φ₁ b else α * φ₀ b := by
  have h1 : glueBits ({c} : Finset (Fin n)) a b c = a ⟨c, by simp⟩ := by
    simp [glueBits]
  have h2 : (fun q : ↥(Finset.univ.filter (fun q : Fin n => q ∉ ({c} : Finset (Fin n)))) =>
      glueBits ({c} : Finset (Fin n)) a b q.1) = b := by
    funext q
    have hq : (q : Fin n) ∉ ({c} : Finset (Fin n)) := by simpa using q.2
    simp [glueBits, hq]
  rw [cutMatrix_apply_eq]
  simp only [branchState]
  rw [h1, h2]

/-- **A two-row matrix has rank one exactly when its rows are proportional.** -/
theorem rank_twoRows {ι : Type*} [Fintype ι] [DecidableEq ι] (α β : ℂ) (u v : ι → ℂ) (hα : α ≠ 0)
    (hβ : β ≠ 0) (hne : u ≠ 0 ∨ v ≠ 0) :
    (Matrix.of fun a : Bool => fun b : ι => if a then β * v b else α * u b).rank = 1 ↔
      Proportional u v := by
  constructor
  · intro h
    obtain ⟨w, z, hw⟩ := exists_vecMulVec_of_rank_eq_one _ h
    have hrow : ∀ (a : Bool) (b : ι), w a * z b = if a then β * v b else α * u b := by
      intro a b
      have := congrFun (congrFun hw a) b
      simpa [Matrix.vecMulVec_apply] using this.symm
    by_cases h0 : w false = 0
    · have hu : u = 0 := by
        funext b
        have hb := hrow false b
        rw [h0] at hb
        simp only [zero_mul] at hb
        exact (mul_eq_zero.mp hb.symm).resolve_left hα
      rcases hne with h | h
      · exact absurd hu h
      · exact Or.inr ⟨0, by rw [hu]; simp⟩
    · by_cases h1 : w true = 0
      · have hv : v = 0 := by
          funext b
          have hb := hrow true b
          rw [h1] at hb
          simp only [ite_true, zero_mul] at hb
          exact (mul_eq_zero.mp hb.symm).resolve_left hβ
        exact Or.inl ⟨0, by rw [hv]; simp⟩
      · refine Or.inl ⟨(w true * α) / (β * w false), ?_⟩
        funext b
        have e0 := hrow false b
        have e1 := hrow true b
        simp only [Bool.false_eq_true, ite_false] at e0
        simp only [ite_true] at e1
        have hz : z b = α * u b / w false := by
          rw [eq_div_iff h0]
          linear_combination e0
        have key : w false * β * v b = w true * α * u b := by
          linear_combination w true * e0 - w false * e1
        have hv : v b = w true * α * u b / (w false * β) := by
          rw [eq_div_iff (mul_ne_zero h0 hβ)]
          linear_combination key
        rw [hv]
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp [hβ, h0]
  · rintro (⟨r, hr⟩ | ⟨r, hr⟩)
    · have hu : u ≠ 0 := by
        intro h0
        rw [h0] at hr
        simp at hr
        rcases hne with h | h
        · exact h h0
        · exact h hr
      have hM : (Matrix.of fun a : Bool => fun b : ι => if a then β * v b else α * u b)
          = Matrix.vecMulVec (fun a => if a then β * r else α) u := by
        ext a b
        cases a
        · simp only [hr, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.vecMulVec_apply,
          Bool.false_eq_true, ite_false]
        · simp only [hr, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.vecMulVec_apply, ite_true]
          ring
      rw [hM]
      exact rank_vecMulVec_eq_one _ _ (ne_zero_of_apply _ false (by simp [hα])) hu
    · have hv : v ≠ 0 := by
        intro h0
        rw [h0] at hr
        simp at hr
        rcases hne with h | h
        · exact h hr
        · exact h h0
      have hM : (Matrix.of fun a : Bool => fun b : ι => if a then β * v b else α * u b)
          = Matrix.vecMulVec (fun a => if a then β else α * r) v := by
        ext a b
        cases a
        · simp only [hr, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.vecMulVec_apply,
          Bool.false_eq_true, ite_false]
          ring
        · simp only [hr, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.vecMulVec_apply, ite_true]
      rw [hM]
      exact rank_vecMulVec_eq_one _ _ (ne_zero_of_apply _ true (by simp [hβ])) hv

/-- **P27-10 (the branch gadget).** For `α ≠ 0`, `β ≠ 0` and a nonzero branch, the cut of the control
qubit has rank one exactly when the two branches are proportional. -/
theorem cutRank_branchState {n : ℕ} (c : Fin n) (α β : ℂ)
    (φ₀ φ₁ : ComplAssign ({c} : Finset (Fin n)) → ℂ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hne : φ₀ ≠ 0 ∨ φ₁ ≠ 0) :
    cutRank (branchState c α β φ₀ φ₁) {c} = 1 ↔ Proportional φ₀ φ₁ := by
  classical
  have hem : ⇑((Equiv.piUnique (fun _ : ↥({c} : Finset (Fin n)) => Bool)).symm) = fun t _ => t := by
    funext t
    rfl
  have hsub : (Matrix.of fun a : Bool => fun b : ComplAssign ({c} : Finset (Fin n)) =>
        if a then β * φ₁ b else α * φ₀ b)
      = (cutMatrix (branchState c α β φ₀ φ₁) {c}).submatrix
          (fun t : Bool => fun _ : ↥({c} : Finset (Fin n)) => t) (Equiv.refl _).toFun := by
    ext a b
    simp only [Matrix.of_apply, Matrix.submatrix_apply]
    exact (cutMatrix_branchState c α β φ₀ φ₁ (fun _ => a) b).symm
  have hrank : (cutMatrix (branchState c α β φ₀ φ₁) {c}).rank
      = (Matrix.of fun a : Bool => fun b : ComplAssign ({c} : Finset (Fin n)) =>
          if a then β * φ₁ b else α * φ₀ b).rank := by
    rw [hsub, ← hem]
    exact (Matrix.rank_submatrix _ _ (Equiv.refl _)).symm
  rw [cutRank, hrank]
  exact rank_twoRows α β φ₀ φ₁ hα hβ hne

/-- **For normalised branches the factor is a phase**: `φ₁ = e^{iθ} φ₀` or `φ₀ = e^{iθ} φ₁`. -/
theorem cutRank_branchState' {n : ℕ} (c : Fin n) (α β : ℂ)
    (φ₀ φ₁ : ComplAssign ({c} : Finset (Fin n)) → ℂ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hn₀ : ∑ b, Complex.normSq (φ₀ b) = 1) (hn₁ : ∑ b, Complex.normSq (φ₁ b) = 1)
    (hrank : cutRank (branchState c α β φ₀ φ₁) {c} = 1) :
    ∃ θ : ℝ, φ₁ = Complex.exp (θ * Complex.I) • φ₀ ∨ φ₀ = Complex.exp (θ * Complex.I) • φ₁ := by
  have hn0 : φ₀ ≠ 0 := by
    intro h0
    rw [h0] at hn₀
    simp at hn₀
  have hn1 : φ₁ ≠ 0 := by
    intro h0
    rw [h0] at hn₁
    simp at hn₁
  have hsum : ∀ (r : ℂ) (u : ComplAssign ({c} : Finset (Fin n)) → ℂ),
      ∑ b, Complex.normSq (u b) = 1 → ∑ b, Complex.normSq (r * u b) = Complex.normSq r := by
    intro r u hu
    rw [Finset.sum_congr rfl fun b _ => Complex.normSq_mul r (u b), ← Finset.mul_sum, hu, mul_one]
  have hphase : ∀ r : ℂ, Complex.normSq r = 1 → ∃ θ : ℝ, r = Complex.exp (θ * Complex.I) := by
    intro r hr
    refine exists_exp_of_norm_one ?_
    have h := Complex.sq_norm r
    rw [hr] at h
    exact (sq_eq_one_iff.mp h).resolve_right (fun hc => by nlinarith [norm_nonneg r])
  rcases (cutRank_branchState c α β φ₀ φ₁ hα hβ (Or.inl hn0)).mp hrank with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h1 : (∑ b, Complex.normSq (φ₁ b)) = ∑ b, Complex.normSq (r * φ₀ b) := by
      rw [hr]
      simp only [Pi.smul_apply, smul_eq_mul]
    have h3 : Complex.normSq r = 1 := by rw [← hsum r φ₀ hn₀, ← h1, hn₁]
    obtain ⟨θ, hθ⟩ := hphase r h3
    exact ⟨θ, Or.inl (by rw [← hθ]; exact hr)⟩
  · have h1 : (∑ b, Complex.normSq (φ₀ b)) = ∑ b, Complex.normSq (r * φ₁ b) := by
      rw [hr]
      simp only [Pi.smul_apply, smul_eq_mul]
    have h3 : Complex.normSq r = 1 := by rw [← hsum r φ₁ hn₁, ← h1, hn₀]
    obtain ⟨θ, hθ⟩ := hphase r h3
    exact ⟨θ, Or.inr (by rw [← hθ]; exact hr)⟩

end

end QuantumComplexityTheory.Shallow2DBoundary.GadgetObstructionContinuity
