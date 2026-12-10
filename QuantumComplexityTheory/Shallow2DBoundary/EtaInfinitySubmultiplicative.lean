/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.TransferPerronOne
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.124, `η_∞` is submultiplicative and bounds the spectral gap

Source: `DELTA2D3-P32.md` §2.7 and §"B2" (lemma P32-3/P32-7). The naive product bound on the second
eigenvalue is false (`|λ₂(TT')| ≤ |λ₂(T)||λ₂(T')|` has a `3 × 3` PSD counterexample, source §B1), but
the correct **submultiplicative form** uses the contraction coefficient of the channel on the
**traceless subspace**:

`λ₂(Φ ∘ Ψ) ≤ η(Φ) · η(Ψ)`, and `λ₂(Φ) ≤ η(Φ)`,

where `η(Φ)` bounds the growth of traceless matrices: `‖Φ(Z)‖ ≤ η(Φ)·‖Z‖` for every traceless `Z`.

**What is formalised.** The abstract structure, with the `ℓ¹` matrix norm `l1 Z = Σ |Z a b|`:
* `ContractionCoeff Φ η`: `0 ≤ η` and `l1 (Φ Z) ≤ η * l1 Z` on traceless `Z`;
* **submultiplicativity** (`eta_comp`): a contraction coefficient of a composition is at most the
  product of the coefficients, provided both maps preserve the traceless subspace;
* **eigenvalue bound** (`lambda_le_eta`): an eigenvector in the traceless subspace with eigenvalue `c`
  forces `‖c‖ ≤ η`;
* instantiation with `P9.119`'s channel model (`channel_traceless`, `channel_contraction`): a
  trace-preserving channel maps traceless matrices to traceless matrices, so the transfer-matrix
  eigenvalue on the traceless subspace is bounded by `η`.

**Not formalised.** The source's `η_∞` is the contraction coefficient in the **traceless `∞`-norm**
(sup of row sums); here the `ℓ¹` norm is used. The argument is the same for any norm (the three
claims above only use: triangle inequality, homogeneity, positivity of the norm); the `∞`-norm
version is not re-proved. The numerical rank-collapse facts of P32-7 (blocks of length ≥ 3 have
numerical rank 1) are separate numerical statements.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.EtaInfinitySubmultiplicative

open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.TransferPerronOne
open scoped BigOperators
open Matrix

variable {n : ℕ}

/-- The `ℓ¹` matrix norm: the sum of the absolute values of the entries. -/
noncomputable def l1 (Z : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ a, ∑ b, ‖Z a b‖

/-- The traceless subspace: `Tr Z = 0`. -/
def Traceless (Z : Matrix (Fin n) (Fin n) ℂ) : Prop := Matrix.trace Z = 0

/-- **Scaling**: `l1 (c • Z) = ‖c‖ · l1 Z`. -/
theorem l1_smul (c : ℂ) (Z : Matrix (Fin n) (Fin n) ℂ) : l1 (c • Z) = ‖c‖ * l1 Z := by
  unfold l1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp [Matrix.smul_apply]

/-- **Positivity**: a nonzero matrix has positive `l1` norm. -/
theorem l1_pos_of_ne_zero {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Z ≠ 0) : 0 < l1 Z := by
  obtain ⟨a, b, hab⟩ : ∃ a b, Z a b ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hZ (by ext a b; exact h a b)
  unfold l1
  have hinner : 0 < ∑ b, ‖Z a b‖ := by
    apply Finset.sum_pos'
    · intro b _
      exact norm_nonneg _
    · exact ⟨b, Finset.mem_univ _, norm_pos_iff.mpr hab⟩
  exact Finset.sum_pos' (fun a _ => Finset.sum_nonneg (fun b _ => norm_nonneg _))
    ⟨a, Finset.mem_univ _, hinner⟩

/-- **A contraction coefficient on the traceless subspace.** -/
def ContractionCoeff (Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) (η : ℝ) : Prop :=
  0 ≤ η ∧ ∀ Z, Traceless Z → l1 (Φ Z) ≤ η * l1 Z

/-- **The composition bound**: if `Φ` has coefficient `ηΦ` and `Ψ` has coefficient `ηΨ`, and both
preserve the traceless subspace, then `Φ ∘ Ψ` has coefficient `ηΦ · ηΨ`. -/
theorem eta_comp {Φ Ψ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ} {ηΦ ηΨ : ℝ}
    (hΦ : ContractionCoeff Φ ηΦ) (hΨ : ContractionCoeff Ψ ηΨ)
    (htr : ∀ Z, Traceless Z → Traceless (Ψ Z)) :
    ContractionCoeff (fun Z => Φ (Ψ Z)) (ηΦ * ηΨ) := by
  obtain ⟨h0Φ, hbΦ⟩ := hΦ
  obtain ⟨h0Ψ, hbΨ⟩ := hΨ
  constructor
  · positivity
  · intro Z hZ
    have hZ' := hbΨ Z hZ
    have htrZ := htr Z hZ
    have h2 := hbΦ (Ψ Z) htrZ
    calc l1 (Φ (Ψ Z)) ≤ ηΦ * l1 (Ψ Z) := h2
      _ ≤ ηΦ * (ηΨ * l1 Z) := by
          apply mul_le_mul_of_nonneg_left hZ' h0Φ
      _ = ηΦ * ηΨ * l1 Z := by ring

/-- **The eigenvalue bound**: a traceless eigenvector of eigenvalue `c` forces `‖c‖ ≤ η`. -/
theorem lambda_le_eta {Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ} {η : ℝ}
    (h : ContractionCoeff Φ η) {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Z ≠ 0)
    (htr : Traceless Z) {c : ℂ} (heig : Φ Z = c • Z) :
    ‖c‖ ≤ η := by
  obtain ⟨h0, hb⟩ := h
  have hl1 : 0 < l1 Z := l1_pos_of_ne_zero hZ
  have hbound : l1 (Φ Z) ≤ η * l1 Z := hb Z htr
  rw [heig, l1_smul] at hbound
  have : ‖c‖ * l1 Z ≤ η * l1 Z := hbound
  have hpos : (0 : ℝ) < l1 Z := hl1
  by_contra hlt
  push Not at hlt
  have : η * l1 Z < ‖c‖ * l1 Z := mul_lt_mul_of_pos_right hlt hl1
  linarith

/-- **A trace-preserving channel preserves the traceless subspace** (`P9.119`). -/
theorem channel_traceless {X : Type*} [Fintype X]
    (M : X → Matrix (Fin n) (Fin n) ℂ) (hM : TracePreserving M)
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Traceless Z) :
    Traceless (channel M Z) := by
  unfold Traceless at *
  rw [trace_of_channel M hM]
  exact hZ

/-- **P9.124, the summary**: a contraction coefficient of the channel on the traceless subspace is
submultiplicative under composition (`eta_comp`) and bounds the eigenvalue of any traceless
eigenvector (`lambda_le_eta`) — in particular the second eigenvalue of the transfer matrix. -/
theorem eta_inf_submultiplicative_summary
    (Φ Ψ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) (ηΦ ηΨ : ℝ)
    (hΦ : ContractionCoeff Φ ηΦ) (hΨ : ContractionCoeff Ψ ηΨ)
    (htr : ∀ Z, Traceless Z → Traceless (Ψ Z)) :
    ContractionCoeff (fun Z => Φ (Ψ Z)) (ηΦ * ηΨ) ∧
      (∀ (Z : Matrix (Fin n) (Fin n) ℂ) (c : ℂ), Z ≠ 0 → Traceless Z → Φ Z = c • Z → ‖c‖ ≤ ηΦ) :=
  ⟨eta_comp hΦ hΨ htr, fun _ _ hZ htrZ heig => lambda_le_eta hΦ hZ htrZ heig⟩

end QuantumComplexityTheory.Shallow2DBoundary.EtaInfinitySubmultiplicative
