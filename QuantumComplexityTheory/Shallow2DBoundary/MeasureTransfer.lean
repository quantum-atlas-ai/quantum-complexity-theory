/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.InterfaceNormalForm

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The frontier theorem under another measure

Source: `C1ENUMI5-P41.md`, §5 (inventory: P41-5).

**The statement of the source, and a correction.** The source says: if `dν / dμ ≤ C` and the premise
`C1enumi_ν(c, η_ν)` holds under `ν`, then `C1enumi_μ(c, C η_ν)` holds under `μ`. As written the hypothesis has
the wrong direction: `dν / dμ ≤ C` gives `ν(S) ≤ C μ(S)`, a lower bound on `μ(S)`, from which no upper bound
follows (`not_literal_statement`). The transfer needs `dμ / dν ≤ C`. This is the direction used in the
reconciliation of the source (`ρ = μ_Q / u ≤ C`) and the one under which its remark on the reverse direction
makes sense. So the hypothesis is taken here as `dμ / dν ≤ C`, written `DensBound C ν μ`.

**What is proved (`transfer`, `p41_5_heavy`, `p41_5`).** With `dμ / dν ≤ C` and `C ≥ 0`: a premise under `ν`
gives the premise under `μ` with failure mass `C η`; combined with the frontier theorem the admissible failure
mass on the `ν` side is `η < (h - 2 ε / c) / C` for the heavy-restricted premise (with the heavy set heavy under
`μ`), and `η < (1 - 2 ε / c) / C` for the unrestricted one. The reverse direction needs `dν / dμ ≤ C'`; when
`inf dν / dμ = 0` no such `C'` exists (`no_reverse_bound`): in a two-atom model the premise under one measure
holds with `η = 0` while the success mass under the other measure is `1 / 2` (`device_premise_says_nothing`).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.MeasureTransfer

open scoped _root_.Matrix BigOperators
open C1enumiMonotonicity (C1enumi RelSuccess)
open FrontierTheorem (Prob Prob.mass Estimator C1enumiHeavy C1enumi.toHeavy p41_1_heavy p41_1)
open Classical

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- `dν / dμ ≤ C`: the density of `ν` with respect to `μ` is bounded by `C`, pointwise. -/
def DensBound (C : ℝ) (μ ν : Prob Ω) : Prop := ∀ β, ν.w β ≤ C * μ.w β

omit [DecidableEq Ω] in
/-- Masses transfer along a bounded density. -/
lemma Prob.mass_le_of_densBound {C : ℝ} {μ ν : Prob Ω} (h : DensBound C μ ν) (S : Finset Ω) :
    ν.mass S ≤ C * μ.mass S := by
  simp only [Prob.mass]
  calc ∑ β ∈ S, ν.w β ≤ ∑ β ∈ S, C * μ.w β := Finset.sum_le_sum (fun β _ => h β)
    _ = C * ∑ β ∈ S, μ.w β := by rw [Finset.mul_sum]

/-- **Transfer of the premise** (P41-5, with the hypothesis `dμ / dν ≤ C`): a premise under `ν` gives the
premise under `μ` with failure mass `C η`. -/
theorem transfer {C : ℝ} (hC : 0 ≤ C) {μ ν : Prob Ω} (h : DensBound C ν μ) (ℬ : Set (Ω → ℝ)) (f : Ω → ℝ)
    {c η : ℝ} (hpre : C1enumi ℬ ν.toMass f c η) : C1enumi ℬ μ.toMass f c (C * η) := by
  intro B hB
  have h1 : ν.mass (RelSuccess f c B) ≤ η := hpre B hB
  have h2 := Prob.mass_le_of_densBound h (RelSuccess f c B)
  have h3 : μ.mass (RelSuccess f c B) ≤ 1 := Prob.mass_le_one _ _
  exact le_trans h2 (mul_le_mul_of_nonneg_left h1 hC)

/-- **`P41-5`, heavy-restricted premise.** With `dμ / dν ≤ C`, `C > 0`, a heavy set of mass at least `h` under
`μ`, and the premise under `ν` at `η < (h - 2 ε / c) / C`: no sampler. -/
theorem p41_5_heavy {C : ℝ} (hC : 0 < C) {μ ν : Prob Ω} (h : DensBound C ν μ) (ℬ : Set (Ω → ℝ)) (f : Ω → ℝ)
    (H : Finset Ω) (hH : 1 / 12 ≤ μ.mass H) {ε c η : ℝ} (hc : 0 < c)
    (hη : η < (1 / 12 - 2 * ε / c) / C) (hpre : C1enumi ℬ ν.toMass f c η) :
    ¬ ∃ B ∈ ℬ, Estimator μ f ε (c / 2) (c / (2 + c)) B := by
  have hpre' := transfer (le_of_lt hC) h ℬ f hpre
  have hEq : C * ((1 / 12 - 2 * ε / c) / C) = 1 / 12 - 2 * ε / c := by
    have hC0 : C ≠ 0 := ne_of_gt hC
    field_simp
  have h1 := mul_lt_mul_of_pos_left hη hC
  rw [hEq] at h1
  exact p41_1 ℬ μ f H hH hc (by linarith) hpre'

/-- **`P41-5`, unrestricted premise.** The admissible failure mass on the `ν` side is `(1 - 2 ε / c) / C`
(the sharper threshold of the unrestricted premise). -/
theorem p41_5 {C : ℝ} (hC : 0 < C) {μ ν : Prob Ω} (h : DensBound C ν μ) (ℬ : Set (Ω → ℝ)) (f : Ω → ℝ)
    {ε c η : ℝ} (hc : 0 < c) (hη : η < (1 - 2 * ε / c) / C) (hpre : C1enumi ℬ ν.toMass f c η) :
    ¬ ∃ B ∈ ℬ, Estimator μ f ε (c / 2) (c / (2 + c)) B := by
  have hpre' := transfer (le_of_lt hC) h ℬ f hpre
  have hC0 : C ≠ 0 := ne_of_gt hC
  have hEq : C * ((1 - 2 * ε / c) / C) = 1 - 2 * ε / c := by
    field_simp
  have h1 := mul_lt_mul_of_pos_left hη hC
  rw [hEq] at h1
  intro hcontr
  obtain ⟨B, hB, hE⟩ := hcontr
  have hle := FrontierTheorem.mass_success_ge μ f hE (FrontierTheorem.route_B_rel c hc)
  rw [FrontierTheorem.route_B_mass] at hle
  have h3 := le_trans hle (hpre' B hB)
  linarith

/-! ### A two-atom model: the literal statement fails, and the reverse is unbounded -/

/-- The two measures of the model: `ν` lives on the first atom only, `μ` is uniform. -/
def ν2 : Prob (Fin 2) := ⟨![1, 0], fun i => by fin_cases i <;> simp, by simp⟩

def μ2 : Prob (Fin 2) := ⟨![1 / 2, 1 / 2], fun i => by fin_cases i <;> simp, by norm_num⟩

lemma ν2_w0 : ν2.w 0 = 1 := rfl
lemma ν2_w1 : ν2.w 1 = 0 := rfl
lemma μ2_w0 : μ2.w 0 = 1 / 2 := rfl
lemma μ2_w1 : μ2.w 1 = 1 / 2 := rfl

/-- `dν / dμ ≤ 2` in the model. -/
lemma dens_literal : DensBound 2 μ2 ν2 := by
  intro i
  fin_cases i
  · simp [ν2_w0, μ2_w0]
  · simp [ν2_w1, μ2_w1]

/-- The target is `1` everywhere; the machine succeeds on the second atom only. -/
def f2 : Fin 2 → ℝ := fun _ => 1

def B2 : Fin 2 → ℝ := ![0, 1]

lemma success_B2 : RelSuccess f2 (1 / 4) B2 = {1} := by
  ext i
  fin_cases i
  · norm_num [RelSuccess, f2, B2]
  · simp [RelSuccess, f2, B2]

lemma mass_succ_ν2 : ν2.mass (RelSuccess f2 (1 / 4) B2) = 0 := by
  rw [success_B2]
  simp [Prob.mass, ν2_w1]

lemma mass_succ_μ2 : μ2.mass (RelSuccess f2 (1 / 4) B2) = 1 / 2 := by
  rw [success_B2]
  simp [Prob.mass, μ2_w1]

/-- **The literal statement of the source fails.** With `dν / dμ ≤ 2` and the premise under `ν` at `η = 0`,
the premise under `μ` at `C η = 0` does not hold. -/
theorem not_literal_statement :
    DensBound 2 μ2 ν2 ∧ C1enumi {B2} ν2.toMass f2 (1 / 4) 0 ∧ ¬ C1enumi {B2} μ2.toMass f2 (1 / 4) (2 * 0) := by
  refine ⟨dens_literal, ?_, ?_⟩
  · intro B hB
    simp only [Set.mem_singleton_iff] at hB
    subst hB
    rw [Prob.toMass_mass, mass_succ_ν2]
  · intro h
    have h1 := h B2 (Set.mem_singleton _)
    rw [Prob.toMass_mass, mass_succ_μ2] at h1
    norm_num at h1

/-- **The reverse direction is unbounded.** There is no `C'` with `dμ / dν ≤ C'` in the model. -/
theorem no_reverse_bound (C' : ℝ) : ¬ DensBound C' ν2 μ2 := by
  intro h
  have h1 := h 1
  simp [μ2_w1, ν2_w1] at h1
  linarith

/-- The premise under `ν` at `η = 0` (the strongest possible) coexists with a success mass of `1 / 2` under
`μ`: the premise under one measure says nothing about the other when the density is not bounded. -/
theorem device_premise_says_nothing :
    C1enumi {B2} ν2.toMass f2 (1 / 4) 0 ∧
      ∀ η : ℝ, C1enumi {B2} μ2.toMass f2 (1 / 4) η → 1 / 2 ≤ η := by
  refine ⟨?_, ?_⟩
  · intro B hB
    simp only [Set.mem_singleton_iff] at hB
    subst hB
    rw [Prob.toMass_mass, mass_succ_ν2]
  · intro η h
    have h1 := h B2 (Set.mem_singleton _)
    rw [Prob.toMass_mass, mass_succ_μ2] at h1
    linarith

end

end QuantumComplexityTheory.Shallow2DBoundary.MeasureTransfer
