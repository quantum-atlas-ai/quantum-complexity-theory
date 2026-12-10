/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.FrontierSharpness

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The heavy restriction is the only strict weakening of the premise

Source: `C1ENUMI5-P41.md`, §3.3 (remark (iii)) and §3.4 (inventory: P41-H).

**What is claimed.** Replacing the premise `C1enumi(c, η)` by its heavy-restricted form `C1enumi^∩(c, η)`
(relative-`c` hardness asked on the heavy instances only) is a strict weakening: the unrestricted premise
implies the restricted one, not conversely; and since the frontier theorem uses only `H ∩ G`, the restricted
premise still suffices at the same threshold `η < h - 2 ε / c`.

**What is proved (`p41_H`, `not_converse`).**
* `C1enumi ⇒ C1enumi^∩` is `C1enumi.toHeavy`; sufficiency of the restricted premise is `p41_1_heavy`
  (both in `FrontierTheorem.lean`); `p41_H` combines them.
* The converse fails: in the 24-instance model of `FrontierSharpness.lean`, the zero machine succeeds exactly
  outside the heavy set. Its heavy success mass is `0`, so the restricted premise holds at `η = 1 / 24`, while
  its success mass is `11 / 12`, so the unrestricted premise fails.
* The thresholds listed in the source for `c = 1 / 2, 3 / 4, 7 / 8` are `1 / 16, 5 / 72, 1 / 14`
  (`threshold_table'`).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.HeavyRestriction

open scoped _root_.Matrix BigOperators
open C1enumiMonotonicity (C1enumi RelSuccess)
open FrontierTheorem (Prob Prob.mass Estimator C1enumiHeavy C1enumi.toHeavy p41_1_heavy)
open FrontierSharpness (P24 f24 H24 mass_H24)
open Classical

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- **`P41-H`.** The heavy-restricted premise is implied by the unrestricted one and suffices at the same
threshold: with the unrestricted premise at `η < h - 2 ε / c` there is no estimator, and the restricted premise
holds. -/
theorem p41_H (ℬ : Set (Ω → ℝ)) (μ : Prob Ω) (f : Ω → ℝ) (H : Finset Ω) (hH : 1 / 12 ≤ μ.mass H)
    {ε c η : ℝ} (hc : 0 < c) (hη : η < 1 / 12 - 2 * ε / c) (hpremise : C1enumi ℬ μ.toMass f c η) :
    (¬ ∃ B ∈ ℬ, Estimator μ f ε (c / 2) (c / (2 + c)) B) ∧ C1enumiHeavy ℬ μ.toMass f H c η :=
  ⟨p41_1_heavy ℬ μ f H hH hc hη (C1enumi.toHeavy ℬ μ f hpremise H), C1enumi.toHeavy ℬ μ f hpremise H⟩

/-- The zero machine: it succeeds exactly outside the heavy set. -/
def B0 : Fin 24 → ℝ := fun _ => 0

lemma success_B0 : RelSuccess f24 (1 / 4) B0 = H24ᶜ := by
  ext β
  simp only [RelSuccess, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, H24,
    Finset.mem_insert, Finset.mem_singleton]
  by_cases h01 : β = 0 ∨ β = 1
  · have hlt : (β : ℕ) < 2 := by
      rcases h01 with rfl | rfl <;> decide
    have hf : f24 β = 1 := by simp [f24, hlt]
    simp [B0, hf, h01]
    norm_num
  · have hne : (β : ℕ) ≠ 0 ∧ (β : ℕ) ≠ 1 := by
      refine ⟨fun he => h01 (Or.inl (Fin.val_inj.mp he)), fun he => h01 (Or.inr (Fin.val_inj.mp he))⟩
    have hge : 2 ≤ (β : ℕ) := by omega
    have hf : f24 β = 0 := by simp [f24, Nat.not_lt.mpr hge]
    simp [B0, hf, h01]

/-- The mass of the success set of the zero machine: everything but the heavy set. -/
lemma mass_success_B0 : P24.mass (RelSuccess f24 (1 / 4) B0) = 11 / 12 := by
  rw [success_B0]
  have h := P24.mass_inter_add_union H24 H24ᶜ
  simp only [Finset.inter_compl, Finset.union_compl] at h
  rw [Prob.mass_univ] at h
  have h0 : P24.mass (∅ : Finset (Fin 24)) = 0 := by simp [Prob.mass]
  rw [h0, mass_H24] at h
  linarith
/-- **The converse fails.** In the model the heavy-restricted premise holds at `η = 1 / 24` for the zero
machine, while the unrestricted premise fails. -/
theorem not_converse :
    C1enumiHeavy {B0} P24.toMass f24 H24 (1 / 4) (1 / 24) ∧ ¬ C1enumi {B0} P24.toMass f24 (1 / 4) (1 / 24) := by
  constructor
  · intro B hB
    simp only [Set.mem_singleton_iff] at hB
    subst hB
    rw [success_B0, Finset.inter_compl, Prob.toMass_mass]
    simp [Prob.mass]
  · intro h
    have h1 := h B0 (Set.mem_singleton _)
    rw [Prob.toMass_mass, mass_success_B0] at h1
    norm_num at h1

/-- The thresholds of the source for `c = 1 / 2, 3 / 4, 7 / 8`: `1 / 16, 5 / 72, 1 / 14`. -/
lemma threshold_table' :
    (1 / 12 - 1 / (96 * (1 / 2 : ℝ)) = 1 / 16) ∧ (1 / 12 - 1 / (96 * (3 / 4 : ℝ)) = 5 / 72) ∧
      (1 / 12 - 1 / (96 * (7 / 8 : ℝ)) = 1 / 14) := by
  norm_num [div_eq_mul_inv]

end

end QuantumComplexityTheory.Shallow2DBoundary.HeavyRestriction
