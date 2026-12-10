/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.C1enumiMonotonicity

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The frontier theorem: when the premise `C1enumi(c, η)` suffices

Source: `C1ENUMI5-P41.md`, §2.1–§2.2 and appendix A.1 (inventory: P41-1).

**The setting.** A finite probability space of instances (`Prob`: nonnegative weights of sum `1`), a target
`f : Ω → ℝ` (a probability, `0 ≤ f ≤ 1`), and a set `H` of heavy instances of mass at least `h = 1 / 12`
(fixed part F1 of the framework: anticoncentration).

**The estimator (`Estimator`).** A machine `B` with a good set `G` of mass at least `1 - ε / ηG` on which the
relative error is at most `ηG + ν (1 + ηG)`. This is what a sampler of `ℓ1` error `ε` provides (fixed part F3 of
the framework, a result of the literature: the good set is where Stockmeyer's counting is accurate, `ν` is its
precision). It is an assumption here.

**The theorem (`p41_1_heavy`, `p41_1`).** With `ηG = c / 2` and `ν = c / (2 + c)` the relative error is exactly
`c` and the good set has mass at least `1 - 2 ε / c` (the two identities of §2.1, `route_B_rel`,
`route_B_mass`). So `H ∩ G` lies in the success set of `B` and has mass at least `h - 2 ε / c`. Hence, if the
premise holds with `η < h - 2 ε / c`, no machine of the class has the estimator guarantee: there is no such
sampler. This is proved for the heavy-restricted premise (the weaker one); the unrestricted premise implies it.
With `ε = 1 / 192` the threshold is `1 / 12 - 1 / (96 c)`, and `c = 1 / 4` gives `1 / 24` (`p41_1_inst`,
`p41_1_quarter`).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.FrontierTheorem

open scoped _root_.Matrix BigOperators
open C1enumiMonotonicity (Mass C1enumi RelSuccess)
open Classical

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ### Finite probability spaces -/

/-- A finite probability space, given by its weights: nonnegative and of sum `1`. -/
structure Prob (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  w_nonneg : ∀ β, 0 ≤ w β
  sum_w : ∑ β, w β = 1

/-- The mass of a set of instances. -/
def Prob.mass (μ : Prob Ω) (A : Finset Ω) : ℝ := ∑ β ∈ A, μ.w β

omit [DecidableEq Ω] in
lemma Prob.mass_univ (μ : Prob Ω) : μ.mass Finset.univ = 1 := by
  simp [Prob.mass, μ.sum_w]

lemma Prob.mass_mono (μ : Prob Ω) {A B : Finset Ω} (h : A ⊆ B) : μ.mass A ≤ μ.mass B := by
  have h1 : ∑ β ∈ B \ A, μ.w β + ∑ β ∈ A, μ.w β = ∑ β ∈ B, μ.w β := Finset.sum_sdiff h
  have h2 : 0 ≤ ∑ β ∈ B \ A, μ.w β := Finset.sum_nonneg (fun β _ => μ.w_nonneg β)
  simp only [Prob.mass]
  linarith

lemma Prob.mass_le_one (μ : Prob Ω) (A : Finset Ω) : μ.mass A ≤ 1 := by
  refine le_trans (μ.mass_mono (Finset.subset_univ A)) ?_
  rw [Prob.mass_univ]

/-- Inclusion–exclusion for the masses of two sets. -/
lemma Prob.mass_inter_add_union (μ : Prob Ω) (A B : Finset Ω) :
    μ.mass (A ∩ B) + μ.mass (A ∪ B) = μ.mass A + μ.mass B := by
  have hind : ∀ S : Finset Ω, μ.mass S = ∑ β, if β ∈ S then μ.w β else 0 := by
    intro S
    simp [Prob.mass]
  rw [hind, hind, hind, hind, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  by_cases hA : β ∈ A <;> by_cases hB : β ∈ B <;>
    simp [hA, hB, Finset.mem_inter, Finset.mem_union]

/-- The overlap of two sets is at least the sum of their masses minus `1`. -/
lemma Prob.mass_inter_ge (μ : Prob Ω) (A B : Finset Ω) : μ.mass A + μ.mass B - 1 ≤ μ.mass (A ∩ B) := by
  have h1 := μ.mass_inter_add_union A B
  have h2 := μ.mass_le_one (A ∪ B)
  linarith

/-- The mass, as the monotone mass of the monotonicity module. -/
def Prob.toMass (μ : Prob Ω) : Mass Ω := ⟨μ.mass, fun h => μ.mass_mono h⟩

lemma Prob.toMass_mass (μ : Prob Ω) (A : Finset Ω) : μ.toMass.mass A = μ.mass A := rfl

/-! ### The two identities of the source -/

/-- Route B of the source, exact: with `ηG = c / 2` and `ν = c / (2 + c)` the relative error is `c`. -/
lemma route_B_rel (c : ℝ) (hc : 0 < c) : c / 2 + (c / (2 + c)) * (1 + c / 2) = c := by
  field_simp
  ring

/-- The good set has mass at least `1 - 2 ε / c`: `ε / (c / 2) = 2 ε / c`. -/
lemma route_B_mass (ε c : ℝ) : ε / (c / 2) = 2 * ε / c := by
  field_simp

/-! ### The estimator and the premises -/

variable (ℬ : Set (Ω → ℝ)) (μ : Prob Ω) (f : Ω → ℝ)

/-- The guarantee of an estimator machine for a sampler of `ℓ1` error `ε`: there is a good set of mass at least
`1 - ε / ηG` on which the relative error is at most `ηG + ν (1 + ηG)`, with `ν` the precision of the counting.
This is fixed part F3 of the framework, a result of the literature; here it is an assumption. -/
def Estimator (μ : Prob Ω) (f : Ω → ℝ) (ε ηG ν : ℝ) (B : Ω → ℝ) : Prop :=
  ∃ G : Finset Ω, 1 - ε / ηG ≤ μ.mass G ∧ ∀ β ∈ G, |B β - f β| ≤ (ηG + ν * (1 + ηG)) * f β

/-- The heavy-restricted premise `C1enumi^∩(c, η)`: no machine of the class succeeds on more than `η` of the
heavy instances. -/
def C1enumiHeavy (ℬ : Set (Ω → ℝ)) (μ : Mass Ω) (f : Ω → ℝ) (H : Finset Ω) (c η : ℝ) : Prop :=
  ∀ B ∈ ℬ, μ.mass (H ∩ RelSuccess f c B) ≤ η

/-- The unrestricted premise implies the heavy-restricted one. -/
lemma C1enumi.toHeavy {c η : ℝ} (h : C1enumi ℬ μ.toMass f c η) (H : Finset Ω) :
    C1enumiHeavy ℬ μ.toMass f H c η := by
  intro B hB
  exact le_trans (μ.toMass.mono (Finset.inter_subset_right)) (h B hB)

/-- **The bookkeeping of the frontier theorem.** If `B` has the estimator guarantee with a relative error of
exactly `c` on the good set, then the part of the heavy set inside the good set lies in the success set of
`B`, and that overlap has mass at least `1 / 12 - ε / ηG`. -/
lemma mass_inter_success_ge {ε ηG ν c : ℝ} {B : Ω → ℝ} (hE : Estimator μ f ε ηG ν B)
    (heq : ηG + ν * (1 + ηG) = c) (H : Finset Ω) (hH : 1 / 12 ≤ μ.mass H) :
    1 / 12 - ε / ηG ≤ μ.mass (H ∩ RelSuccess f c B) := by
  obtain ⟨G, hG, hrel⟩ := hE
  have hsub : G ⊆ RelSuccess f c B := by
    intro β hβ
    simp only [RelSuccess, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← heq]
    exact hrel β hβ
  have h1 := μ.mass_inter_ge H G
  have h2 : 1 / 12 - ε / ηG ≤ μ.mass (H ∩ G) := by linarith
  exact le_trans h2 (μ.mass_mono (Finset.inter_subset_inter (Finset.Subset.refl H) hsub))

/-- **`P41-1` (the frontier theorem), for the heavy-restricted premise.** If the heavy set has mass at least
`h = 1 / 12` and the premise `C1enumi^∩(c, η)` holds with `η < h - 2 ε / c`, then no machine of the class has
the estimator guarantee: there is no sampler with `ℓ1` error `ε`. -/
theorem p41_1_heavy (H : Finset Ω) (hH : 1 / 12 ≤ μ.mass H) {ε c η : ℝ} (hc : 0 < c)
    (hη : η < 1 / 12 - 2 * ε / c) (hpremise : C1enumiHeavy ℬ μ.toMass f H c η) :
    ¬ ∃ B ∈ ℬ, Estimator μ f ε (c / 2) (c / (2 + c)) B := by
  rintro ⟨B, hB, hE⟩
  have hle := mass_inter_success_ge μ f hE (route_B_rel c hc) H hH
  rw [route_B_mass] at hle
  have h3 := le_trans hle (hpremise B hB)
  linarith

/-- **`P41-1` (the frontier theorem).** With the unrestricted premise `C1enumi(c, η)`. -/
theorem p41_1 (H : Finset Ω) (hH : 1 / 12 ≤ μ.mass H) {ε c η : ℝ} (hc : 0 < c)
    (hη : η < 1 / 12 - 2 * ε / c) (hpremise : C1enumi ℬ μ.toMass f c η) :
    ¬ ∃ B ∈ ℬ, Estimator μ f ε (c / 2) (c / (2 + c)) B :=
  p41_1_heavy ℬ μ f H hH hc hη (C1enumi.toHeavy ℬ μ f hpremise H)

/-- **Sharper, for the unrestricted premise (an observation of this repository, not stated in the source).**
With the exact estimator guarantee the whole good set lies in the success set, so already `η < 1 - 2 ε / c`
rules out the sampler. The threshold `h - 2 ε / c` is needed for the heavy-restricted premise only. -/
lemma mass_success_ge {ε ηG ν c : ℝ} {B : Ω → ℝ} (hE : Estimator μ f ε ηG ν B)
    (heq : ηG + ν * (1 + ηG) = c) : 1 - ε / ηG ≤ μ.mass (RelSuccess f c B) := by
  obtain ⟨G, hG, hrel⟩ := hE
  have hsub : G ⊆ RelSuccess f c B := by
    intro β hβ
    simp only [RelSuccess, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← heq]
    exact hrel β hβ
  exact le_trans hG (μ.mass_mono hsub)

theorem p41_1_unrestricted {ε c η : ℝ} (hc : 0 < c) (hη : η < 1 - 2 * ε / c)
    (hpremise : C1enumi ℬ μ.toMass f c η) :
    ¬ ∃ B ∈ ℬ, Estimator μ f ε (c / 2) (c / (2 + c)) B := by
  rintro ⟨B, hB, hE⟩
  have hle := mass_success_ge μ f hE (route_B_rel c hc)
  rw [route_B_mass] at hle
  have h3 := le_trans hle (hpremise B hB)
  linarith

/-- Comparison of the two thresholds: `h - 2 ε / c ≤ 1 - 2 ε / c`, with equality only for `h = 1`. -/
lemma threshold_unrestricted_le {ε c : ℝ} : 1 / 12 - 2 * ε / c ≤ 1 - 2 * ε / c := by linarith
/-- The instance of the source: the sampler has `ℓ1` error `ε = 1 / 192`, so `2 ε = 1 / 96` and the threshold
is `1 / 12 - 1 / (96 c)`. -/
theorem p41_1_inst (H : Finset Ω) (hH : 1 / 12 ≤ μ.mass H) {c η : ℝ} (hc : 0 < c)
    (hη : η < 1 / 12 - 1 / (96 * c)) (hpremise : C1enumi ℬ μ.toMass f c η) :
    ¬ ∃ B ∈ ℬ, Estimator μ f (1 / 192) (c / 2) (c / (2 + c)) B := by
  have heq : (1 / 12 - 1 / (96 * c) : ℝ) = 1 / 12 - 2 * (1 / 192) / c := by
    field_simp
    ring
  rw [heq] at hη
  exact p41_1 ℬ μ f H hH hc hη hpremise

/-- With `c = 1 / 4`: the threshold is `1 / 24`, and the parameters of the estimator are `ηG = 1 / 8` and
`ν = 1 / 9`. -/
theorem p41_1_quarter (H : Finset Ω) (hH : 1 / 12 ≤ μ.mass H) {η : ℝ} (hη : η < 1 / 24)
    (hpremise : C1enumi ℬ μ.toMass f (1 / 4) η) :
    ¬ ∃ B ∈ ℬ, Estimator μ f (1 / 192) (1 / 8) (1 / 9) B := by
  have heq : (1 / 24 : ℝ) ≤ 1 / 12 - 1 / (96 * (1 / 4)) := by norm_num
  have hη' : η < 1 / 12 - 1 / (96 * (1 / 4)) := by linarith
  have h1 := p41_1_inst ℬ μ f H hH (by norm_num) hη' hpremise
  have hηG : ((1 / 4) / 2 : ℝ) = 1 / 8 := by norm_num
  have hν : ((1 / 4) / (2 + 1 / 4) : ℝ) = 1 / 9 := by norm_num
  rintro ⟨B, hB, hE⟩
  exact h1 ⟨B, hB, by rw [hηG, hν]; exact hE⟩

/-- The equivalent form of the source: `η < 1 / 12 - 1 / (96 c)` is `1 - η > 11 / 12 + 1 / (96 c)`. -/
lemma threshold_iff (c η : ℝ) : η < 1 / 12 - 1 / (96 * c) ↔ 1 - η > 11 / 12 + 1 / (96 * c) := by
  constructor <;> intro h <;> linarith

/-- The four thresholds listed in the source: `c = 1 / 4, 1 / 2, 3 / 4, 1` give `1 / 24, 1 / 16, 5 / 72, 7 / 96`. -/
lemma threshold_table :
    (1 / 12 - 1 / (96 * (1 / 4 : ℝ)) = 1 / 24) ∧ (1 / 12 - 1 / (96 * (1 / 2 : ℝ)) = 1 / 16) ∧
      (1 / 12 - 1 / (96 * (3 / 4 : ℝ)) = 5 / 72) ∧ (1 / 12 - 1 / (96 * (1 : ℝ)) = 7 / 96) := by
  norm_num [div_eq_mul_inv]

end

end QuantumComplexityTheory.Shallow2DBoundary.FrontierTheorem
