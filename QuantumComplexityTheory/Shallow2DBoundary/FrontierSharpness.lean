/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.FrontierTheorem

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The frontier inequality is sharp

Source: `C1ENUMI5-P41.md`, §2.3 and appendix A.2 (inventory: P41-1b).

**The model.** `24` instances of equal weight. The heavy set `H24` is the first two instances, of mass
`2 / 24 = 1 / 12`. The target `f24` is `1` on `H24` and `0` elsewhere. The machine `B24` is right on the first
instance and `0` elsewhere. The good set `G24` is everything but the second instance, of mass `23 / 24`.

**What it shows (`p41_1b`).** With `c = 1 / 4` and `ε = 1 / 192` the threshold of the frontier theorem is
`1 / 12 - 2 ε / c = 1 / 24`. In this model: the machine has the estimator guarantee (with `ηG = 1 / 8` and
`ν = 1 / 9`, the relative error is `c` and the good set has mass exactly `1 - 2 ε / c`); its success set is
`G24`; so the heavy-restricted premise `C1enumi^∩(c, η)` holds with `η = 1 / 24`, at equality, while the
estimator exists. Hence the strict inequality of `p41_1_heavy` cannot be relaxed to `≤` (`p41_1b_no_le`).

**About the unrestricted premise.** Here the success mass is `23 / 24`, far above `η = 1 / 24`: the
unrestricted premise `C1enumi(c, η)` does not hold in this model. The model of the source lets the machine be
arbitrary outside `H ∩ G`, which the exact estimator guarantee does not allow; so the sharpness is for the
heavy-restricted premise (see STATUS §9.85 and `p41_1_unrestricted`).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.FrontierSharpness

open scoped _root_.Matrix BigOperators
open C1enumiMonotonicity (RelSuccess)
open FrontierTheorem (Prob Prob.mass Estimator C1enumiHeavy)
open Classical

noncomputable section

/-- The weights of the model: `24` equal weights. -/
def w24 : Fin 24 → ℝ := fun _ => 1 / 24

/-- The model probability space. -/
def P24 : Prob (Fin 24) := ⟨w24, fun _ => by unfold w24; positivity, by simp [w24]⟩

lemma P24_w (a : Fin 24) : P24.w a = 1 / 24 := rfl

/-- The target: `1` on the two heavy instances, `0` elsewhere. -/
def f24 : Fin 24 → ℝ := fun β => if (β : ℕ) < 2 then 1 else 0

/-- The heavy set: the first two instances. -/
def H24 : Finset (Fin 24) := {0, 1}

/-- The machine: right on the first instance, `0` elsewhere. -/
def B24 : Fin 24 → ℝ := fun β => if (β : ℕ) = 0 then 1 else 0

/-- The good set: everything but the second instance. -/
def G24 : Finset (Fin 24) := Finset.univ \ {1}

lemma mass_single (a : Fin 24) : P24.mass {a} = 1 / 24 := by
  simp [Prob.mass, P24_w]

lemma mass_H24 : P24.mass H24 = 1 / 12 := by
  simp [Prob.mass, H24, P24_w]
  norm_num

lemma mass_G24 : P24.mass G24 = 23 / 24 := by
  have hc : (Finset.univ \ ({1} : Finset (Fin 24))).card = 23 := by
    rw [Finset.card_sdiff]
    norm_num [Finset.card_univ, Fintype.card_fin, Finset.card_singleton, Finset.inter_univ]
  simp [Prob.mass, G24, P24_w, hc]
  norm_num

/-- The machine has the estimator guarantee, with parameters `ηG = 1 / 8` and `ν = 1 / 9`. -/
lemma estimator_B24 : Estimator P24 f24 (1 / 192) (1 / 8) (1 / 9) B24 := by
  refine ⟨G24, ?_, ?_⟩
  · rw [mass_G24]
    norm_num
  · intro β hβ
    have h1 : β ≠ 1 := fun h => (Finset.mem_sdiff.mp hβ).2 (Finset.mem_singleton.mpr h)
    by_cases h0 : β = 0
    · subst h0
      norm_num [f24, B24]
    · have h2 : 2 ≤ (β : ℕ) := by omega
      have hv : (β : ℕ) ≠ 0 := by exact_mod_cast h0
      have hf : f24 β = 0 := by simp [f24, Nat.not_lt.mpr h2]
      simp [B24, hv, hf]

/-- The success set of the machine at tolerance `1 / 4` is the good set. -/
lemma success_B24 : RelSuccess f24 (1 / 4) B24 = G24 := by
  ext β
  simp only [RelSuccess, Finset.mem_filter, Finset.mem_univ, true_and, G24, Finset.mem_sdiff,
    Finset.mem_singleton]
  by_cases h1 : β = 1
  · subst h1
    norm_num [f24, B24]
  · by_cases h0 : β = 0
    · subst h0
      norm_num [f24, B24]
    · have h2 : 2 ≤ (β : ℕ) := by omega
      have hv : (β : ℕ) ≠ 0 := by exact_mod_cast h0
      have hf : f24 β = 0 := by simp [f24, Nat.not_lt.mpr h2]
      simp [B24, hv, hf, h1]

/-- The success mass is `23 / 24`: the unrestricted premise does not hold at `η = 1 / 24`. -/
lemma mass_success_B24 : P24.mass (RelSuccess f24 (1 / 4) B24) = 23 / 24 := by
  rw [success_B24, mass_G24]

/-- The heavy-restricted premise holds in the model, at the threshold. -/
lemma heavy_B24 : C1enumiHeavy {B24} P24.toMass f24 H24 (1 / 4) (1 / 24) := by
  intro B hB
  simp only [Set.mem_singleton_iff] at hB
  subst hB
  rw [success_B24]
  have hint : H24 ∩ G24 = ({0} : Finset (Fin 24)) := by
    ext β
    simp [H24, G24]
  rw [hint, Prob.toMass_mass, mass_single]

/-- **`P41-1b` (sharpness).** At `η = h - 2 ε / c` the heavy-restricted premise holds in the model, while the
estimator exists: the conclusion of the frontier theorem fails at equality. -/
theorem p41_1b :
    (1 / 24 : ℝ) = 1 / 12 - 2 * (1 / 192) / (1 / 4) ∧
      C1enumiHeavy {B24} P24.toMass f24 H24 (1 / 4) (1 / 24) ∧
      ∃ B ∈ ({B24} : Set (Fin 24 → ℝ)), Estimator P24 f24 (1 / 192) (1 / 8) (1 / 9) B := by
  refine ⟨by norm_num, heavy_B24, B24, Set.mem_singleton _, estimator_B24⟩

/-- The strict inequality of the frontier theorem cannot be relaxed to `≤`, for the heavy-restricted premise. -/
theorem p41_1b_no_le :
    ¬ ∀ (ℬ : Set (Fin 24 → ℝ)) (μ : Prob (Fin 24)) (f : Fin 24 → ℝ) (H : Finset (Fin 24)) {ε c η : ℝ},
      0 < c → η ≤ 1 / 12 - 2 * ε / c → C1enumiHeavy ℬ μ.toMass f H c η →
        ¬ ∃ B ∈ ℬ, Estimator μ f ε (c / 2) (c / (2 + c)) B := by
  intro h
  have hle : (1 / 24 : ℝ) ≤ 1 / 12 - 2 * (1 / 192) / (1 / 4) := by rw [(p41_1b).1]
  have h1 := h {B24} P24 f24 H24 (c := 1 / 4) (η := 1 / 24) (ε := 1 / 192) (by norm_num) hle heavy_B24
  apply h1
  refine ⟨B24, Set.mem_singleton _, ?_⟩
  have hηG : ((1 / 4) / 2 : ℝ) = 1 / 8 := by norm_num
  have hν : ((1 / 4) / (2 + 1 / 4) : ℝ) = 1 / 9 := by norm_num
  rw [hηG, hν]
  exact estimator_B24

end

end QuantumComplexityTheory.Shallow2DBoundary.FrontierSharpness
