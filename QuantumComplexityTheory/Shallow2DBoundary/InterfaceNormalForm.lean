/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.FrontierSharpness

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The interface normal form, for premises that bound a success mass

Source: `C1ENUMI5-P41.md`, §4.1 (inventory: P41-3).

**What the source says.** In the framework F a premise `P` that does not mention the sampler is sufficient
only if its "consumable content" is an upper bound on the success mass of the machine class that lies below
the frontier `h - 2 ε / c`. The source is explicit that this is about the consumable content, not about all of
`P`. The literal statement ("`P` implies some frontier point") is not true for all premises: a premise can
rule out the sampler without implying any frontier point.

**What is proved here (`p41_3_heavy`, `p41_3`).** For the premises that are a success-mass bound, namely
`C1enumi^∩(c, η)` and `C1enumi(c, η)`, sufficiency in F is equivalent to being below the frontier:
`SufficientAt ε c P ↔ η < threshold`. Sufficiency is P41-1. For the converse, a four-atom interface model
`Ω = H ⊔ R` (weights `h - δ, δ, δ, 1 - h - δ`, with `δ = 2 ε / c ≤ h`) has a machine with the estimator
guarantee whose success set has mass `1 - δ`, of which the heavy part has mass `h - δ`. So at `η ≥ threshold`
the premise holds in the model while the estimator exists. The threshold is `h - 2 ε / c` for the
heavy-restricted premise (the frontier of the source) and `1 - 2 ε / c` for the unrestricted one (see
`p41_1_unrestricted`).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.InterfaceNormalForm

open scoped _root_.Matrix BigOperators
open C1enumiMonotonicity (C1enumi RelSuccess)
open FrontierTheorem (Prob Prob.mass Estimator C1enumiHeavy C1enumi.toHeavy p41_1_heavy p41_1)
open Classical

noncomputable section

/-! ### Premises and sufficiency -/

/-- A premise that does not mention the sampler: a property of the machine class, the probability space, the
target and the heavy set, in any finite type. -/
def Premise : Type 1 :=
  {Ω : Type} → [Fintype Ω] → [DecidableEq Ω] → Set (Ω → ℝ) → Prob Ω → (Ω → ℝ) → Finset Ω → Prop

/-- The heavy-restricted premise `C1enumi^∩(c, η)` as a premise. -/
def PremHeavy (c η : ℝ) : Premise := fun ℬ μ f H => C1enumiHeavy ℬ μ.toMass f H c η

/-- The premise `C1enumi(c, η)` as a premise. -/
def PremC1 (c η : ℝ) : Premise := fun ℬ μ f _ => C1enumi ℬ μ.toMass f c η

/-- `P` is sufficient in the framework at `(ε, c)`: whenever the heavy set has mass at least `h = 1 / 12`
and `P` holds, no machine of the class has the estimator guarantee, that is, there is no sampler with `ℓ1`
error `ε`. -/
def SufficientAt (ε c : ℝ) (P : Premise) : Prop :=
  ∀ ⦃Ω : Type⦄ [Fintype Ω] [DecidableEq Ω] (ℬ : Set (Ω → ℝ)) (μ : Prob Ω) (f : Ω → ℝ) (H : Finset Ω),
    1 / 12 ≤ μ.mass H → P ℬ μ f H → ¬ ∃ B ∈ ℬ, Estimator μ f ε (c / 2) (c / (2 + c)) B

/-! ### The interface model -/

variable {δ : ℝ}

/-- The weights of the interface model: `Ω = H ⊔ R` with two atoms each, of masses `h - δ, δ` and
`δ, 1 - h - δ`, with `h = 1 / 12`. -/
def wI (δ : ℝ) : Fin 4 → ℝ := ![1 / 12 - δ, δ, δ, 1 - 1 / 12 - δ]

/-- The model probability space. -/
def PI (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 12) : Prob (Fin 4) :=
  ⟨wI δ, fun i => by
    fin_cases i <;> simp [wI] <;> [linarith; linarith; linarith; linarith],
    by rw [Fin.sum_univ_four]; simp [wI]⟩

lemma PI_w (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 12) (i : Fin 4) : (PI δ hδ hδ').w i = wI δ i := rfl

/-- The target: `1` on the heavy instances. -/
def fI : Fin 4 → ℝ := ![1, 1, 0, 0]

/-- The machine of the model: right on the heavy instance that lies in the good set, `0` elsewhere. -/
def BI : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- The heavy set: the first two instances. -/
def HI : Finset (Fin 4) := {0, 1}

/-- The good set: the first instance and the two instances outside the heavy set. -/
def GI : Finset (Fin 4) := {0, 2, 3}

lemma mass_HI (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 12) : (PI δ hδ hδ').mass HI = 1 / 12 := by
  simp [Prob.mass, HI, PI_w, wI]

lemma mass_GI (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 12) : (PI δ hδ hδ').mass GI = 1 - δ := by
  simp [Prob.mass, GI, PI_w, wI]

/-- For `0 < c < 1` the success set of the machine is the good set. -/
lemma success_BI {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : RelSuccess fI c BI = GI := by
  have hnc : ¬ (1 : ℝ) ≤ c := by linarith
  ext β
  simp only [RelSuccess, Finset.mem_filter, Finset.mem_univ, true_and, GI, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases β
  · simp [fI, BI, hc0.le]
  · simp [fI, BI, hnc]
  · simp [fI, BI]
  · simp [fI, BI]

/-- The machine has the estimator guarantee when `δ = 2 ε / c`. -/
lemma estimator_BI {ε c : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 12) (heq : δ = 2 * ε / c) :
    Estimator (PI δ hδ hδ') fI ε (c / 2) (c / (2 + c)) BI := by
  refine ⟨GI, ?_, ?_⟩
  · rw [mass_GI hδ hδ', heq, FrontierTheorem.route_B_mass]
  · intro β hβ
    fin_cases β
    · simp [fI, BI]
      positivity
    · simp [GI] at hβ
    · simp [fI, BI]
    · simp [fI, BI]

/-- The heavy part of the success set has mass `h - δ`. -/
lemma heavy_success_BI {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 12) :
    (PI δ hδ hδ').mass (HI ∩ RelSuccess fI c BI) = 1 / 12 - δ := by
  rw [success_BI hc0 hc1]
  have hint : HI ∩ GI = ({0} : Finset (Fin 4)) := by
    ext β
    simp [HI, GI]
  rw [hint]
  simp [Prob.mass, PI_w, wI]

/-- **`P41-3`, for the heavy-restricted premise.** It is sufficient in the framework at `(ε, c)` if and only
if `η < h - 2 ε / c`. -/
theorem p41_3_heavy {ε c η : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hε : 0 ≤ ε) (hδ : 2 * ε / c ≤ 1 / 12) :
    SufficientAt ε c (PremHeavy c η) ↔ η < 1 / 12 - 2 * ε / c := by
  constructor
  · intro hs
    by_contra hcon
    have hle : 1 / 12 - 2 * ε / c ≤ η := by linarith
    have hδ0 : 0 ≤ 2 * ε / c := div_nonneg (mul_nonneg (by norm_num) hε) hc0.le
    have hm : 1 / 12 ≤ (PI (2 * ε / c) hδ0 hδ).mass HI := by rw [mass_HI hδ0 hδ]
    have hpre : (PremHeavy c η) ({BI} : Set (Fin 4 → ℝ)) (PI (2 * ε / c) hδ0 hδ) fI HI := by
      intro B hB
      simp only [Set.mem_singleton_iff] at hB
      subst hB
      rw [Prob.toMass_mass, heavy_success_BI hc0 hc1 hδ0 hδ]
      exact hle
    exact hs {BI} (PI (2 * ε / c) hδ0 hδ) fI HI hm hpre ⟨BI, Set.mem_singleton _, estimator_BI hc0 hδ0 hδ rfl⟩
  · intro hη _ _ _ ℬ μ f H hH hpre
    exact p41_1_heavy ℬ μ f H hH hc0 hη hpre

/-- **`P41-3`, for the unrestricted premise.** It is sufficient in the framework at `(ε, c)` if and only if
`η < 1 - 2 ε / c`. -/
theorem p41_3 {ε c η : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hε : 0 ≤ ε) (hδ : 2 * ε / c ≤ 1 / 12) :
    SufficientAt ε c (PremC1 c η) ↔ η < 1 - 2 * ε / c := by
  constructor
  · intro hs
    by_contra hcon
    have hle : 1 - 2 * ε / c ≤ η := by linarith
    have hδ0 : 0 ≤ 2 * ε / c := div_nonneg (mul_nonneg (by norm_num) hε) hc0.le
    have hm : 1 / 12 ≤ (PI (2 * ε / c) hδ0 hδ).mass HI := by rw [mass_HI hδ0 hδ]
    have hpre : (PremC1 c η) ({BI} : Set (Fin 4 → ℝ)) (PI (2 * ε / c) hδ0 hδ) fI HI := by
      intro B hB
      simp only [Set.mem_singleton_iff] at hB
      subst hB
      rw [success_BI hc0 hc1, Prob.toMass_mass, mass_GI hδ0 hδ]
      exact hle
    exact hs {BI} (PI (2 * ε / c) hδ0 hδ) fI HI hm hpre ⟨BI, Set.mem_singleton _, estimator_BI hc0 hδ0 hδ rfl⟩
  · intro hη _ _ _ ℬ μ f H hH hpre hcontr
    obtain ⟨B, hB, hE⟩ := hcontr
    have hle := FrontierTheorem.mass_success_ge μ f hE (FrontierTheorem.route_B_rel c hc0)
    rw [FrontierTheorem.route_B_mass] at hle
    have h3 := le_trans hle (hpre B hB)
    linarith

end

end QuantumComplexityTheory.Shallow2DBoundary.InterfaceNormalForm
