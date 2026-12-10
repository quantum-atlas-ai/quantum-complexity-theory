/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.InterfaceNormalForm

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The ceiling: how weak the premise can get

Source: `C1ENUMI5-P41.md`, §4.2 (inventory: P41-4).

**Relative family.** For `c ≥ 1` the premise `C1enumi(c, η)` is false whenever the class contains the zero
machine and `η < 1`: the zero machine succeeds everywhere (`not_C1enumi_of_one_le`). For `0 < c < 1` a
sufficient premise has `η < h - 2 ε`, so the admissible failure mass is bounded by
`sup_{c < 1} (h - 2 ε / c) = h - 2 ε`, not attained (`ceiling_rel`); with `ε = 1 / 192` this is `7 / 96`, which
is `7 / 4` times the L7 point `1 / 24` (`ceiling_rel_inst`). For the unrestricted premise the ceiling is
`1 - 2 ε` (`ceiling_unrestricted`; see `p41_1_unrestricted`).

**Additive family.** `Add(δ, η)`: the success condition is the additive error `|B - f| ≤ δ`. For `δ ≥ 1 / 2`
the premise is false whenever the class contains the constant machine `1 / 2` and `0 ≤ f ≤ 1`
(`not_Add_of_half_le`). With the additive estimator guarantee (`EstimatorAdd`) the same bookkeeping gives the
threshold `h - 2 ε / δ`, and the interface normal form of the additive family holds on `0 < δ < 1 / 2`
(`p41_4_add_iff`). So its ceiling is `h - 4 ε` (`ceiling_add`); with `ε = 1 / 192` this is `1 / 16`, which is
`3 / 2` times the L7 point (`ceiling_add_inst`).

**Relation between the families.** For `0 ≤ f ≤ 1` a relative-`x` success is an additive-`x` success
(`RelSuccess_subset_AddSuccess`); the converse fails (`not_Add_implies_Rel`). The two families share the curve
`η < h - 2 ε / x`; the additive family only shortens the window from `(0, 1)` to `(0, 1 / 2)`, so the relative
family gives the weaker admissible points.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.FrontierCeiling

open scoped _root_.Matrix BigOperators
open C1enumiMonotonicity (C1enumi RelSuccess Mass)
open FrontierTheorem (Prob Prob.mass Estimator C1enumiHeavy C1enumi.toHeavy p41_1_heavy p41_1 route_B_rel route_B_mass)
open InterfaceNormalForm (Premise PremHeavy PremC1 SufficientAt p41_3_heavy p41_3 PI PI_w wI fI BI HI GI mass_HI
  mass_GI)
open Classical

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ### 1. The relative family -/

omit [DecidableEq Ω] in
/-- The zero machine succeeds everywhere at tolerance `c ≥ 1`, for a nonnegative target. -/
lemma RelSuccess_zero {c : ℝ} (hc : 1 ≤ c) {f : Ω → ℝ} (hf : ∀ β, 0 ≤ f β) :
    RelSuccess f c (fun _ => 0) = Finset.univ := by
  ext β
  simp only [RelSuccess, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  have h1 : |(0 : ℝ) - f β| = f β := by rw [zero_sub, abs_neg, abs_of_nonneg (hf β)]
  rw [h1]
  have h2 : (1 : ℝ) * f β ≤ c * f β := mul_le_mul_of_nonneg_right hc (hf β)
  rw [one_mul] at h2
  linarith

/-- **The relative family is degenerate for `c ≥ 1`.** -/
theorem not_C1enumi_of_one_le (ℬ : Set (Ω → ℝ)) (μ : Prob Ω) {f : Ω → ℝ} (hf : ∀ β, 0 ≤ f β)
    (hzero : (fun _ => (0 : ℝ)) ∈ ℬ) {c : ℝ} (hc : 1 ≤ c) {η : ℝ} (hη : η < 1) :
    ¬ C1enumi ℬ μ.toMass f c η := by
  intro h
  have h1 := h (fun _ => (0 : ℝ)) hzero
  rw [Prob.toMass_mass, RelSuccess_zero hc hf, Prob.mass_univ] at h1
  linarith

/-- The threshold decreases with `c`: for `c ≤ 1`, `2 ε / c ≥ 2 ε` when `ε ≥ 0`. -/
lemma two_eps_div_ge_of_le_one {ε c : ℝ} (hε : 0 ≤ ε) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    2 * ε ≤ 2 * ε / c := by
  rw [le_div_iff₀ hc0]
  have h2 := mul_le_mul_of_nonneg_left hc1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε)
  nlinarith

omit [DecidableEq Ω] in
/-- **The ceiling of the relative family, heavy-restricted premise.** For `0 < c < 1` a sufficient premise has
`η < h - 2 ε`: the supremum over `c < 1` of the threshold is `h - 2 ε`, not attained. -/
theorem ceiling_rel {ε c η : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hε : 0 ≤ ε) (hδ : 2 * ε / c ≤ 1 / 12)
    (hs : SufficientAt ε c (PremHeavy c η)) : η < 1 / 12 - 2 * ε := by
  have h1 := (p41_3_heavy hc0 hc1 hε hδ).mp hs
  have h2 := two_eps_div_ge_of_le_one hε hc0 hc1.le
  linarith

/-- With `ε = 1 / 192` the ceiling is `7 / 96`, which is `7 / 4` times the L7 point `1 / 24`. -/
lemma ceiling_rel_inst : (1 / 12 - 2 * (1 / 192) : ℝ) = 7 / 96 ∧ ((7 / 96) / (1 / 24) : ℝ) = 7 / 4 := by
  constructor <;> norm_num

omit [DecidableEq Ω] in
/-- **The ceiling for the unrestricted premise** (an observation of this repository): `1 - 2 ε`; with
`ε = 1 / 192` this is `95 / 96`. -/
theorem ceiling_unrestricted {ε c η : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hε : 0 ≤ ε) (hδ : 2 * ε / c ≤ 1 / 12)
    (hs : SufficientAt ε c (PremC1 c η)) : η < 1 - 2 * ε := by
  have h1 := (p41_3 hc0 hc1 hε hδ).mp hs
  have h2 := two_eps_div_ge_of_le_one hε hc0 hc1.le
  linarith

lemma ceiling_unrestricted_inst : (1 - 2 * (1 / 192) : ℝ) = 95 / 96 := by norm_num

/-! ### 2. The additive family -/

/-- The additive success set: additive error at most `δ`. -/
def AddSuccess (f : Ω → ℝ) (δ : ℝ) (B : Ω → ℝ) : Finset Ω :=
  Finset.univ.filter fun β => |B β - f β| ≤ δ

/-- The additive premise `Add(δ, η)`. -/
def Add (ℬ : Set (Ω → ℝ)) (μ : Mass Ω) (f : Ω → ℝ) (δ η : ℝ) : Prop :=
  ∀ B ∈ ℬ, μ.mass (AddSuccess f δ B) ≤ η

/-- The heavy-restricted additive premise. -/
def AddHeavy (ℬ : Set (Ω → ℝ)) (μ : Mass Ω) (f : Ω → ℝ) (H : Finset Ω) (δ η : ℝ) : Prop :=
  ∀ B ∈ ℬ, μ.mass (H ∩ AddSuccess f δ B) ≤ η

/-- The additive estimator guarantee: a good set of mass at least `1 - ε / ηG` with additive error at most
`ηG` on it. -/
def EstimatorAdd (μ : Prob Ω) (f : Ω → ℝ) (ε ηG : ℝ) (B : Ω → ℝ) : Prop :=
  ∃ G : Finset Ω, 1 - ε / ηG ≤ μ.mass G ∧ ∀ β ∈ G, |B β - f β| ≤ ηG

/-- `P` is sufficient in the additive family at `(ε, δ)`. -/
def SufficientAddAt (ε δ : ℝ) (P : Premise) : Prop :=
  ∀ ⦃Ω : Type⦄ [Fintype Ω] [DecidableEq Ω] (ℬ : Set (Ω → ℝ)) (μ : Prob Ω) (f : Ω → ℝ) (H : Finset Ω),
    1 / 12 ≤ μ.mass H → P ℬ μ f H → ¬ ∃ B ∈ ℬ, EstimatorAdd μ f ε (δ / 2) B

/-- The heavy-restricted additive premise as a premise. -/
def PremAddHeavy (δ η : ℝ) : Premise := fun ℬ μ f H => AddHeavy ℬ μ.toMass f H δ η

omit [DecidableEq Ω] in
/-- The constant machine `1 / 2` has additive error at most `1 / 2` everywhere on a target in `[0, 1]`. -/
lemma AddSuccess_half {f : Ω → ℝ} (hf : ∀ β, f β ∈ Set.Icc 0 1) :
    AddSuccess f (1 / 2) (fun _ => 1 / 2) = Finset.univ := by
  ext β
  simp only [AddSuccess, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rw [abs_le]
  obtain ⟨h0, h1⟩ := hf β
  constructor <;> linarith

/-- **The additive family is degenerate for `δ ≥ 1 / 2`.** -/
theorem not_Add_of_half_le (ℬ : Set (Ω → ℝ)) (μ : Prob Ω) {f : Ω → ℝ} (hf : ∀ β, f β ∈ Set.Icc 0 1)
    (hhalf : (fun _ => (1 / 2 : ℝ)) ∈ ℬ) {δ : ℝ} (hδ : 1 / 2 ≤ δ) {η : ℝ} (hη : η < 1) :
    ¬ Add ℬ μ.toMass f δ η := by
  intro h
  have h1 := h (fun _ => (1 / 2 : ℝ)) hhalf
  have h2 : AddSuccess f (1 / 2) (fun _ => (1 / 2 : ℝ)) ⊆ AddSuccess f δ (fun _ => (1 / 2 : ℝ)) := by
    intro β hβ
    simp only [AddSuccess, Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
    exact le_trans hβ hδ
  have h3 : μ.mass (AddSuccess f δ (fun _ => (1 / 2 : ℝ))) = 1 := by
    refine le_antisymm (Prob.mass_le_one _ _) ?_
    calc 1 = μ.mass (AddSuccess f (1 / 2) (fun _ => (1 / 2 : ℝ))) := by rw [AddSuccess_half hf, Prob.mass_univ]
      _ ≤ μ.mass (AddSuccess f δ (fun _ => (1 / 2 : ℝ))) := μ.mass_mono h2
  rw [Prob.toMass_mass, h3] at h1
  linarith

/-- **The frontier theorem in the additive family.** With `ηG = δ / 2` the additive premise is sufficient at
`η < h - 2 ε / δ`. -/
theorem p41_4_add_frontier (ℬ : Set (Ω → ℝ)) (μ : Prob Ω) (f : Ω → ℝ) (H : Finset Ω) (hH : 1 / 12 ≤ μ.mass H)
    {ε δ η : ℝ} (hδ0 : 0 < δ) (hη : η < 1 / 12 - 2 * ε / δ) (hpre : AddHeavy ℬ μ.toMass f H δ η) :
    ¬ ∃ B ∈ ℬ, EstimatorAdd μ f ε (δ / 2) B := by
  rintro ⟨B, hB, ⟨G, hG, hrel⟩⟩
  have hsub : G ⊆ AddSuccess f δ B := by
    intro β hβ
    simp only [AddSuccess, Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_trans (hrel β hβ) (by linarith)
  have h1 := μ.mass_inter_ge H G
  rw [FrontierTheorem.route_B_mass] at hG
  have h2 : 1 / 12 - 2 * ε / δ ≤ μ.mass (H ∩ G) := by linarith
  have hle : 1 / 12 - 2 * ε / δ ≤ μ.mass (H ∩ AddSuccess f δ B) :=
    le_trans h2 (μ.mass_mono (Finset.inter_subset_inter (Finset.Subset.refl H) hsub))
  have h3 := le_trans hle (hpre B hB)
  linarith

/-- In the interface model the machine has additive error `0` on the good set, and for `δ < 1 / 2` its additive
success set is the good set. -/
lemma AddSuccess_BI {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) : AddSuccess fI δ BI = GI := by
  ext β
  simp only [AddSuccess, Finset.mem_filter, Finset.mem_univ, true_and, GI, Finset.mem_insert,
    Finset.mem_singleton]
  have hnc : ¬ (1 : ℝ) ≤ δ := by linarith
  fin_cases β
  · simp [fI, BI, hδ0.le]
  · simp [fI, BI, hnc]
  · simp [fI, BI, hδ0.le]
  · simp [fI, BI, hδ0.le]

lemma estimator_add_BI {ε δ : ℝ} (hδ0 : 0 < δ) (hε : 0 ≤ ε) (hδ : 2 * ε / δ ≤ 1 / 12) :
    EstimatorAdd (PI (2 * ε / δ) (by positivity) hδ) fI ε (δ / 2) BI := by
  refine ⟨GI, ?_, ?_⟩
  · rw [mass_GI (by positivity) hδ, ← route_B_mass]
  · intro β hβ
    fin_cases β
    · simp [fI, BI]
      positivity
    · simp [GI] at hβ
    · simp [fI, BI]
      positivity
    · simp [fI, BI]
      positivity

/-- **The interface normal form of the additive family.** -/
theorem p41_4_add_iff {ε δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε : 0 ≤ ε)
    (hδ : 2 * ε / δ ≤ 1 / 12) :
    SufficientAddAt ε δ (PremAddHeavy δ η) ↔ η < 1 / 12 - 2 * ε / δ := by
  constructor
  · intro hs
    by_contra hcon
    have hle : 1 / 12 - 2 * ε / δ ≤ η := by linarith
    have hd0 : 0 ≤ 2 * ε / δ := by positivity
    have hm : 1 / 12 ≤ (PI (2 * ε / δ) hd0 hδ).mass HI := by rw [mass_HI hd0 hδ]
    have hpre : (PremAddHeavy δ η) ({BI} : Set (Fin 4 → ℝ)) (PI (2 * ε / δ) hd0 hδ) fI HI := by
      intro B hB
      simp only [Set.mem_singleton_iff] at hB
      subst hB
      have hint : HI ∩ GI = ({0} : Finset (Fin 4)) := by
        ext β
        simp [HI, GI]
      rw [AddSuccess_BI hδ0 hδ1, hint, Prob.toMass_mass]
      simp only [Prob.mass, PI_w, wI, Finset.sum_singleton]
      exact hle
    exact hs {BI} (PI (2 * ε / δ) hd0 hδ) fI HI hm hpre ⟨BI, Set.mem_singleton _, estimator_add_BI hδ0 hε hδ⟩
  · intro hη _ _ _ ℬ μ f H hH hpre
    exact p41_4_add_frontier ℬ μ f H hH hδ0 hη hpre

/-- **The ceiling of the additive family:** `h - 4 ε`, since `δ < 1 / 2`. -/
theorem ceiling_add {ε δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε : 0 ≤ ε) (hδ : 2 * ε / δ ≤ 1 / 12)
    (hs : SufficientAddAt ε δ (PremAddHeavy δ η)) : η < 1 / 12 - 4 * ε := by
  have h1 := (p41_4_add_iff hδ0 hδ1 hε hδ).mp hs
  have h2 : 1 / 12 - 2 * ε / δ ≤ 1 / 12 - 4 * ε := by
    have h3 : 4 * ε ≤ 2 * ε / δ := by
      rw [le_div_iff₀ hδ0]
      have h4 := mul_le_mul_of_nonneg_left hδ1.le hε
      nlinarith
    linarith
  exact lt_of_lt_of_le h1 h2

/-- With `ε = 1 / 192` the ceiling is `1 / 16`, which is `3 / 2` times the L7 point `1 / 24`. -/
lemma ceiling_add_inst : (1 / 12 - 4 * (1 / 192) : ℝ) = 1 / 16 ∧ ((1 / 16) / (1 / 24) : ℝ) = 3 / 2 := by
  constructor <;> norm_num

/-! ### 3. Relation between the families -/

omit [DecidableEq Ω] in
/-- For a target in `[0, 1]`, a relative-`x` success is an additive-`x` success. -/
lemma RelSuccess_subset_AddSuccess {f : Ω → ℝ} (hf : ∀ β, f β ∈ Set.Icc 0 1) {x : ℝ} (hx : 0 ≤ x) (B : Ω → ℝ) :
    RelSuccess f x B ⊆ AddSuccess f x B := by
  intro β hβ
  simp only [RelSuccess, Finset.mem_filter, Finset.mem_univ, true_and] at hβ
  simp only [AddSuccess, Finset.mem_filter, Finset.mem_univ, true_and]
  calc |B β - f β| ≤ x * f β := hβ
    _ ≤ x * 1 := mul_le_mul_of_nonneg_left (hf β).2 hx
    _ = x := mul_one _

/-- The converse fails: with `f = 2⁻²⁰` (written `1 / 1048576`) and `B = f + 1 / 4` the additive error is `1 / 4`,
but the relative error is `2²⁰ / 4 = 2¹⁸`. -/
lemma not_Add_implies_Rel :
    ¬ ∀ (f : Fin 1 → ℝ) (B : Fin 1 → ℝ) (x : ℝ), AddSuccess f x B = Finset.univ → RelSuccess f x B = Finset.univ := by
  intro h
  have hadd : AddSuccess (fun _ => (1 : ℝ) / 1048576) (1 / 4) (fun _ => (1 : ℝ) / 1048576 + 1 / 4) =
      (Finset.univ : Finset (Fin 1)) := by
    ext β
    fin_cases β
    simp [AddSuccess]
  have h1 := h (fun _ => (1 : ℝ) / 1048576) (fun _ => (1 : ℝ) / 1048576 + 1 / 4) (1 / 4) hadd
  have hrel : RelSuccess (fun _ => (1 : ℝ) / 1048576) (1 / 4) (fun _ => (1 : ℝ) / 1048576 + 1 / 4) =
      (∅ : Finset (Fin 1)) := by
    ext β
    fin_cases β
    simp [RelSuccess]
    norm_num
  rw [hrel] at h1
  simp at h1

end

end QuantumComplexityTheory.Shallow2DBoundary.FrontierCeiling
