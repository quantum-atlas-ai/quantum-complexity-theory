/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The uniform phase is not preserved by multiplication by `c`: the claim of the source holds for `c = 1` only

Source: `C1ENUMI3-P33.md`, §2 (document proposition P33-1; inventory label P33-2, P9.126).

**The claim of the source.** With i.i.d. uniform phases on `[0, 2π)`, the interpolation acts on each gate as
`φ ↦ c φ` with `c = 1 - θ / m ∈ (0, 1]`; the map `φ ↦ c φ mod 2π` is called a bijective linear automorphism of
the torus that preserves Haar measure; hence the distribution of the circuits is the same for every `θ`, and
the total variation distance is exactly `0`.

**What is true.** For `0 < c < 1` the image of `[0, 2π)` under `φ ↦ c φ` is `[0, 2πc)`: the map is neither
surjective nor injective on the circle. The law of `c φ` is the uniform law restricted to `[0, 2πc)` and
rescaled by `1 / c` (`law_eq_smul`); it puts probability `1` on that interval while the uniform law puts `c`
there (`law_Ico`, `unif_Ico_c`), so the two laws are different (`not_uniform`). Their total variation distance
is exactly `1 - c` (`TV_exact`), not `0`. Only `c = 1` gives the uniform law back (`law_one`,
`TV_one`). So the claim of the source holds for `θ = 0` only; its reading ("the total variation constant is no
obstacle for the natural continuous family") does not follow.

**Conventions.** `tvDist` is the total variation distance of the library, which is twice the usual one for
probability measures; `TV μ ν := tvDist μ ν / 2` is the usual one. For `N` independent phases the same
computation gives `TV = 1 - c ^ N` on the product space; that step is not formalised here.

**What is not disputed.** For a nonzero integer `n`, the map `φ ↦ n φ` on the circle is an automorphism and
preserves the uniform law; the interpolation never has such a parameter except `c = 1`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.IIDPhaseExactZero

open scoped ENNReal
open MeasureTheory Set

noncomputable section

/-- The usual total variation distance of two measures (half the `tvDist` of the library). -/
def TV (μ ν : Measure ℝ) : ℝ := tvDist μ ν / 2

/-- Lebesgue measure restricted to the phase interval `[0, 2π)`. -/
def Leb : Measure ℝ := volume.restrict (Ico 0 (2 * Real.pi))

lemma measurableSet_Ico2 (a b : ℝ) : MeasurableSet (Ico a b) := measurableSet_Ico

lemma Leb_univ : Leb Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [Leb, Measure.restrict_apply_univ (Ico 0 (2 * Real.pi)), Real.volume_Ico, sub_zero]

/-- The uniform phase on `[0, 2π)`. -/
def unif : Measure ℝ := (ENNReal.ofReal (2 * Real.pi))⁻¹ • Leb

instance : IsProbabilityMeasure unif := ⟨by
  rw [unif, Measure.smul_apply, Leb_univ, smul_eq_mul]
  refine ENNReal.inv_mul_cancel ?_ ENNReal.ofReal_ne_top
  intro h
  have h4 := ENNReal.ofReal_eq_zero.mp h
  linarith [Real.pi_pos]⟩

/-- `2π c ≤ 2π` for `c ≤ 1`. -/
lemma two_pi_mul_le (c : ℝ) (hc1 : c ≤ 1) : 2 * Real.pi * c ≤ 2 * Real.pi := by
  simpa using mul_le_mul_of_nonneg_left hc1 (show (0 : ℝ) ≤ 2 * Real.pi by positivity)

/-- The uniform mass of an interval `[a, b) ⊆ [0, 2π)`. -/
lemma unif_Ico {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2 * Real.pi) :
    unif (Ico a b) = ENNReal.ofReal ((b - a) / (2 * Real.pi)) := by
  have hint : Ico a b ∩ Ico 0 (2 * Real.pi) = Ico a b := by
    ext x
    simp only [mem_inter_iff, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨_, _⟩⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩
  rw [unif, Measure.smul_apply, Leb, Measure.restrict_apply (measurableSet_Ico2 _ _), hint, Real.volume_Ico,
    smul_eq_mul, ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_eq_mul_inv, mul_comm]

/-- The law of the phase `c • φ` for a uniform phase `φ`: the pushforward of `unif` under multiplication by
`c`. -/
def law (c : ℝ) : Measure ℝ := Measure.map (fun x => c * x) unif

instance (c : ℝ) : IsProbabilityMeasure (law c) := ⟨by
  rw [law, Measure.map_apply (measurable_const_mul c) MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- **The law of `c • φ` is the uniform law restricted to `[0, 2πc)` and rescaled by `1 / c`** (`0 < c ≤ 1`). -/
theorem law_eq_smul (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    law c = (ENNReal.ofReal c)⁻¹ • (unif.restrict (Ico 0 (2 * Real.pi * c))) := by
  have hL : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpre : ∀ B : Set ℝ,
      (fun x => c * x) ⁻¹' B ∩ Ico 0 (2 * Real.pi) =
        (fun x => c * x) ⁻¹' (B ∩ Ico 0 (2 * Real.pi * c)) := by
    intro B
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ico]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by nlinarith, by nlinarith⟩
  have hint2 : Ico 0 (2 * Real.pi * c) ∩ Ico 0 (2 * Real.pi) = Ico 0 (2 * Real.pi * c) := by
    ext x
    simp only [mem_inter_iff, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨_, _⟩⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2⟩, ⟨h1, by nlinarith⟩⟩
  have hinv : (ENNReal.ofReal |(c : ℝ)⁻¹|) = (ENNReal.ofReal c)⁻¹ := by
    rw [abs_of_pos (inv_pos.2 hc), ENNReal.ofReal_inv_of_pos hc]
  refine Measure.ext fun A hA => ?_
  rw [law, Measure.map_apply (measurable_const_mul c) hA, unif, Measure.smul_apply, smul_eq_mul,
    Leb, Measure.restrict_apply (hA.preimage (measurable_const_mul c)),
    hpre A, ← Measure.map_apply (measurable_const_mul c) (hA.inter (measurableSet_Ico2 _ _)),
    Real.map_volume_mul_left (ne_of_gt hc), Measure.smul_apply, smul_eq_mul, hinv,
    Measure.smul_apply, Measure.restrict_apply hA, Measure.smul_apply,
    Measure.restrict_apply (hA.inter (measurableSet_Ico2 _ _)), inter_assoc, hint2, smul_eq_mul]
  ring

/-- The law of `c • φ` puts probability `1` on `[0, 2πc)`. -/
lemma law_Ico (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) : law c (Ico 0 (2 * Real.pi * c)) = 1 := by
  have hratio : (2 * Real.pi * c - 0) / (2 * Real.pi) = c := by
    rw [sub_zero]
    field_simp
  rw [law_eq_smul c hc hc1, Measure.smul_apply, Measure.restrict_apply (measurableSet_Ico2 _ _), inter_self,
    unif_Ico (le_refl 0) (two_pi_mul_le c hc1), hratio, smul_eq_mul]
  refine ENNReal.inv_mul_cancel ?_ ENNReal.ofReal_ne_top
  intro h
  have h4 := ENNReal.ofReal_eq_zero.mp h
  linarith

/-- The uniform law puts probability `c` on `[0, 2πc)` (`0 < c ≤ 1`). -/
lemma unif_Ico_c (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    unif (Ico 0 (2 * Real.pi * c)) = ENNReal.ofReal c := by
  have hratio : (2 * Real.pi * c - 0) / (2 * Real.pi) = c := by
    rw [sub_zero]
    field_simp
  rw [unif_Ico (le_refl 0) (two_pi_mul_le c hc1), hratio]

/-- **The two laws are not the same for `0 < c < 1`.** -/
theorem not_uniform (c : ℝ) (hc : 0 < c) (hc1 : c < 1) : law c ≠ unif := by
  intro h
  have h1 := congrArg (fun μ : Measure ℝ => μ (Ico 0 (2 * Real.pi * c))) h
  rw [law_Ico c hc hc1.le, unif_Ico_c c hc hc1.le] at h1
  have h2 : (1 : ℝ≥0∞) ≠ ENNReal.ofReal c := by
    intro h3
    have h5 := congrArg ENNReal.toReal h3
    have h6 : (1 : ℝ) = c := by
      simpa [ENNReal.toReal_ofReal hc.le] using h5
    linarith
  exact h2 h1

/-- A measure is below its multiple by a scalar at least `1`. -/
lemma le_smul_self {k : ℝ≥0∞} (ρ : Measure ℝ) (hk : 1 ≤ k) : ρ ≤ k • ρ := by
  rw [Measure.le_iff]
  intro A hA
  rw [Measure.smul_apply, smul_eq_mul]
  exact le_mul_of_one_le_left (by simp) hk

/-- **The exact distance.** For `0 < c < 1` the total variation distance between the law of `c • φ` and the
uniform law is `1 - c`, not `0`. -/
theorem TV_exact (c : ℝ) (hc : 0 < c) (hc1 : c < 1) : TV (law c) unif = 1 - c := by
  unfold TV
  have hms : MeasurableSet (Ico 0 (2 * Real.pi * c)) := measurableSet_Ico2 _ _
  have hk : (1 : ℝ≥0∞) ≤ (ENNReal.ofReal c)⁻¹ := by
    rw [ENNReal.one_le_inv]
    exact_mod_cast hc1.le
  have hne : ENNReal.ofReal c ≠ 0 := by
    intro h
    have h4 := ENNReal.ofReal_eq_zero.mp h
    linarith
  have hmass_s : unif.restrict (Ico 0 (2 * Real.pi * c)) Set.univ = ENNReal.ofReal c := by
    rw [Measure.restrict_apply_univ (Ico 0 (2 * Real.pi * c)), unif_Ico_c c hc hc1.le]
  have hterm1 : tvDist ((law c).restrict (Ico 0 (2 * Real.pi * c)))
      (unif.restrict (Ico 0 (2 * Real.pi * c))) = 1 - c := by
    rw [law_eq_smul c hc hc1.le, Measure.restrict_smul, Measure.restrict_restrict hms, inter_self]
    have hfin : IsFiniteMeasure
        ((ENNReal.ofReal c)⁻¹ • unif.restrict (Ico 0 (2 * Real.pi * c))) :=
      ⟨by
        rw [Measure.smul_apply]
        refine lt_top_iff_ne_top.mpr ?_
        exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hne)
          (measure_ne_top (unif.restrict (Ico 0 (2 * Real.pi * c))) Set.univ)⟩
    rw [tvDist_of_ge (le_smul_self (unif.restrict (Ico 0 (2 * Real.pi * c))) hk)]
    simp only [Measure.real]
    rw [Measure.smul_apply, hmass_s, smul_eq_mul, ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal hc.le]
  have hterm2 : tvDist ((law c).restrict (Ico 0 (2 * Real.pi * c))ᶜ)
      (unif.restrict (Ico 0 (2 * Real.pi * c))ᶜ) = 1 - c := by
    have h0 : (law c).restrict (Ico 0 (2 * Real.pi * c))ᶜ = 0 := by
      rw [law_eq_smul c hc hc1.le, Measure.restrict_smul, Measure.restrict_restrict hms.compl]
      have h1 : (Ico (0 : ℝ) (2 * Real.pi * c))ᶜ ∩ Ico 0 (2 * Real.pi * c) = ∅ := by
        rw [inter_comm, inter_compl_self]
      rw [h1]
      simp
    rw [h0, tvDist_zero_left]
    simp only [Measure.real]
    rw [Measure.restrict_apply_univ (Ico 0 (2 * Real.pi * c))ᶜ, measure_compl hms (by simp),
      unif_Ico_c c hc hc1.le, measure_univ,
      ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hc1.le) (by simp),
      ENNReal.toReal_one, ENNReal.toReal_ofReal hc.le]
  rw [← tvDist_restrict_add_compl (μ := law c) hms, hterm1, hterm2]
  ring

/-- For `c = 1` the law is the uniform law itself. -/
lemma law_one : law 1 = unif := by
  simp [law]

/-- For `c = 1` the distance is `0`. -/
lemma TV_one : TV (law 1) unif = 0 := by
  simp [law_one, TV]

end

end QuantumComplexityTheory.Shallow2DBoundary.IIDPhaseExactZero
