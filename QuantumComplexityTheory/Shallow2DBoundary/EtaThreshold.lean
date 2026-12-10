/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.FrontierSufficientPoints

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The chain needs `η < 1 / 12`

Source: `C1ENUMI2-P28.md`, §4.4 (inventory: P28 §4.4, P9.94). The threshold is a derivation of this repository,
not a sentence of any original paper.

**The condition.** A heavy set of mass at least `1 / 12` and a hard set of mass at least `1 - η` live in the same
probability space. They have a common instance of positive mass whenever `(1 - η) + 1 / 12 > 1`, that is
`η < 1 / 12` (`common_instance`); equivalently the hard set has mass more than `11 / 12` (`p9_94`). The
condition is necessary in the minimal model: when `1 / 12 ≤ η` there is a two-atom model in which the heavy set
has mass exactly `1 / 12`, the hard set has mass at least `1 - η`, and they are disjoint (`not_enough`).

**Measure transfer of the heavy event.** The heavy event is defined on a space `(x_L, β)` with a measure `μ`;
the map `V` that sends `(x_L, β)` to the circuit pushes `μ` forward to the Haar measure `ν` of the finite group.
The image of a set under a map that pushes `μ` to `ν` has `ν`-mass at least its `μ`-mass (`mass_image_ge`), so
the heavy event has mass at least `1 / 12` under `ν` as well (`chain`).

**What the original proof gives, and a later correction.** P28 reads the explicit thresholds of the original
(`η < 1 / 4` stated, `η < 1 / 2` effective) as "not enough" because `1 / 4 > 1 / 12`. The later document
`C1ENUMI3-P33.md`, §4.3, corrects that reading on three counts: `η_max` is an upper bound on `η`, so the
derivation's threshold `1 / 12` is covered (`1 / 12 < 1 / 4`, `one_twelfth_lt_quarter`); `1 / 12` is the heavy
mass `h`, not a requirement on `η`; and the consumer's requirement is a bound on the success rate, not a
"hard set meets heavy set" argument. The conclusion of P28 (not attainable by the original proof) stands with
the reason of P33 §4.2 (interval separation), which is the item P9.125. What is formalised here is the
intersection arithmetic of P28 §4.1 as written, and the numbers P28 quotes (`quarter_inst`). The bibliographic
statements are not formalised.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.EtaThreshold

open scoped _root_.Matrix BigOperators
open FrontierTheorem (Prob Prob.mass)
open FrontierSufficientPoints (P2 P2_w w2 masses_P2)
open Classical

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ### 1. Two sets in one probability space -/

/-- **`P9.94`.** `(1 - η) + 1 / 12 > 1` exactly when `η < 1 / 12`. -/
lemma p9_94 (η : ℝ) : 1 < (1 - η) + 1 / 12 ↔ η < 1 / 12 := by
  constructor <;> intro h <;> linarith

/-- The hard-set mass `1 - η` exceeds `11 / 12` exactly when `η < 1 / 12`. -/
lemma hard_mass_iff (η : ℝ) : 11 / 12 < 1 - η ↔ η < 1 / 12 := by
  constructor <;> intro h <;> linarith

/-- **A common instance exists when `η < 1 / 12`.** -/
theorem common_instance (μ : Prob Ω) (A B : Finset Ω) {η : ℝ} (hA : 1 / 12 ≤ μ.mass A)
    (hB : 1 - η ≤ μ.mass B) (hη : η < 1 / 12) : 0 < μ.mass (A ∩ B) := by
  have h1 := μ.mass_inter_ge A B
  have h2 : 1 < μ.mass A + μ.mass B := by linarith
  linarith

omit [DecidableEq Ω] in
lemma mass_empty (μ : Prob Ω) : μ.mass (∅ : Finset Ω) = 0 := by simp [Prob.mass]

/-- The mass of the second atom under weights `(m, 1 - m)`. -/
lemma mass_one_P2 (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (P2 m hm0 hm1).mass ({1} : Finset (Fin 2)) = 1 - m := by
  have he : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by
    ext i
    have hi : (i : ℕ) < 2 := i.isLt
    have h0 : i = 0 ∨ i = 1 := by omega
    rcases h0 with rfl | rfl <;> simp
  have hsum := (P2 m hm0 hm1).sum_w
  simp only [Prob.mass]
  have h0 : w2 m 0 = m := rfl
  have h3 := Finset.sum_erase_add (Finset.univ : Finset (Fin 2)) ((P2 m hm0 hm1).w)
    (Finset.mem_univ (0 : Fin 2))
  rw [P2_w, h0, hsum] at h3
  rw [← he]
  linarith

omit [DecidableEq Ω] in
/-- **The condition is necessary in the minimal model.** When `1 / 12 ≤ η` there is a model in which the heavy
set has mass exactly `1 / 12`, the hard set has mass at least `1 - η`, and they are disjoint. -/
theorem not_enough (η : ℝ) (hη : 1 / 12 ≤ η) :
    ∃ (μ : Prob (Fin 2)) (A B : Finset (Fin 2)), 1 / 12 ≤ μ.mass A ∧ 1 - η ≤ μ.mass B ∧ μ.mass (A ∩ B) = 0 := by
  have hm := masses_P2 (1 / 12) (by norm_num) (by norm_num)
  refine ⟨P2 (1 / 12) (by norm_num) (by norm_num), {0}, {1}, hm.2.1.ge, ?_, ?_⟩
  · rw [mass_one_P2 (1 / 12) (by norm_num) (by norm_num)]
    linarith
  · have h2 : ({0} ∩ {1} : Finset (Fin 2)) = ∅ := by simp
    rw [h2]
    exact mass_empty _

/-! ### 2. The image of the heavy event under a measure-preserving map -/

section Push

variable {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω']

omit [DecidableEq Ω] [Fintype Ω'] in
/-- The preimage of a set, as a finite set: the elements that `f` sends into `S`. -/
def pre (f : Ω → Ω') (S : Finset Ω') : Finset Ω := Finset.univ.filter fun a => f a ∈ S

omit [DecidableEq Ω] [Fintype Ω'] in
lemma mem_pre {f : Ω → Ω'} {S : Finset Ω'} {a : Ω} : a ∈ pre f S ↔ f a ∈ S := by
  simp [pre]

/-- `f` pushes the probability `μ` forward to `ν`: every set has the same `ν`-mass as its preimage's `μ`-mass. -/
def Pushes (μ : Prob Ω) (f : Ω → Ω') (ν : Prob Ω') : Prop := ∀ S : Finset Ω', ν.mass S = μ.mass (pre f S)

/-- The identity map pushes `μ` forward to `μ`. -/
lemma pushes_id (μ : Prob Ω) : Pushes μ (fun x => x) μ := by
  intro S
  simp [pre]

/-- **The image of a set under a map that pushes `μ` to `ν` has `ν`-mass at least its `μ`-mass.** -/
lemma mass_image_ge (μ : Prob Ω) (f : Ω → Ω') (ν : Prob Ω') (h : Pushes μ f ν) (A : Finset Ω) :
    μ.mass A ≤ ν.mass (A.image f) := by
  rw [h (A.image f)]
  refine μ.mass_mono ?_
  intro a ha
  rw [mem_pre]
  exact Finset.mem_image_of_mem f ha

/-- **The chain.** The heavy event has mass at least `1 / 12` under `μ`; the map `f` pushes `μ` forward to `ν`;
the hard set has mass at least `1 - η` under `ν`. If `η < 1 / 12` there is an instance that is both heavy and
hard: the image of the heavy event meets the hard set on a set of positive mass. -/
theorem chain (μ : Prob Ω) (f : Ω → Ω') (ν : Prob Ω') (h : Pushes μ f ν) (A : Finset Ω) (B : Finset Ω')
    {η : ℝ} (hA : 1 / 12 ≤ μ.mass A) (hB : 1 - η ≤ ν.mass B) (hη : η < 1 / 12) :
    0 < ν.mass (A.image f ∩ B) :=
  common_instance ν (A.image f) B (le_trans hA (mass_image_ge μ f ν h A)) hB hη

end Push

/-! ### 3. The numbers P28 quotes, and the correction of P33 -/

/-- The numbers P28 quotes: the stated threshold `η < 1 / 4` gives a hard-set mass of at most `3 / 4`, which is
`1 / 6` short of `11 / 12`; and `1 / 4` is three times `1 / 12`. -/
lemma quarter_inst : ((1 : ℝ) - 1 / 4 = 3 / 4) ∧ ((11 : ℝ) / 12 - 3 / 4 = 1 / 6) ∧
    (((1 : ℝ) / 4) / (1 / 12) = 3) := by
  norm_num

/-- The first correction of P33 §4.3: `1 / 4` is an upper bound on `η`, and the threshold `1 / 12` of the
derivation is below it. So `1 / 12` is covered by the stated threshold; "not enough" was a misreading. -/
lemma one_twelfth_lt_quarter : ((1 : ℝ) / 12 < 1 / 4) ∧ ((1 : ℝ) / 12 < 1 / 2) := by norm_num

/-- The two sets of the derivation can be disjoint with a hard-set mass of `3 / 4`: the intersection arithmetic
alone gives nothing at that threshold. -/
theorem not_enough_quarter :
    ∃ (μ : Prob (Fin 2)) (A B : Finset (Fin 2)), 1 / 12 ≤ μ.mass A ∧ 3 / 4 ≤ μ.mass B ∧ μ.mass (A ∩ B) = 0 := by
  obtain ⟨μ, A, B, hA, hB, hAB⟩ := not_enough (1 / 4) (by norm_num)
  refine ⟨μ, A, B, hA, ?_, hAB⟩
  norm_num at hB ⊢
  linarith

end

end QuantumComplexityTheory.Shallow2DBoundary.EtaThreshold
