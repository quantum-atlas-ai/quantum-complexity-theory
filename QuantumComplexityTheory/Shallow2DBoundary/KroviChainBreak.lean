/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.FiniteSupportTV

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# Krovi's interpolation chain breaks at its third step

Source: `C1ENUMI2-P28.md`, §6.2, corollary P28-2 (inventory: P9.96; class D, a condition taken from the
literature).

**The literature condition (`KroviStep`).** In Krovi's argument (Thm 15 and Lemma 16 in the proof of Thm 17),
the step at one interpolation parameter `θ` takes the input `η' = η + TV(H(θ), H(0))` and needs Thm 15's
hypothesis `η' < 1 / 4`. This is a condition of the literature, recorded here as a structure; it is not proved.

**The corollary (`p9_96`).** In the setting of P28-1 with at least one parameter, for every `θ ∈ (0, m)` the
input is at least `1 / 2`, so the step fails; and since the chain needs many distinct parameters
`θᵢ ∈ (0, m)`, no choice of sample points avoids this (`p9_96_chain`). The parameter `θ` of the source is the
scaling `c = 1 - θ / m` of the angles (`cOf`).

**Readings of the source, not formalised.** (1) This is not a matter of constants: with a finite support the TV
distance is close to `1`, which is the mathematical content of "need continuous distributions". (2) It says
nothing about whether the family with finitely many angles can be sampled. (3) A statement about a continuous
family says nothing about a zero-measure subset of it.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.KroviChainBreak

open scoped _root_.Matrix BigOperators
open Classical

noncomputable section

open FiniteSupportTV (fam unif p9_95)

/-- The interpolation parameter `θ ∈ (0, m)` of the source, as a scaling of the angles: `c = 1 - θ / m`. -/
def cOf (m θ : ℝ) : ℝ := 1 - θ / m

lemma cOf_pos (m : ℝ) (hm : 0 < m) {θ : ℝ} (h1 : θ < m) : 0 < cOf m θ := by
  unfold cOf
  have h : θ / m < 1 := (div_lt_one hm).mpr h1
  linarith

lemma cOf_lt_one (m : ℝ) (hm : 0 < m) {θ : ℝ} (h0 : 0 < θ) : cOf m θ < 1 := by
  unfold cOf
  have h : 0 < θ / m := div_pos h0 hm
  linarith

/-- The outcome map separates the circuits of the union of the family interpolated at `c` and the original
family (`c = 1`): the assumption of P28-1. -/
def Separates (L M : ℕ) {Y : Type} (out : (Fin M → AddCircle (1 : ℝ)) → Y) (c : ℝ)
    (h : Fin M → AddCircle (1 : ℝ)) : Prop :=
  ∀ z ∈ (Finset.univ.image (fam L M c h)) ∪ (Finset.univ.image (fam L M 1 h)),
    ∀ z' ∈ (Finset.univ.image (fam L M c h)) ∪ (Finset.univ.image (fam L M 1 h)), out z = out z' → z = z'

/-- **A condition taken from the literature, not proved here.** One step of Krovi's interpolation argument
(Thm 15, used through Lemma 16 in the proof of Thm 17): the input `η' = η + TV` satisfies the hypothesis
`η' < 1 / 4` of Thm 15. -/
structure KroviStep {α : Type} [Fintype α] (η : ℝ) (p q : α → ℝ) : Prop where
  η_nonneg : 0 ≤ η
  input_lt : η + tvd p q < 1 / 4

/-- The distribution of the outcomes of the family at the scaling `c`. -/
def distAt (L M : ℕ) {Y : Type} [Fintype Y] [DecidableEq Y] (c : ℝ) (h : Fin M → AddCircle (1 : ℝ))
    (out : (Fin M → AddCircle (1 : ℝ)) → Y) : Y → ℝ :=
  unif (Finset.univ.image fun ω => out (fam L M c h ω))

/-- **`P9.96` (P28-2).** In the setting of P28-1 with at least one parameter, the input of the step is at least
`1 / 2` for every interpolation parameter `θ ∈ (0, m)`; in particular the step of Krovi's argument does not
exist there. -/
theorem p9_96 {L : ℕ} (hL : 0 < L) (hLe : L % 2 = 0) {m : ℝ} (hm : 0 < m) {M : ℕ} (hM : 1 ≤ M)
    {Y : Type} [Fintype Y] [DecidableEq Y] (h : Fin M → AddCircle (1 : ℝ))
    (out : (Fin M → AddCircle (1 : ℝ)) → Y) {η : ℝ} (hη : 0 ≤ η) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < m)
    (hsep : Separates L M out (cOf m θ) h) :
    1 / 2 ≤ η + tvd (distAt L M (cOf m θ) h out) (distAt L M 1 h out) ∧
      ¬ KroviStep η (distAt L M (cOf m θ) h out) (distAt L M 1 h out) := by
  have hb := p9_95 hL hLe (cOf_pos m hm h1) (cOf_lt_one m hm h0) h out hsep
  have hhalf : (1 / 2 : ℝ) ^ M ≤ 1 / 2 := by
    have := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 : ℝ) / 2 ≤ 1 by norm_num) hM
    rwa [pow_one] at this
  have hle : 1 / 2 ≤ η + tvd (distAt L M (cOf m θ) h out) (distAt L M 1 h out) := by
    unfold distAt
    linarith
  refine ⟨hle, ?_⟩
  rintro ⟨-, hlt⟩
  have : (1 : ℝ) / 4 < 1 / 2 := by norm_num
  linarith

/-- The interpolation chain needs pairwise distinct parameters `θᵢ ∈ (0, m)`. No choice of them can serve as a
step of Krovi's argument. -/
theorem p9_96_chain {L : ℕ} (hL : 0 < L) (hLe : L % 2 = 0) {m : ℝ} (hm : 0 < m) {M : ℕ} (hM : 1 ≤ M)
    {Y : Type} [Fintype Y] [DecidableEq Y] (h : Fin M → AddCircle (1 : ℝ))
    (out : (Fin M → AddCircle (1 : ℝ)) → Y) {η : ℝ} (hη : 0 ≤ η) (Θ : List ℝ)
    (hΘ0 : ∀ θ ∈ Θ, 0 < θ) (hΘ1 : ∀ θ ∈ Θ, θ < m)
    (hsep : ∀ θ ∈ Θ, Separates L M out (cOf m θ) h) :
    ∀ θ ∈ Θ, ¬ KroviStep η (distAt L M (cOf m θ) h out) (distAt L M 1 h out) := by
  intro θ hθ
  exact (p9_96 hL hLe hm hM h out hη (hΘ0 θ hθ) (hΘ1 θ hθ) (hsep θ hθ)).2

end

end QuantumComplexityTheory.Shallow2DBoundary.KroviChainBreak
