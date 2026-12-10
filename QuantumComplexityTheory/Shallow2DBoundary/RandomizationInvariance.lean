/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P39-1b, private randomness does not move the threshold

Source: `RANK1-COVER-P39.md` §2.1 (lemma P39-1b). A verification device in the local-witness model
sees the marginal family `F_k(ψ, S)` and may also use private random bits `r ∈ Ω`. Soundness means:
on every `rank1` instance the device accepts with probability zero, i.e. **for every seed `r`** it
rejects.

The lemma: if `k < t_⊗`, then some pure product state `|α⟩|β⟩` has the *same* `F_k` data as `ψ`,
so by soundness every seed rejects that data, and hence the randomized device accepts `ψ` with
probability zero too — private randomness is only a convex combination of deterministic devices and
cannot improve the threshold.

**What is formalised.** The abstract content: a device is `X → Ω → Bool` (`X` = the data seen, `Ω` =
the random seeds); soundness is `∀ seed, reject`; if the data of the instance equals the data of a
`rank1` instance then every seed rejects, so the device rejects with probability zero; and the
factorisation "a sound randomized device is a family of sound deterministic devices".

**Not formalised.** The marginal family `F_k` itself, the pure product states, and the threshold
`t_⊗` are not constructed here (they are described in the source report); this module isolates the
probability/counting step that makes private randomness useless.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.RandomizationInvariance

variable {X Ω Y : Type*}

/-- A deterministic device seeded by `r`. -/
abbrev Device (X Ω : Type*) := X → Ω → Bool

/-- The device rejects `x` for every seed (acceptance probability zero, finite `Ω`). -/
def Rejects (D : Device X Ω) (x : X) : Prop := ∀ r, D x r = false

/-- The device accepts `x` for some seed (positive acceptance probability). -/
def AcceptsWithPos (D : Device X Ω) (x : X) : Prop := ∃ r, D x r = true

/-- **Rejecting for every seed is the negation of accepting for some seed.** -/
theorem rejects_iff_not_accepts (D : Device X Ω) (x : X) :
    Rejects D x ↔ ¬ AcceptsWithPos D x := by
  constructor
  · intro h ⟨r, hr⟩
    have hfalse := h r
    rw [hfalse] at hr
    exact Bool.noConfusion hr
  · intro h r
    cases hb : D x r
    · rfl
    · exact absurd ⟨r, hb⟩ h

/-- **Soundness factorises over seeds**: a device is sound on the product instances iff every seeded
deterministic device is. -/
theorem sound_iff_seeds_sound (D : Device X Ω) (data : Y → X) :
    (∀ y, ∀ r, D (data y) r = false) ↔ ∀ r, ∀ y, D (data y) r = false :=
  forall_comm

/-- **P39-1b.** If the device is sound on the product instances, and the instance's data `x` equals
the data of a product instance `y₀`, then the device rejects `x` for every seed — private randomness
does not help. -/
theorem p39_1b (D : Device X Ω) (data : Y → X)
    (hSound : ∀ y, ∀ r, D (data y) r = false) {y₀ : Y} {x : X} (hx : data y₀ = x) :
    Rejects D x := by
  intro r
  rw [← hx]
  exact hSound y₀ r

/-- **The threshold does not move**: under the same hypotheses the randomized device accepts `x` with
probability zero (it is not complete), exactly as each deterministic seed. -/
theorem randomization_no_threshold_gain (D : Device X Ω) (data : Y → X)
    (hSound : ∀ y, ∀ r, D (data y) r = false) {y₀ : Y} {x : X} (hx : data y₀ = x) :
    ¬ AcceptsWithPos D x :=
  (rejects_iff_not_accepts D x).mp (p39_1b D data hSound hx)

end QuantumComplexityTheory.Shallow2DBoundary.RandomizationInvariance
