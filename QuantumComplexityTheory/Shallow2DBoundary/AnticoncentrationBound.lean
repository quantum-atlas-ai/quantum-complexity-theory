/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic

set_option autoImplicit false

/-!

# `P9.43`: the finite-measure intersection bound `μ(S ∩ H) ≥ 1/12 - 8ε`

This file formalizes the *finite measure* part of the inventory row `P9.43`
(source document `P19-1`, quoted in `PAPER-STRUCTURED-v20.md` §9.25.2), i.e. the
combination step following the good-set estimate `L9.42` formalized in
`AnticoncentrationLemma.lean`.

Let `μ` be a weight function on a finite type `α` with `∑ x, μ x = 1` and
`0 ≤ μ x` (a probability distribution), and let `S`, `H` be two events (subsets
of `α`).  If `μ S ≥ 1 - 8ε` and `μ H ≥ 1/12`, then

  `μ (S ∩ H) ≥ 1/12 - 8ε`,

and for `ε = 1/192` this is `1/24`.

The proof is the elementary identity `μ (S ∪ H) + μ (S ∩ H) = μ S + μ H`
together with `μ (S ∪ H) ≤ 1`:

  `μ (S ∩ H) = μ S + μ H - μ (S ∪ H) ≥ (1 - 8ε) + 1/12 - 1`.

Scope: only the finite-measure inequality of `P9.43`.  This file says nothing
about *where* the hypotheses `μ S ≥ 1 - 8ε` and `μ H ≥ 1/12` come from: the
`BPP^NP` machine `M` and its set `S` of good instances, and the Cor. 10 joint
bound `μ H ≥ 1/12`, are not constructed or derived here.  The successor
statement `T9.44` and any average-case or class-level conclusion are also out
of scope.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open Finset

open scoped BigOperators

noncomputable section

open Classical

/-- **Event mass.**  The `μ`-mass of an event `E : Set α`, i.e. the sum of the
weights of the points belonging to `E`.  For a probability distribution this is
`μ E` in the usual measure-theoretic notation. -/
def eventMass {α : Type*} [Fintype α] (μ : α → ℝ) (E : Set α) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => x ∈ E), μ x

/-- **Event mass as an indicator sum.**  Unfolding `eventMass` through
`Finset.sum_filter` writes it as a sum over the whole finite type of `μ x`, set
to zero outside the event. -/
theorem eventMass_eq_sum_ite {α : Type*} [Fintype α] (μ : α → ℝ) (E : Set α) :
    eventMass μ E = ∑ x, if x ∈ E then μ x else 0 := by
  classical
  unfold eventMass
  rw [Finset.sum_filter]

/-- **Additivity over union and intersection.**  For any two events `S`, `H`
and any weight function `μ` (no nonnegativity or normalization needed),

  `μ (S ∪ H) + μ (S ∩ H) = μ S + μ H`.

This is the finite form of `μ (S ∪ H) = μ S + μ H - μ (S ∩ H)`; it is proved
pointwise after rewriting both sides as indicator sums. -/
theorem eventMass_union_add_inter {α : Type*} [Fintype α] (μ : α → ℝ) (S H : Set α) :
    eventMass μ (S ∪ H) + eventMass μ (S ∩ H) = eventMass μ S + eventMass μ H := by
  classical
  rw [eventMass_eq_sum_ite, eventMass_eq_sum_ite, eventMass_eq_sum_ite, eventMass_eq_sum_ite,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases hS : x ∈ S <;> by_cases hH : x ∈ H <;>
    simp [Set.mem_union, hS, hH]

/-- **A union carries at most the total mass.**  If `μ` is nonnegative and
`∑ x, μ x = 1`, then the union of two events carries mass at most `1`. -/
theorem eventMass_union_le_one {α : Type*} [Fintype α] {μ : α → ℝ} {S H : Set α}
    (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1) :
    eventMass μ (S ∪ H) ≤ 1 := by
  classical
  have hle : eventMass μ (S ∪ H) ≤ ∑ x, μ x := by
    rw [eventMass_eq_sum_ite]
    refine Finset.sum_le_sum (fun x _ => ?_)
    split_ifs with hx
    · exact le_rfl
    · exact hμ x
  linarith

/-- **`P9.43`, general addition form.**  If the union `S ∪ H` carries mass at
most `1`, then

  `μ S + μ H - 1 ≤ μ (S ∩ H)`.

This is the inclusion–exclusion identity rearranged; it is the only place where
the `< 1` slack of `P9.43` is used. -/
theorem eventMass_inter_ge {α : Type*} [Fintype α] {μ : α → ℝ} {S H : Set α}
    (hsub : eventMass μ (S ∪ H) ≤ 1) :
    eventMass μ S + eventMass μ H - 1 ≤ eventMass μ (S ∩ H) := by
  have h := eventMass_union_add_inter μ S H
  linarith

/-- **`P9.43`, the finite-measure bound.**  Let `μ` be a probability
distribution on a finite type `α`.  If the event `S` carries mass at least
`1 - 8ε` and the event `H` carries mass at least `1/12`, then the intersection
carries mass at least `1/12 - 8ε`:

  `1/12 - 8ε ≤ μ (S ∩ H)`.

No assumption on the sign of `ε` is needed once the two mass hypotheses are
given; in the source application `ε > 0` is the `ℓ₁` sampling error. -/
theorem anticoncentrationBound {α : Type*} [Fintype α] {μ : α → ℝ} {S H : Set α} {ε : ℝ}
    (hS : 1 - 8 * ε ≤ eventMass μ S)
    (hH : 1 / 12 ≤ eventMass μ H)
    (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1) :
    1 / 12 - 8 * ε ≤ eventMass μ (S ∩ H) := by
  have hsub : eventMass μ (S ∪ H) ≤ 1 := eventMass_union_le_one hμ hsum
  have h := eventMass_inter_ge (μ := μ) (S := S) (H := H) hsub
  linarith

/-- **`P9.43` at `ε = 1/192`.**  With `ε = 1/192` the two constants mesh
exactly: `1/12 - 8 · (1/192) = 1/24`, so the intersection carries mass at least
`1/24`. -/
theorem anticoncentrationBound_192 {α : Type*} [Fintype α] {μ : α → ℝ} {S H : Set α}
    (hS : 1 - 8 * (1 / 192) ≤ eventMass μ S)
    (hH : 1 / 12 ≤ eventMass μ H)
    (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1) :
    1 / 24 ≤ eventMass μ (S ∩ H) := by
  have h := anticoncentrationBound (ε := 1 / 192) hS hH hμ hsum
  have hconst : (1 : ℝ) / 12 - 8 * (1 / 192) = 1 / 24 := by norm_num
  linarith

end

end QuantumComplexityTheory.Shallow2DBoundary
