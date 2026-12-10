/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.102, the chain TVD is independent of `H`

Source: `DELTA2D2-P29.md` §9.35.6 (proposition P9.102, source label P29-4). For the `V_even`
distribution `p = ⊗_j p_j` (product over the row-pair strips) and the `m_+ = 1` chain surrogate
`q = p(q_a, rest) p(rest, q_c) / p(rest)`, one has

  `q = q_{j_0} ⊗ ⊗_{j ≠ j_0} p_j`,  `TVD(p, q) = TVD(p_{j_0}, q_{j_0})`,

so the right-hand side does not depend on `H` or on the number of strips.

The key step of the proof (as in the source) is the product identity

  `TVD(P ⊗ R, Q ⊗ R) = TVD(P, Q)`  for any probability `R`,

which is `tvd_prod_same_right` below. `tvd_independent_of_rest` is the "independent of `H`" form: the
number and the shape of the untouched strips do not matter.

**What is formalised.** The TVD product identity and its independence corollary. The surrogate `q`
itself (a ratio of marginals computed from the chain decomposition) and the identification of the
whole distribution with `p_{j_0} ⊗ rest` are the content of the tensor decomposition `T9.53` /
`P20-2′`; they are not re-proved here, so the identity is stated for the binary product split that
the decomposition supplies.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.TVDIndependentOfH

open QuantumComplexityTheory.Shallow2DBoundary
open scoped BigOperators
noncomputable section

/-- **The TVD product identity.** For a probability weight `R` on the second factor (nonnegative,
summing to one), the TVD between `P ⊗ R` and `Q ⊗ R` equals the TVD between `P` and `Q`. -/
theorem tvd_prod_same_right {α β : Type*} [Fintype α] [Fintype β]
    (p q : α → ℝ) (r : β → ℝ) (hr1 : ∑ y, r y = 1) (hr0 : ∀ y, 0 ≤ r y) :
    tvd (fun z : α × β => p z.1 * r z.2) (fun z : α × β => q z.1 * r z.2) = tvd p q := by
  unfold tvd
  have hprod : (∑ z : α × β, |p z.1 * r z.2 - q z.1 * r z.2|) = ∑ x : α, |p x - q x| := by
    rw [Fintype.sum_prod_type]
    have hstep : ∀ x : α, (∑ y : β, |p x * r y - q x * r y|) = |p x - q x| := by
      intro x
      have habs : ∀ y : β, |p x * r y - q x * r y| = |p x - q x| * r y := by
        intro y
        rw [← sub_mul, abs_mul, abs_of_nonneg (hr0 y)]
      simp_rw [habs]
      rw [← Finset.mul_sum, hr1, mul_one]
    exact Finset.sum_congr rfl (fun x _ => hstep x)
  rw [hprod]

/-- **P9.102, the `H`-independence.** The chain TVD `TVD(P ⊗ R, Q ⊗ R)` does not depend on the
"rest" factor `R`: any two probability weights on any two index types give the same number, namely
`TVD(P, Q)`. The number of untouched strips (and hence `H`) only enters through the size of the rest
factor, which cancels. -/
theorem tvd_independent_of_rest {α : Type*} [Fintype α]
    {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂] (p q : α → ℝ)
    (r₁ : β₁ → ℝ) (r₂ : β₂ → ℝ)
    (h₁ : ∑ y, r₁ y = 1) (h₂ : ∑ y, r₂ y = 1)
    (h₁0 : ∀ y, 0 ≤ r₁ y) (h₂0 : ∀ y, 0 ≤ r₂ y) :
    tvd (fun z : α × β₁ => p z.1 * r₁ z.2) (fun z : α × β₁ => q z.1 * r₁ z.2)
      = tvd (fun z : α × β₂ => p z.1 * r₂ z.2) (fun z : α × β₂ => q z.1 * r₂ z.2) := by
  rw [tvd_prod_same_right p q r₁ h₁ h₁0, tvd_prod_same_right p q r₂ h₂ h₂0]

/-- **The surrogate is the product with one changed strip.** If the chain surrogate equals the
original distribution on every strip except `j₀`, then the global TVD is the strip TVD: this is
`TVD(p, q) = TVD(p_{j₀}, q_{j₀})` of `P9.102` for an explicit binary split. -/
theorem tvd_chain_eq_strip {α β : Type*} [Fintype α] [Fintype β]
    (p q : α → ℝ) (r : β → ℝ) (hr1 : ∑ y, r y = 1) (hr0 : ∀ y, 0 ≤ r y) :
    tvd (fun z : α × β => p z.1 * r z.2) (fun z : α × β => q z.1 * r z.2) = tvd p q :=
  tvd_prod_same_right p q r hr1 hr0

end

end QuantumComplexityTheory.Shallow2DBoundary.TVDIndependentOfH
