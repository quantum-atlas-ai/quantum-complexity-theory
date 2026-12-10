import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic

set_option autoImplicit false

/-!

# `L9.55`: total-variation distance transfers to collision probability additively

This file formalizes the single inventory row `L9.55` (source document B1, quoted
in v20 §9.27.4): for two finite probability functions `p`, `q` on a finite type,
the collision probability `Z(p) = ∑ x, p x ^ 2` satisfies

  `|Z(p) - Z(q)| ≤ 4 * tvd p q`.

The proof is the source's three-line computation: expand the difference of the
two sums into `∑ x, (p x - q x) * (p x + q x)`, bound the absolute value term by
term by `|p x - q x| * 2` (because `0 ≤ p x, q x ≤ 1`), and read off
`4 * tvd p q = 2 * ∑ x, |p x - q x|`.

Scope: this is **only** the additive transfer with constant `4`. It says nothing
about the multiplicative/relative-error transfer `Z(p) ≤ (1+η)² Z(q)`, about the
product-marginal lower bound `Z(q) ≥ 2^{-n}` (`L9.56`), about the patching
corollary `C9.57`, or about any concentration / anti-concentration inequality.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-- Collision probability `Z(p) = ∑ x, p x ^ 2` of a finite real function. -/
def collision {α : Type*} [Fintype α] (p : α → ℝ) : ℝ := ∑ x, p x ^ 2

/-- The difference of two collision probabilities as a single sum of the
cross terms `(p x - q x) * (p x + q x)`. -/
lemma collision_sub_collision {α : Type*} [Fintype α] (p q : α → ℝ) :
    collision p - collision q = ∑ x, (p x - q x) * (p x + q x) := by
  unfold collision
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun x _ => by ring)

/-- `L9.55` (source B1): the collision probability is `4`-Lipschitz with respect
to the total-variation distance on `[0,1]`-valued functions.

The bound is purely additive: TVD does **not** transfer to collision
multiplicatively, which is the content of the "additive wall" for
patching-based simulation. -/
theorem abs_collision_sub_le_four_tvd {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) :
    |collision p - collision q| ≤ 4 * tvd p q := by
  rw [collision_sub_collision, tvd]
  have hterm : ∀ x, |(p x - q x) * (p x + q x)| ≤ |p x - q x| * 2 := by
    intro x
    rw [abs_mul]
    have hsum : |p x + q x| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [hp0 x, hp1 x, hq0 x, hq1 x]
    exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
  calc
    |∑ x, (p x - q x) * (p x + q x)|
        ≤ ∑ x, |(p x - q x) * (p x + q x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |p x - q x| * 2 := Finset.sum_le_sum (fun x _ => hterm x)
    _ = 2 * ∑ x, |p x - q x| := by
        rw [← Finset.sum_mul]
        ring
    _ = 4 * ((1 / 2) * ∑ x, |p x - q x|) := by ring

/-- Consumer form of `L9.55` used by the patching argument: a TVD-`ε` bound
gives `Z(p) ≤ Z(q) + 4 ε`. -/
theorem collision_le_add_four_tvd {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) :
    collision p ≤ collision q + 4 * tvd p q := by
  have h := (abs_le.mp (abs_collision_sub_le_four_tvd p q hp0 hp1 hq0 hq1)).2
  linarith

end

end QuantumComplexityTheory.Shallow2DBoundary
