/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.156, the forward transfer `1/(24C)` and the BMS-`β` constant (a conditional statement)

Source: `C1ENUMI4-P37.md` §4.5–§4.7 (inventory label P9.156). The device measure `μ_Q` and the
uniform-field measure on reachable fields are related by the Radon–Nikodym density `ρ` (`P9.155`).
The only forward statement is: if `sup ρ ≤ C` and the uniform-field problem is `1/(24C)`-hard, then
the device problem is `1/24`-hard. The reverse direction fails because `inf ρ = 0` (the device measure
has a vacuum hole).

**What is formalised.** The abstract measure-transfer lemma over a finite type:

* `transfer_hardness`: `ν A ≤ C · μ A` for all `A` and `μ A ≤ 1/(24C)` imply `ν A ≤ 1/24`
  (`C > 0`);
* `bms_constant_not_enough`: with `C = 2` the uniform-field bound `1/24` does **not** transfer —
  it would need `1/48`: the arithmetic `2 · (1/24) = 1/12 > 1/24`;
* `reverse_transfer_fails`: an explicit pair of measures where the reverse implication fails
  (all mass of `ν` sits where `μ` vanishes), matching `inf ρ = 0`;
* `forward_transfer_summary`: the three packaged.

**Not formalised.** The concrete `μ_Q`, the density `ρ` and the claim `sup ρ = 2`, `inf ρ = 0`
(these are `P9.155`/`P37-4` numerical/algebraic facts); the BMS-`β` restatement of the source is a
wording change, cited not proved. Only the abstract transfer arithmetic is formalised.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ForwardTransfer

open scoped BigOperators

/-- `ν` is dominated by `C · μ` on every event (the hypothesis `sup ρ ≤ C`). -/
def DensityBound {α : Type*} [Fintype α] (μ ν : α → ℝ) (C : ℝ) : Prop :=
  ∀ A : Finset α, (∑ a ∈ A, ν a) ≤ C * (∑ a ∈ A, μ a)

/-- **The forward transfer**: if the uniform-field measure `μ` is `1/(24C)`-hard on an event `A` and
`ν` is `C`-dominated by `μ`, then the device measure `ν` is `1/24`-hard on `A`. -/
theorem transfer_hardness {α : Type*} [Fintype α] {μ ν : α → ℝ} {C : ℝ} (hC : 0 < C)
    (hdom : DensityBound μ ν C)
    (A : Finset α) (hhard : (∑ a ∈ A, μ a) ≤ 1 / (24 * C)) :
    (∑ a ∈ A, ν a) ≤ 1 / 24 := by
  have h1 : (∑ a ∈ A, ν a) ≤ C * (∑ a ∈ A, μ a) := hdom A
  have h2 : C * (∑ a ∈ A, μ a) ≤ C * (1 / (24 * C)) :=
    mul_le_mul_of_nonneg_left hhard hC.le
  have h3 : C * (1 / (24 * C)) = 1 / 24 := by
    field_simp
  linarith

/-- **The BMS constant `1/24` is not enough**: with `C = 2` the hypothesis `μ A ≤ 1/24` does not give
`ν A ≤ 1/24` (it gives only `≤ 1/12`); the uniform-field problem would have to be `1/48`-hard. -/
theorem bms_constant_not_enough :
    (2 : ℝ) * (1 / 24) = 1 / 12 ∧ (1 / 12 : ℝ) > 1 / 24 ∧ (2 : ℝ) * (1 / 48) = 1 / 24 := by
  norm_num

/-- An explicit pair of measures where the **reverse** transfer fails: all mass of `ν` sits on a
point where `μ` vanishes (the `inf ρ = 0` vacuum hole). -/
def muHole : Bool → ℝ := fun b => if b then 1 else 0

/-- The device-like measure concentrated on the hole of `muHole`. -/
def nuHole : Bool → ℝ := fun b => if b then 0 else 1

/-- **The reverse transfer fails**: the device measure can be `1/2`-hard on the full space while the
uniform-field measure is `1` on the complement of the hole, so no reverse bound of the same shape
holds. -/
theorem reverse_transfer_fails :
    ¬ ∀ A : Finset Bool, (∑ a ∈ A, nuHole a) ≤ 1 / 2 → (∑ a ∈ A, muHole a) ≤ 1 / 2 := by
  intro h
  have hnu : (∑ a ∈ ({true} : Finset Bool), nuHole a) ≤ 1 / 2 := by
    simp [nuHole]
  have hmu := h {true} hnu
  simp [muHole] at hmu
  norm_num at hmu

/-- **P9.156, the summary**: the forward transfer with the constant `1/(24C)` (`transfer_hardness`),
the constant arithmetic showing BMS's `1/24` is not enough at `C = 2` (it needs `1/48`), and the
failure of the reverse transfer (`reverse_transfer_fails`, the `inf ρ = 0` hole). The concrete
`μ_Q`, `ρ`, `sup ρ = 2`, `inf ρ = 0` and the BMS-`β` restatement are cited from the source. -/
theorem forward_transfer_summary {α : Type*} [Fintype α] :
    (∀ {μ ν : α → ℝ} {C : ℝ}, 0 < C → DensityBound μ ν C →
        ∀ A : Finset α, (∑ a ∈ A, μ a) ≤ 1 / (24 * C) → (∑ a ∈ A, ν a) ≤ 1 / 24) ∧
      ((2 : ℝ) * (1 / 24) = 1 / 12 ∧ (1 / 12 : ℝ) > 1 / 24 ∧ (2 : ℝ) * (1 / 48) = 1 / 24) ∧
      (¬ ∀ A : Finset Bool, (∑ a ∈ A, nuHole a) ≤ 1 / 2 → (∑ a ∈ A, muHole a) ≤ 1 / 2) :=
  ⟨fun hC hdom A hhard => transfer_hardness hC hdom A hhard, bms_constant_not_enough,
    reverse_transfer_fails⟩

end QuantumComplexityTheory.Shallow2DBoundary.ForwardTransfer
