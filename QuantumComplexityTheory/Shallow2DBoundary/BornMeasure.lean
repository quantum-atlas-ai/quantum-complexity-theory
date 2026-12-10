/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.71, the induced measure is the Born measure

Source: `C1ENUMI-P24.md` proposition P24-3. With `β` uniform and `x ~ q_ac(·|β)`, the induced measure
on fields is

`μ_Q(m) = (2^{2n_P} / (4^n · |S_ac|)) · Σ_{p} |Z_I(p, m)|²`.

The derivation uses `P9.70` (proposition P24-2): the preimage of a reachable field `m` is
`{p} × {x_P}` with `2^{2n_P}` elements, and `q_ac(x|β) = 2^{n_P}·4^{-n}·|Z_I(p,m)|²` is constant on
the `2^{n_P}` pink outputs `x_P` and varies with the `2^{n_P}` boundary conditions `p`. Summing term
by term gives the boxed formula.

**What is formalised.** The summation identity: if the preimage of a field decomposes as
`P × XP` (`|XP| = 2^{n_P}`) and each term contributes the weight `2^{n_P}·4^{-n}·Z(p)`, then the total
weight is `2^{2n_P}·4^{-n}·Σ_p Z(p)`; dividing by `|S_ac|` gives the stated formula
(`born_measure_summary`, `measure_of_field`).

**Not formalised.** The definition of `q_ac` and the Ising partition function `Z_I` (they belong to
`P9.69`), and the Born-measure interpretation; this module isolates the finite-sum identity.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.BornMeasure

open scoped BigOperators

variable {P XP Preim : Type*} [Fintype P] [Fintype XP] [Fintype Preim]

/-- The weight of one preimage term: `2^{n_P}·4^{-n}·Z(p)` (the `q_ac` value). -/
noncomputable def weight (n nP : ℕ) (Z : P → ℝ) (p : P) : ℝ :=
  ((2 : ℝ) ^ nP / (4 : ℝ) ^ n) * Z p

/-- **Summing over a preimage `Preim ≃ P × XP`**: each `p` appears `|XP|` times, so the total weight
is `|XP| · 2^{n_P} · 4^{-n} · Σ_p Z(p)`. -/
theorem sum_over_preimage (φ : Preim ≃ P × XP) (n nP : ℕ) (Z : P → ℝ) :
    ∑ z : Preim, weight n nP Z (φ z).1 =
      (Fintype.card XP : ℝ) * ((2 : ℝ) ^ nP / (4 : ℝ) ^ n) * ∑ p : P, Z p := by
  have h1 : ∑ z : Preim, weight n nP Z (φ z).1 =
      ((2 : ℝ) ^ nP / (4 : ℝ) ^ n) * ∑ z : Preim, Z (φ z).1 := by
    rw [Finset.mul_sum]
    rfl
  rw [h1]
  have h2 : ∑ z : Preim, Z (φ z).1 = ∑ q : P × XP, Z q.1 :=
    Equiv.sum_comp φ (fun q : P × XP => Z q.1)
  have h3 : ∑ q : P × XP, Z q.1 = (Fintype.card XP : ℝ) * ∑ p : P, Z p := by
    rw [← Finset.univ_product_univ (α := P) (β := XP)]
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.mul_sum]
  rw [h2, h3]
  ring

/-- **P9.71, the induced-measure sum**: with `|XP| = 2^{n_P}` the total weight of a reachable field
is `2^{2n_P}·4^{-n}·Σ_p Z(p)`. -/
theorem born_measure_summary (φ : Preim ≃ P × XP) (n nP : ℕ) (Z : P → ℝ)
    (hXP : Fintype.card XP = 2 ^ nP) :
    ∑ z : Preim, weight n nP Z (φ z).1 =
      (2 : ℝ) ^ (2 * nP) * ((4 : ℝ) ^ n)⁻¹ * ∑ p : P, Z p := by
  rw [sum_over_preimage φ n nP Z]
  have hcard : ((Fintype.card XP : ℝ)) = (2 : ℝ) ^ nP := by
    rw [hXP]
    push_cast
    rfl
  rw [hcard]
  have hpow : (2 : ℝ) ^ nP * (2 : ℝ) ^ nP = (2 : ℝ) ^ (2 * nP) := by
    rw [← pow_add]
    congr 1
    ring
  calc (2 : ℝ) ^ nP * ((2 : ℝ) ^ nP / (4 : ℝ) ^ n) * ∑ p : P, Z p
      = ((2 : ℝ) ^ nP * (2 : ℝ) ^ nP) * ((4 : ℝ) ^ n)⁻¹ * ∑ p : P, Z p := by
          rw [div_eq_mul_inv]
          ring
    _ = (2 : ℝ) ^ (2 * nP) * ((4 : ℝ) ^ n)⁻¹ * ∑ p : P, Z p := by rw [hpow]

/-- **The measure of a field**: dividing by the number `|S_ac|` of uniform `β` values gives
`μ_Q(m) = |S_ac|^{-1}·2^{2n_P}·4^{-n}·Σ_p Z(p)` — the boxed formula of P24-3. -/
theorem measure_of_field (φ : Preim ≃ P × XP) (n nP : ℕ) (Z : P → ℝ)
    (hXP : Fintype.card XP = 2 ^ nP) (Scard : ℝ) :
    ∑ z : Preim, (1 / Scard) * weight n nP Z (φ z).1 =
      (1 / Scard) * ((2 : ℝ) ^ (2 * nP) * ((4 : ℝ) ^ n)⁻¹ * ∑ p : P, Z p) := by
  rw [← Finset.mul_sum, born_measure_summary φ n nP Z hXP]

end QuantumComplexityTheory.Shallow2DBoundary.BornMeasure
