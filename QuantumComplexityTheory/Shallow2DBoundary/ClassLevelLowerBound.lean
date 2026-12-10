/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.BellPairMember
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.84, the class-level lower bound: chaining the matching size with the Bell-pair bound

Source: `P26` §3.4 (inventory label P9.84). For every linear order `π` the source constructs a member
`ψ` of the class whose induced matching across the relevant cut has size `t = t(π)` with

`t ≥ w/12`  (`w` = the cutwidth of the graph, `P9.82`'s induced-matching extraction + `P9.56`'s
cutwidth characterisation), and then `P9.83` gives

`χ_ε(ψ) ≥ (1 − ε²)·2^{t}`.

Chaining the two: `χ_ε(ψ) ≥ (1 − ε²)·2^{w/12}` for every order — the class-level lower bound.

**What is formalised.** The chaining arithmetic: from `w ≤ 12·t` (`t ≥ w/12`) and the Bell-pair bound
`(1−ε²)·2^t ≤ χ_ε` (`P9.83`), derive `(1−ε²)·2^{w/12} ≤ χ_ε`
(`class_level_bound`). The monotonicity `2^{w/12} ≤ 2^t` is an integer-power comparison.

**Not formalised.** The construction "for every order `π` there exists a member `ψ`" (graph-state
adjacency `Γ[X] = M`, induced matching extraction `P9.82`, cutwidth characterisation `P9.56`) is
cited from the source; only the arithmetic chain is formalised here.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ClassLevelLowerBound

open QuantumComplexityTheory.Shallow2DBoundary.BellPairMember

/-- `t ≥ w/12` as an integer inequality: `w ≤ 12·t` implies `w/12 ≤ t`. -/
lemma div_twelve_le_of_le_mul {w t : ℕ} (h : w ≤ 12 * t) : w / 12 ≤ t :=
  Nat.div_le_of_le_mul h

/-- **The class-level lower bound**: if the induced matching size satisfies `w ≤ 12·t` and
`ε² ≤ 1`, then the `ε`-truncated rank is at least `(1−ε²)·2^{w/12}`. -/
theorem class_level_bound (w t : ℕ) (ε : ℝ) (h : w ≤ 12 * t) (hε : ε ^ 2 ≤ 1) :
    (1 - ε ^ 2) * (2 ^ (w / 12) : ℝ) ≤ (ChiEps t ε : ℝ) := by
  have hdiv : w / 12 ≤ t := div_twelve_le_of_le_mul h
  have hpow : (2 ^ (w / 12) : ℕ) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) hdiv
  have hpowR : (2 ^ (w / 12) : ℝ) ≤ (2 ^ t : ℝ) := by exact_mod_cast hpow
  have hnonneg : (0 : ℝ) ≤ 1 - ε ^ 2 := by linarith
  calc (1 - ε ^ 2) * (2 ^ (w / 12) : ℝ) ≤ (1 - ε ^ 2) * (2 ^ t : ℝ) :=
        mul_le_mul_of_nonneg_left hpowR hnonneg
    _ ≤ (ChiEps t ε : ℝ) := chiEps_bound t ε

/-- **The exponential form of the bound**: for `ε² ≤ 1` and `w ≤ 12·t`,
`χ_ε ≥ (1−ε²)·2^{w/12}`; in particular with `t ≥ w/12` the Bell-pair member's bond dimension grows
at least like `2^{w/12}`. -/
theorem class_level_bound_summary (w t : ℕ) (ε : ℝ) (h : w ≤ 12 * t) (hε : ε ^ 2 ≤ 1) :
    (1 - ε ^ 2) * (2 ^ (w / 12) : ℝ) ≤ (ChiEps t ε : ℝ) ∧
      discardWeight t (ChiEps t ε) ≤ ε ^ 2 :=
  ⟨class_level_bound w t ε h hε, chiEps_spec t ε⟩

end QuantumComplexityTheory.Shallow2DBoundary.ClassLevelLowerBound
