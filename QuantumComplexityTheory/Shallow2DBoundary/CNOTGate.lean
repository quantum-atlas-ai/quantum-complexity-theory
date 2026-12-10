/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.Basic

set_option autoImplicit false

/-!

# `H – CZ – H` is `CNOT`

The gate family of `Basic` has no `CNOT`. On the target qubit `t`, Hadamard, then
`CZ` with control `c`, then Hadamard again, is exactly `CNOT`: the target bit is
flipped precisely when the control bit is `true`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

/-- `CNOT` with control `c` and target `t`: the target bit flips when the control
bit is `true`. -/
def applyCNOT {n : ℕ} (c t : Fin n) (ψ : State n) : State n :=
  fun x => if x c = true then ψ (Function.update x t (!(x t))) else ψ x

/-- Updating the same position twice keeps the last value. -/
lemma update_update_same {n : ℕ} (x : BitString n) (t : Fin n) (b b' : Bool) :
    Function.update (Function.update x t b) t b' = Function.update x t b' := by
  simp

/-- Writing the value a bit already has changes nothing. -/
lemma update_self_eq {n : ℕ} (x : BitString n) (t : Fin n) {b : Bool} (h : x t = b) :
    Function.update x t b = x := by
  rw [← h]
  exact Function.update_eq_self t x

/-- The Hadamard scale squares to one half. -/
lemma hadamardScale_mul_self : hadamardScale * hadamardScale = 1 / 2 := by
  have hsq : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hc : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by
    exact_mod_cast hsq
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h
    rw [h] at hc
    norm_num at hc
  unfold hadamardScale
  push_cast
  first
  | (rw [← mul_inv_rev, hc]
     first
     | norm_num
     | exact_mod_cast (show (2 : ℝ)⁻¹ = 1 / 2 by norm_num))
  | (field_simp
     first
     | (rw [hc]; norm_num)
     | nlinarith [hc])

/-- **`H – CZ – H` on the target is `CNOT`.** -/
theorem apply1q_CZ_apply1q_eq_applyCNOT {n : ℕ} {c t : Fin n} (hct : c ≠ t)
    (ψ : State n) :
    apply1q hadamard t (applyCZ c t (apply1q hadamard t ψ)) = applyCNOT c t ψ := by
  have hs : hadamardScale * hadamardScale = 1 / 2 := hadamardScale_mul_self
  funext x
  have hcf : Function.update x t false c = x c := Function.update_of_ne hct false x
  have hct' : Function.update x t true c = x c := Function.update_of_ne hct true x
  cases hxc : x c with
  | false =>
    cases hxt : x t with
    | false =>
      have e1 : applyCZ c t (apply1q hadamard t ψ) x = apply1q hadamard t ψ x := by
        simp [applyCZ, hxt]
      have e2 : applyCZ c t (apply1q hadamard t ψ) (Function.update x t true)
          = apply1q hadamard t ψ (Function.update x t true) := by
        simp [applyCZ, hct', hxc]
      have hrhs : applyCNOT c t ψ x = ψ x := by
        unfold applyCNOT; rw [hxc]; simp
      rw [apply1q_hadamard_of_false t (applyCZ c t (apply1q hadamard t ψ)) hxt, e1, e2,
        apply1q_hadamard_of_false t ψ hxt,
        apply1q_hadamard_of_true t ψ (Function.update_self t true x),
        update_update_same, update_self_eq x t hxt, hrhs]
      linear_combination (2 * ψ x) * hs
    | true =>
      have e1 : applyCZ c t (apply1q hadamard t ψ) x = apply1q hadamard t ψ x := by
        simp [applyCZ, hxc]
      have e2 : applyCZ c t (apply1q hadamard t ψ) (Function.update x t false)
          = apply1q hadamard t ψ (Function.update x t false) := by
        simp [applyCZ, hcf, hxc]
      have hrhs : applyCNOT c t ψ x = ψ x := by
        unfold applyCNOT; rw [hxc]; simp
      rw [apply1q_hadamard_of_true t (applyCZ c t (apply1q hadamard t ψ)) hxt, e1, e2,
        apply1q_hadamard_of_false t ψ (Function.update_self t false x),
        update_update_same, update_self_eq x t hxt,
        apply1q_hadamard_of_true t ψ hxt, hrhs]
      linear_combination (2 * ψ x) * hs
  | true =>
    cases hxt : x t with
    | false =>
      have e1 : applyCZ c t (apply1q hadamard t ψ) x = apply1q hadamard t ψ x := by
        simp [applyCZ, hxt]
      have e2 : applyCZ c t (apply1q hadamard t ψ) (Function.update x t true)
          = -(apply1q hadamard t ψ (Function.update x t true)) := by
        simp [applyCZ, hct', hxc]
      have hrhs : applyCNOT c t ψ x = ψ (Function.update x t true) := by
        unfold applyCNOT; rw [hxc, hxt]; simp
      rw [apply1q_hadamard_of_false t (applyCZ c t (apply1q hadamard t ψ)) hxt, e1, e2,
        apply1q_hadamard_of_false t ψ hxt,
        apply1q_hadamard_of_true t ψ (Function.update_self t true x),
        update_update_same, update_self_eq x t hxt, hrhs]
      linear_combination (2 * ψ (Function.update x t true)) * hs
    | true =>
      have e1 : applyCZ c t (apply1q hadamard t ψ) x = -(apply1q hadamard t ψ x) := by
        simp [applyCZ, hxt, hxc]
      have e2 : applyCZ c t (apply1q hadamard t ψ) (Function.update x t false)
          = apply1q hadamard t ψ (Function.update x t false) := by
        simp [applyCZ, hcf, hxc]
      have hrhs : applyCNOT c t ψ x = ψ (Function.update x t false) := by
        unfold applyCNOT; rw [hxc, hxt]; simp
      rw [apply1q_hadamard_of_true t (applyCZ c t (apply1q hadamard t ψ)) hxt, e1, e2,
        apply1q_hadamard_of_false t ψ (Function.update_self t false x),
        update_update_same, update_self_eq x t hxt,
        apply1q_hadamard_of_true t ψ hxt, hrhs]
      linear_combination (2 * ψ (Function.update x t false)) * hs

/-- The gate form of `CNOT`: `H t`, then `CZ c t`, then `H t`. -/
theorem applyGate_H_CZ_H_eq_applyCNOT {n : ℕ} {c t : Fin n} (hct : c ≠ t) (ψ : State n) :
    applyGate (Gate.H t) (applyGate (Gate.CZ c t) (applyGate (Gate.H t) ψ)) =
      applyCNOT c t ψ := by
  simpa only [applyGate] using apply1q_CZ_apply1q_eq_applyCNOT hct ψ

/-- The circuit form: three one-gate layers, listed last-applied first. -/
theorem applyCircuit_hczh_eq_applyCNOT {n : ℕ} {c t : Fin n} (hct : c ≠ t) (ψ : State n) :
    applyCircuit [[Gate.H t], [Gate.CZ c t], [Gate.H t]] ψ = applyCNOT c t ψ := by
  first
  | (simp only [applyCircuit_cons, applyLayer_cons]
     exact applyGate_H_CZ_H_eq_applyCNOT hct ψ)
  | (show applyLayer [Gate.H t] (applyLayer [Gate.CZ c t] (applyLayer [Gate.H t] ψ)) =
        applyCNOT c t ψ
     simp only [applyLayer_cons]
     exact applyGate_H_CZ_H_eq_applyCNOT hct ψ)

end QuantumComplexityTheory.Shallow2DBoundary
