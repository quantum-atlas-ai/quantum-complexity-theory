/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.GraphPauli
import QuantumComplexityTheory.Shallow2DBoundary.EvenParityCount

set_option autoImplicit false

/-!

# Two stabilizers of the 5-bit even-parity state

The even-parity state is stabilized by the even-weight `X` operators and by the
all-`Z` operator. This file proves the two simplest cases, `X₀X₁` and `Z₀…Z₄`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

/-- The (unnormalised) 5-bit even-parity state. -/
noncomputable def evenState : State 5 :=
  fun x => if parityWeight x = 0 then (1 / 4 : ℂ) else 0

/-- The Pauli string `X₀X₁`. -/
def X01 : PauliString 5 := ⟨{0, 1}, ∅⟩

/-- The all-`Z` Pauli string on five qubits. -/
def Zall : PauliString 5 := ⟨∅, Finset.univ⟩

/-- An even parity weight means an even number of `true` bits. -/
lemma even_card_filter_of_parityWeight {x : BitString 5} (hx : parityWeight x = 0) :
    Even (Finset.univ.filter (fun i : Fin 5 => x i = true)).card := by
  rw [← ZMod.natCast_eq_zero_iff_even]
  have h : parityWeight x =
      ((Finset.univ.filter (fun i : Fin 5 => x i = true)).card : ZMod 2) := by
    unfold parityWeight
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul]
  rwa [h] at hx

/-- The all-`Z` sign is `+1` on even strings. -/
lemma zall_sign_even (x : BitString 5) (hx : parityWeight x = 0) :
    (-1 : ℂ) ^ (Finset.univ.filter (fun i : Fin 5 => x i = true)).card = 1 :=
  Even.neg_one_pow (even_card_filter_of_parityWeight hx)

/-- **The all-`Z` operator stabilizes the even-parity state.** -/
theorem pauliApply_Zall_evenState : pauliApply Zall evenState = evenState := by
  funext x
  rw [pauliApply_apply]
  have hflip : pauliFlip Zall x = x := by
    funext i
    simp [Zall, pauliFlip]
  rw [hflip]
  by_cases hx : parityWeight x = 0
  · change (-1 : ℂ) ^ (Finset.univ.filter (fun i : Fin 5 => x i = true)).card *
        evenState x = evenState x
    rw [zall_sign_even x hx, one_mul]
  · simp [evenState, hx]

/-- Flipping an even-weight set of bits preserves the parity weight. -/
lemma parityWeight_pauliFlip_of_even (A : Finset (Fin 5)) (hA : Even A.card)
    (x : BitString 5) :
    parityWeight (pauliFlip (⟨A, ∅⟩ : PauliString 5) x) = parityWeight x := by
  unfold parityWeight
  have hterm : ∀ i : Fin 5,
      (if pauliFlip (⟨A, ∅⟩ : PauliString 5) x i = true then (1 : ZMod 2) else 0) =
      (if x i = true then (1 : ZMod 2) else 0) + (if i ∈ A then (1 : ZMod 2) else 0) := by
    intro i
    by_cases hi : i ∈ A
    · simp only [pauliFlip, hi, ite_true]
      cases x i <;> decide
    · simp [pauliFlip, hi]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
  have hcard : (∑ i : Fin 5, (if i ∈ A then (1 : ZMod 2) else 0)) = (A.card : ZMod 2) := by
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hcard, ZMod.natCast_eq_zero_iff_even.mpr hA, add_zero]

/-- **Every even-weight `X` operator stabilizes the even-parity state.** -/
theorem pauliApply_X_even (A : Finset (Fin 5)) (hA : Even A.card) :
    pauliApply (⟨A, ∅⟩ : PauliString 5) evenState = evenState := by
  funext x
  rw [pauliApply_apply]
  simp only [Finset.filter_empty, Finset.card_empty, pow_zero, one_mul]
  unfold evenState
  rw [parityWeight_pauliFlip_of_even A hA]

/-- **All 32 operators of the even-code stabilizer group stabilize the state.**  The
`X` part is an even-weight set; the `Z` part is either empty or the full set. -/
theorem pauliApply_stabilizer (A : Finset (Fin 5)) (hA : Even A.card) (z : Bool) :
    pauliApply (⟨A, if z then Finset.univ else ∅⟩ : PauliString 5) evenState = evenState := by
  cases z with
  | false =>
      simpa using pauliApply_X_even A hA
  | true =>
      change pauliApply (⟨A, Finset.univ⟩ : PauliString 5) evenState = evenState
      funext x
      rw [pauliApply_apply]
      have hflip : parityWeight (pauliFlip (⟨A, Finset.univ⟩ : PauliString 5) x) =
          parityWeight x := by
        rw [show pauliFlip (⟨A, Finset.univ⟩ : PauliString 5) x =
            pauliFlip (⟨A, ∅⟩ : PauliString 5) x from rfl]
        exact parityWeight_pauliFlip_of_even A hA x
      unfold evenState
      by_cases hx : parityWeight x = 0
      · have hx' : parityWeight (pauliFlip (⟨A, Finset.univ⟩ : PauliString 5) x) = 0 := by
          rw [hflip, hx]
        rw [zall_sign_even x hx, one_mul, hx, hx']
      · have hx' : parityWeight (pauliFlip (⟨A, Finset.univ⟩ : PauliString 5) x) ≠ 0 := by
          rw [hflip]
          exact hx
        rw [ite_eq_right hx, ite_eq_right hx', mul_zero]

end QuantumComplexityTheory.Shallow2DBoundary
