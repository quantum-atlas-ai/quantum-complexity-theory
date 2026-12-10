/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.StabilizerClassify

set_option autoImplicit false

/-!

# Uniqueness of the even-parity state from its stabilizers

A state stabilized by all even-weight `X` operators and by the all-`Z` operator is
supported on even strings and is constant there; hence it is a scalar multiple of
`evenState`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

/-- The all-`Z` stabilizer forces odd strings to have zero amplitude. -/
lemma eq_zero_of_odd_weight (ψ : State 5) (hZ : pauliApply Zall ψ = ψ)
    {x : BitString 5} (hx : parityWeight x = 1) : ψ x = 0 := by
  have h := congrFun hZ x
  rw [pauliApply_apply] at h
  have hflip : pauliFlip Zall x = x := by
    funext i
    simp [Zall, pauliFlip]
  rw [hflip] at h
  have hk : Odd (Finset.univ.filter (fun i : Fin 5 => x i = true)).card := by
    rw [← ZMod.natCast_eq_one_iff_odd, ← parityWeight_eq_card_filter]
    exact hx
  have hsign : (-1 : ℂ) ^ (Finset.univ.filter (fun i : Fin 5 => x i = true)).card = -1 :=
    Odd.neg_one_pow hk
  simp only [Zall] at h ⊢
  rw [hsign] at h
  have h' : -ψ x = ψ x := by simpa using h
  have h2 : ψ x + ψ x = 0 := by
    calc ψ x + ψ x = ψ x + (-ψ x) := by rw [h']
      _ = 0 := add_neg_cancel _
  have h3 : (2 : ℂ) * ψ x = 0 := by
    rw [two_mul]
    exact h2
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

/-- The parity weight of the symmetric difference is the sum of the two weights. -/
lemma parityWeight_filter_ne (x y : BitString 5) :
    parityWeight (fun i => x i ≠ y i) = parityWeight x + parityWeight y := by
  unfold parityWeight
  simp only [decide_eq_true_eq]
  have hterm : ∀ i : Fin 5,
      (if x i ≠ y i then (1 : ZMod 2) else 0) =
      (if x i = true then (1 : ZMod 2) else 0) +
        (if y i = true then (1 : ZMod 2) else 0) := by
    intro i
    cases x i <;> cases y i <;> decide
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]

/-- Flipping exactly the differing bits turns `x` into `y`. -/
lemma pauliFlip_filter_ne (x y : BitString 5) :
    pauliFlip (⟨Finset.univ.filter (fun i => x i ≠ y i), ∅⟩ : PauliString 5) x = y := by
  funext i
  by_cases h : x i = y i
  · simp [pauliFlip, h]
  · have hmem : i ∈ Finset.univ.filter (fun i : Fin 5 => x i ≠ y i) := by
      simp [h]
    rw [pauliFlip_of_mem _ _ hmem]
    cases hx : x i <;> cases hy : y i <;> simp_all

/-- The differing set of two even strings has even cardinality. -/
lemma even_card_filter_ne {x y : BitString 5}
    (hx : parityWeight x = 0) (hy : parityWeight y = 0) :
    Even (Finset.univ.filter (fun i : Fin 5 => x i ≠ y i)).card := by
  have hzero : parityWeight (fun i => x i ≠ y i) = 0 := by
    rw [parityWeight_filter_ne, hx, hy, add_zero]
  have hcard := parityWeight_eq_card_filter (fun i => x i ≠ y i)
  rw [hzero] at hcard
  have heven : Even ((Finset.univ.filter
      (fun i : Fin 5 => (fun j => x j ≠ y j) i = true)).card) :=
    ZMod.natCast_eq_zero_iff_even.mp hcard.symm
  simpa using heven

/-- All even `X` stabilizers force the state to be constant on even strings. -/
lemma eq_of_even (ψ : State 5)
    (hX : ∀ A : Finset (Fin 5), Even A.card →
      pauliApply (⟨A, ∅⟩ : PauliString 5) ψ = ψ)
    {x y : BitString 5} (hx : parityWeight x = 0) (hy : parityWeight y = 0) :
    ψ x = ψ y := by
  let A : Finset (Fin 5) := Finset.univ.filter (fun i => x i ≠ y i)
  have hA : Even A.card := even_card_filter_ne hx hy
  have h := congrFun (hX A hA) x
  rw [pauliApply_apply] at h
  simp only [Finset.filter_empty, Finset.card_empty, pow_zero, one_mul] at h
  have hflip : pauliFlip (⟨A, ∅⟩ : PauliString 5) x = y := pauliFlip_filter_ne x y
  rw [hflip] at h
  exact h.symm

/-- In `ZMod 2`, every element is `0` or `1`. -/
private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The all-zero string has even parity. -/
lemma parityWeight_zeroBits : parityWeight zeroBits = 0 := by
  simp [zeroBits, parityWeight]

/-- **Uniqueness**: a state stabilized by all even `X` operators and by all `Z` is
a scalar multiple of the even-parity state. -/
theorem eq_smul_evenState (ψ : State 5)
    (hX : ∀ A : Finset (Fin 5), Even A.card →
      pauliApply (⟨A, ∅⟩ : PauliString 5) ψ = ψ)
    (hZ : pauliApply Zall ψ = ψ) :
    ψ = (4 * ψ zeroBits) • evenState := by
  funext x
  by_cases hx : parityWeight x = 0
  · rw [eq_of_even ψ hX hx parityWeight_zeroBits]
    simp [evenState, hx, smul_eq_mul]
    ring
  · have hx1 : parityWeight x = 1 := by
      rcases zmod2_eq_zero_or_one (parityWeight x) with h | h
      · exact absurd h hx
      · exact h
    rw [eq_zero_of_odd_weight ψ hZ hx1]
    simp [evenState, hx]

end QuantumComplexityTheory.Shallow2DBoundary
