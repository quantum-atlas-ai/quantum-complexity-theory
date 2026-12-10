/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.StabilizerEven

set_option autoImplicit false

/-!

# Classification of the stabilizers of the even-parity state

A Pauli string stabilizes `evenState` exactly when its `X` set has even weight and
its `Z` set is either empty or the full set. This completes the list of 32
stabilizers proved in `StabilizerEven`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

/-- The all-zero bit string. -/
def zeroBits : BitString 5 := fun _ => false

/-- Flipping `A` on the all-zero string gives the indicator of `A`. -/
lemma pauliFlip_zero (A : Finset (Fin 5)) :
    pauliFlip (⟨A, ∅⟩ : PauliString 5) zeroBits = fun i => decide (i ∈ A) := by
  funext i
  by_cases hi : i ∈ A <;> simp [pauliFlip, zeroBits, hi]

/-- The parity of the indicator of `A` is `|A|` in `ZMod 2`. -/
lemma parityWeight_indicator (A : Finset (Fin 5)) :
    parityWeight (fun i => decide (i ∈ A)) = (A.card : ZMod 2) := by
  unfold parityWeight
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- A stabilizer has even `X` weight. -/
lemma even_card_xset_of_stabilizes (P : PauliString 5)
    (hP : pauliApply P evenState = evenState) : Even P.xset.card := by
  have h0 := congrFun hP zeroBits
  rw [pauliApply_apply] at h0
  simp only [zeroBits] at h0
  have hflip : pauliFlip P zeroBits = fun i => decide (i ∈ P.xset) := by
    funext i
    by_cases hi : i ∈ P.xset <;> simp [pauliFlip, zeroBits, hi]
  rw [hflip] at h0
  have hz : parityWeight (fun i => decide (i ∈ P.xset)) = 0 := by
    by_contra hne
    have : evenState (fun i => decide (i ∈ P.xset)) = 0 := by
      unfold evenState
      rw [ite_eq_right hne]
    rw [this] at h0
    have hz0 : evenState zeroBits = (1 / 4 : ℂ) := by
      simp [evenState, zeroBits, parityWeight]
    rw [hz0] at h0
    norm_num at h0
  rw [parityWeight_indicator] at hz
  exact ZMod.natCast_eq_zero_iff_even.mp hz

/-- The parity weight is the cardinality of the `true` set, in `ZMod 2`. -/
lemma parityWeight_eq_card_filter (x : BitString 5) :
    parityWeight x = ((Finset.univ.filter (fun i : Fin 5 => x i = true)).card : ZMod 2) := by
  unfold parityWeight
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- The intersection parity condition forces `Z` to be empty or full. -/
lemma zset_empty_or_univ_of_even_intersections (Z : Finset (Fin 5))
    (h : ∀ x : BitString 5, Even (Finset.univ.filter (fun i => x i = true)).card →
      Even (Z.filter (fun i => x i = true)).card) :
    Z = ∅ ∨ Z = Finset.univ := by
  revert Z
  decide

/-- A stabilizer's `Z` set is empty or full. -/
lemma zset_empty_or_univ_of_stabilizes (P : PauliString 5)
    (hP : pauliApply P evenState = evenState) (hA : Even P.xset.card) :
    P.zset = ∅ ∨ P.zset = Finset.univ := by
  apply zset_empty_or_univ_of_even_intersections
  intro x hx
  have hxpar : parityWeight x = 0 := by
    rw [parityWeight_eq_card_filter, ZMod.natCast_eq_zero_iff_even.mpr hx]
  have h := congrFun hP x
  rw [pauliApply_apply] at h
  have hflip : parityWeight (pauliFlip P x) = 0 := by
    have hPx : pauliFlip P x = pauliFlip (⟨P.xset, ∅⟩ : PauliString 5) x := rfl
    rw [hPx, parityWeight_pauliFlip_of_even P.xset hA x, hxpar]
  have hx0 : evenState x = (1 / 4 : ℂ) := by
    simp [evenState, hxpar]
  have hf0 : evenState (pauliFlip P x) = (1 / 4 : ℂ) := by
    simp [evenState, hflip]
  rw [hx0, hf0] at h
  have hsign : (-1 : ℂ) ^ (P.zset.filter (fun i : Fin 5 => x i = true)).card = 1 := by
    have h' : (-1 : ℂ) ^ (P.zset.filter (fun i : Fin 5 => x i = true)).card * (1 / 4 : ℂ) =
        (1 : ℂ) * (1 / 4 : ℂ) := by simpa using h
    exact mul_right_cancel₀ (by norm_num : (1 / 4 : ℂ) ≠ 0) h'
  exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp hsign

/-- **Complete classification**: a Pauli string stabilizes the even-parity state
exactly when its `X` set is even and its `Z` set is empty or full. -/
theorem stabilizer_classification (P : PauliString 5)
    (hP : pauliApply P evenState = evenState) :
    Even P.xset.card ∧ (P.zset = ∅ ∨ P.zset = Finset.univ) := by
  have hA := even_card_xset_of_stabilizes P hP
  exact ⟨hA, zset_empty_or_univ_of_stabilizes P hP hA⟩

end QuantumComplexityTheory.Shallow2DBoundary
