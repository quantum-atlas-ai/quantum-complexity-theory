/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.StripRank

set_option autoImplicit false

/-!

# Counting Boolean assignments by parity

For a nonempty finite type `α`, exactly half of the assignments `α → Bool` have
even parity. This is the counting fact needed for the marginals of the uniform
distribution on the even-parity code.

Parity is taken as the sum in `ZMod 2`; flipping one coordinate adds `1`, which
pairs the even assignments with the odd ones.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

/-- Parity weight of a Boolean assignment, as an element of `ZMod 2`. -/
def parityWeight {α : Type*} [Fintype α] (x : α → Bool) : ZMod 2 :=
  ∑ i, if x i then (1 : ZMod 2) else 0

/-- Flip the Boolean value at one coordinate. -/
def flipAt {α : Type*} [DecidableEq α] (i : α) (x : α → Bool) : α → Bool :=
  fun j => if j = i then !(x j) else x j

@[simp] lemma flipAt_self {α : Type*} [DecidableEq α] (i : α) (x : α → Bool) :
    flipAt i x i = !(x i) := by
  simp [flipAt]

lemma flipAt_of_ne {α : Type*} [DecidableEq α] {i j : α} (x : α → Bool) (h : j ≠ i) :
    flipAt i x j = x j := by
  simp [flipAt, h]

lemma flipAt_involutive {α : Type*} [DecidableEq α] (i : α) (x : α → Bool) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst h
    simp [flipAt]
  · simp [flipAt, h]

/-- **Flipping one coordinate adds one to the parity weight.** -/
lemma parityWeight_flipAt {α : Type*} [Fintype α] [DecidableEq α]
    (i : α) (x : α → Bool) :
    parityWeight (flipAt i x) = parityWeight x + 1 := by
  classical
  unfold parityWeight
  rw [Finset.sum_congr rfl (fun j _ => ?_)]
  · rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq' Finset.univ i (fun _ => (1 : ZMod 2))]
    simp
  · by_cases h : j = i
    · subst h
      by_cases hx : x j
      · simp [flipAt, hx]
        decide
      · simp [flipAt, hx]
    · by_cases hx : x j
      · simp [flipAt, h, hx]
      · simp [flipAt, h, hx]

/-- In `ZMod 2`, being nonzero is the same as being one. -/
lemma zmod2_ne_zero_iff_eq_one (z : ZMod 2) : z ≠ 0 ↔ z = 1 := by
  constructor
  · intro h
    fin_cases z
    · exact absurd rfl h
    · rfl
  · intro h
    rw [h]
    decide

/-- **Exactly half of the Boolean assignments on a nonempty finite type have
even parity.** -/
theorem card_parityWeight_zero {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    (Finset.univ.filter (fun x : α → Bool => parityWeight x = 0)).card =
      2 ^ (Fintype.card α - 1) := by
  classical
  let i0 : α := Classical.choice ‹Nonempty α›
  let e : {x : α → Bool // parityWeight x = 0} ≃ {x : α → Bool // parityWeight x = 1} :=
  { toFun := fun x => ⟨flipAt i0 x.1, by
      show parityWeight (flipAt i0 x.1) = 1
      rw [parityWeight_flipAt, x.2]
      decide⟩
    invFun := fun x => ⟨flipAt i0 x.1, by
      show parityWeight (flipAt i0 x.1) = 0
      rw [parityWeight_flipAt]
      have hx : parityWeight x.1 = 1 := x.2
      rw [hx]
      decide⟩
    left_inv := fun x => by
      apply Subtype.ext
      exact flipAt_involutive i0 x.1
    right_inv := fun x => by
      apply Subtype.ext
      exact flipAt_involutive i0 x.1 }
  have hsub := Fintype.card_congr e
  rw [Fintype.card_subtype (fun x : α → Bool => parityWeight x = 0),
      Fintype.card_subtype (fun x : α → Bool => parityWeight x = 1)] at hsub
  have hcard : (Finset.univ.filter (fun x : α → Bool => parityWeight x = 0)).card =
      (Finset.univ.filter (fun x : α → Bool => parityWeight x = 1)).card := hsub
  have hpart : (Finset.univ.filter (fun x : α → Bool => parityWeight x = 0)).card +
      (Finset.univ.filter (fun x : α → Bool => parityWeight x = 1)).card =
      2 ^ Fintype.card α := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (α → Bool))) (p := fun x => parityWeight x = 0)
    have hnot : (Finset.univ.filter (fun x : α → Bool => ¬ parityWeight x = 0)) =
        (Finset.univ.filter (fun x : α → Bool => parityWeight x = 1)) := by
      apply Finset.filter_congr
      intro x _
      exact zmod2_ne_zero_iff_eq_one (parityWeight x)
    rw [hnot] at hsplit
    rw [hsplit]
    simp [Fintype.card_fun]
  have hn : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ‹Nonempty α›
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [hm] at hpart ⊢
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hpart ⊢
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  rw [hpow] at hpart
  omega

section GlueParity

open QuantumComplexityTheory.Shallow2DBoundary

/-- Parity of an assignment on a Finset, written as a sum over all sites with
an indicator for membership. -/
def parityOn {n : ℕ} (S : Finset (Fin n)) (a : ↥S → Bool) : ZMod 2 :=
  ∑ q : Fin n, if h : q ∈ S then (if a ⟨q, h⟩ then (1 : ZMod 2) else 0) else 0

/-- Parity of an assignment on the complement of a Finset. -/
def parityOnCompl {n : ℕ} (S : Finset (Fin n))
    (c : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) : ZMod 2 :=
  ∑ q : Fin n,
    if h : q ∉ S then
      (if c ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩⟩ then (1 : ZMod 2) else 0)
    else 0

/-- **Parity is additive under gluing.** -/
theorem parityWeight_glueBits {n : ℕ} (S : Finset (Fin n))
    (a : ↥S → Bool)
    (c : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) :
    parityWeight (glueBits S a c) = parityOn S a + parityOnCompl S c := by
  classical
  unfold parityWeight parityOn parityOnCompl
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : q ∈ S
  · simp [glueBits, h]
  · simp [glueBits, h]

end GlueParity


/-- **Exactly half of the Boolean assignments have odd parity** (the same count
as the even ones, by the total split). -/
theorem card_parityWeight_one {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    (Finset.univ.filter (fun x : α → Bool => parityWeight x = 1)).card =
      2 ^ (Fintype.card α - 1) := by
  classical
  have h0 := card_parityWeight_zero (α := α)
  have hpart : (Finset.univ.filter (fun x : α → Bool => parityWeight x = 0)).card +
      (Finset.univ.filter (fun x : α → Bool => parityWeight x = 1)).card =
      2 ^ Fintype.card α := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (α → Bool))) (p := fun x => parityWeight x = 0)
    have hnot : (Finset.univ.filter (fun x : α → Bool => ¬ parityWeight x = 0)) =
        (Finset.univ.filter (fun x : α → Bool => parityWeight x = 1)) := by
      apply Finset.filter_congr
      intro x _
      exact zmod2_ne_zero_iff_eq_one (parityWeight x)
    rw [hnot] at hsplit
    rw [hsplit]
    simp [Fintype.card_fun]
  have hn : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ‹Nonempty α›
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [hm] at h0 hpart ⊢
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h0 hpart ⊢
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  rw [hpow] at hpart
  omega

end QuantumComplexityTheory.Shallow2DBoundary
