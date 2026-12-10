/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.EvenParityAttach
import QuantumComplexityTheory.Shallow2DBoundary.UniformEntropy

set_option autoImplicit false

/-!

# The 5-bit even-parity counterexample

The uniform distribution on the 5-bit even-weight code. This file sets up the
distribution and its normalisation; the marginal/entropy computation follows.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

/-- The uniform distribution on the 5-bit even-weight code. -/
noncomputable def evenP : Prob 5 :=
  fun x => if parityWeight x = 0 then (1 / 16 : ℝ) else 0

/-- **The even-parity distribution has total mass one.** -/
theorem sum_evenP : ∑ x : BitString 5, evenP x = 1 := by
  classical
  have hcard : (Finset.univ.filter (fun x : BitString 5 => parityWeight x = 0)).card = 16 := by
    have := card_parityWeight_zero (α := Fin 5)
    norm_num at this ⊢
    simpa using this
  have hsum : (∑ x : BitString 5, evenP x) =
      ((Finset.univ.filter (fun x : BitString 5 => parityWeight x = 0)).card : ℝ) * (1 / 16) := by
    simp only [evenP]
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hcard]
  norm_num


/-- In `ZMod 2`, `x + y = 0` iff `y = x`. -/
private lemma zmod2_neg_eq_self (x : ZMod 2) : -x = x := ZMod.neg_eq_self_mod_two x

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  calc x + x = x + -x := by rw [zmod2_neg_eq_self x]
    _ = 0 := add_neg_cancel x

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_eq_zero_iff (x y : ZMod 2) : x + y = 0 ↔ y = x := by
  constructor
  · intro h
    have hy : y = -x := eq_neg_of_add_eq_zero_right h
    rwa [zmod2_neg_eq_self] at hy
  · intro h
    rw [h]
    exact zmod2_add_self x

/-- **Marginal formula for the even-parity distribution.** For a region whose
complement is nonempty, the marginal is constant `2^(补集大小-1) / 16`. -/
theorem marginal_evenP (S : Finset (Fin 5))
    (hT : (Finset.univ.filter (fun q : Fin 5 => q ∉ S)).Nonempty)
    (a : ↥S → Bool) :
    marginal evenP S a =
      ((2 ^ ((Finset.univ.filter (fun q : Fin 5 => q ∉ S)).card - 1) : ℕ) : ℝ) *
        (1 / 16) := by
  classical
  unfold marginal evenP
  let z : ZMod 2 := parityOnAttach S a
  have hterm : ∀ c : ComplAssign S,
      (if parityWeight (glueBits S a c) = 0 then (1 / 16 : ℝ) else 0) =
      (if parityOnComplAttach S c = z then (1 / 16 : ℝ) else 0) := by
    intro c
    rw [parityWeight_glueBits_attach]
    have h := zmod2_add_eq_zero_iff (parityOnAttach S a) (parityOnComplAttach S c)
    by_cases hc : parityOnComplAttach S c = parityOnAttach S a
    · rw [ite_eq_left (h.mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (fun hh => hc (h.mp hh)), ite_eq_right hc]
  rw [Finset.sum_congr rfl (fun c _ => hterm c)]
  have hsum : (∑ c : ComplAssign S,
      (if parityOnComplAttach S c = z then (1 / 16 : ℝ) else 0)) =
      ((Finset.univ.filter (fun c : ComplAssign S => parityOnComplAttach S c = z)).card : ℝ) *
        (1 / 16) := by
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  rcases zmod2_eq_zero_or_one z with hz0 | hz1
  · rw [hz0, card_parityOnComplAttach_zero S hT]
  · rw [hz1, card_parityOnComplAttach_one S hT]


/-- The number of Boolean assignments on a Finset subtype. -/
lemma card_bool_fun_subtype {n : ℕ} (S : Finset (Fin n)) :
    Fintype.card (↥S → Bool) = 2 ^ S.card := by
  rw [Fintype.card_fun]
  simp [Fintype.card_coe]


/-- Site sets of the counterexample: `A = {0}`, `B = {1,2,3}`, `C = {4}`. -/
def sA : Finset (Fin 5) := {0}
def sB : Finset (Fin 5) := {1, 2, 3}
def sC : Finset (Fin 5) := {4}

lemma entropy_AB : regionEntropy evenP (sA ∪ sB) = Real.log 16 := by
  classical
  unfold regionEntropy
  have hT : (Finset.univ.filter (fun q : Fin 5 => q ∉ sA ∪ sB)).Nonempty := by
    refine ⟨4, ?_⟩
    decide
  have hcardT : (Finset.univ.filter (fun q : Fin 5 => q ∉ sA ∪ sB)).card = 1 := by
    decide
  have hm : marginal evenP (sA ∪ sB) = fun _ => (1 / 16 : ℝ) := by
    funext a
    rw [marginal_evenP (sA ∪ sB) hT a, hcardT]
    norm_num
  rw [hm]
  have hcard : ((Fintype.card (↥(sA ∪ sB) → Bool) : ℝ)) * (1 / 16) = 1 := by
    rw [card_bool_fun_subtype]
    have hc : (sA ∪ sB).card = 4 := by decide
    rw [hc]
    norm_num
  have hpos : (0 : ℝ) < 1 / 16 := by norm_num
  rw [shannonEntropy_const (1 / 16) hpos hcard]
  rw [one_div, Real.log_inv]
  ring

lemma entropy_B : regionEntropy evenP sB = Real.log 8 := by
  classical
  unfold regionEntropy
  have hT : (Finset.univ.filter (fun q : Fin 5 => q ∉ sB)).Nonempty := by
    refine ⟨0, ?_⟩
    decide
  have hcardT : (Finset.univ.filter (fun q : Fin 5 => q ∉ sB)).card = 2 := by
    decide
  have hm : marginal evenP sB = fun _ => (1 / 8 : ℝ) := by
    funext a
    rw [marginal_evenP sB hT a, hcardT]
    norm_num
  rw [hm]
  have hcard : ((Fintype.card (↥sB → Bool) : ℝ)) * (1 / 8) = 1 := by
    rw [card_bool_fun_subtype]
    have hc : sB.card = 3 := by decide
    rw [hc]
    norm_num
  have hpos : (0 : ℝ) < 1 / 8 := by norm_num
  rw [shannonEntropy_const (1 / 8) hpos hcard]
  rw [one_div, Real.log_inv]
  ring

lemma entropy_BC : regionEntropy evenP (sB ∪ sC) = Real.log 16 := by
  classical
  unfold regionEntropy
  have hT : (Finset.univ.filter (fun q : Fin 5 => q ∉ sB ∪ sC)).Nonempty := by
    refine ⟨0, ?_⟩
    decide
  have hcardT : (Finset.univ.filter (fun q : Fin 5 => q ∉ sB ∪ sC)).card = 1 := by
    decide
  have hm : marginal evenP (sB ∪ sC) = fun _ => (1 / 16 : ℝ) := by
    funext a
    rw [marginal_evenP (sB ∪ sC) hT a, hcardT]
    norm_num
  rw [hm]
  have hcard : ((Fintype.card (↥(sB ∪ sC) → Bool) : ℝ)) * (1 / 16) = 1 := by
    rw [card_bool_fun_subtype]
    have hc : (sB ∪ sC).card = 4 := by decide
    rw [hc]
    norm_num
  have hpos : (0 : ℝ) < 1 / 16 := by norm_num
  rw [shannonEntropy_const (1 / 16) hpos hcard]
  rw [one_div, Real.log_inv]
  ring


/-- **The entropy of the even-parity distribution is `log 16`.** -/
lemma shannonEntropy_evenP : shannonEntropy evenP = Real.log 16 := by
  classical
  have hcard : (Finset.univ.filter (fun x : BitString 5 => parityWeight x = 0)).card = 16 := by
    have := card_parityWeight_zero (α := Fin 5)
    norm_num at this ⊢
    simpa using this
  have hs : evenP = uniformOn
      (Finset.univ.filter (fun x : BitString 5 => parityWeight x = 0)) := by
    funext x
    by_cases h : parityWeight x = 0
    · have hx : x ∈ Finset.univ.filter (fun x : BitString 5 => parityWeight x = 0) := by
        simp [h]
      rw [evenP, ite_eq_left h, uniformOn, ite_eq_left hx, hcard]
      norm_num
    · have hx : x ∉ Finset.univ.filter (fun x : BitString 5 => parityWeight x = 0) := by
        simp [h]
      rw [evenP, ite_eq_right h, uniformOn, ite_eq_right hx]
  rw [hs, shannonEntropy_uniformOn]
  · rw [hcard]
    norm_num
  · exact ⟨fun _ => false, by simp [parityWeight]⟩


/-- The entropy of the whole region. -/
lemma entropy_ABC : regionEntropy evenP (sA ∪ sB ∪ sC) = Real.log 16 := by
  classical
  unfold regionEntropy
  have hset : (sA ∪ sB ∪ sC) = (Finset.univ : Finset (Fin 5)) := by decide
  rw [hset]
  have hm : marginal evenP (Finset.univ : Finset (Fin 5)) =
      fun a => evenP (univBitStringEquiv 5 a) := funext (marginal_univ evenP)
  rw [hm, shannonEntropy_equiv (univBitStringEquiv 5) evenP]
  exact shannonEntropy_evenP

/-- **The 5-bit even-parity distribution violates the `P11.6` truncation claim.** -/
theorem cmi_evenP_pos : 0 < classicalCMI evenP sA sB sC := by
  unfold classicalCMI
  rw [entropy_AB, entropy_BC, entropy_B, entropy_ABC]
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  rw [h16, h8]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end QuantumComplexityTheory.Shallow2DBoundary
