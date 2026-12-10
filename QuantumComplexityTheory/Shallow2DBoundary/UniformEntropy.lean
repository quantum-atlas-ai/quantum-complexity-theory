/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.DeltaStar

set_option autoImplicit false

/-!

# Entropy of the uniform distribution on a finite set

If `q` is `1 / |s|` on a nonempty finite set `s` and zero elsewhere, then its
Shannon entropy is `log |s|`. This is the elementary computation used when a
marginal of the even-parity distribution turns out to be uniform on a finite
support.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

/-- The uniform distribution on a finite set: `1 / |s|` on `s`, zero outside. -/
noncomputable def uniformOn {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) : α → ℝ :=
  fun x => if x ∈ s then (1 / (s.card : ℝ)) else 0

/-- **Uniform distributions have total mass one.** -/
theorem sum_uniformOn {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) :
    ∑ x, uniformOn s x = 1 := by
  classical
  have hc : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have h : ∑ x, uniformOn s x = ∑ x ∈ s, (1 / (s.card : ℝ)) := by
    simp only [uniformOn]
    rw [Finset.sum_ite_mem]
    simp
  rw [h, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- **The entropy of the uniform distribution on `s` is `log |s|`.** -/
theorem shannonEntropy_uniformOn {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) :
    shannonEntropy (uniformOn s) = Real.log (s.card : ℝ) := by
  classical
  have hc : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hterm : ∀ x, uniformOn s x * Real.log (uniformOn s x) =
      if x ∈ s then (1 / (s.card : ℝ)) * Real.log (1 / (s.card : ℝ)) else 0 := by
    intro x
    by_cases hx : x ∈ s
    · simp [uniformOn, hx]
    · simp [uniformOn, hx]
  rw [shannonEntropy, Finset.sum_congr rfl (fun x _ => hterm x)]
  rw [Finset.sum_ite_mem]
  simp only [Finset.univ_inter]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hlog : Real.log (1 / (s.card : ℝ)) = - Real.log (s.card : ℝ) := by
    rw [one_div, Real.log_inv]
  rw [hlog]
  field_simp


/-- **Entropy of a constant distribution.** If `α` has `N` elements and the
constant value `c > 0` satisfies `N * c = 1`, the Shannon entropy is `-log c`. -/
theorem shannonEntropy_const {α : Type*} [Fintype α] [Nonempty α]
    (c : ℝ) (hc : 0 < c) (h : (Fintype.card α : ℝ) * c = 1) :
    shannonEntropy (fun _ : α => c) = - Real.log c := by
  classical
  have hN : ((Fintype.card α : ℝ)) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [shannonEntropy, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hlog : (Fintype.card α : ℝ) * (c * Real.log c) =
      ((Fintype.card α : ℝ) * c) * Real.log c := by ring
  rw [hlog, h, one_mul]

end QuantumComplexityTheory.Shallow2DBoundary
