/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import QuantumComplexityTheory.Shallow2DBoundary.P11Counterexample

set_option autoImplicit false

/-!

# A finite-range generator matrix for the even-parity code

The `4 × 5` matrix over `ZMod 2` whose row `i` is `e_i + e_{i+1}`. Its rows are
even-weight, each row has support of diameter one, and the code contains the
sites `0` and `4` at distance four. Since the rows are linearly independent and
the even-weight vectors of length five form a space of the same dimension, the
row space is exactly the 5-bit even-parity code `evenParityCode`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

/-- The generator matrix of the 5-bit even-parity code. -/
def evenGen : Matrix (Fin 4) (Fin 5) (ZMod 2) :=
  fun i j => if j.val = i.val then 1 else if j.val = i.val + 1 then 1 else 0

/-- **Each row has support of diameter one.** -/
lemma evenGen_row_support {i : Fin 4} {j : Fin 5} (h : evenGen i j ≠ 0) :
    j.val = i.val ∨ j.val = i.val + 1 := by
  unfold evenGen at h
  by_cases h1 : j.val = i.val
  · exact Or.inl h1
  · by_cases h2 : j.val = i.val + 1
    · exact Or.inr h2
    · simp [h1, h2] at h

/-- **Each row is even-weight.** -/
lemma evenGen_row_even (i : Fin 4) : (∑ j : Fin 5, evenGen i j) = 0 := by
  fin_cases i <;> decide

/-- Distance on the line of `n` sites. -/
def lineDist {n : ℕ} (a b : Fin n) : ℕ :=
  if a.val ≤ b.val then b.val - a.val else a.val - b.val

/-- The two sites `0` and `4` are at distance four. -/
lemma lineDist_zero_four : lineDist (0 : Fin 5) (4 : Fin 5) = 4 := by
  decide

/-- The parity functional: the sum of the five coordinates. -/
def parityLM : (Fin 5 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  ∑ j : Fin 5, (LinearMap.proj j : (Fin 5 → ZMod 2) →ₗ[ZMod 2] ZMod 2)

@[simp] lemma parityLM_apply (x : Fin 5 → ZMod 2) : parityLM x = ∑ j, x j := by
  simp [parityLM]

/-- The 5-bit even-parity code: the kernel of the parity functional. -/
def evenParityCode : Submodule (ZMod 2) (Fin 5 → ZMod 2) := LinearMap.ker parityLM

/-- **Every row of `evenGen` is a codeword.** -/
lemma evenGen_mem_evenCode (i : Fin 4) : evenGen i ∈ evenParityCode := by
  rw [evenParityCode, LinearMap.mem_ker, parityLM_apply]
  exact evenGen_row_even i

/-- The first four columns of `evenGen`, a square `4 × 4` minor. -/
def evenGenMinor : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  fun i j => evenGen i (Fin.castSucc j)

/-- The minor is upper triangular with unit diagonal. -/
lemma evenGenMinor_eq :
    evenGenMinor = !![1, 1, 0, 0; 0, 1, 1, 0; 0, 0, 1, 1; 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- **The minor is invertible**, so its rows are linearly independent. -/
lemma evenGenMinor_det_ne_zero : evenGenMinor.det ≠ 0 := by
  rw [evenGenMinor_eq]
  decide

/-- **The rows of `evenGen` are linearly independent.** -/
lemma evenGen_linearIndependent : LinearIndependent (ZMod 2) (fun i : Fin 4 => evenGen i) := by
  have hN : LinearIndependent (ZMod 2) evenGenMinor.row :=
    Matrix.linearIndependent_rows_of_det_ne_zero evenGenMinor_det_ne_zero
  rw [Fintype.linearIndependent_iff] at hN ⊢
  intro g hg i
  refine hN g ?_ i
  ext j
  have := congrFun hg (Fin.castSucc j)
  simpa [evenGenMinor, Matrix.row] using this

/-- **The row space of `evenGen` has dimension four.** -/
lemma evenGen_span_finrank :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (fun i : Fin 4 => evenGen i)))
      = 4 := by
  rw [finrank_span_eq_card evenGen_linearIndependent]
  simp

/-- **The parity functional is onto**: a constant vector has sum equal to that constant. -/
lemma parityLM_surjective : Function.Surjective parityLM := by
  intro y
  refine ⟨fun _ => y, ?_⟩
  have h5 : (5 : ZMod 2) = 1 := by decide
  simp [parityLM_apply, h5]

/-- **The even-parity code has dimension four.** -/
lemma finrank_evenCode : Module.finrank (ZMod 2) evenParityCode = 4 := by
  have h := LinearMap.finrank_range_add_finrank_ker parityLM
  rw [LinearMap.range_eq_top.2 parityLM_surjective, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  show Module.finrank (ZMod 2) (LinearMap.ker parityLM) = 4
  omega

/-- **The rows of `evenGen` span the 5-bit even-parity code.** -/
theorem evenGen_span_eq_evenCode :
    Submodule.span (ZMod 2) (Set.range (fun i : Fin 4 => evenGen i)) = evenParityCode := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact evenGen_mem_evenCode i
  · rw [evenGen_span_finrank, finrank_evenCode]

end QuantumComplexityTheory.Shallow2DBoundary
