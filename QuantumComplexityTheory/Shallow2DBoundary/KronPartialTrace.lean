import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.StripRank

set_option autoImplicit false

/-!

# shallow-2d formalization: partial trace and trace of a Kronecker product

This file collects the matrix-level identities used when a two-factor density matrix
is written as a Kronecker product. It is deliberately confined to finite matrices:
there is no `ρ`, no bond cut `t_×`, and no claim about graph states here.

* `partialTraceRight`: the partial trace over the second factor, `M ↦ fun i j => ∑ k, M (i,k) (j,k)`.
* `partialTraceRight_kron`: `partialTraceRight (kron X Y) = trace Y • X`.
* `trace_kron`: `trace (kron X Y) = trace X * trace Y`
  (Mathlib's `Matrix.trace_kronecker`, whose `⊗ₖ` is definitionally our `kron`).
* `partialTraceRight_kron_ne_zero`: a nonvanishing product with `trace Y ≠ 0` has
  nonvanishing partial trace.
* `partialTraceRight_kron_eq_zero_iff`: over `ℂ`, the partial trace vanishes iff
  `trace Y = 0` or `X = 0`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators Matrix

/-- **Partial trace over the second factor** of a matrix indexed by `m × n`: keep the
row index over `m` and sum the diagonal over `n`. -/
def partialTraceRight {m n : Type*} [Fintype n]
    (M : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  fun i j => ∑ k, M (i, k) (j, k)

@[simp]
lemma partialTraceRight_apply {m n : Type*} [Fintype n]
    (M : Matrix (m × n) (m × n) ℂ) (i j : m) :
    partialTraceRight M i j = ∑ k, M (i, k) (j, k) :=
  rfl

/-- **Partial trace of a Kronecker product**: tracing out the second factor leaves
the first factor scaled by the trace of the second. -/
theorem partialTraceRight_kron {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    partialTraceRight (kron X Y) = (Matrix.trace Y) • X := by
  ext i j
  simp only [partialTraceRight, kron_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

/-- **Trace of a Kronecker product** is the product of the traces. -/
theorem trace_kron {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    Matrix.trace (kron X Y) = Matrix.trace X * Matrix.trace Y :=
  Matrix.trace_kronecker X Y

/-- If the second factor has nonzero trace and the first factor is nonzero, then the
Kronecker product has nonzero partial trace (over the second factor). -/
theorem partialTraceRight_kron_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m m ℂ) (Y : Matrix n n ℂ) (hY : Matrix.trace Y ≠ 0) (hX : X ≠ 0) :
    partialTraceRight (kron X Y) ≠ 0 := by
  rw [partialTraceRight_kron]
  intro h
  rcases smul_eq_zero.mp h with h' | h'
  · exact hY h'
  · exact hX h'

/-- Over `ℂ`, the partial trace of a Kronecker product vanishes exactly when the
second factor is traceless or the first factor vanishes. -/
theorem partialTraceRight_kron_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    partialTraceRight (kron X Y) = 0 ↔ Matrix.trace Y = 0 ∨ X = 0 := by
  rw [partialTraceRight_kron, smul_eq_zero]

end QuantumComplexityTheory.Shallow2DBoundary
