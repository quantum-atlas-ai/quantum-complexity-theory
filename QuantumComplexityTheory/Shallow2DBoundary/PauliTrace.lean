import QuantumComplexityTheory.Shallow2DBoundary.PauliExpectationLocal
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace

/-!

# shallow-2d formalization: the Pauli expectation as a matrix trace

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It reads the reduced-density-matrix formula of
`PauliExpectationLocal.lean` as a matrix trace, which is the form a later
comparison with `tr (ρ P)` needs.

* §1 the **Pauli submatrix** `pauliSubmatrix P`: on the support of `P`
  (`pauliSupport P`) it is the permutation-with-signs matrix whose single nonzero
  entry in row `a` is `signLeft (pauliSupport P) P a` in column
  `flipLeft (pauliSupport P) P a`.  Its entries are exactly the sign and flip
  used in `pauliExpectation_eq_sum_rho`, so the two descriptions agree termwise;
* §2 the **row computation** `pauliSubmatrix_mul_rho_apply`: the `(a,a)` entry of
  `pauliSubmatrix P * rho ψ (pauliSupport P)` is
  `signLeft (pauliSupport P) P a * rho ψ (pauliSupport P) (flipLeft … a) a`,
  because every other entry of row `a` of `pauliSubmatrix P` is zero;
* §3 the **trace formula** `pauliExpectation_eq_matrix_trace`:
  `pauliExpectation ψ P = Matrix.trace (pauliSubmatrix P * rho ψ (pauliSupport P))`,
  obtained from `pauliExpectation_eq_sum_rho` by writing the trace as the diagonal
  sum and applying §2;
* §4 the **reversed order** `pauliExpectation_eq_matrix_trace_mul_comm`:
  `pauliExpectation ψ P = Matrix.trace (rho ψ (pauliSupport P) * pauliSubmatrix P)`,
  by cyclicity of the trace (`Matrix.trace_mul_comm`).

**Boundary.**  This file stops at the trace formula.  It does **not** turn
`pauliSubmatrix` into a Kronecker product of single-qubit matrices, does **not**
relate the trace formula to `pauliApply` on the full `n`-qubit space, does
**not** define or estimate `t_×`, the minimum weight of a stabilizer element, the
subgroups `𝔄` / `𝔅`, or any threshold equality, and does **not** claim any of
`P9.116`, `P9.117`, `P9.118`, `P9.141`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped BigOperators

variable {n : ℕ}

/-! ## 1. The Pauli submatrix on the support -/

/-- **The Pauli submatrix on the support of `P`.**  Row `a` has a single nonzero
entry, in the column `flipLeft (pauliSupport P) P a` produced by the `X` part of
`P`, and that entry is the `Z` sign `signLeft (pauliSupport P) P a`.  These are the
same sign and flip that appear in `pauliExpectation_eq_sum_rho`, so the matrix is
the support-restricted matrix of the Pauli string in the sense of that formula. -/
def pauliSubmatrix {n : ℕ} (P : PauliString n) :
    Matrix (↥(pauliSupport P) → Bool) (↥(pauliSupport P) → Bool) ℂ :=
  fun a b => if b = flipLeft (pauliSupport P) P a then signLeft (pauliSupport P) P a else 0

/-- The defining equation of `pauliSubmatrix`, as a rewrite rule. -/
@[simp] lemma pauliSubmatrix_apply {n : ℕ} (P : PauliString n)
    (a b : ↥(pauliSupport P) → Bool) :
    pauliSubmatrix P a b =
      if b = flipLeft (pauliSupport P) P a then signLeft (pauliSupport P) P a else 0 :=
  rfl

/-- **Row `a` of the Pauli submatrix is supported on the flipped assignment.**  Any
column different from `flipLeft (pauliSupport P) P a` has entry `0`; this is the
only fact needed to collapse the matrix product in §2. -/
lemma pauliSubmatrix_apply_of_ne {n : ℕ} (P : PauliString n)
    {a b : ↥(pauliSupport P) → Bool} (h : b ≠ flipLeft (pauliSupport P) P a) :
    pauliSubmatrix P a b = 0 := by
  simp [pauliSubmatrix_apply, h]

/-- **Row sums of the Pauli submatrix.**  Each row has a single nonzero entry, so the
row sum is the `Z` sign at `a`.  This is a sanity check that the matrix really is a
permutation-with-signs matrix; it is not used in the trace formula. -/
lemma pauliSubmatrix_row_sum {n : ℕ} (P : PauliString n)
    (a : ↥(pauliSupport P) → Bool) :
    ∑ b : ↥(pauliSupport P) → Bool, pauliSubmatrix P a b =
      signLeft (pauliSupport P) P a := by
  rw [Finset.sum_eq_single (flipLeft (pauliSupport P) P a)]
  · simp [pauliSubmatrix_apply]
  · intro b _ hb
    exact pauliSubmatrix_apply_of_ne P hb
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## 2. The diagonal entries of `pauliSubmatrix * rho` -/

/-- **The matrix product collapses to the single nonzero entry of the row.**  The
`(a,a)` entry of `pauliSubmatrix P * rho ψ (pauliSupport P)` is the sum over `b` of
`pauliSubmatrix P a b * rho ψ (pauliSupport P) b a`; all terms with
`b ≠ flipLeft (pauliSupport P) P a` vanish, leaving exactly the summand appearing in
`pauliExpectation_eq_sum_rho`. -/
theorem pauliSubmatrix_mul_rho_apply {n : ℕ} (ψ : State n) (P : PauliString n)
    (a : ↥(pauliSupport P) → Bool) :
    (pauliSubmatrix P * rho ψ (pauliSupport P)) a a =
      signLeft (pauliSupport P) P a *
        rho ψ (pauliSupport P) (flipLeft (pauliSupport P) P a) a := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (flipLeft (pauliSupport P) P a)]
  · simp [pauliSubmatrix_apply]
  · intro b _ hb
    rw [pauliSubmatrix_apply_of_ne P hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## 3. The expectation is the trace -/

/-- **The Pauli expectation is the trace of the Pauli submatrix times `rho` on the
support.**  Writing `Matrix.trace` as the diagonal sum and applying
`pauliSubmatrix_mul_rho_apply` to each diagonal entry turns the right-hand side into
the right-hand side of `pauliExpectation_eq_sum_rho`. -/
theorem pauliExpectation_eq_matrix_trace {n : ℕ} (ψ : State n) (P : PauliString n) :
    pauliExpectation ψ P =
      Matrix.trace (pauliSubmatrix P * rho ψ (pauliSupport P)) := by
  rw [pauliExpectation_eq_sum_rho]
  rw [Matrix.trace]
  exact Finset.sum_congr rfl (fun a _ => (pauliSubmatrix_mul_rho_apply ψ P a).symm)

/-! ## 4. The reversed order -/

/-- **The trace formula with the factors in the other order.**  The trace is
invariant under cyclic permutation of a product (`Matrix.trace_mul_comm`), so the
Pauli submatrix may sit on the right of `rho` as well.  The two forms are therefore
interchangeable as descriptions of the expectation. -/
theorem pauliExpectation_eq_matrix_trace_mul_comm {n : ℕ} (ψ : State n)
    (P : PauliString n) :
    pauliExpectation ψ P =
      Matrix.trace (rho ψ (pauliSupport P) * pauliSubmatrix P) := by
  rw [pauliExpectation_eq_matrix_trace ψ P]
  exact Matrix.trace_mul_comm _ _

end

end QuantumComplexityTheory.Shallow2DBoundary
