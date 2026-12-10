import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

/-!

# Side-local invariance of the cut rank (source P9.66, inventory row `P9.66`)

Source: the research draft
§9.29.8, proposition P9.66 (originally P23-7). The proposition states that for
a state `|ψ⟩` and invertible matrices `A` on the `S` side and `B` on the `Sᶜ`
side, the cut matrix of `(A ⊗ B)|ψ⟩` has the same rank as that of `|ψ⟩`,
because the cut matrix of the transformed state is `A * B_S(ψ) * Bᵀ` and
left/right multiplication by invertible matrices does not change the rank.

This module proves the **matrix core** of that statement: multiplying a
complex matrix on either side by a square matrix with a unit determinant, or
on both sides at once, preserves the rank; consequently rank one is preserved
under a single-side insertion. The connection to the unitary group is also
recorded: a unitary matrix has unit determinant, so the unitary case is a
special case of the `IsUnit det` statements.

Not claimed here (see the README's unproven list): the passage from the
abstract cut matrix `B_S(ψ)` to the state-level statement
`rank(B_S((A ⊗ B)|ψ⟩)) = rank(B_S(ψ))` (which needs the concrete tensor-product
action of gates on `State n`), the converse direction, any statement about the
entanglement spectrum beyond equality of ranks, and anything about `P9.67`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open Matrix

noncomputable section

/-! ## Rank invariance under multiplication by matrices with unit determinant -/

/-- **Left side.** Multiplying on the left by a square matrix with a unit
determinant preserves the rank.

Mathlib names this direction `rank_mul_eq_right_of_isUnit_det` (the `left` /
`right` in the Mathlib names refer to the position of the variable in the
lemma's own binder order, not to the side of the product), so that is the
lemma used below. -/
theorem rank_mul_eq_of_isUnit_det_left {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m m ℂ) (M : Matrix m n ℂ)
    (hA : IsUnit A.det) : (A * M).rank = M.rank :=
  Matrix.rank_mul_eq_right_of_isUnit_det A M hA

/-- **Right side.** Multiplying on the right by a square matrix with a unit
determinant preserves the rank. -/
theorem rank_mul_eq_of_isUnit_det_right {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℂ) (B : Matrix n n ℂ)
    (hB : IsUnit B.det) : (M * B).rank = M.rank :=
  Matrix.rank_mul_eq_left_of_isUnit_det B M hB

/-- **Both sides at once.** Sandwiching a matrix between two square matrices
with unit determinants preserves the rank. -/
theorem rank_mul_mul_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m ℂ) (M : Matrix m n ℂ)
    (B : Matrix n n ℂ) (hA : IsUnit A.det) (hB : IsUnit B.det) :
    (A * M * B).rank = M.rank := by
  rw [rank_mul_eq_of_isUnit_det_right (A * M) B hB,
    rank_mul_eq_of_isUnit_det_left A M hA]

/-- Rank-one is preserved by left multiplication with a unit determinant. -/
theorem rank_one_mul_left {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m m ℂ) (M : Matrix m n ℂ)
    (hA : IsUnit A.det) (hM : M.rank = 1) : (A * M).rank = 1 := by
  rw [rank_mul_eq_of_isUnit_det_left A M hA, hM]

/-- Rank-one is preserved by right multiplication with a unit determinant. -/
theorem rank_one_mul_right {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℂ) (B : Matrix n n ℂ)
    (hB : IsUnit B.det) (hM : M.rank = 1) : (M * B).rank = 1 := by
  rw [rank_mul_eq_of_isUnit_det_right M B hB, hM]

/-- Rank-one is preserved by sandwiching between two unit-determinant
matrices. -/
theorem rank_one_mul_mul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m ℂ) (M : Matrix m n ℂ)
    (B : Matrix n n ℂ) (hA : IsUnit A.det) (hB : IsUnit B.det)
    (hM : M.rank = 1) : (A * M * B).rank = 1 := by
  rw [rank_mul_mul_eq A M B hA hB, hM]

/-! ## From unitarity to a unit determinant

A unitary matrix `U` satisfies `U * Uᴴ = 1`, hence `det U * conj (det U) = 1`
and `det U ≠ 0`, i.e. `IsUnit U.det` over the field `ℂ`. This is precisely the
Mathlib lemma `Matrix.UnitaryGroup.det_isUnit`; the statement below restates it
in the elementwise-membership form used by the invariance lemmas above. -/

/-- Membership in the unitary group gives a unit determinant. -/
theorem isUnit_det_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    IsUnit U.det :=
  Matrix.UnitaryGroup.det_isUnit ⟨U, hU⟩

/-- Unitary left multiplication preserves the rank. -/
theorem rank_mul_eq_of_mem_unitaryGroup_left {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] (U : Matrix m m ℂ) (M : Matrix m n ℂ)
    (hU : U ∈ Matrix.unitaryGroup m ℂ) : (U * M).rank = M.rank :=
  rank_mul_eq_of_isUnit_det_left U M (isUnit_det_of_mem_unitaryGroup hU)

/-- Unitary right multiplication preserves the rank. -/
theorem rank_mul_eq_of_mem_unitaryGroup_right {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℂ) (V : Matrix n n ℂ)
    (hV : V ∈ Matrix.unitaryGroup n ℂ) : (M * V).rank = M.rank :=
  rank_mul_eq_of_isUnit_det_right M V (isUnit_det_of_mem_unitaryGroup hV)

/-- Rank-one is preserved by unitary left multiplication. -/
theorem rank_one_mul_left_of_mem_unitaryGroup {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] (U : Matrix m m ℂ) (M : Matrix m n ℂ)
    (hU : U ∈ Matrix.unitaryGroup m ℂ) (hM : M.rank = 1) :
    (U * M).rank = 1 :=
  rank_one_mul_left U M (isUnit_det_of_mem_unitaryGroup hU) hM

/-- Rank-one is preserved by unitary right multiplication. -/
theorem rank_one_mul_right_of_mem_unitaryGroup {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℂ) (V : Matrix n n ℂ)
    (hV : V ∈ Matrix.unitaryGroup n ℂ) (hM : M.rank = 1) :
    (M * V).rank = 1 :=
  rank_one_mul_right M V (isUnit_det_of_mem_unitaryGroup hV) hM

end

end QuantumComplexityTheory.Shallow2DBoundary
