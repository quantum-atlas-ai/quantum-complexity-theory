import QuantumComplexityTheory.Shallow2DBoundary.PauliBasis
import Mathlib.Algebra.Module.Basic
import Mathlib.LinearAlgebra.Basis.Defs

/-!

# shallow-2d formalization: the Pauli expansion of a matrix

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It continues `PauliBasis.lean`, which proves that the
Pauli matrices `P ↦ pauliMatrix P` form a `ℂ`-basis `pauliBasis n` of the matrix space
`Matrix (BitString n) (BitString n) ℂ`.

From the basis we extract the **expansion theorem**:

* §1 the coefficient formula: the `Q`-th coefficient of a matrix `M` in the Pauli basis
  is `2^{-n} tr((pauliMatrix Q)ᴴ * M)`, i.e. the trace pairing reproduces the basis
  coefficient up to the factor `Fintype.card (BitString n) = 2^n`
  (`trace_conjTranspose_eq_sum_repr`);
* §2 the expansion theorem itself:
  `M = 2^{-n} ∑ P, tr((pauliMatrix P)ᴴ * M) • pauliMatrix P`
  (`pauli_expansion`), together with the unnormalised sum form
  `∑ P, tr((pauliMatrix P)ᴴ * M) • pauliMatrix P = 2^n • M` (`pauli_sum_eq_card_smul`);
* §3 the coefficient as a basis coefficient (`pauliBasis_repr_eq_inv_trace`).

The sum `∑ P : PauliString n, f P` is `Finset.univ.sum f` by definition, so the
expansion is already a finite sum over the indexing `Fintype`.

**Boundary.**  This file stops at the expansion theorem.  It does **not** prove the
factorisation of Pauli expectations on product states, does **not** define or estimate
`t_×`, the minimum weight of a stabilizer element, the subgroups `𝔄` / `𝔅`, or any
threshold equality, and does **not** claim any of `P9.116`, `P9.117`, `P9.118`,
`P9.141`.
-/

open scoped Matrix
open Classical

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

variable {n : ℕ}

/-! ## 0. The cardinality of the basis, as a nonzero complex number -/

/-- **There are `2^n` basis strings**, in the complex form used to invert the factor of
the trace pairing.  This is `card_bitString_cast` from `PauliMatrix.lean` together with
`2^n ≠ 0`. -/
lemma card_bitString_cast_ne_zero (n : ℕ) : (Fintype.card (BitString n) : ℂ) ≠ 0 := by
  rw [card_bitString_cast]
  exact pow_ne_zero _ (by norm_num)

/-- **The Pauli expansion a priori**, read off from `Basis.sum_repr` for `pauliBasis n`:
`M` is the sum of its basis coefficients times the Pauli matrices.  This is the form
of the expansion whose coefficients the trace pairing computes. -/
lemma sum_repr_pauliBasis {n : ℕ} (M : Matrix (BitString n) (BitString n) ℂ) :
    M = ∑ P : PauliString n, (pauliBasis n).repr M P • pauliMatrix P := by
  simpa only [coe_pauliBasis] using ((pauliBasis n).sum_repr M).symm

/-! ## 1. The coefficient formula -/

/-- **The trace pairing against `pauliMatrix Q` is `2^n` times the `Q`-th basis
coefficient.**  Expanding `M` in the Pauli basis and applying the trace pairing term by
term, the orthogonality relation `trace_conjTranspose_mul_pauliMatrix` collapses the sum
to the single term `Q`. -/
theorem trace_conjTranspose_eq_sum_repr {n : ℕ}
    (M : Matrix (BitString n) (BitString n) ℂ) (Q : PauliString n) :
    Matrix.trace ((pauliMatrix Q)ᴴ * M) =
      (Fintype.card (BitString n) : ℂ) * (pauliBasis n).repr M Q := by
  have hM := sum_repr_pauliBasis M
  have hterm : ∀ P : PauliString n,
      pauliTracePairing Q ((pauliBasis n).repr M P • pauliMatrix P)
        = (pauliBasis n).repr M P
            * Matrix.trace ((pauliMatrix Q)ᴴ * pauliMatrix P) := by
    intro P
    rw [map_smul, smul_eq_mul]
    rfl
  have hsum : pauliTracePairing Q M
      = (pauliBasis n).repr M Q * (Fintype.card (BitString n) : ℂ) := by
    conv_lhs => rw [hM]
    rw [map_sum, Finset.sum_congr rfl (fun P _ => hterm P)]
    rw [Finset.sum_eq_single Q]
    · rw [trace_conjTranspose_mul_pauliMatrix, ite_eq_left rfl]
    · intro P _ hPQ
      rw [trace_conjTranspose_mul_pauliMatrix, ite_eq_right (Ne.symm hPQ), mul_zero]
    · intro hQ
      exact absurd (Finset.mem_univ Q) hQ
  show Matrix.trace ((pauliMatrix Q)ᴴ * M) = (Fintype.card (BitString n) : ℂ)
    * (pauliBasis n).repr M Q
  rw [show Matrix.trace ((pauliMatrix Q)ᴴ * M) = pauliTracePairing Q M from rfl, hsum,
    mul_comm]

/-- **The `Q`-th Pauli coefficient is `2^{-n} tr((pauliMatrix Q)ᴴ * M)`.**  Dividing the
coefficient formula `trace_conjTranspose_eq_sum_repr` by the nonzero factor `2^n`. -/
theorem pauliBasis_repr_eq_inv_trace {n : ℕ}
    (M : Matrix (BitString n) (BitString n) ℂ) (Q : PauliString n) :
    (pauliBasis n).repr M Q
      = ((Fintype.card (BitString n) : ℂ))⁻¹
          * Matrix.trace ((pauliMatrix Q)ᴴ * M) := by
  rw [trace_conjTranspose_eq_sum_repr, ← mul_assoc, inv_mul_cancel₀
    (card_bitString_cast_ne_zero n), one_mul]

/-! ## 2. The expansion theorem -/

/-- **The Pauli expansion of a matrix.**
Any `M : Matrix (BitString n) (BitString n) ℂ` is the normalised sum of its trace
pairings with the Pauli matrices.  This is `sum_repr` together with the coefficient
formula `trace_conjTranspose_eq_sum_repr`. -/
theorem pauli_expansion {n : ℕ} (M : Matrix (BitString n) (BitString n) ℂ) :
    M = ((Fintype.card (BitString n) : ℂ)⁻¹) •
      ∑ P : PauliString n,
        (Matrix.trace ((pauliMatrix P)ᴴ * M)) • pauliMatrix P := by
  have hM := sum_repr_pauliBasis M
  have hsum : (∑ P : PauliString n,
        (Matrix.trace ((pauliMatrix P)ᴴ * M)) • pauliMatrix P)
      = (Fintype.card (BitString n) : ℂ) •
          ∑ P : PauliString n, (pauliBasis n).repr M P • pauliMatrix P := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [trace_conjTranspose_eq_sum_repr, smul_smul]
  rw [hsum, ← hM, smul_smul, inv_mul_cancel₀ (card_bitString_cast_ne_zero n), one_smul]

/-- **The unnormalised Pauli sum is `2^n • M`.**  Multiplying the expansion theorem by
the nonzero factor `2^n`. -/
theorem pauli_sum_eq_card_smul {n : ℕ} (M : Matrix (BitString n) (BitString n) ℂ) :
    (∑ P : PauliString n,
        (Matrix.trace ((pauliMatrix P)ᴴ * M)) • pauliMatrix P)
      = (Fintype.card (BitString n) : ℂ) • M := by
  have h := pauli_expansion M
  calc (∑ P : PauliString n,
        (Matrix.trace ((pauliMatrix P)ᴴ * M)) • pauliMatrix P)
      = (Fintype.card (BitString n) : ℂ) •
          ((Fintype.card (BitString n) : ℂ)⁻¹ •
            ∑ P : PauliString n,
              (Matrix.trace ((pauliMatrix P)ᴴ * M)) • pauliMatrix P) := by
        rw [smul_smul, mul_inv_cancel₀ (card_bitString_cast_ne_zero n), one_smul]
    _ = (Fintype.card (BitString n) : ℂ) • M := by rw [← h]

end

end QuantumComplexityTheory.Shallow2DBoundary
