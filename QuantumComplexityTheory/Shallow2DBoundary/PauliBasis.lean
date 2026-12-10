import QuantumComplexityTheory.Shallow2DBoundary.PauliMatrix
import QuantumComplexityTheory.Shallow2DBoundary.MinABWeight
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false

/-!

# shallow-2d formalization: the Pauli matrices are linearly independent and form a basis

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It continues `PauliMatrix.lean`, which defines the Pauli
matrix `pauliMatrix P` of a Pauli string and proves the trace orthogonality

`tr ((pauliMatrix P)ᴴ * pauliMatrix Q) = if P = Q then 2^n else 0`.

From that orthogonality we extract the **linear independence** and the **basis**
statement for the family `P ↦ pauliMatrix P`:

* §1 the finite type of Pauli strings: `PauliString n` is a pair of finsets, so
  `Fintype.card (PauliString n) = 2 ^ (2 * n)`;
* §2 the trace pairing `M ↦ tr((pauliMatrix P)ᴴ * M)` as a linear functional, and the
  **linear independence** `LinearIndependent ℂ (fun P => pauliMatrix P)`.  Applying the
  functional to a vanishing linear combination collapses the sum to the single term
  `c Q * 2^n`, so `c Q = 0`;
* §3 the **dimension** of the ambient matrix space,
  `finrank ℂ (Matrix (BitString n) (BitString n) ℂ) = 2 ^ (2 * n)`;
* §4 **spanning**: since the family is linearly independent and its index type has
  exactly the dimension of the ambient space, the Pauli matrices span the whole matrix
  space, `span ℂ (range pauliMatrix) = ⊤`, and therefore form a basis `pauliBasis n`.

**Boundary.**  This file stops at linear independence, the cardinality of `PauliString n`,
the dimension count, the spanning statement and the resulting basis.  It does **not**
prove an expansion theorem (no "every matrix is a linear combination of Pauli matrices"
in coefficient form, no Pauli coefficients `2^{-n} tr(Pᴴ M)`, no Pauli transfer matrix),
does **not** define or estimate `t_×`, the minimum weight of a stabilizer element, the
subgroups `𝔄` / `𝔅`, or any threshold equality, and does **not** claim any of `P9.116`,
`P9.117`, `P9.118`, `P9.141`.
-/

open scoped Matrix
open Classical

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

variable {n : ℕ}

/-! ## 1. The cardinality of the Pauli strings -/

/-- **There are `2^(2n)` Pauli strings on `n` qubits.**  A Pauli string is a pair
`(xset, zset)` of subfinsets of `Fin n` (`pauliStringEquivProd`), and there are `2^n`
subfinsets of an `n`-element type. -/
theorem card_pauliString (n : ℕ) :
    Fintype.card (PauliString n) = 2 ^ (2 * n) := by
  calc Fintype.card (PauliString n)
      = Fintype.card (Finset (Fin n) × Finset (Fin n)) :=
        Fintype.card_congr pauliStringEquivProd
    _ = Fintype.card (Finset (Fin n)) * Fintype.card (Finset (Fin n)) :=
        Fintype.card_prod _ _
    _ = 2 ^ n * 2 ^ n := by rw [Fintype.card_finset, Fintype.card_fin]
    _ = 2 ^ (2 * n) := by
        rw [← pow_add]
        congr 1
        omega

/-- The number of Pauli strings is nonzero, in the form used to cancel the `2^n` factor
of the trace pairing. -/
lemma card_pauliString_ne_zero (n : ℕ) : Fintype.card (PauliString n) ≠ 0 := by
  rw [card_pauliString]
  exact pow_ne_zero _ (by norm_num)

/-! ## 2. Linear independence of the Pauli matrices -/

/-- **The trace pairing against a fixed Pauli matrix**,
`M ↦ tr((pauliMatrix P)ᴴ * M)`, as a `ℂ`-linear functional on matrices.  Its linearity
is exactly additivity and homogeneity of the trace together with distributivity of the
matrix product. -/
def pauliTracePairing (P : PauliString n) :
    Matrix (BitString n) (BitString n) ℂ →ₗ[ℂ] ℂ where
  toFun M := Matrix.trace ((pauliMatrix P)ᴴ * M)
  map_add' A B := by rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c A := by
    rw [Matrix.mul_smul, Matrix.trace_smul]
    rfl

/-- **The trace pairing is `2^n` on the Pauli matrix itself.**  This is the orthogonality
relation of `PauliMatrix.lean` read through `pauliTracePairing`. -/
@[simp] lemma pauliTracePairing_pauliMatrix (P : PauliString n) :
    pauliTracePairing P (pauliMatrix P) = (Fintype.card (BitString n) : ℂ) :=
  trace_conjTranspose_mul_pauliMatrix_self P

/-- **The trace pairing vanishes on a different Pauli matrix.** -/
lemma pauliTracePairing_pauliMatrix_of_ne {P Q : PauliString n} (h : P ≠ Q) :
    pauliTracePairing P (pauliMatrix Q) = 0 :=
  trace_conjTranspose_mul_pauliMatrix_of_ne h

/-- **Every Pauli matrix is nonzero.**  Its trace pairing with itself is `2^n ≠ 0`, while
the zero matrix pairs to `0`. -/
theorem pauliMatrix_ne_zero (P : PauliString n) : pauliMatrix P ≠ 0 := by
  intro h
  have hself := trace_conjTranspose_mul_pauliMatrix_self P
  rw [h] at hself
  simp only [Matrix.mul_zero, Matrix.trace_zero] at hself
  have hcard : (Fintype.card (BitString n) : ℂ) ≠ 0 := by
    rw [card_bitString_cast]
    exact pow_ne_zero _ (by norm_num)
  exact hcard hself.symm

/-- **The Pauli matrices are linearly independent over `ℂ`.**  Given a vanishing linear
combination `∑ P, c P • pauliMatrix P = 0`, apply the functional
`M ↦ tr((pauliMatrix Q)ᴴ * M)`: linearity turns the image of the combination into
`∑ P, c P * tr((pauliMatrix Q)ᴴ * pauliMatrix P)`, orthogonality collapses it to the
single term `c Q * 2^n`, and `2^n ≠ 0` forces `c Q = 0`. -/
theorem linearIndependent_pauliMatrix {n : ℕ} :
    LinearIndependent ℂ (fun P : PauliString n => pauliMatrix P) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc Q
  have h := congrArg (pauliTracePairing Q) hc
  rw [map_zero, map_sum] at h
  have hterm : ∀ P : PauliString n,
      pauliTracePairing Q (c P • pauliMatrix P)
        = c P * Matrix.trace ((pauliMatrix Q)ᴴ * pauliMatrix P) := by
    intro P
    rw [map_smul, smul_eq_mul]
    rfl
  rw [Finset.sum_congr rfl (fun P _ => hterm P)] at h
  have hsingle : (∑ P : PauliString n,
        c P * Matrix.trace ((pauliMatrix Q)ᴴ * pauliMatrix P))
      = c Q * (Fintype.card (BitString n) : ℂ) := by
    rw [Finset.sum_eq_single Q]
    · rw [trace_conjTranspose_mul_pauliMatrix, ite_eq_left rfl]
    · intro P _ hPQ
      rw [trace_conjTranspose_mul_pauliMatrix, ite_eq_right (Ne.symm hPQ), mul_zero]
    · intro hQ
      exact absurd (Finset.mem_univ Q) hQ
  rw [hsingle] at h
  have hcard : (Fintype.card (BitString n) : ℂ) ≠ 0 := by
    rw [card_bitString_cast]
    exact pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp h).resolve_right hcard

/-! ## 3. The dimension of the ambient matrix space -/

/-- **The complex matrices on `n` qubits form a space of dimension `2^(2n)`.**  This is
`Module.finrank_matrix` together with `Fintype.card (BitString n) = 2^n`. -/
theorem finrank_matrix_bitString (n : ℕ) :
    Module.finrank ℂ (Matrix (BitString n) (BitString n) ℂ) = 2 ^ (2 * n) := by
  simp only [Module.finrank_matrix, card_bitString, Module.finrank_self, mul_one]
  rw [← pow_add]
  congr 1
  omega

/-! ## 4. The Pauli matrices span the matrix space -/

/-- **The Pauli matrices span the whole matrix space.**  The family
`P ↦ pauliMatrix P` has `2^(2n)` members by `card_pauliString`, the ambient space has
dimension `2^(2n)` by `finrank_matrix_bitString`, and a linearly independent family whose
index type has cardinality equal to the dimension spans the space
(`LinearIndependent.span_eq_top_of_card_eq_finrank'`). -/
theorem pauliMatrix_span_eq_top {n : ℕ} :
    Submodule.span ℂ (Set.range (fun P : PauliString n => pauliMatrix P)) = ⊤ := by
  refine LinearIndependent.span_eq_top_of_card_eq_finrank' linearIndependent_pauliMatrix ?_
  rw [card_pauliString, finrank_matrix_bitString]

/-- **The Pauli matrices form a `ℂ`-basis of the matrix space.**  The basis is exactly
the family `P ↦ pauliMatrix P` (`coe_pauliBasis`).  This packages
`linearIndependent_pauliMatrix`, `card_pauliString` and `finrank_matrix_bitString`; it is
**not** an expansion theorem and gives no coefficient formula. -/
def pauliBasis (n : ℕ) :
    Module.Basis (PauliString n) ℂ (Matrix (BitString n) (BitString n) ℂ) :=
  haveI : Nonempty (PauliString n) := ⟨⟨∅, ∅⟩⟩
  basisOfLinearIndependentOfCardEqFinrank (b := fun P : PauliString n => pauliMatrix P)
    linearIndependent_pauliMatrix
    (by rw [card_pauliString, finrank_matrix_bitString])

/-- The basis vectors of `pauliBasis` are the Pauli matrices. -/
@[simp] theorem coe_pauliBasis (n : ℕ) :
    ⇑(pauliBasis n) = fun P : PauliString n => pauliMatrix P := by
  simp only [pauliBasis]
  exact coe_basisOfLinearIndependentOfCardEqFinrank _ _

end

end QuantumComplexityTheory.Shallow2DBoundary
