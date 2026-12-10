import QuantumComplexityTheory.Shallow2DBoundary.PauliExpansion
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.Reindex

set_option autoImplicit false

/-!

# shallow-2d formalization: the Pauli basis on an arbitrary finite site set

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It continues `PauliMatrix.lean`, `PauliBasis.lean` and
`PauliExpansion.lean`, which work on the concrete index type `BitString n = Fin n → Bool`.
Here the whole Pauli package is moved to an **arbitrary finite site set** `ι`:

* §1 the bit-string equivalence `bitStringEquiv ι : (ι → Bool) ≃ BitString (card ι)`,
  obtained by identifying `ι` with `Fin (card ι)` (`Fintype.equivFin ι`) and then
  reading the bit at each site;
* §2 the Pauli matrix `pauliMatrixOn P` of a Pauli string on `ι`, defined as the
  reindexing of `pauliMatrix P` along `bitStringEquiv ι`; the reindexing is packaged as
  the `ℂ`-algebra equivalence `bitStringReindexAlg`, which preserves traces, products
  and conjugate transposes;
* §3 the `ℂ`-basis `pauliBasisOn ι` of `Matrix (ι → Bool) (ι → Bool) ℂ`, the image of
  `pauliBasis (card ι)` under `bitStringReindexAlg` (`coe_pauliBasisOn`);
* §4 the transported trace orthogonality
  `tr ((pauliMatrixOn P)ᴴ * pauliMatrixOn Q) = if P = Q then card (ι → Bool) else 0`;
* §5 the **expansion theorem on `ι`**:
  `M = card(ι → Bool)⁻¹ • ∑ P, tr((pauliMatrixOn P)ᴴ * M) • pauliMatrixOn P`.

The sum `∑ P : PauliString (card ι), f P` is `Finset.univ.sum f` by definition, so the
expansion is already a finite sum over the indexing `Fintype`.

**Boundary.**  This file stops at the transported Pauli basis and its expansion
theorem.  It does **not** prove the factorisation of Pauli expectations on product
states, does **not** define or estimate `t_×`, the minimum weight of a stabilizer
element, the subgroups `𝔄` / `𝔅`, or any threshold equality, and does **not** claim any
of `P9.116`, `P9.117`, `P9.118`, `P9.141`.  It does not touch the existing modules.
-/

open scoped Matrix
open Classical

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. The bit-string equivalence for a finite site set -/

/-- **A bit assignment on the sites as a bit string.**  Identify `ι` with
`Fin (Fintype.card ι)` by `Fintype.equivFin ι` and apply the identification pointwise to
the bit values. -/
def bitStringEquiv (ι : Type*) [Fintype ι] :
    (ι → Bool) ≃ BitString (Fintype.card ι) :=
  (Fintype.equivFin ι).arrowCongr (Equiv.refl Bool)

/-- The forward map reads the bit at the site corresponding to the `Fin` index. -/
@[simp] theorem bitStringEquiv_apply {ι : Type*} [Fintype ι] (x : ι → Bool)
    (i : Fin (Fintype.card ι)) :
    bitStringEquiv ι x i = x ((Fintype.equivFin ι).symm i) :=
  rfl

/-- The inverse map reads the bit at the `Fin` index corresponding to the site. -/
@[simp] theorem bitStringEquiv_symm_apply {ι : Type*} [Fintype ι]
    (x : BitString (Fintype.card ι)) (i : ι) :
    (bitStringEquiv ι).symm x i = x (Fintype.equivFin ι i) :=
  rfl

/-- **The two bit-string types have the same cardinality**, hence the same number of
computational-basis strings `2 ^ card ι`. -/
theorem card_bitString_site (ι : Type*) [Fintype ι] :
    Fintype.card (BitString (Fintype.card ι)) = Fintype.card (ι → Bool) :=
  (Fintype.card_congr (bitStringEquiv ι)).symm

/-! ## 2. Pauli matrices and reindexing on an arbitrary finite site set -/

/-- Reindexing matrices along the site bijection, as a `ℂ`-algebra equivalence
`Matrix (BitString (card ι)) (BitString (card ι)) ℂ ≃ₐ[ℂ] Matrix (ι → Bool) (ι → Bool) ℂ`.
It is `Matrix.reindex` (in the direction `BitString (card ι) → ι → Bool`) bundled with
its product and unit structure. -/
def bitStringReindexAlg (ι : Type*) [Fintype ι] :
    Matrix (BitString (Fintype.card ι)) (BitString (Fintype.card ι)) ℂ ≃ₐ[ℂ]
      Matrix (ι → Bool) (ι → Bool) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (bitStringEquiv ι).symm

/-- The action of `bitStringReindexAlg` is `Matrix.submatrix` along `bitStringEquiv ι`. -/
@[simp] theorem bitStringReindexAlg_apply {ι : Type*} [Fintype ι]
    (M : Matrix (BitString (Fintype.card ι)) (BitString (Fintype.card ι)) ℂ) :
    bitStringReindexAlg ι M = M.submatrix (bitStringEquiv ι) (bitStringEquiv ι) := by
  simp [bitStringReindexAlg, Matrix.reindex_apply]

universe u v

/-- **Reindexing along an equivalence preserves the trace** (universe-polymorphic form of
`trace_submatrix_equiv` suited to `BitString (card ι)` versus `ι → Bool`). -/
theorem trace_submatrix_equiv_sites {m : Type u} {n : Type v} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (e : n ≃ m) :
    Matrix.trace (A.submatrix e e) = Matrix.trace A := by
  rw [Matrix.trace, Matrix.trace]
  exact Equiv.sum_comp e (fun i => A i i)

/-- Reindexing along the site bijection preserves the trace. -/
theorem trace_bitStringReindexAlg {ι : Type*} [Fintype ι]
    (M : Matrix (BitString (Fintype.card ι)) (BitString (Fintype.card ι)) ℂ) :
    Matrix.trace (bitStringReindexAlg ι M) = Matrix.trace M := by
  rw [bitStringReindexAlg_apply]
  exact trace_submatrix_equiv_sites M (bitStringEquiv ι)

/-- Reindexing along the site bijection commutes with the conjugate transpose. -/
theorem bitStringReindexAlg_conjTranspose {ι : Type*} [Fintype ι]
    (M : Matrix (BitString (Fintype.card ι)) (BitString (Fintype.card ι)) ℂ) :
    bitStringReindexAlg ι Mᴴ = (bitStringReindexAlg ι M)ᴴ := by
  rw [bitStringReindexAlg_apply, bitStringReindexAlg_apply]
  exact (Matrix.conjTranspose_submatrix M (bitStringEquiv ι) (bitStringEquiv ι)).symm

/-- **The Pauli matrix of a Pauli string on an arbitrary finite site set.**  It is the
reindexing of `pauliMatrix P` along the site bijection `bitStringEquiv ι`. -/
def pauliMatrixOn {ι : Type*} [Fintype ι] (P : PauliString (Fintype.card ι)) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  Matrix.reindex (bitStringEquiv ι).symm (bitStringEquiv ι).symm (pauliMatrix P)

/-- The defining entries of `pauliMatrixOn` are those of `pauliMatrix`, read through
`bitStringEquiv ι`. -/
@[simp] theorem pauliMatrixOn_apply {ι : Type*} [Fintype ι]
    (P : PauliString (Fintype.card ι)) (y x : ι → Bool) :
    pauliMatrixOn P y x =
      pauliMatrix P (bitStringEquiv ι y) (bitStringEquiv ι x) := by
  simp [pauliMatrixOn, Matrix.reindex_apply]

/-- The reindexing of a Pauli matrix is the Pauli matrix on the sites. -/
@[simp] theorem bitStringReindexAlg_pauliMatrix {ι : Type*} [Fintype ι]
    (P : PauliString (Fintype.card ι)) :
    bitStringReindexAlg ι (pauliMatrix P) = pauliMatrixOn P := by
  simp [bitStringReindexAlg_apply, pauliMatrixOn, Matrix.reindex_apply]

/-! ## 3. The Pauli basis on an arbitrary finite site set -/

/-- **The Pauli matrices on the sites form a `ℂ`-basis of the matrix space.**  The basis
is the image of `pauliBasis (card ι)` under the algebra equivalence
`bitStringReindexAlg`; its vectors are the Pauli matrices `pauliMatrixOn P`
(`coe_pauliBasisOn`). -/
def pauliBasisOn (ι : Type*) [Fintype ι] :
    Module.Basis (PauliString (Fintype.card ι)) ℂ (Matrix (ι → Bool) (ι → Bool) ℂ) :=
  (pauliBasis (Fintype.card ι)).map (bitStringReindexAlg ι)

/-- The basis vectors of `pauliBasisOn` are the Pauli matrices on the sites. -/
@[simp] theorem coe_pauliBasisOn {ι : Type*} [Fintype ι] :
    ⇑(pauliBasisOn ι) = fun P : PauliString (Fintype.card ι) => pauliMatrixOn P := by
  funext P
  simp only [pauliBasisOn, Module.Basis.map_apply, coe_pauliBasis]
  exact bitStringReindexAlg_pauliMatrix P

/-- The `P`-th vector of `pauliBasisOn` is `pauliMatrixOn P`. -/
@[simp] theorem pauliBasisOn_apply {ι : Type*} [Fintype ι]
    (P : PauliString (Fintype.card ι)) :
    pauliBasisOn ι P = pauliMatrixOn P :=
  congrFun (coe_pauliBasisOn (ι := ι)) P

/-- **The basis expansion a priori**, read off from `Basis.sum_repr` for `pauliBasisOn`:
`M` is the sum of its basis coefficients times the Pauli matrices on the sites. -/
theorem sum_repr_pauliBasisOn {ι : Type*} [Fintype ι]
    (M : Matrix (ι → Bool) (ι → Bool) ℂ) :
    M = ∑ P : PauliString (Fintype.card ι),
      (pauliBasisOn ι).repr M P • pauliMatrixOn P := by
  simpa only [coe_pauliBasisOn] using ((pauliBasisOn ι).sum_repr M).symm

/-! ## 4. Trace orthogonality on the sites -/

/-- **Orthogonality of the Pauli matrices on the sites.**  The trace of
`(pauliMatrixOn P)ᴴ * pauliMatrixOn Q` is the number of bit strings when `P = Q` and
`0` otherwise; it is the transport of `trace_conjTranspose_mul_pauliMatrix` along the
site bijection. -/
theorem trace_conjTranspose_mul_pauliMatrixOn {ι : Type*} [Fintype ι]
    (P Q : PauliString (Fintype.card ι)) :
    Matrix.trace ((pauliMatrixOn P)ᴴ * pauliMatrixOn Q)
      = if P = Q then (Fintype.card (ι → Bool) : ℂ) else 0 := by
  have hL : bitStringReindexAlg ι ((pauliMatrix P)ᴴ * pauliMatrix Q)
      = (pauliMatrixOn P)ᴴ * pauliMatrixOn Q := by
    rw [map_mul, bitStringReindexAlg_conjTranspose, bitStringReindexAlg_pauliMatrix,
      bitStringReindexAlg_pauliMatrix]
  rw [← hL, trace_bitStringReindexAlg, trace_conjTranspose_mul_pauliMatrix]
  by_cases h : P = Q <;> simp [h]

/-- The trace pairing against `pauliMatrixOn P` is `card (ι → Bool)` times the `P`-th
basis coefficient. -/
theorem trace_conjTranspose_eq_sum_repr_on {ι : Type*} [Fintype ι]
    (M : Matrix (ι → Bool) (ι → Bool) ℂ) (Q : PauliString (Fintype.card ι)) :
    Matrix.trace ((pauliMatrixOn Q)ᴴ * M) =
      (Fintype.card (ι → Bool) : ℂ) * (pauliBasisOn ι).repr M Q := by
  have hM := sum_repr_pauliBasisOn M
  have hsum : (∑ P : PauliString (Fintype.card ι),
        (pauliBasisOn ι).repr M P
          * Matrix.trace ((pauliMatrixOn Q)ᴴ * pauliMatrixOn P))
      = (pauliBasisOn ι).repr M Q * (Fintype.card (ι → Bool) : ℂ) := by
    rw [Finset.sum_eq_single Q]
    · rw [trace_conjTranspose_mul_pauliMatrixOn, ite_eq_left rfl]
    · intro P _ hPQ
      rw [trace_conjTranspose_mul_pauliMatrixOn, ite_eq_right (Ne.symm hPQ), mul_zero]
    · intro hQ
      exact absurd (Finset.mem_univ Q) hQ
  have htrace : Matrix.trace ((pauliMatrixOn Q)ᴴ * M)
      = ∑ P : PauliString (Fintype.card ι),
          (pauliBasisOn ι).repr M P
            * Matrix.trace ((pauliMatrixOn Q)ᴴ * pauliMatrixOn P) := by
    conv_lhs => rw [hM]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [htrace, hsum, mul_comm]

/-! ## 5. The Pauli expansion on the sites -/

/-- **The trace pairing computed on the sites equals the one computed on `BitString`.**
This is the transport identity behind the expansion theorem: reindexing is an algebra
equivalence and preserves the trace, the product and the conjugate transpose. -/
theorem trace_conjTranspose_mul_reindex_symm {ι : Type*} [Fintype ι]
    (M : Matrix (ι → Bool) (ι → Bool) ℂ) (P : PauliString (Fintype.card ι)) :
    Matrix.trace ((pauliMatrixOn P)ᴴ * M)
      = Matrix.trace ((pauliMatrix P)ᴴ * ((bitStringReindexAlg ι).symm M)) := by
  have hL : bitStringReindexAlg ι
        ((pauliMatrix P)ᴴ * ((bitStringReindexAlg ι).symm M))
      = (pauliMatrixOn P)ᴴ * M := by
    rw [map_mul, bitStringReindexAlg_conjTranspose, bitStringReindexAlg_pauliMatrix,
      AlgEquiv.apply_symm_apply]
  rw [← hL, trace_bitStringReindexAlg]

/-- **The Pauli expansion of a matrix on an arbitrary finite site set.**
Any `M : Matrix (ι → Bool) (ι → Bool) ℂ` is the normalised sum of its trace pairings
with the Pauli matrices `pauliMatrixOn P`.  It is `pauli_expansion` transported along
the site bijection `bitStringEquiv ι`. -/
theorem pauli_expansion_on {ι : Type*} [Fintype ι]
    (M : Matrix (ι → Bool) (ι → Bool) ℂ) :
    M = ((Fintype.card (ι → Bool) : ℂ)⁻¹) •
      ∑ P : PauliString (Fintype.card ι),
        (Matrix.trace ((pauliMatrixOn P)ᴴ * M)) • pauliMatrixOn P := by
  have hbase := pauli_expansion ((bitStringReindexAlg ι).symm M)
  have hsum : bitStringReindexAlg ι
        (∑ P : PauliString (Fintype.card ι),
          (Matrix.trace ((pauliMatrix P)ᴴ * ((bitStringReindexAlg ι).symm M))) •
            pauliMatrix P)
      = ∑ P : PauliString (Fintype.card ι),
          (Matrix.trace ((pauliMatrixOn P)ᴴ * M)) • pauliMatrixOn P := by
    rw [map_sum]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [map_smul, bitStringReindexAlg_pauliMatrix, trace_conjTranspose_mul_reindex_symm]
  calc M = bitStringReindexAlg ι ((bitStringReindexAlg ι).symm M) :=
        (AlgEquiv.apply_symm_apply _ M).symm
    _ = bitStringReindexAlg ι
          (((Fintype.card (BitString (Fintype.card ι)) : ℂ)⁻¹) •
            ∑ P : PauliString (Fintype.card ι),
              (Matrix.trace ((pauliMatrix P)ᴴ * ((bitStringReindexAlg ι).symm M))) •
                pauliMatrix P) := by
        conv_lhs => rw [hbase]
    _ = ((Fintype.card (BitString (Fintype.card ι)) : ℂ)⁻¹) •
          ∑ P : PauliString (Fintype.card ι),
            (Matrix.trace ((pauliMatrixOn P)ᴴ * M)) • pauliMatrixOn P := by
        rw [map_smul, hsum]
    _ = ((Fintype.card (ι → Bool) : ℂ)⁻¹) •
          ∑ P : PauliString (Fintype.card ι),
            (Matrix.trace ((pauliMatrixOn P)ᴴ * M)) • pauliMatrixOn P := by
        rw [card_bitString_site]

/-- The number of bit strings on the sites is nonzero, in the complex form used to
invert the factor of the trace pairing. -/
theorem card_site_cast_ne_zero {ι : Type*} [Fintype ι] :
    (Fintype.card (ι → Bool) : ℂ) ≠ 0 := by
  rw [Nat.cast_ne_zero]
  exact (Fintype.card_pos_iff.mpr ⟨fun _ => false⟩).ne'

/-- **The unnormalised Pauli sum on the sites is `card (ι → Bool) • M`.**
Multiplying the expansion theorem by the nonzero factor. -/
theorem pauli_sum_on_eq_card_smul {ι : Type*} [Fintype ι]
    (M : Matrix (ι → Bool) (ι → Bool) ℂ) :
    (∑ P : PauliString (Fintype.card ι),
        (Matrix.trace ((pauliMatrixOn P)ᴴ * M)) • pauliMatrixOn P)
      = (Fintype.card (ι → Bool) : ℂ) • M := by
  have h := pauli_expansion_on M
  calc (∑ P : PauliString (Fintype.card ι),
        (Matrix.trace ((pauliMatrixOn P)ᴴ * M)) • pauliMatrixOn P)
      = (Fintype.card (ι → Bool) : ℂ) •
          ((Fintype.card (ι → Bool) : ℂ)⁻¹ •
            ∑ P : PauliString (Fintype.card ι),
              (Matrix.trace ((pauliMatrixOn P)ᴴ * M)) • pauliMatrixOn P) := by
        rw [smul_smul, mul_inv_cancel₀ card_site_cast_ne_zero, one_smul]
    _ = (Fintype.card (ι → Bool) : ℂ) • M := by rw [← h]

end

end QuantumComplexityTheory.Shallow2DBoundary
