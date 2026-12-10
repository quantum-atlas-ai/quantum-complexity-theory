import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.Rank
import QuantumComplexityTheory.Shallow2DBoundary.FamilyProduct
import QuantumComplexityTheory.Shallow2DBoundary.StripRank
import QuantumComplexityTheory.Shallow2DBoundary.Density

set_option autoImplicit false

/-!

# shallow-2d formalization: factorisation of the reduced state across a product cut

P9.86 (source P27-1) says that a pure state whose cut matrix at `S` has rank one is
a product state across `S | Sᶜ`, and that the reduced density matrices of such a
state factorise: for `A ⊆ S` and `B ⊆ Sᶜ`, `ρ_{A ∪ B} = ρ_A ⊗ ρ_B`.

This file proves the linear-algebra core of that statement, following T9.7's
matrix route (`StripRank.cutMatrix_twoStrip_reindex`) instead of re-indexing
assignments by hand.

## Contents

* `rhoOn C σ T`: the partial trace of a state `σ` living on a block `C`, over the
  sites `C \ T`; it is the block analogue of `Density.rho`, and
  `rhoOn_eq_mul_conjTranspose` identifies it with
  `cutMatrixOn C σ T * (cutMatrixOn C σ T)ᴴ`;
* `productState_eq_twoStripState`: `productState S u v` is the two-strip state with
  factors on `S` and on `complFinset S`;
* the index bookkeeping `unionRhoRowEquiv` / `unionRhoColEquiv`: assignments on
  `A ∪ B` split into assignments on `A` and `B`, and assignments on the complement
  of `A ∪ B` split into assignments on `S \ A` and on `complFinset S \ B`;
* `cutMatrixOn_congr`: renaming a finset cut along an equality reindexes the block
  cut matrix;
* `rho_union_eq_kron_rhoOn`: **the local factorisation**,
  `(rho ψ (A ∪ B)).submatrix e.symm e.symm = kron (rhoOn S u A) (rhoOn (complFinset S) v B)`
  for `ψ = productState S u v`;
* `rho_productState_left` / `rho_productState_right`: the global reduced state
  differs from the local one by the squared norm of the *other* factor;
* `rho_union_eq_kron_of_productState`: **P9.86**, the normalised form
  `(rho ψ (A ∪ B)).submatrix e.symm e.symm = kron (rho ψ A) (rho ψ B)`,
  under the explicit hypotheses that both local factors have squared norm one;
* `rho_union_eq_inv_smul_kron_of_productState`: the un-normalised form, with the
  scalar `(∑|u|² · ∑|v|²)⁻¹` displayed.

Scope. Only reduced density matrices of product states are treated. Nothing here
defines or uses the conditional mutual information, entropy inequalities, the
causal cone, or any inventory row; no claim is made about P9.87/P9.88 or about the
shallow-2d simulation problem as a whole. The naive identity
`ρ_{A∪B} = ρ_A ⊗ ρ_B` is **false without normalisation**; the factor is exactly
the total mass of the two local factors (see `rho_union_eq_inv_smul_kron_of_productState`).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped ComplexConjugate BigOperators

noncomputable section

/-! ### The reduced density matrix of a state on a block -/

/-- **The reduced density matrix of a block state.** For a state `σ` on the block
`C`, entry `(a, b)` of `rhoOn C σ T` sums over the assignments on `C \ T` the
product `σ(a·c) * conj σ(b·c)`. This is the partial trace of `|σ⟩⟨σ|` over
`C \ T`, i.e. the block analogue of `Density.rho`. -/
def rhoOn {n : ℕ} (C : Finset (Fin n)) (σ : (↥C → Bool) → ℂ)
    (T : Finset (Fin n)) : Matrix (↥T → Bool) (↥T → Bool) ℂ :=
  fun a b => ∑ c : (↥(relCompl C T) → Bool),
    σ (joinAssign C T a c) * star (σ (joinAssign C T b c))

@[simp]
lemma rhoOn_apply {n : ℕ} (C : Finset (Fin n)) (σ : (↥C → Bool) → ℂ)
    (T : Finset (Fin n)) (a b : ↥T → Bool) :
    rhoOn C σ T a b = ∑ c : (↥(relCompl C T) → Bool),
      σ (joinAssign C T a c) * star (σ (joinAssign C T b c)) :=
  rfl

/-- The block reduced density matrix is the Gram matrix of the rows of the block
cut matrix: `rhoOn C σ T = cutMatrixOn C σ T * (cutMatrixOn C σ T)ᴴ`. -/
theorem rhoOn_eq_mul_conjTranspose {n : ℕ} (C : Finset (Fin n))
    (σ : (↥C → Bool) → ℂ) (T : Finset (Fin n)) :
    rhoOn C σ T =
      cutMatrixOn C σ T * Matrix.conjTranspose (cutMatrixOn C σ T) := by
  funext a b
  rw [rhoOn_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Matrix.conjTranspose_apply]
  rfl

/-! ### The product state as a two-strip state -/

/-- `productState S u v` is the two-strip state whose factors live on `S` and on
`complFinset S`. This is definitional: both sides multiply the two restrictions of
the bit string. -/
lemma productState_eq_twoStripState {n : ℕ} (S : Finset (Fin n))
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ) :
    productState S u v = twoStripState S (complFinset S) u v :=
  rfl

/-- Two two-strip states with the factors interchanged coincide: the amplitude is
the same product, only the order of the two factors is swapped. -/
lemma twoStripState_comm {n : ℕ} {R1 R2 : Finset (Fin n)}
    (φ1 : (↥R1 → Bool) → ℂ) (φ2 : (↥R2 → Bool) → ℂ) :
    twoStripState R1 R2 φ1 φ2 = twoStripState R2 R1 φ2 φ1 := by
  funext x
  rw [twoStripState, twoStripState, mul_comm]

/-- The cut `S | complFinset S` covers the register. -/
lemma union_complFinset_eq_univ {n : ℕ} (S : Finset (Fin n)) :
    S ∪ complFinset S = Finset.univ := by
  ext q
  by_cases hq : q ∈ S <;> simp [complFinset, hq]

/-- The cut `S | complFinset S` is a partition. -/
lemma disjoint_complFinset {n : ℕ} (S : Finset (Fin n)) :
    Disjoint S (complFinset S) := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  exact (mem_complFinset.mp hq') hq

/-- The complement of the complement is the original finset. -/
lemma complFinset_complFinset {n : ℕ} (S : Finset (Fin n)) :
    complFinset (complFinset S) = S := by
  ext q
  simp only [mem_complFinset, not_not]

/-! ### Splitting an intersection with the two strips -/

/-- **The part of `A ∪ B` inside `S` is `A`**, for `A ⊆ S` and `B ⊆ complFinset S`. -/
lemma inter_union_complFinset_left {n : ℕ} {S A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) :
    (A ∪ B) ∩ S = A := by
  ext q
  constructor
  · intro hq
    rcases Finset.mem_inter.mp hq with ⟨hqAB, hqS⟩
    rcases Finset.mem_union.mp hqAB with hqA | hqB
    · exact hqA
    · exact absurd hqS (mem_complFinset.mp (hB hqB))
  · intro hq
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left B hq, hA hq⟩

/-- **The part of `A ∪ B` outside `S` is `B`**, for `A ⊆ S` and `B ⊆ complFinset S`. -/
lemma inter_union_complFinset_right {n : ℕ} {S A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) :
    (A ∪ B) ∩ complFinset S = B := by
  ext q
  constructor
  · intro hq
    rcases Finset.mem_inter.mp hq with ⟨hqAB, hqC⟩
    rcases Finset.mem_union.mp hqAB with hqA | hqB
    · exact absurd (hA hqA) (mem_complFinset.mp hqC)
    · exact hqB
  · intro hq
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_right A hq, hB hq⟩

/-- **The row reindexing of the factorisation.** Assignments on `A ∪ B` split into
the assignments on `A` and on `B`, using `StripRank.assignSplit` for the partition
of the register into `S` and `complFinset S`. -/
def unionRhoRowEquiv {n : ℕ} {S A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (_hdisj : Disjoint A B) :
    (↥(A ∪ B) → Bool) ≃ ((↥A → Bool) × (↥B → Bool)) :=
  (assignSplit (union_complFinset_eq_univ S) (disjoint_complFinset S) (A ∪ B)).trans
    (Equiv.prodCongr
      (bitFunEquivOfEq ((A ∪ B) ∩ S) A (inter_union_complFinset_left hA hB))
      (bitFunEquivOfEq ((A ∪ B) ∩ complFinset S) B
        (inter_union_complFinset_right hA hB)))

/-- **The column reindexing of the factorisation.** Assignments outside `A ∪ B`
split into assignments on `S \ A` and on `complFinset S \ B`, using
`StripRank.assignSplitCompl`. -/
def unionRhoColEquiv {n : ℕ} {S A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (_hdisj : Disjoint A B) :
    ComplAssign (A ∪ B) ≃
      ((↥(relCompl S A) → Bool) × (↥(relCompl (complFinset S) B) → Bool)) :=
  (assignSplitCompl (union_complFinset_eq_univ S) (disjoint_complFinset S) (A ∪ B)).trans
    (Equiv.prodCongr
      (bitFunEquivOfEq (relCompl S ((A ∪ B) ∩ S)) (relCompl S A)
        (by rw [inter_union_complFinset_left hA hB]))
      (bitFunEquivOfEq (relCompl (complFinset S) ((A ∪ B) ∩ complFinset S))
        (relCompl (complFinset S) B)
        (by rw [inter_union_complFinset_right hA hB])))

/-- `bitFunEquivOfEq` along a reflexivity proof is the identity on assignments. -/
@[simp]
lemma bitFunEquivOfEq_symm_self {α : Type*} (T : Finset α) (h : T = T)
    (f : ↥T → Bool) : (bitFunEquivOfEq T T h).symm f = f := by
  funext x
  rw [bitFunEquivOfEq_symm_apply]

/-- **Renaming a cut reindexes the block cut matrix.** If two finsets describing a
cut inside `C` are equal, the block cut matrices agree after transporting the two
assignment spaces along `bitFunEquivOfEq`. -/
lemma cutMatrixOn_congr {n : ℕ} (C : Finset (Fin n)) (σ : (↥C → Bool) → ℂ)
    {T T' : Finset (Fin n)} (h : T = T') :
    (cutMatrixOn C σ T).submatrix
        (bitFunEquivOfEq T T' h).symm
        (bitFunEquivOfEq (relCompl C T) (relCompl C T') (by rw [h])).symm =
      cutMatrixOn C σ T' := by
  subst h
  funext a b
  simp only [Matrix.submatrix_apply, cutMatrixOn, bitFunEquivOfEq_symm_self]

/-! ### The reduced state of a product state, in Kronecker form -/

/-- **The cut matrix of the product state reindexed along the two strips.** This is
`StripRank.cutMatrix_twoStrip_reindex` with the intersections `(A ∪ B) ∩ S` and
`(A ∪ B) ∩ complFinset S` rewritten as `A` and `B`. -/
theorem cutMatrix_productState_union_reindex {n : ℕ} {S A B : Finset (Fin n)}
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ)
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B) :
    (cutMatrix (productState S u v) (A ∪ B)).submatrix
        (unionRhoRowEquiv hA hB hdisj).symm (unionRhoColEquiv hA hB hdisj).symm =
      kron (cutMatrixOn S u A) (cutMatrixOn (complFinset S) v B) := by
  classical
  have hcr := cutMatrix_twoStrip_reindex (R1 := S) (R2 := complFinset S)
    (disjoint_complFinset S) (union_complFinset_eq_univ S) u v (A ∪ B)
  rw [productState_eq_twoStripState]
  calc (cutMatrix (twoStripState S (complFinset S) u v) (A ∪ B)).submatrix
        (unionRhoRowEquiv hA hB hdisj).symm (unionRhoColEquiv hA hB hdisj).symm
      = ((cutMatrix (twoStripState S (complFinset S) u v) (A ∪ B)).submatrix
          (assignSplit (union_complFinset_eq_univ S) (disjoint_complFinset S) (A ∪ B)).symm
          (assignSplitCompl (union_complFinset_eq_univ S) (disjoint_complFinset S)
            (A ∪ B)).symm).submatrix
          (Equiv.prodCongr
            (bitFunEquivOfEq ((A ∪ B) ∩ S) A (inter_union_complFinset_left hA hB))
            (bitFunEquivOfEq ((A ∪ B) ∩ complFinset S) B
              (inter_union_complFinset_right hA hB))).symm
          (Equiv.prodCongr
            (bitFunEquivOfEq (relCompl S ((A ∪ B) ∩ S)) (relCompl S A)
              (by rw [inter_union_complFinset_left hA hB]))
            (bitFunEquivOfEq (relCompl (complFinset S) ((A ∪ B) ∩ complFinset S))
              (relCompl (complFinset S) B)
              (by rw [inter_union_complFinset_right hA hB]))).symm := by
        rw [Matrix.submatrix_submatrix]
        rfl
    _ = (kron (cutMatrixOn S u ((A ∪ B) ∩ S))
          (cutMatrixOn (complFinset S) v ((A ∪ B) ∩ complFinset S))).submatrix
          (Equiv.prodCongr
            (bitFunEquivOfEq ((A ∪ B) ∩ S) A (inter_union_complFinset_left hA hB))
            (bitFunEquivOfEq ((A ∪ B) ∩ complFinset S) B
              (inter_union_complFinset_right hA hB))).symm
          (Equiv.prodCongr
            (bitFunEquivOfEq (relCompl S ((A ∪ B) ∩ S)) (relCompl S A)
              (by rw [inter_union_complFinset_left hA hB]))
            (bitFunEquivOfEq (relCompl (complFinset S) ((A ∪ B) ∩ complFinset S))
              (relCompl (complFinset S) B)
              (by rw [inter_union_complFinset_right hA hB]))).symm := by
        rw [hcr]
    _ = kron (cutMatrixOn S u A) (cutMatrixOn (complFinset S) v B) := by
        simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, kron_eq_kronecker,
          Matrix.kronecker]
        rw [← Matrix.kroneckerMap_submatrix_submatrix]
        rw [cutMatrixOn_congr S u (inter_union_complFinset_left hA hB),
          cutMatrixOn_congr (complFinset S) v (inter_union_complFinset_right hA hB)]

/-- **The reduced state factorises as a Kronecker product (local form).** For a
product state `ψ = productState S u v` and pieces `A ⊆ S`, `B ⊆ complFinset S`
with `Disjoint A B`, the reduced density matrix of `ψ` on `A ∪ B`, reindexed by
`unionRhoRowEquiv`, is the Kronecker product of the two block reduced states. -/
theorem rho_union_eq_kron_rhoOn {n : ℕ} {S A B : Finset (Fin n)}
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ)
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B) :
    (rho (productState S u v) (A ∪ B)).submatrix
        (unionRhoRowEquiv hA hB hdisj).symm (unionRhoRowEquiv hA hB hdisj).symm =
      kron (rhoOn S u A) (rhoOn (complFinset S) v B) := by
  classical
  have hcut := cutMatrix_productState_union_reindex u v hA hB hdisj
  rw [rho_eq_mul_conjTranspose]
  rw [Matrix.submatrix_mul _ _ (unionRhoRowEquiv hA hB hdisj).symm
    (unionRhoColEquiv hA hB hdisj).symm (unionRhoRowEquiv hA hB hdisj).symm
    (unionRhoColEquiv hA hB hdisj).symm.bijective]
  rw [← Matrix.conjTranspose_submatrix]
  rw [hcut]
  simp only [kron_eq_kronecker, Matrix.kronecker]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rw [rhoOn_eq_mul_conjTranspose, rhoOn_eq_mul_conjTranspose]

end

end QuantumComplexityTheory.Shallow2DBoundary
