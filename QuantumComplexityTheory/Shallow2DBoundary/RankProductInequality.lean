import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.InnerProductFunctions
import QuantumComplexityTheory.Shallow2DBoundary.KronLinearIndependent
import QuantumComplexityTheory.Shallow2DBoundary.PSDKernelBoth
import QuantumComplexityTheory.Shallow2DBoundary.PSDKernelLeft
import QuantumComplexityTheory.Shallow2DBoundary.PSDKernelSpan
import QuantumComplexityTheory.Shallow2DBoundary.PSDRangeInclusion
import QuantumComplexityTheory.Shallow2DBoundary.StripRank

set_option autoImplicit false

/-!


# shallow-2d formalization: the rank-product inequality for positive semidefinite states

This module proves proposition `P9.143` of the paper, part one, for **arbitrary
finite-dimensional bipartite matrices**: for a positive semidefinite `ρ` on `ι × κ`,

`rank ρ ≤ rank ρ_A · rank ρ_B`,

where `ρ_A = partialTraceRight ρ` and `ρ_B = partialTraceLeft ρ` are the two partial
traces (the marginals). No purity, normalisation or density-operator hypothesis is
used.

## Contents

The proof goes through the support (range) of `ρ`, not through an explicit
eigen-decomposition:

* `kronVec_add_left`, `kronVec_smul_left`, `kronVec_add_right`, `kronVec_smul_right`:
  `kronVec` is bilinear;
* `eq_sum_kronVec_slice_right`, `eq_sum_kronVec_slice_left`: a two-factor vector is the
  sum of its second (resp. first) factor slices;
* `kronVec_basisVec_eq_single`, `eq_sum_smul_kronVec_basisVec`: the standard basis of
  `ι × κ` consists of the tensor vectors `e_a ⊗ e_b`;
* `mulVec_kron_one_apply`, `mulVec_one_kron_apply`: the coordinate formulas for
  `kron M 1` and `kron 1 N` on the slices;
* `mulVec_kron_one_kronVec`, `mulVec_one_kron_kronVec`: the same on tensor vectors;
* `mulVec_kron_one_eq_sum_slices`, `mulVec_one_kron_eq_sum_slices`: the slice
  decompositions of `(kron M 1) *ᵥ z` and `(kron 1 N) *ᵥ z`;
* `isHermitian_kron_one`, `isHermitian_one_kron`: `ρ_A ⊗ 1` and `1 ⊗ ρ_B` are Hermitian;
* `contractMap`, `contractMap_kronVec`, `contractMap_mulVec_one_kron`,
  `contractMap_mulVec_one_kron_eq_zero`: the partial inner product of a two-factor
  vector with a fixed second factor, and its vanishing on the image of `1 ⊗ ρ_B` when
  that factor lies in `ker ρ_B`;
* `ker_kron_one_le_ker_right`, `ker_one_kron_le_ker_left`: **the key kernel
  inclusions** `ker (ρ_A ⊗ 1) ≤ ker ρ` and `ker (1 ⊗ ρ_B) ≤ ker ρ`;
* `mulVec_eq_zero_of_kron_one_mulVec_eq_zero`,
  `mulVec_eq_zero_of_one_kron_mulVec_eq_zero`: the same, pointwise;
* `range_le_range_kron_one_right`, `range_le_range_one_kron_left`,
  `range_subset_ranges`: **the support inclusions**
  `range ρ ≤ range (ρ_A ⊗ 1)` and `range ρ ≤ range (1 ⊗ ρ_B)`;
* `tensorSpanRep`, `generator_mem_tensorSpanRep`, `kronVec_mem_tensorSpanRep`,
  `range_kron_one_le_tensorSpanRep`: the image of `kron M 1` is contained in the
  submodule of vectors `∑ i, u i ⊗ c i` for a family `u` spanning `range M`;
* `kronVec_mem_span_tensor`: products `u i ⊗ v j` of two spanning families lie in the
  span of the tensor family;
* `rank_le_rank_mul_rank`: **the rank-product inequality**.

## Proof route

1. `ρ` is Hermitian because it is positive semidefinite, so its range is the orthogonal
   complement of its kernel (`range_eq_orthogonal_ker` in `InnerProductFunctions.lean`).
2. Decomposing a vector into second-factor slices reduces `(ρ_A ⊗ 1) *ᵥ z = 0` to
   `ρ_A *ᵥ z_b = 0` for every slice `z_b`; then
   `partialTraceRight_mulVec_eq_zero_imp_kronVec` (`PSDKernel.lean`) kills every slice
   `z_b ⊗ e_b`, hence `ρ *ᵥ z = 0`. The mirror statement uses
   `partialTraceLeft_mulVec_eq_zero_imp_kronVec` (`PSDKernelLeft.lean`).
3. Antitonicity of the orthogonal complement turns these kernel inclusions into
   `range ρ ≤ range (ρ_A ⊗ 1)` and `range ρ ≤ range (1 ⊗ ρ_B)`.
4. Choosing bases `u` of `range ρ_A` and `v` of `range ρ_B`, every `x ∈ range ρ` is of
   the form `x = ∑ i, u i ⊗ c i`. Contracting against `w ∈ ker ρ_B` gives
   `∑ i, fInner w (c i) • u i = 0`, hence `fInner w (c i) = 0` for all `i` by linear
   independence; since `range ρ_B = (ker ρ_B)^⊥`, every `c i` lies in `range ρ_B`.
5. Therefore `range ρ` is contained in the span of the `rank ρ_A · rank ρ_B` tensor
   vectors `u i ⊗ v j`, whose dimension is `card ι * card κ = rank ρ_A · rank ρ_B`
   (`finrank_span_kronVec` in `KronLinearIndependent.lean`).

## Scope

Only the inequality is proved. The file says nothing about equality, does not claim
that a strict inequality is a witness against a product state, and does not repeat the
two-qubit counterexamples to the converse: those live in `RankProductIncomplete.lean`.
There is no density operator normalisation, no bond cut `t_×`, and no claim about the
remaining parts of `P9.143`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators Matrix ComplexOrder
open Classical

/-! ## Bilinearity of `kronVec` in both arguments -/

lemma kronVec_add_left {ι κ : Type*} (a a' : ι → ℂ) (b : κ → ℂ) :
    kronVec (a + a') b = kronVec a b + kronVec a' b := by
  funext z
  simp only [kronVec, Pi.add_apply, add_mul]

lemma kronVec_smul_left {ι κ : Type*} (c : ℂ) (a : ι → ℂ) (b : κ → ℂ) :
    kronVec (c • a) b = c • kronVec a b := by
  funext z
  simp only [kronVec, Pi.smul_apply, smul_eq_mul, mul_assoc]

lemma kronVec_add_right {ι κ : Type*} (a : ι → ℂ) (b b' : κ → ℂ) :
    kronVec a (b + b') = kronVec a b + kronVec a b' := by
  funext z
  simp only [kronVec, Pi.add_apply, mul_add]

lemma kronVec_smul_right {ι κ : Type*} (c : ℂ) (a : ι → ℂ) (b : κ → ℂ) :
    kronVec a (c • b) = c • kronVec a b := by
  funext z
  simp only [kronVec, Pi.smul_apply, smul_eq_mul]
  ring

/-! ## Slice decompositions of a two-factor vector -/

/-- A vector on `ι × κ` is the sum of its `κ`-slices in the second factor. -/
theorem eq_sum_kronVec_slice_right {ι κ : Type*} [Fintype κ] (v : ι × κ → ℂ) :
    v = ∑ b, kronVec (fun a => v (a, b)) (basisVec b) := by
  funext p
  obtain ⟨a, b⟩ := p
  simp only [kronVec, basisVec, Finset.sum_apply]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    simp [Ne.symm hb']
  · intro h
    exact absurd (Finset.mem_univ b) h

/-- A vector on `ι × κ` is the sum of its `ι`-slices in the first factor. -/
theorem eq_sum_kronVec_slice_left {ι κ : Type*} [Fintype ι] (v : ι × κ → ℂ) :
    v = ∑ a, kronVec (basisVec a) (fun b => v (a, b)) := by
  funext p
  obtain ⟨a, b⟩ := p
  simp only [kronVec, basisVec, Finset.sum_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'
    simp [Ne.symm ha']
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- The standard basis vector of `ι × κ` is a tensor vector. -/
theorem kronVec_basisVec_eq_single {ι κ : Type*} (a : ι) (b : κ) :
    kronVec (basisVec a) (basisVec b) = Pi.single (a, b) (1 : ℂ) := by
  funext p
  obtain ⟨a', b'⟩ := p
  by_cases h1 : a' = a <;> by_cases h2 : b' = b <;>
    simp [kronVec, basisVec, h1, h2, Pi.single_eq_same, Pi.single_eq_of_ne, Prod.ext_iff]

/-- A vector on `ι × κ` is the finite sum `∑ p, v p • (e_{p.1} ⊗ e_{p.2})`. -/
theorem eq_sum_smul_kronVec_basisVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι × κ → ℂ) :
    v = ∑ p : ι × κ, v p • kronVec (basisVec p.1) (basisVec p.2) := by
  ext p
  simp only [kronVec_basisVec_eq_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    show v q * (Pi.single q (1 : ℂ) : ι × κ → ℂ) p = 0
    rw [Pi.single_eq_of_ne (Ne.symm hq)]
    ring
  · intro h
    exact absurd (Finset.mem_univ p) h

/-! ## The two Kronecker factors acting on tensor vectors -/

/-- **The coordinate formula for `ρ_A ⊗ 1`.** Multiplying
`kron M 1` into a two-factor vector acts on the second-factor slices of `z` by `M`. -/
theorem mulVec_kron_one_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι ι ℂ) (z : ι × κ → ℂ) (a : ι) (b : κ) :
    ((kron M 1) *ᵥ z) (a, b) = (M *ᵥ fun a' => z (a', b)) a := by
  simp only [Matrix.mulVec, dotProduct, kron_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single b]
  · rw [Matrix.one_apply_eq, mul_one]
  · intro b' _ hb'
    rw [Matrix.one_apply_ne' hb']
    ring
  · intro h
    exact absurd (Finset.mem_univ b) h

/-- **The coordinate formula for `1 ⊗ ρ_B`.** Multiplying `kron 1 N` into a
two-factor vector acts on the first-factor slices of `z` by `N`. -/
theorem mulVec_one_kron_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (N : Matrix κ κ ℂ) (z : ι × κ → ℂ) (a : ι) (b : κ) :
    ((kron (1 : Matrix ι ι ℂ) N) *ᵥ z) (a, b) = (N *ᵥ fun b' => z (a, b')) b := by
  simp only [Matrix.mulVec, dotProduct, kron_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [Matrix.one_apply_eq, one_mul]
  · intro a' _ ha'
    rw [Matrix.one_apply_ne' ha']
    ring
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- **`kron M 1` on a tensor vector.** -/
theorem mulVec_kron_one_kronVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι ι ℂ) (v : ι → ℂ) (w : κ → ℂ) :
    (kron M 1) *ᵥ kronVec v w = kronVec (M *ᵥ v) w := by
  funext p
  obtain ⟨a, b⟩ := p
  rw [mulVec_kron_one_apply]
  simp only [kronVec, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **`kron 1 N` on a tensor vector.** -/
theorem mulVec_one_kron_kronVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (N : Matrix κ κ ℂ) (v : ι → ℂ) (w : κ → ℂ) :
    (kron (1 : Matrix ι ι ℂ) N) *ᵥ kronVec v w = kronVec v (N *ᵥ w) := by
  funext p
  obtain ⟨a, b⟩ := p
  rw [mulVec_one_kron_apply]
  simp only [kronVec, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **`kron M 1` acting on a slice decomposition.** -/
theorem mulVec_kron_one_eq_sum_slices {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι ι ℂ) (z : ι × κ → ℂ) :
    (kron M 1) *ᵥ z
      = ∑ b, kronVec (M *ᵥ fun a => z (a, b)) (basisVec b) := by
  conv_lhs => rw [eq_sum_kronVec_slice_right z]
  rw [Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun b _ => mulVec_kron_one_kronVec M _ _

/-- **`kron 1 N` acting on a slice decomposition.** -/
theorem mulVec_one_kron_eq_sum_slices {ι κ : Type*} [Fintype ι] [Fintype κ]
    (N : Matrix κ κ ℂ) (z : ι × κ → ℂ) :
    (kron (1 : Matrix ι ι ℂ) N) *ᵥ z
      = ∑ a, kronVec (basisVec a) (N *ᵥ fun b => z (a, b)) := by
  conv_lhs => rw [eq_sum_kronVec_slice_left z]
  rw [Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun a _ => mulVec_one_kron_kronVec N _ _

/-- **`kron M 1` is Hermitian when `M` is.** -/
theorem isHermitian_kron_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (kron M (1 : Matrix κ κ ℂ)).IsHermitian := by
  refine Matrix.IsHermitian.ext fun p q => ?_
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  by_cases h : b = b'
  · subst h
    simp [kron_apply, Matrix.one_apply_eq, hM.apply]
  · rw [kron_apply, kron_apply, Matrix.one_apply_ne' (Ne.symm h), Matrix.one_apply_ne' h]
    simp

/-- **`kron 1 N` is Hermitian when `N` is.** -/
theorem isHermitian_one_kron {ι κ : Type*} [Fintype ι] [Fintype κ]
    {N : Matrix κ κ ℂ} (hN : N.IsHermitian) :
    (kron (1 : Matrix ι ι ℂ) N).IsHermitian := by
  refine Matrix.IsHermitian.ext fun p q => ?_
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  by_cases h : a = a'
  · subst h
    simp [kron_apply, Matrix.one_apply_eq, hN.apply]
  · rw [kron_apply, kron_apply, Matrix.one_apply_ne' h, Matrix.one_apply_ne' (Ne.symm h)]
    simp

/-! ## Contracting the second factor -/

/-- **Contract the second factor against a fixed vector.** The map
`z ↦ fun a => ∑ b, star (u b) * z (a, b)` is the partial inner product of `z`
with `u` along the second factor. -/
noncomputable def contractMap {ι κ : Type*} [Fintype κ] (u : κ → ℂ) :
    (ι × κ → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun z := fun a => ∑ b, star (u b) * z (a, b)
  map_add' z z' := by
    funext a
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

/-- **The contraction of a tensor vector.** -/
theorem contractMap_kronVec {ι κ : Type*} [Fintype κ] (u : κ → ℂ) (a : ι → ℂ)
    (b : κ → ℂ) :
    contractMap u (kronVec a b) = fInner u b • a := by
  funext x
  simp only [contractMap, LinearMap.coe_mk, AddHom.coe_mk, kronVec, Pi.smul_apply,
    smul_eq_mul, fInner]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- **The contraction of `kron 1 N` acting on a vector.** -/
theorem contractMap_mulVec_one_kron {ι κ : Type*} [Fintype ι] [Fintype κ]
    (N : Matrix κ κ ℂ) (z : ι × κ → ℂ) (u : κ → ℂ) :
    contractMap u ((kron (1 : Matrix ι ι ℂ) N) *ᵥ z)
      = fun a => fInner u (N *ᵥ fun b => z (a, b)) := by
  funext a
  simp only [contractMap, LinearMap.coe_mk, AddHom.coe_mk, mulVec_one_kron_apply, fInner]

/-- **A vector in the kernel of `N` kills the range of `kron 1 N` under the
contraction.** -/
theorem contractMap_mulVec_one_kron_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {N : Matrix κ κ ℂ} (hN : N.IsHermitian) {u : κ → ℂ} (hu : N *ᵥ u = 0)
    (z : ι × κ → ℂ) :
    contractMap u ((kron (1 : Matrix ι ι ℂ) N) *ᵥ z) = 0 := by
  rw [contractMap_mulVec_one_kron]
  funext a
  rw [← fInner_mulVec N hN u (fun b => z (a, b)), hu]
  simp [fInner]

/-! ## Kernel and range inclusions for the two Kronecker factors -/

/-- **The kernel of `ρ_A ⊗ 1` lies in the kernel of `ρ`.** -/
theorem ker_kron_one_le_ker_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) :
    LinearMap.ker (Matrix.mulVecLin (kron (partialTraceRight ρ) (1 : Matrix κ κ ℂ)))
      ≤ LinearMap.ker (Matrix.mulVecLin ρ) := by
  intro z hz
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz ⊢
  have hslice (b : κ) : partialTraceRight ρ *ᵥ (fun a => z (a, b)) = 0 := by
    funext a
    have h := congrFun hz (a, b)
    rw [mulVec_kron_one_apply] at h
    simpa using h
  rw [eq_sum_kronVec_slice_right z, Matrix.mulVec_sum]
  exact Finset.sum_eq_zero fun b _ =>
    partialTraceRight_mulVec_eq_zero_imp_kronVec hρ (hslice b) (basisVec b)

/-- **The kernel of `1 ⊗ ρ_B` lies in the kernel of `ρ`.** -/
theorem ker_one_kron_le_ker_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) :
    LinearMap.ker (Matrix.mulVecLin (kron (1 : Matrix ι ι ℂ) (partialTraceLeft ρ)))
      ≤ LinearMap.ker (Matrix.mulVecLin ρ) := by
  intro z hz
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz ⊢
  have hslice (a : ι) : partialTraceLeft ρ *ᵥ (fun b => z (a, b)) = 0 := by
    funext b
    have h := congrFun hz (a, b)
    rw [mulVec_one_kron_apply] at h
    simpa using h
  rw [eq_sum_kronVec_slice_left z, Matrix.mulVec_sum]
  exact Finset.sum_eq_zero fun a _ =>
    partialTraceLeft_mulVec_eq_zero_imp_kronVec hρ (hslice a) (basisVec a)

/-- **The range of `ρ` is contained in the range of `ρ_A ⊗ 1`.** -/
theorem range_le_range_kron_one_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) :
    LinearMap.range (Matrix.mulVecLin ρ)
      ≤ LinearMap.range (Matrix.mulVecLin (kron (partialTraceRight ρ) (1 : Matrix κ κ ℂ))) := by
  rw [← range_eq_orthogonal_ker ρ hρ.isHermitian,
    ← range_eq_orthogonal_ker _
      (isHermitian_kron_one (partialTraceRight_isHermitian hρ.isHermitian))]
  intro z hz w hw
  exact hz w (ker_kron_one_le_ker_right hρ hw)

/-- **The range of `ρ` is contained in the range of `1 ⊗ ρ_B`.** -/
theorem range_le_range_one_kron_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) :
    LinearMap.range (Matrix.mulVecLin ρ)
      ≤ LinearMap.range (Matrix.mulVecLin (kron (1 : Matrix ι ι ℂ) (partialTraceLeft ρ))) := by
  rw [← range_eq_orthogonal_ker ρ hρ.isHermitian,
    ← range_eq_orthogonal_ker _
      (isHermitian_one_kron (partialTraceLeft_isHermitian hρ.isHermitian))]
  intro z hz w hw
  exact hz w (ker_one_kron_le_ker_left hρ hw)

/-- **The key kernel inclusion** (pointwise form). If `ρ_A ⊗ 1` annihilates `z`, then
`ρ` annihilates `z`. -/
theorem mulVec_eq_zero_of_kron_one_mulVec_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) {z : ι × κ → ℂ}
    (hz : (kron (partialTraceRight ρ) (1 : Matrix κ κ ℂ)) *ᵥ z = 0) :
    ρ *ᵥ z = 0 := by
  have hmem : z ∈ LinearMap.ker
      (Matrix.mulVecLin (kron (partialTraceRight ρ) (1 : Matrix κ κ ℂ))) := by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hz
  have h := ker_kron_one_le_ker_right hρ hmem
  simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using h

/-- **The key kernel inclusion on the other side** (pointwise form). If `1 ⊗ ρ_B`
annihilates `z`, then `ρ` annihilates `z`. -/
theorem mulVec_eq_zero_of_one_kron_mulVec_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) {z : ι × κ → ℂ}
    (hz : (kron (1 : Matrix ι ι ℂ) (partialTraceLeft ρ)) *ᵥ z = 0) :
    ρ *ᵥ z = 0 := by
  have hmem : z ∈ LinearMap.ker
      (Matrix.mulVecLin (kron (1 : Matrix ι ι ℂ) (partialTraceLeft ρ))) := by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hz
  have h := ker_one_kron_le_ker_left hρ hmem
  simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using h

/-- **The support of `ρ` sits inside both Kronecker ranges.** -/
theorem range_subset_ranges {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) :
    LinearMap.range (Matrix.mulVecLin ρ)
        ≤ LinearMap.range (Matrix.mulVecLin (kron (partialTraceRight ρ)
          (1 : Matrix κ κ ℂ))) ∧
      LinearMap.range (Matrix.mulVecLin ρ)
        ≤ LinearMap.range (Matrix.mulVecLin (kron (1 : Matrix ι ι ℂ)
          (partialTraceLeft ρ))) :=
  ⟨range_le_range_kron_one_right hρ, range_le_range_one_kron_left hρ⟩

/-! ## Vectors represented as `∑ i, u i ⊗ c i` -/

@[simp]
lemma kronVec_zero_left {ι κ : Type*} (b : κ → ℂ) : kronVec (0 : ι → ℂ) b = 0 := by
  funext z
  simp [kronVec]

@[simp]
lemma kronVec_zero_right {ι κ : Type*} (a : ι → ℂ) : kronVec a (0 : κ → ℂ) = 0 := by
  funext z
  simp [kronVec]

/-- **The submodule of vectors of the form `∑ i, u i ⊗ c i`.** -/
def tensorSpanRep {α β ι : Type*} [Fintype ι] (u : ι → (α → ℂ)) :
    Submodule ℂ (α × β → ℂ) where
  carrier := {x | ∃ c : ι → (β → ℂ), x = ∑ i, kronVec (u i) (c i)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨c, rfl⟩ ⟨d, rfl⟩
    refine ⟨c + d, ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, kronVec_add_right]
  smul_mem' := by
    rintro t x ⟨c, rfl⟩
    refine ⟨t • c, ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, kronVec_smul_right]

/-- **A single generator lies in `tensorSpanRep`.** -/
theorem generator_mem_tensorSpanRep {α β ι : Type*} [Fintype ι]
    (u : ι → (α → ℂ)) (i : ι) (c : β → ℂ) :
    kronVec (u i) c ∈ tensorSpanRep u := by
  refine ⟨Pi.single i c, ?_⟩
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    simp
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **Every product of a vector in the span of `u` with an arbitrary vector lies in
`tensorSpanRep u`.** -/
theorem kronVec_mem_tensorSpanRep {α β ι : Type*} [Fintype ι]
    (u : ι → (α → ℂ)) {a : α → ℂ}
    (ha : a ∈ Submodule.span ℂ (Set.range u)) (c : β → ℂ) :
    kronVec a c ∈ tensorSpanRep u := by
  refine Submodule.span_induction (p := fun a _ => kronVec a c ∈ tensorSpanRep u)
    ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i, rfl⟩
    exact generator_mem_tensorSpanRep u i c
  · rw [kronVec_zero_left]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [kronVec_add_left]
    exact Submodule.add_mem _ hx hy
  · intro t x _ hx
    rw [kronVec_smul_left]
    exact Submodule.smul_mem _ _ hx

/-- **The range of `kron M 1` lies in `tensorSpanRep u`** as soon as `u` spans the
range of `M`. -/
theorem range_kron_one_le_tensorSpanRep {α β ι : Type*} [Fintype α] [Fintype β]
    [Fintype ι] {M : Matrix α α ℂ} (u : ι → (α → ℂ))
    (hu : Submodule.span ℂ (Set.range u) = LinearMap.range (Matrix.mulVecLin M)) :
    LinearMap.range (Matrix.mulVecLin (kron M (1 : Matrix β β ℂ)))
      ≤ tensorSpanRep (β := β) u := by
  rintro z ⟨y, rfl⟩
  rw [Matrix.mulVecLin_apply, mulVec_kron_one_eq_sum_slices]
  refine Submodule.sum_mem _ fun b _ => ?_
  exact kronVec_mem_tensorSpanRep u
    (hu.symm ▸ LinearMap.mem_range_self (Matrix.mulVecLin M) (fun a => y (a, b))) _

/-- **The tensor product of two vectors from the two spans lies in the span of the
tensor basis.** -/
theorem kronVec_mem_span_tensor {α β ι κs : Type*} [Fintype ι] [Fintype κs]
    (u : ι → (α → ℂ)) (v : κs → (β → ℂ)) {a : α → ℂ} {b : β → ℂ}
    (ha : a ∈ Submodule.span ℂ (Set.range u)) (hb : b ∈ Submodule.span ℂ (Set.range v)) :
    kronVec a b ∈ Submodule.span ℂ (Set.range fun p : ι × κs => kronVec (u p.1) (v p.2)) := by
  set S : Submodule ℂ (α × β → ℂ) :=
    Submodule.span ℂ (Set.range fun p : ι × κs => kronVec (u p.1) (v p.2)) with hS
  have h1 : ∀ a ∈ Submodule.span ℂ (Set.range u), kronVec a b ∈ S := by
    intro a ha
    refine Submodule.span_induction (p := fun a _ => kronVec a b ∈ S) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩
      refine Submodule.span_induction (p := fun b _ => kronVec (u i) b ∈ S) ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨(i, j), rfl⟩
      · rw [kronVec_zero_right]
        exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        rw [kronVec_add_right]
        exact Submodule.add_mem _ hx hy
      · intro t x _ hx
        rw [kronVec_smul_right]
        exact Submodule.smul_mem _ _ hx
    · rw [kronVec_zero_left]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [kronVec_add_left]
      exact Submodule.add_mem _ hx hy
    · intro t x _ hx
      rw [kronVec_smul_left]
      exact Submodule.smul_mem _ _ hx
  have h := h1 a ha
  rwa [hS] at h

/-! ## The rank-product inequality -/

/-- **The rank of a positive semidefinite two-factor matrix is at most the product of
the ranks of its two partial traces.**

The proof bounds the support of `ρ`: it is contained both in `range (ρ_A ⊗ 1)` and in
`range (1 ⊗ ρ_B)`, so every `x = ρ *ᵥ y` can be written as `∑ i, u i ⊗ c i` with
`u` a basis of `range ρ_A`, and contracting against any `w ∈ ker ρ_B` shows that every
`c i` lies in `range ρ_B`.  Hence the support is contained in the span of the
`rank ρ_A · rank ρ_B` tensor products `u i ⊗ v j`. -/
theorem rank_le_rank_mul_rank {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) :
    ρ.rank ≤ (partialTraceRight ρ).rank * (partialTraceLeft ρ).rank := by
  classical
  have hBherm : (partialTraceLeft ρ).IsHermitian := partialTraceLeft_isHermitian hρ.isHermitian
  set UA := LinearMap.range (Matrix.mulVecLin (partialTraceRight ρ)) with hUA
  set UB := LinearMap.range (Matrix.mulVecLin (partialTraceLeft ρ)) with hUB
  set bA := Module.finBasis ℂ UA with hbA
  set bB := Module.finBasis ℂ UB with hbB
  set u : Fin (Module.finrank ℂ UA) → (ι → ℂ) := fun i => (bA i : ι → ℂ) with hu
  set v : Fin (Module.finrank ℂ UB) → (κ → ℂ) := fun i => (bB i : κ → ℂ) with hv
  -- `u` spans `range ρ_A` and is linearly independent
  have hspanA : Submodule.span ℂ (Set.range u) = UA := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro x ⟨i, rfl⟩
      exact (bA i).2
    · intro x hx
      have hmap : Submodule.map UA.subtype (Submodule.span ℂ (Set.range bA))
          = Submodule.span ℂ (Set.range u) := by
        rw [Submodule.map_span]
        congr 1
        ext y
        constructor
        · rintro ⟨w, ⟨i, rfl⟩, rfl⟩
          exact ⟨i, by simp [hu]⟩
        · rintro ⟨i, rfl⟩
          exact ⟨bA i, ⟨i, rfl⟩, by simp [hu]⟩
      rw [← hmap, bA.span_eq, Submodule.map_subtype_top]
      exact hx
  have hindA : LinearIndependent ℂ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ i, c i • bA i = 0 := by
      apply Subtype.ext
      simpa [hu] using hc
    intro i
    exact (Fintype.linearIndependent_iff.mp bA.linearIndependent) c hc' i
  -- `v` spans `range ρ_B` and is linearly independent
  have hspanB : Submodule.span ℂ (Set.range v) = UB := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro x ⟨i, rfl⟩
      exact (bB i).2
    · intro x hx
      have hmap : Submodule.map UB.subtype (Submodule.span ℂ (Set.range bB))
          = Submodule.span ℂ (Set.range v) := by
        rw [Submodule.map_span]
        congr 1
        ext y
        constructor
        · rintro ⟨w, ⟨i, rfl⟩, rfl⟩
          exact ⟨i, by simp [hv]⟩
        · rintro ⟨i, rfl⟩
          exact ⟨bB i, ⟨i, rfl⟩, by simp [hv]⟩
      rw [← hmap, bB.span_eq, Submodule.map_subtype_top]
      exact hx
  have hindB : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ i, c i • bB i = 0 := by
      apply Subtype.ext
      simpa [hv] using hc
    intro i
    exact (Fintype.linearIndependent_iff.mp bB.linearIndependent) c hc' i
  -- the two support inclusions
  have hleft : LinearMap.range (Matrix.mulVecLin ρ)
      ≤ LinearMap.range (Matrix.mulVecLin (kron (1 : Matrix ι ι ℂ) (partialTraceLeft ρ))) :=
    range_le_range_one_kron_left hρ
  -- the final span
  set S : Submodule ℂ (ι × κ → ℂ) :=
    Submodule.span ℂ (Set.range fun p : Fin (Module.finrank ℂ UA) × Fin (Module.finrank ℂ UB) =>
      kronVec (u p.1) (v p.2)) with hS
  have hle : LinearMap.range (Matrix.mulVecLin ρ) ≤ S := by
    intro x hx
    -- write `x = ∑ i, u i ⊗ c i`
    have hrep : x ∈ tensorSpanRep (β := κ) u :=
      range_kron_one_le_tensorSpanRep (M := partialTraceRight ρ) u
        (hspanA.trans hUA) (range_le_range_kron_one_right hρ hx)
    obtain ⟨c, hc⟩ := hrep
    -- every coefficient lies in `range ρ_B`
    have hcV : ∀ i, c i ∈ Submodule.span ℂ (Set.range v) := by
      intro i
      rw [hspanB, hUB]
      rw [← range_eq_orthogonal_ker (partialTraceLeft ρ) hBherm, mem_orthogonalSubmodule]
      intro w hw
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
      -- contracting `x` against a kernel vector of `ρ_B` vanishes
      have hx0 : contractMap w x = 0 := by
        obtain ⟨y, rfl⟩ := hleft hx
        exact contractMap_mulVec_one_kron_eq_zero hBherm hw y
      have hexp : ∑ i, fInner w (c i) • u i = 0 := by
        have hsum : contractMap w x = ∑ i, fInner w (c i) • u i := by
          rw [hc, map_sum]
          exact Finset.sum_congr rfl fun i _ => contractMap_kronVec w (u i) (c i)
        rw [← hsum, hx0]
      exact (Fintype.linearIndependent_iff.mp hindA) (fun i => fInner w (c i)) hexp i
    rw [hc, hS]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact kronVec_mem_span_tensor u v (Submodule.subset_span ⟨i, rfl⟩) (hcV i)
  calc ρ.rank
      = Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin ρ)) := rfl
    _ ≤ Module.finrank ℂ S := Submodule.finrank_mono hle
    _ = Fintype.card (Fin (Module.finrank ℂ UA)) *
          Fintype.card (Fin (Module.finrank ℂ UB)) := by
        rw [hS]
        exact finrank_span_kronVec hindA hindB
    _ = Module.finrank ℂ UA * Module.finrank ℂ UB := by simp
    _ = (partialTraceRight ρ).rank * (partialTraceLeft ρ).rank := by
        have h1 : Module.finrank ℂ UA = (partialTraceRight ρ).rank := by
          rw [hUA]; rfl
        have h2 : Module.finrank ℂ UB = (partialTraceLeft ρ).rank := by
          rw [hUB]; rfl
        rw [h1, h2]

end QuantumComplexityTheory.Shallow2DBoundary
