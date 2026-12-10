import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.PSDKernel
import QuantumComplexityTheory.Shallow2DBoundary.PSDKernelLeft
import QuantumComplexityTheory.Shallow2DBoundary.RealignmentRank
import QuantumComplexityTheory.Shallow2DBoundary.StripRank

/-!

# shallow-2d formalization: the naive rank-product witness (P9.143)

The paper's proposition P9.143 (source P35-5) has three parts: the rank inequality
`rank ρ_AB ≤ rank ρ_A · rank ρ_B` for a density matrix, the soundness of the *strict*
inequality as a no-side test, and an explicit two-qubit counterexample showing that
equality does not force a product state.

* **Part 1 (counterexample).** `rhoHalf` is the Bell-diagonal matrix
  `(1/8) • 1 + (1/2) • |bell⟩⟨bell|` (with the unnormalised Bell vector). It has rank
  `4`, both marginals `marginalA`/`marginalB` have rank `2`, so equality holds, and its
  realignment has rank `4`, i.e. `Corr` holds: `rankProductNotComplete`.
* **Part 2 (rank inequality and soundness).** `rank_le_rank_mul_rank_twoQubit`
  proves the inequality for two-qubit matrices (blocks `Fin 2 × Fin 2`);
  `IsProductMatrix` is the intrinsic product-state predicate `ρ = ρ_A ⊗ ρ_B`;
  `rank_eq_of_isProductState` shows a product state attains equality, and
  `not_isProductState_of_rank_lt` is the sound no-side test. The proper density
  matrix `classicalCorr = diag(3/8, 1/8, 1/8, 3/8)` has rank `4`, marginals of rank
  `2`, so equality holds, yet it is not a product state:
  `rankProduct_incomplete` packages these statements.

## Scope

The rank inequality is formalized only for two-qubit systems; the general
finite-dimensional statement of the paper is not proved in this file. The
counterexamples are not normalised to trace `1` in Part 1; rank statements are
unaffected by the scalar normalisation, and `classicalCorr` is a genuine trace-`1`
state.
-/

set_option autoImplicit false

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### The Bell vector and its rank-one projection -/

/-- The unnormalised Bell vector `|00⟩ + |11⟩`, indexed by `Fin 2 × Fin 2`. -/
def bellVec : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = p.2 then 1 else 0

/-- The rank-one matrix `|bell⟩⟨bell|`. -/
def bellProj : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec bellVec bellVec

lemma bellVec_dot_self : bellVec ⬝ᵥ bellVec = (2 : ℂ) := by
  rw [dotProduct, Fintype.sum_prod_type]
  simp [bellVec]

lemma bellProj_mul_self : bellProj * bellProj = (2 : ℂ) • bellProj := by
  rw [bellProj, Matrix.vecMulVec_mul_vecMulVec, bellVec_dot_self]
  ext i j
  simp [Matrix.vecMulVec_apply]
  ring

/-! ### The rank-one product identity -/

/-- Multiplication of `x • 1 + y • P` by `a • 1 + b • P` when `P * P = c • P`. -/
lemma smul_one_add_smul_mul {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (c x y a b : ℂ) (hP : P * P = c • P) :
    (x • (1 : Matrix n n ℂ) + y • P) * (a • 1 + b • P)
      = (x * a) • 1 + (x * b + y * a + y * b * c) • P := by
  rw [add_mul, mul_add, mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, hP]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  ring

/-! ### The counterexample matrix -/

/-- The matrix `ρ = (1/2) • (1/4 • 1) + (1/2) • |bell⟩⟨bell|`, i.e. the state
`ρ_{1/2}` with the unnormalised Bell vector. -/
def rhoHalf : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • ((1 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) +
    (1 / 2 : ℂ) • bellProj

lemma rhoHalf_eq :
    rhoHalf = (1 / 8 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
      (1 / 2 : ℂ) • bellProj := by
  rw [rhoHalf, smul_smul]
  norm_num

/-- The explicit inverse of `rhoHalf`. -/
def rhoHalfInv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (8 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) + (-(32 / 9) : ℂ) • bellProj

lemma rhoHalf_mul_inv : rhoHalf * rhoHalfInv = 1 := by
  rw [rhoHalf_eq, rhoHalfInv]
  rw [smul_one_add_smul_mul bellProj 2 (1 / 8) (1 / 2) 8 (-(32 / 9)) bellProj_mul_self]
  norm_num

lemma rhoHalf_rank : rhoHalf.rank = 4 := by
  have hunit : IsUnit rhoHalf := isUnit_iff_exists_inv.mpr ⟨rhoHalfInv, rhoHalf_mul_inv⟩
  rw [Matrix.rank_of_isUnit _ hunit]
  simp [Fintype.card_prod]

/-! ### The realignment -/

lemma realign_add {α α' β β' : Type*} (M N : Matrix (α × β) (α' × β') ℂ) :
    realign (M + N) = realign M + realign N := rfl

lemma realign_smul {α α' β β' : Type*} (c : ℂ) (M : Matrix (α × β) (α' × β') ℂ) :
    realign (c • M) = c • realign M := rfl

lemma realign_one :
    realign (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = bellProj := by
  ext p q
  obtain ⟨a, a'⟩ := p
  obtain ⟨b, b'⟩ := q
  simp only [realign_apply, Matrix.one_apply, bellProj, Matrix.vecMulVec_apply, bellVec,
    Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2]

lemma realign_bellProj : realign bellProj = 1 := by
  ext p q
  obtain ⟨a, a'⟩ := p
  obtain ⟨b, b'⟩ := q
  simp only [realign_apply, bellProj, Matrix.vecMulVec_apply, bellVec, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases h1 : a = b <;> by_cases h2 : a' = b' <;> simp [h1, h2]

lemma realign_rhoHalf :
    realign rhoHalf = (1 / 2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
      (1 / 8 : ℂ) • bellProj := by
  rw [rhoHalf_eq, realign_add, realign_smul, realign_smul, realign_one, realign_bellProj]
  module

/-- The explicit inverse of `realign rhoHalf`. -/
def realignRhoHalfInv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) + (-(1 / 3) : ℂ) • bellProj

lemma realign_rhoHalf_mul_inv : realign rhoHalf * realignRhoHalfInv = 1 := by
  rw [realign_rhoHalf, realignRhoHalfInv]
  rw [smul_one_add_smul_mul bellProj 2 (1 / 2) (1 / 8) 2 (-(1 / 3)) bellProj_mul_self]
  norm_num

lemma realign_rhoHalf_rank : (realign rhoHalf).rank = 4 := by
  have hunit : IsUnit (realign rhoHalf) :=
    isUnit_iff_exists_inv.mpr ⟨realignRhoHalfInv, realign_rhoHalf_mul_inv⟩
  rw [Matrix.rank_of_isUnit _ hunit]
  simp [Fintype.card_prod]

/-! ### The marginals -/

/-- Partial trace over the second factor. -/
def marginalA (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a a' => ∑ b, ρ (a, b) (a', b)

/-- Partial trace over the first factor. -/
def marginalB (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun b b' => ∑ a, ρ (a, b) (a, b')

lemma marginalA_rhoHalf :
    marginalA rhoHalf = (3 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a a'
  fin_cases a <;> fin_cases a' <;>
    simp [marginalA, rhoHalf_eq, bellProj, Matrix.vecMulVec_apply, bellVec,
      Fin.sum_univ_two] <;> norm_num

lemma marginalB_rhoHalf :
    marginalB rhoHalf = (3 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext b b'
  fin_cases b <;> fin_cases b' <;>
    simp [marginalB, rhoHalf_eq, bellProj, Matrix.vecMulVec_apply, bellVec,
      Fin.sum_univ_two] <;> norm_num

lemma marginalA_rank : (marginalA rhoHalf).rank = 2 := by
  rw [marginalA_rhoHalf,
    Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num : (3 / 4 : ℂ) ≠ 0))]
  simp

lemma marginalB_rank : (marginalB rhoHalf).rank = 2 := by
  rw [marginalB_rhoHalf,
    Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num : (3 / 4 : ℂ) ≠ 0))]
  simp

/-! ### The counterexample -/

theorem rankProductNotComplete :
    rhoHalf.rank = (marginalA rhoHalf).rank * (marginalB rhoHalf).rank ∧ Corr rhoHalf := by
  refine ⟨?_, ?_⟩
  · rw [rhoHalf_rank, marginalA_rank, marginalB_rank]
  · rw [corr_iff_two_le_rank_realign, realign_rhoHalf_rank]
    norm_num

/-!
## Part 2: the rank inequality `rank ρ_AB ≤ rank ρ_A · rank ρ_B` for two qubits

The proposition P9.143 of the paper has three parts: the rank inequality, the
soundness of the *strict* inequality as a no-witness, and an explicit two-qubit
counterexample showing that equality does not force a product state. The
counterexample half was proved above on a Bell-diagonal state; the sections below
add the general soundness statement and the rank inequality.

The rank inequality needs positivity: for a general (not positive semidefinite)
matrix it is false. The proof below works for two-qubit systems `Fin 2 × Fin 2`:

* `rank_add_finrank_ker` is rank–nullity for square complex matrices;
* `kronVec_mem_ker_of_partialTraceRight_eq_zero` places tensor slices in the
  kernel of `ρ` (from `PSDKernel`/`PSDKernelLeft`);
* `rank_le_two_of_partialTraceRight_kernel` and its left mirror bound the rank
  by two as soon as one marginal has nontrivial kernel (`2 × 2` gives one kernel
  vector, hence two independent kernel slices);
* `rank_le_one_of_both_kernels` bounds the rank by one when both marginals have
  nontrivial kernels (three independent kernel slices, an explicit case split on
  the first marginal kernel vector);
* `rank_le_rank_mul_rank_twoQubit` combines the cases `rank ∈ {0,1,2}` for the
  two marginals;
* `IsProductState` is the intrinsic product-state predicate `ρ = ρ_A ⊗ ρ_B`;
  `rank_eq_of_isProductState` shows it forces equality, and
  `not_isProductState_of_rank_lt` is the sound no-side test;
* `classicalCorr` is the classical correlation state
  `diag(3/8, 1/8, 1/8, 3/8)` with marginals `I / 2`: it has rank `4`, both
  marginals have rank `2`, so equality holds, yet it is not a product state;
* `rankProduct_incomplete` packages the sound direction together with the
  counterexample.

The rank inequality is only formalized for two-qubit systems here; the general
finite-dimensional statement is not proven in this file.
-/

section RankProductInequality

open scoped BigOperators _root_.Matrix ComplexOrder

/-- **Rank–nullity for square complex matrices.** The rank plus the dimension of
the kernel of `mulVecLin` is the number of columns. -/
theorem rank_add_finrank_ker {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    M.rank + Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin M)) = Fintype.card ι := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M)
  rw [Module.finrank_pi] at h
  exact h

/-- **A kernel-dimension lower bound is a rank upper bound.** -/
theorem rank_le_card_sub_of_finrank_ker_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {d : ℕ}
    (h : d ≤ Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin M))) :
    M.rank ≤ Fintype.card ι - d := by
  have h2 := rank_add_finrank_ker M
  omega

/-- **A vanishing partial trace puts tensor slices in the kernel.** -/
theorem kronVec_mem_ker_of_partialTraceRight_eq_zero
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef)
    {v : ι → ℂ} (hv : partialTraceRight ρ *ᵥ v = 0) (w : κ → ℂ) :
    kronVec v w ∈ LinearMap.ker (Matrix.mulVecLin ρ) := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact partialTraceRight_mulVec_eq_zero_imp_kronVec hρ hv w

/-- **A vanishing left partial trace puts tensor slices in the kernel.** -/
theorem kronVec_mem_ker_of_partialTraceLeft_eq_zero
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef)
    {w : κ → ℂ} (hw : partialTraceLeft ρ *ᵥ w = 0) (v : ι → ℂ) :
    kronVec v w ∈ LinearMap.ker (Matrix.mulVecLin ρ) := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact partialTraceLeft_mulVec_eq_zero_imp_kronVec hρ hw v

/-- **A nonzero vector has a nonzero coordinate** (two components). -/
theorem exists_coord_ne_zero {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    ∃ i : Fin 2, v i ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hv (funext h)

/-- **The two basis slices of a nonzero vector are independent.** -/
theorem linearIndependent_kronVec_basisVec_right {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    LinearIndependent ℂ (fun j : Fin 2 => kronVec v (basisVec j)) := by
  obtain ⟨i0, hi0⟩ := exists_coord_ne_zero hv
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hzero (j : Fin 2) : c j = 0 := by
    have h := congrFun hc (i0, j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, kronVec, basisVec,
      Fin.sum_univ_two] at h
    fin_cases j
    · have h' : c 0 * v i0 = 0 := by simpa using h
      exact (mul_eq_zero.mp h').resolve_right hi0
    · have h' : c 1 * v i0 = 0 := by simpa using h
      exact (mul_eq_zero.mp h').resolve_right hi0
  intro j
  exact hzero j

/-- **The two basis slices of a nonzero vector are independent** (left factor). -/
theorem linearIndependent_kronVec_basisVec_left {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    LinearIndependent ℂ (fun i : Fin 2 => kronVec (basisVec i) w) := by
  obtain ⟨j0, hj0⟩ := exists_coord_ne_zero hw
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hzero (i : Fin 2) : c i = 0 := by
    have h := congrFun hc (i, j0)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, kronVec, basisVec,
      Fin.sum_univ_two] at h
    fin_cases i
    · have h' : c 0 * w j0 = 0 := by simpa using h
      exact (mul_eq_zero.mp h').resolve_right hj0
    · have h' : c 1 * w j0 = 0 := by simpa using h
      exact (mul_eq_zero.mp h').resolve_right hj0
  intro i
  exact hzero i

/-- **Coordinate form of a zero combination of three kernel slices.** -/
theorem three_slices_coord_zero {u u' : Fin 2 → ℂ} {c : Fin 3 → ℂ}
    {b : Fin 2 → ℂ}
    (hc : ∑ j, c j • ![kronVec u (basisVec 0), kronVec u (basisVec 1),
      kronVec b u'] j = 0) (p : Fin 2 × Fin 2) :
    c 0 * kronVec u (basisVec 0) p + c 1 * kronVec u (basisVec 1) p
      + c 2 * kronVec b u' p = 0 := by
  have h := congrFun hc p
  simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply] at h
  simpa using h

/-- **Three kernel slices, first case.** If `u` has vanishing second coordinate
and `u'` is nonzero, then `u ⊗ e₀`, `u ⊗ e₁`, `e₁ ⊗ u'` are independent. -/
theorem linearIndependent_three_slices_of_first_coord {u u' : Fin 2 → ℂ}
    (h1 : u 1 = 0) (h0 : u 0 ≠ 0) (hu' : u' ≠ 0) :
    LinearIndependent ℂ ![kronVec u (basisVec 0), kronVec u (basisVec 1),
      kronVec (basisVec 1) u'] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h00 : c 0 * u 0 = 0 := by
    have h := three_slices_coord_zero hc (0, 0)
    simpa [kronVec, basisVec, h1] using h
  have h01 : c 1 * u 0 = 0 := by
    have h := three_slices_coord_zero hc (0, 1)
    simpa [kronVec, basisVec, h1] using h
  have hc0 : c 0 = 0 := (mul_eq_zero.mp h00).resolve_right h0
  have hc1 : c 1 = 0 := (mul_eq_zero.mp h01).resolve_right h0
  have h20 : c 2 * u' 0 = 0 := by
    have h := three_slices_coord_zero hc (1, 0)
    simpa [kronVec, basisVec, h1, hc0, hc1] using h
  have h21 : c 2 * u' 1 = 0 := by
    have h := three_slices_coord_zero hc (1, 1)
    simpa [kronVec, basisVec, h1, hc0, hc1] using h
  have hc2 : c 2 = 0 := by
    rcases exists_coord_ne_zero hu' with ⟨j0, hj0⟩
    fin_cases j0
    · exact (mul_eq_zero.mp h20).resolve_right hj0
    · exact (mul_eq_zero.mp h21).resolve_right hj0
  intro j
  fin_cases j
  · exact hc0
  · exact hc1
  · exact hc2

/-- **Three kernel slices, second case.** If `u` has nonzero second coordinate
and `u'` is nonzero, then `u ⊗ e₀`, `u ⊗ e₁`, `e₀ ⊗ u'` are independent. -/
theorem linearIndependent_three_slices_of_second_coord {u u' : Fin 2 → ℂ}
    (h1 : u 1 ≠ 0) (hu' : u' ≠ 0) :
    LinearIndependent ℂ ![kronVec u (basisVec 0), kronVec u (basisVec 1),
      kronVec (basisVec 0) u'] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h10 : c 0 * u 1 = 0 := by
    have h := three_slices_coord_zero hc (1, 0)
    simpa [kronVec, basisVec] using h
  have h11 : c 1 * u 1 = 0 := by
    have h := three_slices_coord_zero hc (1, 1)
    simpa [kronVec, basisVec] using h
  have hc0 : c 0 = 0 := (mul_eq_zero.mp h10).resolve_right h1
  have hc1 : c 1 = 0 := (mul_eq_zero.mp h11).resolve_right h1
  have h20 : c 2 * u' 0 = 0 := by
    have h := three_slices_coord_zero hc (0, 0)
    simpa [kronVec, basisVec, hc0, hc1] using h
  have h21 : c 2 * u' 1 = 0 := by
    have h := three_slices_coord_zero hc (0, 1)
    simpa [kronVec, basisVec, hc0, hc1] using h
  have hc2 : c 2 = 0 := by
    rcases exists_coord_ne_zero hu' with ⟨j0, hj0⟩
    fin_cases j0
    · exact (mul_eq_zero.mp h20).resolve_right hj0
    · exact (mul_eq_zero.mp h21).resolve_right hj0
  intro j
  fin_cases j
  · exact hc0
  · exact hc1
  · exact hc2

/-- **Three independent vectors in the kernel bound its dimension from below.** -/
theorem finrank_ker_ge_three {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    {v : Fin 3 → (Fin 2 × Fin 2 → ℂ)} (hv : LinearIndependent ℂ v)
    (hmem : ∀ j, v j ∈ LinearMap.ker (Matrix.mulVecLin ρ)) :
    3 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin ρ)) := by
  have hspan : Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = 3 := by
    rw [finrank_span_eq_card hv]
    simp
  rw [← hspan]
  exact Submodule.finrank_mono (Submodule.span_le.mpr (by rintro z ⟨j, rfl⟩; exact hmem j))

/-- **Two independent kernel vectors bound the rank by two.** -/
theorem rank_le_two_of_partialTraceRight_kernel
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    {u : Fin 2 → ℂ} (hu : u ≠ 0) (hu0 : partialTraceRight ρ *ᵥ u = 0) :
    ρ.rank ≤ 2 := by
  have hind := linearIndependent_kronVec_basisVec_right hu
  have hmem : ∀ j : Fin 2, kronVec u (basisVec j) ∈ LinearMap.ker (Matrix.mulVecLin ρ) :=
    fun j => kronVec_mem_ker_of_partialTraceRight_eq_zero hρ hu0 (basisVec j)
  have hspan : Module.finrank ℂ
      (Submodule.span ℂ (Set.range (fun j : Fin 2 => kronVec u (basisVec j)))) = 2 := by
    rw [finrank_span_eq_card hind]
    simp
  have hle : 2 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin ρ)) := by
    have hmono : Module.finrank ℂ
        (Submodule.span ℂ (Set.range (fun j : Fin 2 => kronVec u (basisVec j))))
        ≤ Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin ρ)) :=
      Submodule.finrank_mono (Submodule.span_le.mpr (by rintro z ⟨j, rfl⟩; exact hmem j))
    omega
  have := rank_le_card_sub_of_finrank_ker_ge (M := ρ) (d := 2) hle
  simpa using this

/-- **Two independent kernel vectors bound the rank by two** (left marginal). -/
theorem rank_le_two_of_partialTraceLeft_kernel
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    {w : Fin 2 → ℂ} (hw : w ≠ 0) (hw0 : partialTraceLeft ρ *ᵥ w = 0) :
    ρ.rank ≤ 2 := by
  have hind := linearIndependent_kronVec_basisVec_left hw
  have hmem : ∀ i : Fin 2, kronVec (basisVec i) w ∈ LinearMap.ker (Matrix.mulVecLin ρ) :=
    fun i => kronVec_mem_ker_of_partialTraceLeft_eq_zero hρ hw0 (basisVec i)
  have hspan : Module.finrank ℂ
      (Submodule.span ℂ (Set.range (fun i : Fin 2 => kronVec (basisVec i) w))) = 2 := by
    rw [finrank_span_eq_card hind]
    simp
  have hle : 2 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin ρ)) := by
    have hmono : Module.finrank ℂ
        (Submodule.span ℂ (Set.range (fun i : Fin 2 => kronVec (basisVec i) w)))
        ≤ Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin ρ)) :=
      Submodule.finrank_mono (Submodule.span_le.mpr (by rintro z ⟨i, rfl⟩; exact hmem i))
    omega
  have := rank_le_card_sub_of_finrank_ker_ge (M := ρ) (d := 2) hle
  simpa using this

/-- **Nontrivial kernels on both sides bound the rank by one.** -/
theorem rank_le_one_of_both_kernels
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    {u u' : Fin 2 → ℂ} (hu : u ≠ 0) (hu0 : partialTraceRight ρ *ᵥ u = 0)
    (hu' : u' ≠ 0) (hu'0 : partialTraceLeft ρ *ᵥ u' = 0) :
    ρ.rank ≤ 1 := by
  have hmemr (j : Fin 2) : kronVec u (basisVec j) ∈ LinearMap.ker (Matrix.mulVecLin ρ) :=
    kronVec_mem_ker_of_partialTraceRight_eq_zero hρ hu0 (basisVec j)
  have hmeml (i : Fin 2) : kronVec (basisVec i) u' ∈ LinearMap.ker (Matrix.mulVecLin ρ) :=
    kronVec_mem_ker_of_partialTraceLeft_eq_zero hρ hu'0 (basisVec i)
  have h3 : 3 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin ρ)) := by
    by_cases h1 : u 1 = 0
    · have h0 : u 0 ≠ 0 := by
        rcases exists_coord_ne_zero hu with ⟨i0, hi0⟩
        fin_cases i0
        · exact hi0
        · exact absurd h1 hi0
      refine finrank_ker_ge_three
        (linearIndependent_three_slices_of_first_coord h1 h0 hu') ?_
      intro j
      fin_cases j
      · exact hmemr 0
      · exact hmemr 1
      · exact hmeml 1
    · refine finrank_ker_ge_three
        (linearIndependent_three_slices_of_second_coord h1 hu') ?_
      intro j
      fin_cases j
      · exact hmemr 0
      · exact hmemr 1
      · exact hmeml 0
  have := rank_le_card_sub_of_finrank_ker_ge (M := ρ) (d := 3) h3
  simpa using this

/-! ### Kernel vectors from a rank deficiency -/

/-- **A rank-deficient `2 × 2` matrix has a nonzero kernel vector.** -/
theorem exists_ne_zero_mulVec_eq_zero_of_rank_lt_two {A : Matrix (Fin 2) (Fin 2) ℂ}
    (h : A.rank < 2) : ∃ u : Fin 2 → ℂ, u ≠ 0 ∧ A *ᵥ u = 0 := by
  have hker : 0 < Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin A)) := by
    have hrn := rank_add_finrank_ker A
    have hcard : Fintype.card (Fin 2) = 2 := by simp
    omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker
  refine ⟨x.1, ?_, ?_⟩
  · intro hx0
    exact hx (Subtype.ext hx0)
  · have hmem := LinearMap.mem_ker.mp x.2
    rwa [Matrix.mulVecLin_apply] at hmem

/-! ### The product basis of the two-qubit space -/

/-- **The four two-qubit basis vectors are independent.** The family
`p ↦ e_{p.1} ⊗ e_{p.2}` is the standard basis of `Fin 2 × Fin 2 → ℂ`. -/
theorem linearIndependent_kronVec_basisVec_prod :
    LinearIndependent ℂ
      (fun p : Fin 2 × Fin 2 => kronVec (basisVec p.1) (basisVec p.2)) := by
  have hb := (Pi.basisFun ℂ (Fin 2 × Fin 2)).linearIndependent
  have hfam : (fun p : Fin 2 × Fin 2 => kronVec (basisVec p.1) (basisVec p.2))
      = (fun p : Fin 2 × Fin 2 => Pi.single p (1 : ℂ)) := by
    funext p q
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    by_cases h1 : c = a <;> by_cases h2 : d = b <;>
      simp [kronVec, basisVec, h1, h2, Prod.ext_iff]
  rw [hfam]
  have hb' : ⇑(Pi.basisFun ℂ (Fin 2 × Fin 2)) = (fun p => Pi.single p (1 : ℂ)) := by
    funext p
    exact Pi.basisFun_apply ℂ (Fin 2 × Fin 2) p
  rw [hb'] at hb
  exact hb

/-- **A vanishing right marginal forces the zero matrix.** If the partial trace over
the second factor of a positive semidefinite two-qubit matrix has rank zero (hence
vanishes), the matrix itself has rank zero. -/
theorem rank_eq_zero_of_marginalA_rank_zero
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (h : (marginalA ρ).rank = 0) : ρ.rank = 0 := by
  have hzero : marginalA ρ = 0 := by
    by_contra hne
    have := Matrix.one_le_rank_iff_ne_zero.mpr hne
    omega
  have hmem (i j : Fin 2) :
      kronVec (basisVec i) (basisVec j) ∈ LinearMap.ker (Matrix.mulVecLin ρ) := by
    have h0 : partialTraceRight ρ *ᵥ basisVec i = 0 := by
      have h' : marginalA ρ *ᵥ basisVec i = 0 := by
        rw [hzero, Matrix.zero_mulVec]
      exact h'
    exact kronVec_mem_ker_of_partialTraceRight_eq_zero hρ h0 (basisVec j)
  have hind := linearIndependent_kronVec_basisVec_prod
  have hspan : Module.finrank ℂ
      (Submodule.span ℂ (Set.range (fun p : Fin 2 × Fin 2 =>
        kronVec (basisVec p.1) (basisVec p.2)))) = 4 := by
    rw [finrank_span_eq_card hind]
    simp [Fintype.card_prod]
  have hmono : Module.finrank ℂ
      (Submodule.span ℂ (Set.range (fun p : Fin 2 × Fin 2 =>
        kronVec (basisVec p.1) (basisVec p.2))))
      ≤ Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin ρ)) :=
    Submodule.finrank_mono (Submodule.span_le.mpr (by
      rintro z ⟨p, rfl⟩
      exact hmem p.1 p.2))
  have hle := rank_le_card_sub_of_finrank_ker_ge (M := ρ) (d := 4) (by omega)
  simpa using hle

/-- **A vanishing left marginal forces the zero matrix** (mirror of
`rank_eq_zero_of_marginalA_rank_zero`). -/
theorem rank_eq_zero_of_marginalB_rank_zero
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (h : (marginalB ρ).rank = 0) : ρ.rank = 0 := by
  have hzero : marginalB ρ = 0 := by
    by_contra hne
    have := Matrix.one_le_rank_iff_ne_zero.mpr hne
    omega
  have hmem (i j : Fin 2) :
      kronVec (basisVec i) (basisVec j) ∈ LinearMap.ker (Matrix.mulVecLin ρ) := by
    have h0 : partialTraceLeft ρ *ᵥ basisVec j = 0 := by
      have h' : marginalB ρ *ᵥ basisVec j = 0 := by
        rw [hzero, Matrix.zero_mulVec]
      exact h'
    exact kronVec_mem_ker_of_partialTraceLeft_eq_zero hρ h0 (basisVec i)
  have hind := linearIndependent_kronVec_basisVec_prod
  have hspan : Module.finrank ℂ
      (Submodule.span ℂ (Set.range (fun p : Fin 2 × Fin 2 =>
        kronVec (basisVec p.1) (basisVec p.2)))) = 4 := by
    rw [finrank_span_eq_card hind]
    simp [Fintype.card_prod]
  have hmono : Module.finrank ℂ
      (Submodule.span ℂ (Set.range (fun p : Fin 2 × Fin 2 =>
        kronVec (basisVec p.1) (basisVec p.2))))
      ≤ Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin ρ)) :=
    Submodule.finrank_mono (Submodule.span_le.mpr (by
      rintro z ⟨p, rfl⟩
      exact hmem p.1 p.2))
  have hle := rank_le_card_sub_of_finrank_ker_ge (M := ρ) (d := 4) (by omega)
  simpa using hle

/-- **The rank product inequality for two qubits.**
For a positive semidefinite two-qubit matrix,
`rank ρ ≤ rank ρ_A · rank ρ_B`. The proof splits on the two marginal ranks (each at
most `2`): a zero rank forces the zero matrix, a deficient rank supplies a kernel
vector, and `rank_le_two_of_partialTrace*_kernel`, `rank_le_one_of_both_kernels`
give the remaining bounds. -/
theorem rank_le_rank_mul_rank_twoQubit
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.PosSemidef) :
    ρ.rank ≤ (marginalA ρ).rank * (marginalB ρ).rank := by
  have hA2 : (marginalA ρ).rank ≤ 2 := by
    simpa using Matrix.rank_le_card_height (marginalA ρ)
  have hB2 : (marginalB ρ).rank ≤ 2 := by
    simpa using Matrix.rank_le_card_height (marginalB ρ)
  interval_cases hA : (marginalA ρ).rank
  · -- `rank ρ_A = 0`: the whole matrix vanishes
    have hzero := rank_eq_zero_of_marginalA_rank_zero hρ hA
    omega
  · -- `rank ρ_A = 1`
    interval_cases hB : (marginalB ρ).rank
    · have hzero := rank_eq_zero_of_marginalB_rank_zero hρ hB
      omega
    · obtain ⟨u, hu, hu0⟩ :=
        exists_ne_zero_mulVec_eq_zero_of_rank_lt_two (A := marginalA ρ) (by omega)
      obtain ⟨u', hu', hu'0⟩ :=
        exists_ne_zero_mulVec_eq_zero_of_rank_lt_two (A := marginalB ρ) (by omega)
      have hle := rank_le_one_of_both_kernels hρ hu hu0 hu' hu'0
      omega
    · obtain ⟨u, hu, hu0⟩ :=
        exists_ne_zero_mulVec_eq_zero_of_rank_lt_two (A := marginalA ρ) (by omega)
      have hle := rank_le_two_of_partialTraceRight_kernel hρ hu hu0
      omega
  · -- `rank ρ_A = 2`
    interval_cases hB : (marginalB ρ).rank
    · have hzero := rank_eq_zero_of_marginalB_rank_zero hρ hB
      omega
    · obtain ⟨u', hu', hu'0⟩ :=
        exists_ne_zero_mulVec_eq_zero_of_rank_lt_two (A := marginalB ρ) (by omega)
      have hle := rank_le_two_of_partialTraceLeft_kernel hρ hu' hu'0
      omega
    · have hle : ρ.rank ≤ 4 := by
        simpa [Fintype.card_prod] using Matrix.rank_le_card_height ρ
      omega

end RankProductInequality

/-! ### Product states and the sound no-side test

`IsProductState` is taken at the matrix level: `ρ = ρ_A ⊗ ρ_B`. It is the usual
product-state condition for a density matrix (trace one); the general predicate
`IsProductState` on state vectors already exists in `Basic.lean`, so the matrix
predicate is called `IsProductMatrix`. -/

open scoped BigOperators _root_.Matrix ComplexOrder

/-- **A two-qubit matrix is a product matrix** when it equals the Kronecker product
of its two marginals. For a density matrix this is exactly `ρ_AB = ρ_A ⊗ ρ_B`. -/
def IsProductMatrix (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  ρ = kron (marginalA ρ) (marginalB ρ)

/-- **A product matrix attains equality in the rank product.** -/
theorem rank_eq_of_isProductState {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (h : IsProductMatrix ρ) :
    ρ.rank = (marginalA ρ).rank * (marginalB ρ).rank := by
  have h' := congrArg Matrix.rank h
  rwa [rank_kron] at h'

/-- **Sound no-side test**: a strict inequality in the rank product rules out a
product state. -/
theorem not_isProductState_of_rank_lt {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (h : ρ.rank < (marginalA ρ).rank * (marginalB ρ).rank) :
    ¬ IsProductMatrix ρ := by
  intro hρ
  have := rank_eq_of_isProductState hρ
  omega

/-! ### The classical correlation counterexample -/

/-- The **classical correlation state** `diag(3/8, 1/8, 1/8, 3/8)` on two qubits
(indexed by `Fin 2 × Fin 2`). It is a genuine density matrix (positive semidefinite,
trace one) with both marginals `(1/2) • 1`. -/
def classicalCorr : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun p : Fin 2 × Fin 2 =>
    if p = (0, 0) ∨ p = (1, 1) then (3 / 8 : ℂ) else (1 / 8 : ℂ)

/-- The diagonal entries of `classicalCorr`. -/
lemma classicalCorr_apply_self (p : Fin 2 × Fin 2) :
    classicalCorr p p =
      if p = (0, 0) ∨ p = (1, 1) then (3 / 8 : ℂ) else (1 / 8 : ℂ) := by
  rw [classicalCorr, Matrix.diagonal_apply_eq]

/-- The off-diagonal entries of `classicalCorr` vanish. -/
lemma classicalCorr_apply_of_ne {p q : Fin 2 × Fin 2} (h : p ≠ q) :
    classicalCorr p q = 0 := by
  rw [classicalCorr, Matrix.diagonal_apply_ne _ h]

/-- **`classicalCorr` is positive semidefinite.** -/
theorem classicalCorr_posSemidef : classicalCorr.PosSemidef := by
  rw [classicalCorr]
  refine Matrix.PosSemidef.diagonal ?_
  intro p
  obtain ⟨a, b⟩ := p
  fin_cases a <;> fin_cases b <;> positivity

/-- **`classicalCorr` has trace one**: together with `classicalCorr_posSemidef` it is a
genuine two-qubit density matrix. -/
theorem classicalCorr_trace : Matrix.trace classicalCorr = 1 := by
  rw [classicalCorr, Matrix.trace_diagonal, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two]
  norm_num

/-- **`classicalCorr` has rank four.** -/
theorem classicalCorr_rank : classicalCorr.rank = 4 := by
  have hAll : ∀ p : Fin 2 × Fin 2,
      (if p = (0, 0) ∨ p = (1, 1) then (3 / 8 : ℂ) else (1 / 8 : ℂ)) ≠ 0 := by
    intro p
    obtain ⟨a, b⟩ := p
    fin_cases a <;> fin_cases b <;> norm_num
  rw [classicalCorr, Matrix.rank_diagonal]
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hAll)]
  simp [Fintype.card_prod]

/-- **The right marginal of `classicalCorr` is `(1/2) • 1`.** -/
lemma marginalA_classicalCorr :
    marginalA classicalCorr = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a a'
  fin_cases a <;> fin_cases a' <;>
    simp [marginalA, classicalCorr, Fin.sum_univ_two] <;> norm_num

/-- **The left marginal of `classicalCorr` is `(1/2) • 1`.** -/
lemma marginalB_classicalCorr :
    marginalB classicalCorr = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext b b'
  fin_cases b <;> fin_cases b' <;>
    simp [marginalB, classicalCorr, Fin.sum_univ_two] <;> norm_num

/-- **The right marginal of `classicalCorr` has rank two.** -/
lemma marginalA_classicalCorr_rank : (marginalA classicalCorr).rank = 2 := by
  rw [marginalA_classicalCorr,
    Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num : (1 / 2 : ℂ) ≠ 0))]
  simp

/-- **The left marginal of `classicalCorr` has rank two.** -/
lemma marginalB_classicalCorr_rank : (marginalB classicalCorr).rank = 2 := by
  rw [marginalB_classicalCorr,
    Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num : (1 / 2 : ℂ) ≠ 0))]
  simp

/-- **`classicalCorr` attains equality in the rank product**: `4 = 2 · 2`. -/
theorem classicalCorr_rank_eq :
    classicalCorr.rank =
      (marginalA classicalCorr).rank * (marginalB classicalCorr).rank := by
  rw [classicalCorr_rank, marginalA_classicalCorr_rank, marginalB_classicalCorr_rank]

/-- **`classicalCorr` is not a product matrix**: its `(0,0)` entry is `3/8`, while
the product of its marginals has entry `1/4` there. -/
theorem not_isProductState_classicalCorr : ¬ IsProductMatrix classicalCorr := by
  intro h
  have hentry := congrFun (congrFun h (0, 0)) (0, 0)
  have hleft : classicalCorr (0, 0) (0, 0) = (3 / 8 : ℂ) := by
    rw [classicalCorr_apply_self]
    norm_num
  have hright : kron (marginalA classicalCorr) (marginalB classicalCorr) (0, 0) (0, 0)
      = (1 / 4 : ℂ) := by
    rw [kron_apply, marginalA_classicalCorr, marginalB_classicalCorr]
    simp [Matrix.smul_apply]
    norm_num
  rw [hleft, hright] at hentry
  norm_num at hentry

/-! ### The assembled statement -/

/-- **P9.143.** For two-qubit matrices: the rank product inequality for positive
semidefinite matrices, the sound no-side test (strict inequality rules out a product
state), and two counterexamples to the converse of product `⇒` equality: the
Bell-diagonal `rhoHalf` (rank `4 = 2 · 2`, `Corr`) and the density matrix
`classicalCorr` (rank `4 = 2 · 2`, not a product matrix). -/
theorem rankProduct_incomplete :
    (∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.PosSemidef →
        ρ.rank ≤ (marginalA ρ).rank * (marginalB ρ).rank) ∧
      (∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        ρ.rank < (marginalA ρ).rank * (marginalB ρ).rank → ¬ IsProductMatrix ρ) ∧
      classicalCorr.PosSemidef ∧
      classicalCorr.rank = (marginalA classicalCorr).rank * (marginalB classicalCorr).rank ∧
      ¬ IsProductMatrix classicalCorr ∧
      rhoHalf.rank = (marginalA rhoHalf).rank * (marginalB rhoHalf).rank ∧
      Corr rhoHalf :=
  ⟨fun _ hρ => rank_le_rank_mul_rank_twoQubit hρ,
    fun _ h => not_isProductState_of_rank_lt h,
    classicalCorr_posSemidef, classicalCorr_rank_eq, not_isProductState_classicalCorr,
    rankProductNotComplete⟩

end
end QuantumComplexityTheory.Shallow2DBoundary
