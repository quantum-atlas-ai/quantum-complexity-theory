import QuantumComplexityTheory.Shallow2DBoundary.RankProductIncomplete

set_option autoImplicit false

/-!

The exact trace-one Bell mixture from the original two-qubit example saturates the marginal
rank bound and is correlated. The separate cross-term example shows the role of positivity.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped BigOperators Matrix ComplexOrder

lemma bellProj_trace : bellProj.trace = (2 : ℂ) := by
  simp [Matrix.trace, bellProj, Matrix.vecMulVec_apply, bellVec, Fintype.sum_prod_type]

/-! ### The counterexample matrix -/

/-- The two-qubit matrix `ρ = (1/2) • (1/4 • 1) + (1/2) • |Φ⁺⟩⟨Φ⁺|`, written with the
unnormalised Bell vector, i.e. `ρ_ε` of P9.143 at `ε = 1/2`. -/
def rhoHalfTraceOne : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • ((1 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) +
    (1 / 2 : ℂ) • ((1 / 2 : ℂ) • bellProj)

/-- The normal form `(1/8) • 1 + (1/4) • bellProj` of `rhoHalfTraceOne`. -/
lemma rhoHalfTraceOne_eq :
    rhoHalfTraceOne = (1 / 8 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
      (1 / 4 : ℂ) • bellProj := by
  rw [rhoHalfTraceOne, smul_smul, smul_smul]
  norm_num

/-- The explicit inverse of `rhoHalfTraceOne`. -/
def rhoHalfTraceOneInv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (8 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) + (-(16 / 5) : ℂ) • bellProj

/-- **`rhoHalfTraceOne` is a unit**: its explicit inverse `rhoHalfTraceOneInv` satisfies
`rhoHalfTraceOne * rhoHalfTraceOneInv = 1`. -/
lemma rhoHalfTraceOne_mul_inv : rhoHalfTraceOne * rhoHalfTraceOneInv = 1 := by
  rw [rhoHalfTraceOne_eq, rhoHalfTraceOneInv]
  rw [smul_one_add_smul_mul bellProj 2 (1 / 8) (1 / 4) 8 (-(16 / 5)) bellProj_mul_self]
  norm_num

lemma rhoHalfTraceOne_rank : rhoHalfTraceOne.rank = 4 := by
  have hunit : IsUnit rhoHalfTraceOne := isUnit_iff_exists_inv.mpr ⟨rhoHalfTraceOneInv, rhoHalfTraceOne_mul_inv⟩
  rw [Matrix.rank_of_isUnit _ hunit]
  simp [Fintype.card_prod]

lemma rhoHalfTraceOne_trace : rhoHalfTraceOne.trace = 1 := by
  rw [rhoHalfTraceOne_eq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
    bellProj_trace]
  norm_num

/-- The trace-one Bell mixture is a positive semidefinite matrix. -/
theorem rhoHalfTraceOne_posSemidef : rhoHalfTraceOne.PosSemidef := by
  rw [rhoHalfTraceOne_eq]
  have hstar : star bellVec = bellVec := by
    funext p
    simp only [Pi.star_apply, bellVec]
    split_ifs <;> simp
  have hbell : bellProj.PosSemidef := by
    simpa only [bellProj, hstar] using Matrix.posSemidef_vecMulVec_self_star bellVec
  exact (Matrix.PosSemidef.one.smul (by norm_num [Complex.nonneg_iff] : 0 ≤ (1 / 8 : ℂ))).add
    (hbell.smul (by norm_num [Complex.nonneg_iff] : 0 ≤ (1 / 4 : ℂ)))

/-- **Realignment exchanges the two coefficients**: `realign rhoHalfTraceOne = (1/4) • 1 +
(1/8) • bellProj`. -/
lemma realign_rhoHalfTraceOne :
    realign rhoHalfTraceOne = (1 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
      (1 / 8 : ℂ) • bellProj := by
  rw [rhoHalfTraceOne_eq, realign_add, realign_smul, realign_smul, realign_one, realign_bellProj]
  module

/-- The explicit inverse of `realign rhoHalfTraceOne`. -/
def realignRhoHalfTraceOneInv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) + (-1 : ℂ) • bellProj

lemma realign_rhoHalfTraceOne_mul_inv : realign rhoHalfTraceOne * realignRhoHalfTraceOneInv = 1 := by
  rw [realign_rhoHalfTraceOne, realignRhoHalfTraceOneInv]
  rw [smul_one_add_smul_mul bellProj 2 (1 / 4) (1 / 8) 4 (-1) bellProj_mul_self]
  norm_num

lemma realign_rhoHalfTraceOne_rank : (realign rhoHalfTraceOne).rank = 4 := by
  have hunit : IsUnit (realign rhoHalfTraceOne) :=
    isUnit_iff_exists_inv.mpr ⟨realignRhoHalfTraceOneInv, realign_rhoHalfTraceOne_mul_inv⟩
  rw [Matrix.rank_of_isUnit _ hunit]
  simp [Fintype.card_prod]

lemma marginalA_rhoHalfTraceOne :
    marginalA rhoHalfTraceOne = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a a'
  fin_cases a <;> fin_cases a' <;>
    simp [marginalA, rhoHalfTraceOne_eq, bellProj, Matrix.vecMulVec_apply, bellVec,
      Fin.sum_univ_two] <;> norm_num

lemma marginalB_rhoHalfTraceOne :
    marginalB rhoHalfTraceOne = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext b b'
  fin_cases b <;> fin_cases b' <;>
    simp [marginalB, rhoHalfTraceOne_eq, bellProj, Matrix.vecMulVec_apply, bellVec,
      Fin.sum_univ_two] <;> norm_num

lemma marginalA_rank_rhoHalfTraceOne : (marginalA rhoHalfTraceOne).rank = 2 := by
  rw [marginalA_rhoHalfTraceOne,
    Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num : (1 / 2 : ℂ) ≠ 0))]
  simp

lemma marginalB_rank_rhoHalfTraceOne : (marginalB rhoHalfTraceOne).rank = 2 := by
  rw [marginalB_rhoHalfTraceOne,
    Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num : (1 / 2 : ℂ) ≠ 0))]
  simp

/-! ### The counterexample -/

/-- **P9.143, counterexample half.** The naive rank-product criterion reaches its maximal
value `rank ρ_A * rank ρ_B = 2 * 2 = 4 = rank ρ_AB`, yet `ρ_AB` is correlated: it is not a
single Kronecker product. Hence equality in the rank-product inequality does not imply a
product state, and the criterion is incomplete. -/
theorem rankProductNotComplete_rhoHalfTraceOne :
    rhoHalfTraceOne.rank = (marginalA rhoHalfTraceOne).rank * (marginalB rhoHalfTraceOne).rank ∧ Corr rhoHalfTraceOne := by
  refine ⟨?_, ?_⟩
  · rw [rhoHalfTraceOne_rank, marginalA_rank_rhoHalfTraceOne, marginalB_rank_rhoHalfTraceOne]
  · rw [corr_iff_two_le_rank_realign, realign_rhoHalfTraceOne_rank]
    norm_num

private theorem matrix_eq_zero_of_rank_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (h : M.rank = 0) : M = 0 := by
  have hbot : LinearMap.range (Matrix.mulVecLin M) = ⊥ := (Submodule.finrank_eq_zero).mp h
  have hzero : Matrix.mulVecLin M = 0 := LinearMap.range_eq_bot.mp hbot
  ext i j
  have hpt := LinearMap.congr_fun hzero (Pi.single j 1)
  have := congrFun hpt i
  simpa [Matrix.mulVec_single_one] using this

/-- **Positivity cannot be dropped.** The cross matrix
`|01⟩⟨10| + |10⟩⟨01|`, i.e. the matrix whose only nonzero entries are at
`((0,1),(1,0))` and `((1,0),(0,1))`. -/
def crossTerm : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun p q =>
  if (p = (0, 1) ∧ q = (1, 0)) ∨ (p = (1, 0) ∧ q = (0, 1)) then 1 else 0

lemma partialTraceRight_crossTerm : partialTraceRight crossTerm = 0 := by
  ext a a'
  rw [partialTraceRight_apply, Matrix.zero_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases a' <;> simp [crossTerm]

lemma partialTraceLeft_crossTerm : partialTraceLeft crossTerm = 0 := by
  ext b b'
  rw [partialTraceLeft_apply, Matrix.zero_apply, Fin.sum_univ_two]
  fin_cases b <;> fin_cases b' <;> simp [crossTerm]

lemma crossTerm_ne_zero : crossTerm ≠ 0 := by
  intro h
  have hpt := congrFun (congrFun h (0, 1)) (1, 0)
  simp [crossTerm] at hpt

/-- **The rank inequality fails without positive semidefiniteness.** For the cross
matrix both partial traces vanish, so the right-hand side is `0`, while the
matrix itself is nonzero and hence of positive rank. -/
theorem rank_product_fails_without_positivity :
    ∃ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (partialTraceRight M).rank * (partialTraceLeft M).rank < M.rank := by
  refine ⟨crossTerm, ?_⟩
  rw [partialTraceRight_crossTerm, partialTraceLeft_crossTerm]
  simp only [Matrix.rank_zero, mul_zero]
  have hne : crossTerm.rank ≠ 0 :=
    fun h => crossTerm_ne_zero (matrix_eq_zero_of_rank_eq_zero h)
  omega


/-- A finite matrix equal to the Kronecker product of its marginals saturates the rank bound. -/
theorem rank_eq_of_partialTrace_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {ρ : Matrix (ι × κ) (ι × κ) ℂ}
    (h : ρ = kron (partialTraceRight ρ) (partialTraceLeft ρ)) :
    ρ.rank = (partialTraceRight ρ).rank * (partialTraceLeft ρ).rank := by
  have ranks := congrArg Matrix.rank h
  rwa [rank_kron] at ranks

end

end QuantumComplexityTheory.Shallow2DBoundary
