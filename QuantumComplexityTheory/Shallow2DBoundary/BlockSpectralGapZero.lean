/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ThreeColumnBlockRankOne
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P40-1b, the block spectral gap: at most one nonzero eigenvalue, in every bond gauge

Source: `DELTA2D5-P40.md`, corollary P40-1b (block-level spectral gap) and the row "块谱 `λ₂`" of the table
of §1; inventory `P40-1b`: "块谱隙、规范无关：`λ₂ = 0` 且对任意 bond 规范成立，对列位置与 `W` 一致".

**Minimal model.** The block is `block g c hc`, the product of the transfer matrices of three consecutive
columns of the depth-3 `H, V, H` strip of `ThreeColumnBlockRankOne.lean` (16 × 16 matrices). A bond gauge
acts as `P ↦ L P R` with `L`, `R` invertible (the source's rule for a block product).

**What is proved.**

*`charpoly_vecMulVec`*: the characteristic polynomial of an outer product `a bᵀ` of two vectors on a
nonempty finite index set of size `N` is `X ^ (N - 1) * (X - ⟨b, a⟩)`. The proof writes `a bᵀ` as an
`N × 1` matrix times a `1 × N` matrix and uses `Matrix.charpoly_mul_comm'` of Mathlib. Consequently
(`countP_roots_vecMulVec_le_one`) at most one root of the characteristic polynomial is nonzero: counted
with multiplicity, there is at most one nonzero eigenvalue. This is the `λ₂ = 0` of the source.

*`block_charpoly`, `block_spectral_gap`*: for every strip, every `W` and every column position `c` with
`c + 2 < W`, the characteristic polynomial of the block is `X ^ 15 * (X - C ν)` for a number `ν`, and
every nonzero eigenvalue equals `ν`: uniform in the column position and in `W`.

*In every bond gauge.* `gauged_eq_vecMulVec`: `L P R` is again an outer product, of the nonzero vectors
`L a` and `Rᵀ b`. `gauged_charpoly`, `gauged_spectral_gap`: the statements above hold for `L P R`
whatever the invertible `L`, `R`.

**Not formalised** (outside the statement of the item). The remark of the source that in a
right-canonical gauge every column channel is unital, `P · vec(I) = vec(I)`, so that
`P = vec(I) ν†` and the three-column window replaces the bond operator by `⟨ν, X⟩ · I`: that gauge is
not constructed. A numerical probe script compares the formulas with the spectra of
explicit blocks.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.BlockSpectralGapZero

open scoped BigOperators _root_.Matrix
open Polynomial
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.ThreeColumnBlockRankOne

/-! ### The characteristic polynomial of an outer product -/

/-- The characteristic polynomial of a `1 × 1` matrix. -/
lemma charpoly_fin_one' (M : Matrix (Fin 1) (Fin 1) ℂ) : M.charpoly = X - C (M 0 0) := by
  show (Matrix.charmatrix M).det = _
  rw [Matrix.det_fin_one, Matrix.charmatrix_apply]
  simp

/-- **The characteristic polynomial of an outer product.** On a nonempty finite index set of size `N`,
`charpoly (a bᵀ) = X ^ (N - 1) * (X - ⟨b, a⟩)`. -/
theorem charpoly_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (a b : ι → ℂ) :
    (Matrix.vecMulVec a b).charpoly = X ^ (Fintype.card ι - 1) * (X - C (b ⬝ᵥ a)) := by
  have hN : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ‹Nonempty ι›
  have hd : b ⬝ᵥ a = ∑ x : ι, b x * a x := rfl
  have hAB : (Matrix.of fun (i : ι) (_ : Fin 1) => a i) * (Matrix.of fun (_ : Fin 1) (j : ι) => b j)
      = Matrix.vecMulVec a b := by
    funext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.vecMulVec_apply, Fin.sum_univ_one]
  have hBA : ((Matrix.of fun (_ : Fin 1) (j : ι) => b j) * (Matrix.of fun (i : ι) (_ : Fin 1) => a i)).charpoly
      = X - C (b ⬝ᵥ a) := by
    have h1 : (Matrix.of fun (_ : Fin 1) (j : ι) => b j) * (Matrix.of fun (i : ι) (_ : Fin 1) => a i)
        = Matrix.of fun (_ _ : Fin 1) => b ⬝ᵥ a := by
      funext k l
      have hk : k = 0 := Subsingleton.elim k 0
      have hl : l = 0 := Subsingleton.elim l 0
      subst hk
      subst hl
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [hd]
    rw [h1, charpoly_fin_one']
    simp only [Matrix.of_apply]
  have h := Matrix.charpoly_mul_comm' (Matrix.of fun (i : ι) (_ : Fin 1) => a i)
    (Matrix.of fun (_ : Fin 1) (j : ι) => b j)
  rw [hAB, hBA, Fintype.card_fin] at h
  have hpow : (X : ℂ[X]) ^ Fintype.card ι = X ^ (Fintype.card ι - 1) * X := by
    calc (X : ℂ[X]) ^ Fintype.card ι = X ^ ((Fintype.card ι - 1) + 1) := by
          rw [Nat.sub_add_cancel hN]
      _ = X ^ (Fintype.card ι - 1) * X := pow_succ X (Fintype.card ι - 1)
  have h2 : (X : ℂ[X]) ^ (Fintype.card ι - 1) * X * (X - C (b ⬝ᵥ a))
      = X * (X ^ (Fintype.card ι - 1) * (X - C (b ⬝ᵥ a))) := by ring
  rw [hpow, h2, pow_one] at h
  exact mul_left_cancel₀ (X_ne_zero : (X : ℂ[X]) ≠ 0) h

/-- No element of `n • {0}` is nonzero. -/
lemma countP_ne_zero_nsmul_singleton (n : ℕ) :
    ((n • ({0} : Multiset ℂ)).countP (fun x : ℂ => x ≠ 0)) = 0 := by
  rw [Multiset.nsmul_singleton, Multiset.countP_eq_zero]
  intro a ha
  rw [(Multiset.mem_replicate.1 ha).2]
  simp

/-- `countP` on a singleton. -/
lemma countP_ne_zero_singleton (a : ℂ) :
    (({a} : Multiset ℂ).countP (fun x : ℂ => x ≠ 0)) = if a ≠ 0 then 1 else 0 := by
  show (Multiset.countP (fun x : ℂ => x ≠ 0) (a ::ₘ 0)) = _
  rw [Multiset.countP_cons, Multiset.countP_zero, Nat.zero_add]

/-- A linear polynomial is not zero. -/
lemma X_sub_C_ne_zero (c : ℂ) : (X - C c : ℂ[X]) ≠ 0 := by
  intro h0
  have := congrArg (fun p : ℂ[X] => p.coeff 1) h0
  simp at this

/-- **At most one nonzero eigenvalue, counted with multiplicity**: at most one root of the
characteristic polynomial of `a bᵀ` is nonzero. -/
theorem countP_roots_vecMulVec_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (a b : ι → ℂ) :
    ((Matrix.vecMulVec a b).charpoly.roots).countP (fun x : ℂ => x ≠ 0) ≤ 1 := by
  rw [charpoly_vecMulVec,
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ (X_ne_zero : (X : ℂ[X]) ≠ 0)) (X_sub_C_ne_zero _)),
    Polynomial.roots_X_pow, Polynomial.roots_X_sub_C, Multiset.countP_add, countP_ne_zero_nsmul_singleton,
    Nat.zero_add, countP_ne_zero_singleton]
  split
  · norm_num
  · norm_num

/-- The count of the nonzero roots of `X ^ 15 * (X - C ν)`. -/
lemma countP_roots_X_pow_fifteen (ν : ℂ) :
    ((X ^ 15 * (X - C ν) : ℂ[X]).roots.countP (fun x : ℂ => x ≠ 0)) = if ν ≠ 0 then 1 else 0 := by
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ (X_ne_zero : (X : ℂ[X]) ≠ 0)) (X_sub_C_ne_zero ν)),
    Polynomial.roots_X_pow, Polynomial.roots_X_sub_C, Multiset.countP_add, countP_ne_zero_nsmul_singleton,
    Nat.zero_add, countP_ne_zero_singleton]

/-! ### The block -/

/-- An odd-start block is an outer product of nonzero vectors. -/
theorem block_factors_odd {W : ℕ} (g : Fin W → ColGates) (c : ℕ) (hc : c + 2 < W) (hodd : c % 2 = 1) :
    ∃ a b : OpIdx → ℂ, a ≠ 0 ∧ b ≠ 0 ∧ block g c hc = Matrix.vecMulVec a b := by
  have hb : block g c hc = blockOdd (g ⟨c, by omega⟩) (g ⟨c + 1, by omega⟩) (g ⟨c + 2, by omega⟩) := by
    unfold block
    split
    · rfl
    · next h => exact absurd hodd h
  exact ⟨ao (g ⟨c, by omega⟩), bo (g ⟨c + 1, by omega⟩) (g ⟨c + 2, by omega⟩), ao_ne_zero _,
    bo_ne_zero _ _, by rw [hb, blockOdd_eq]⟩

/-- An even-start block is an outer product of nonzero vectors. -/
theorem block_factors_even {W : ℕ} (g : Fin W → ColGates) (c : ℕ) (hc : c + 2 < W) (hodd : ¬ c % 2 = 1) :
    ∃ a b : OpIdx → ℂ, a ≠ 0 ∧ b ≠ 0 ∧ block g c hc = Matrix.vecMulVec a b := by
  have hb : block g c hc = blockEven (g ⟨c, by omega⟩) (g ⟨c + 1, by omega⟩) (g ⟨c + 2, by omega⟩) := by
    unfold block
    split
    · next h => exact absurd h hodd
    · rfl
  exact ⟨ae (g ⟨c, by omega⟩) (g ⟨c + 1, by omega⟩), be (g ⟨c + 2, by omega⟩), ae_ne_zero _ _,
    be_ne_zero _, by rw [hb, blockEven_eq]⟩

/-- **The characteristic polynomial of the block** is `X ^ 15 * (X - C ν)`, and every nonzero
eigenvalue equals `ν`; for every strip, every `W` and every column position `c` with `c + 2 < W`. -/
theorem block_charpoly {W : ℕ} (g : Fin W → ColGates) (c : ℕ) (hc : c + 2 < W) :
    ∃ ν : ℂ, (block g c hc).charpoly = X ^ 15 * (X - C ν) ∧
      ∀ v : OpIdx → ℂ, v ≠ 0 → ∀ μ : ℂ, block g c hc *ᵥ v = μ • v → μ ≠ 0 → μ = ν := by
  have hcard : Fintype.card OpIdx = 16 := by simp
  by_cases hodd : c % 2 = 1
  · obtain ⟨a, b, ha, hb, hab⟩ := block_factors_odd g c hc hodd
    refine ⟨b ⬝ᵥ a, ?_, ?_⟩
    · rw [hab, charpoly_vecMulVec, hcard]
    · intro v hv μ hμe hμ
      exact vecMulVec_eigenvalue ha hv (by rw [← hab]; exact hμe) hμ
  · obtain ⟨a, b, ha, hb, hab⟩ := block_factors_even g c hc hodd
    refine ⟨b ⬝ᵥ a, ?_, ?_⟩
    · rw [hab, charpoly_vecMulVec, hcard]
    · intro v hv μ hμe hμ
      exact vecMulVec_eigenvalue ha hv (by rw [← hab]; exact hμe) hμ

/-- **The block spectral gap (`λ₂ = 0`)**: counted with multiplicity, the block has at most one nonzero
eigenvalue. -/
theorem block_spectral_gap {W : ℕ} (g : Fin W → ColGates) (c : ℕ) (hc : c + 2 < W) :
    ((block g c hc).charpoly.roots).countP (fun x : ℂ => x ≠ 0) ≤ 1 := by
  obtain ⟨ν, hchar, -⟩ := block_charpoly g c hc
  rw [hchar, countP_roots_X_pow_fifteen]
  split
  · norm_num
  · norm_num

/-! ### In every bond gauge -/

/-- A block in a bond gauge: `L P R`. -/
def gauged {W : ℕ} (g : Fin W → ColGates) (c : ℕ) (hc : c + 2 < W)
    (L R : Matrix OpIdx OpIdx ℂ) : Matrix OpIdx OpIdx ℂ := L * block g c hc * R

/-- `L (a bᵀ) R` is the outer product of `L a` and `Rᵀ b`. -/
theorem mul_vecMulVec_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (L R : Matrix ι ι ℂ) (a b : ι → ℂ) :
    L * Matrix.vecMulVec a b * R = Matrix.vecMulVec (L *ᵥ a) (Matrix.transpose R *ᵥ b) := by
  funext i j
  calc (L * Matrix.vecMulVec a b * R) i j
      = ∑ m : ι, ∑ n : ι, L i n * (a n * b m) * R m j := by
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_mul]
    _ = ∑ k : ι, ∑ l : ι, L i k * (a k * b l) * R l j := Finset.sum_comm
    _ = (∑ k : ι, L i k * a k) * (∑ l : ι, R l j * b l) := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    _ = (Matrix.vecMulVec (L *ᵥ a) (Matrix.transpose R *ᵥ b)) i j := by
        simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- A nonzero vector stays nonzero under an invertible matrix. -/
lemma mulVec_ne_zero_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℂ}
    (hL : IsUnit L.det) {a : ι → ℂ} (ha : a ≠ 0) : L *ᵥ a ≠ 0 := by
  intro h0
  apply ha
  have h1 : L⁻¹ *ᵥ (L *ᵥ a) = (L⁻¹ * L) *ᵥ a := Matrix.mulVec_mulVec _ _ _
  rw [h0, Matrix.mulVec_zero, Matrix.nonsing_inv_mul L hL, Matrix.one_mulVec] at h1
  exact h1.symm

/-- **A block in any bond gauge is again an outer product of nonzero vectors.** -/
theorem gauged_eq_vecMulVec {W : ℕ} (g : Fin W → ColGates) (c : ℕ) (hc : c + 2 < W)
    {L R : Matrix OpIdx OpIdx ℂ} (hL : IsUnit L.det) (hR : IsUnit R.det) :
    ∃ a b : OpIdx → ℂ, a ≠ 0 ∧ b ≠ 0 ∧ gauged g c hc L R = Matrix.vecMulVec a b := by
  have hRT : IsUnit (Matrix.transpose R).det := by rw [Matrix.det_transpose]; exact hR
  by_cases hodd : c % 2 = 1
  · obtain ⟨a, b, ha, hb, hab⟩ := block_factors_odd g c hc hodd
    exact ⟨L *ᵥ a, Matrix.transpose R *ᵥ b, mulVec_ne_zero_of_isUnit hL ha,
      mulVec_ne_zero_of_isUnit hRT hb, by rw [gauged, hab, mul_vecMulVec_mul]⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := block_factors_even g c hc hodd
    exact ⟨L *ᵥ a, Matrix.transpose R *ᵥ b, mulVec_ne_zero_of_isUnit hL ha,
      mulVec_ne_zero_of_isUnit hRT hb, by rw [gauged, hab, mul_vecMulVec_mul]⟩

/-- **In every bond gauge**: the characteristic polynomial of `L P R` is `X ^ 15 * (X - C ν)` and every
nonzero eigenvalue equals `ν`. -/
theorem gauged_charpoly {W : ℕ} (g : Fin W → ColGates) (c : ℕ) (hc : c + 2 < W)
    {L R : Matrix OpIdx OpIdx ℂ} (hL : IsUnit L.det) (hR : IsUnit R.det) :
    ∃ ν : ℂ, (gauged g c hc L R).charpoly = X ^ 15 * (X - C ν) ∧
      ∀ v : OpIdx → ℂ, v ≠ 0 → ∀ μ : ℂ, gauged g c hc L R *ᵥ v = μ • v → μ ≠ 0 → μ = ν := by
  have hcard : Fintype.card OpIdx = 16 := by simp
  have hpos : 0 < Fintype.card OpIdx := Fintype.card_pos_iff.2 ⟨(0, 0), (0, 0)⟩
  obtain ⟨a, b, ha, hb, hab⟩ := gauged_eq_vecMulVec g c hc hL hR
  refine ⟨b ⬝ᵥ a, ?_, ?_⟩
  · rw [hab, charpoly_vecMulVec, hcard]
  · intro v hv μ hμe hμ
    exact vecMulVec_eigenvalue ha hv (by rw [← hab]; exact hμe) hμ

/-- **The block spectral gap in every bond gauge**: `L P R` has at most one nonzero eigenvalue, counted
with multiplicity. -/
theorem gauged_spectral_gap {W : ℕ} (g : Fin W → ColGates) (c : ℕ) (hc : c + 2 < W)
    {L R : Matrix OpIdx OpIdx ℂ} (hL : IsUnit L.det) (hR : IsUnit R.det) :
    ((gauged g c hc L R).charpoly.roots).countP (fun x : ℂ => x ≠ 0) ≤ 1 := by
  obtain ⟨ν, hchar, -⟩ := gauged_charpoly g c hc hL hR
  rw [hchar, countP_roots_X_pow_fifteen]
  split
  · norm_num
  · norm_num

end QuantumComplexityTheory.Shallow2DBoundary.BlockSpectralGapZero
