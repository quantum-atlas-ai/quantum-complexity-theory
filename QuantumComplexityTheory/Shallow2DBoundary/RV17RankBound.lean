/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.FrontierCeiling

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The rank bound of Riazanov–Vyalyi

Source: `DELTA2D-P25.md`, §2.1, lemma P25-1 (inventory label P25-1, P9.74). Class D: the literature theorem is
recorded as a hypothesis and not proved.

**The theorem (arXiv:1704.06507, Theorem 4.1).** For the joint distribution matrix `P` of two discrete
variables, `I(X : Y) ≤ log (rank_ℝ P)`, with the ordinary real rank, not the nonnegative rank
(`RV17`, a hypothesis). The proof of the paper eliminates linearly dependent rows while keeping nonnegativity
and the column marginals, choosing in each direction an endpoint that does not decrease the mutual
information, until only `rank P` nonzero rows remain.

**Definitions.** A joint distribution (`Joint`: nonnegative, total mass one), the Shannon entropy with the
convention `0 log 0 = 0` (`H`), the marginals (`rowMarg`, `colMarg`, `flat`) and the mutual information
`H(X) + H(Y) - H(X, Y)` (`MI`).

**Elementary facts proved here.**
* The rank of a joint distribution is positive and at most `min m n`, so the bound never exceeds
  `log (min m n)` (`rank_pos`, `rank_le_min`, `rv17_le_log_min`).
* A product of two distributions (independent variables) has rank at most one (`rank_prod`), so the bound gives
  `I ≤ 0` there.
* A matrix that is a sum of `D` matrices of rank one has rank at most `D` (`rank_sum_rank_one_le`): this is
  the step of lemma P25-1′ that turns a bond dimension `D` into a rank bound (the item P9.75).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.RV17RankBound

open scoped _root_.Matrix BigOperators

noncomputable section

/-- A joint distribution matrix on `m × n`: nonnegative entries, total mass one. -/
structure Joint (m n : Type) [Fintype m] [Fintype n] where
  /-- the matrix -/
  P : Matrix m n ℝ
  /-- nonnegative entries -/
  nonneg : ∀ i j, 0 ≤ P i j
  /-- total mass one -/
  sum_one : ∑ i, ∑ j, P i j = 1

/-- The Shannon entropy of a finite distribution, with the convention `0 log 0 = 0`. -/
def H {k : Type} [Fintype k] (p : k → ℝ) : ℝ := -∑ x, if p x = 0 then 0 else p x * Real.log (p x)

/-- The row marginal. -/
def rowMarg {m n : Type} [Fintype m] [Fintype n] (P : Matrix m n ℝ) : m → ℝ := fun i => ∑ j, P i j

/-- The column marginal. -/
def colMarg {m n : Type} [Fintype m] [Fintype n] (P : Matrix m n ℝ) : n → ℝ := fun j => ∑ i, P i j

/-- The joint distribution as one distribution on the product. -/
def flat {m n : Type} [Fintype m] [Fintype n] (P : Matrix m n ℝ) : m × n → ℝ := fun p => P p.1 p.2

/-- The mutual information of the two coordinates: `H(X) + H(Y) - H(X, Y)`. -/
def MI {m n : Type} [Fintype m] [Fintype n] (P : Matrix m n ℝ) : ℝ := H (rowMarg P) + H (colMarg P) - H (flat P)

/-- **Riazanov–Vyalyi, Theorem 4.1 (arXiv:1704.06507), recorded as a hypothesis (class D).** For the joint
distribution of two discrete variables the mutual information is at most the logarithm of the (real) rank. -/
def RV17 : Prop :=
  ∀ (m n : ℕ) (J : Joint (Fin m) (Fin n)), MI J.P ≤ Real.log (Matrix.rank J.P)

/-! ### 1. Elementary bounds on the rank of a joint distribution -/

/-- A joint distribution is not the zero matrix. -/
lemma ne_zero {m n : Type} [Fintype m] [Fintype n] (J : Joint m n) : J.P ≠ 0 := by
  intro h
  have h1 := J.sum_one
  rw [h] at h1
  simp at h1

/-- A matrix whose linear map is zero is the zero matrix. -/
lemma eq_zero_of_mulVecLin_eq_zero {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    {M : Matrix m n ℝ} (h : M.mulVecLin = 0) : M = 0 := by
  ext i j
  have h1 := congrFun (congrArg (fun f => f (Pi.single j 1)) h) i
  simp [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Pi.single_apply] at h1
  exact h1

/-- **The rank of a joint distribution is positive.** -/
lemma rank_pos {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (J : Joint m n) :
    0 < Matrix.rank J.P := by
  by_contra h
  have h0 : Matrix.rank J.P = 0 := le_antisymm (by omega) (Nat.zero_le _)
  rw [show Matrix.rank J.P = Module.finrank ℝ (LinearMap.range J.P.mulVecLin) from rfl,
    Submodule.finrank_eq_zero] at h0
  have h1 : J.P.mulVecLin = 0 := by
    apply LinearMap.ext
    intro x
    have hx : J.P.mulVecLin x ∈ LinearMap.range J.P.mulVecLin := LinearMap.mem_range_self _ x
    rw [h0] at hx
    simpa using hx
  exact ne_zero J (eq_zero_of_mulVecLin_eq_zero h1)

/-- **The rank is at most the smaller of the two sizes.** -/
lemma rank_le_min (m n : ℕ) (P : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.rank P ≤ min m n :=
  le_min (by simpa using Matrix.rank_le_card_height P) (by simpa using Matrix.rank_le_card_width P)

/-- **The bound of RV17 never exceeds `log (min m n)`.** -/
theorem rv17_le_log_min (hrv : RV17) (m n : ℕ) (J : Joint (Fin m) (Fin n)) :
    MI J.P ≤ Real.log (min m n : ℕ) :=
  le_trans (hrv m n J) (Real.log_le_log (Nat.cast_pos.2 (rank_pos J)) (by exact_mod_cast rank_le_min m n J.P))

/-- **A product of two distributions has rank at most one**, so the bound gives `I ≤ 0` there. -/
theorem rank_prod {k l : Type} [Fintype k] [Fintype l] (p : k → ℝ) (q : l → ℝ) :
    Matrix.rank (Matrix.of fun i j => p i * q j) ≤ 1 := by
  have h : (Matrix.of fun i j => p i * q j) =
      (Matrix.of fun i (_ : Fin 1) => p i) * (Matrix.of fun (_ : Fin 1) j => q j) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h]
  refine le_trans (Matrix.rank_mul_le_left _ _) ?_
  simpa using Matrix.rank_le_card_width (Matrix.of fun (i : k) (_ : Fin 1) => p i)

/-! ### 2. A sum of `D` rank-one matrices has rank at most `D` -/

/-- **A sum of `D` matrices of rank one has rank at most `D`**: the linear-algebra step of lemma P25-1′ (a
matrix-product decomposition with bond dimension `D` gives a rank bound `D` after conditioning). -/
theorem rank_sum_rank_one_le {m n : Type} [Fintype m] [Fintype n] (D : ℕ) (u : Fin D → m → ℝ)
    (v : Fin D → n → ℝ) :
    Matrix.rank (Matrix.of fun i j => ∑ s, u s i * v s j) ≤ D := by
  have h : (Matrix.of fun i j => ∑ s, u s i * v s j) =
      (Matrix.of fun i s => u s i) * (Matrix.of fun s j => v s j) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h]
  refine le_trans (Matrix.rank_mul_le_left _ _) ?_
  simpa using Matrix.rank_le_card_width (Matrix.of fun (i : m) (s : Fin D) => u s i)

end

end QuantumComplexityTheory.Shallow2DBoundary.RV17RankBound
