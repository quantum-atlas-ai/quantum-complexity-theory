import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.MinorCriterion
import QuantumComplexityTheory.Shallow2DBoundary.SingleCrossing

/-!

# The single-edge kernel is a `2 × 2` Hadamard: ranks of its sub-blocks

Source: the research draft
theorem P9.135 (inventory row `P9.135`, source P34-4), **first step only**.

P9.135 claims the exact cut rank `rank B_S = 2 ^ free(M)` for a cut crossed by a
single `CZ` layer `M` (a matching). The full formula is not proved in this file.
What is proved here is its **single-edge kernel-rank component**:

* `H2 : Matrix (Fin 2) (Fin 2) ℂ` is the (unnormalised) `CZ` kernel
  `!![1, 1; 1, -1]`, and `bitToFin2 : Bool → Fin 2` (`false ↦ 0`, `true ↦ 1`) is
  the order-preserving relabelling that turns the `Bool`-indexed kernel
  `SingleCrossing.czKernel` into `H2`:
  `czKernel a b = H2 (bitToFin2 a) (bitToFin2 b)`.
* `h2Minor P Q = H2.submatrix (fun p : ↥P => p.1) (fun q : ↥Q => q.1)` is the
  kernel restricted to the supports `P × Q`, with `P, Q ⊆ {0, 1}`.
* **Pinning one side.** If `P.card = 1` (and `Q` is nonempty), or `Q.card = 1`
  (and `P` is nonempty), the restricted block has rank `1`: a single row or
  column of the Hadamard remains, and the block is an outer product of two
  nonzero vectors.
* **Freeing both sides.** If `P.card = 2` and `Q.card = 2`, the block is the
  whole `2 × 2` Hadamard and has rank `2` (`H2.rank = 2`, `H2.det = -2`).
* Umbrella: with `P`, `Q` nonempty,
  `(h2Minor P Q).rank = if P.card = 2 ∧ Q.card = 2 then 2 else 1`.
  The concrete cases `P = {0}`, `Q = {0, 1}` and `P = Q = {0, 1}` are recorded
  separately.

This is **not** P9.135. In particular nothing here is about a cut matrix `B_S`,
the tensor product of the kernels over the edges of a matching, the rank-one
product state below the crossing layer, or the exponent `2 ^ free(M)`. The
tensor-product step over a whole matching already lives in
`SingleCrossing.lean` (`tensorSupp_rank`); the `Bool`-indexed version of the
per-block statement below is `SingleCrossing.czBlock_rank`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped Matrix

noncomputable section

/-! ## 1. The `2 × 2` Hadamard kernel -/

/-- The (unnormalised) `CZ` kernel on one edge: `!![1, 1; 1, -1]`. -/
def H2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]

/-- The order-preserving relabelling of the two values of a bit:
`false ↦ 0`, `true ↦ 1`. -/
def bitToFin2 : Bool → Fin 2
  | false => 0
  | true => 1

@[simp] lemma bitToFin2_false : bitToFin2 false = 0 := rfl

@[simp] lemma bitToFin2_true : bitToFin2 true = 1 := rfl

lemma bitToFin2_injective : Function.Injective bitToFin2 := by
  intro a b h
  cases a <;> cases b <;> simp_all

lemma bitToFin2_surjective : Function.Surjective bitToFin2 := by
  intro i
  fin_cases i
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- **The `Bool`-indexed `CZ` kernel is the `2 × 2` Hadamard.** -/
theorem czKernel_eq_H2 (a b : Bool) :
    czKernel a b = H2 (bitToFin2 a) (bitToFin2 b) := by
  cases a <;> cases b <;> norm_num [czKernel, H2, bitToFin2]

@[simp] lemma H2_zero_zero : H2 0 0 = (1 : ℂ) := by norm_num [H2]

@[simp] lemma H2_zero_one : H2 0 1 = (1 : ℂ) := by norm_num [H2]

@[simp] lemma H2_one_zero : H2 1 0 = (1 : ℂ) := by norm_num [H2]

@[simp] lemma H2_one_one : H2 1 1 = (-1 : ℂ) := by norm_num [H2]

/-- Every entry of the kernel is nonzero. -/
lemma H2_apply_ne_zero (i j : Fin 2) : H2 i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> norm_num

/-- The determinant of the kernel is `-2`, so the whole block is invertible. -/
lemma H2_det : H2.det = (-2 : ℂ) := by
  rw [Matrix.det_fin_two]
  norm_num

/-- **The full `2 × 2` kernel has rank two.** -/
theorem H2_rank : H2.rank = 2 := by
  have hle : H2.rank ≤ 2 := by
    simpa using Matrix.rank_le_card_width H2
  have hnot : ¬ H2.rank ≤ 1 := by
    intro h
    have hminor := (rank_le_one_iff_minor_fin2 H2).mp h
    norm_num at hminor
  omega

/-! ## 2. Restriction to the supports `P × Q` -/

/-- The `CZ` kernel restricted to the supports `P × Q`, with `P, Q ⊆ {0, 1}`. -/
def h2Minor (P Q : Finset (Fin 2)) : Matrix ↥P ↥Q ℂ :=
  H2.submatrix (fun p : ↥P => p.1) (fun q : ↥Q => q.1)

@[simp] lemma h2Minor_apply (P Q : Finset (Fin 2)) (p : ↥P) (q : ↥Q) :
    h2Minor P Q p q = H2 p.1 q.1 := rfl

/-- The order-isomorphism `↥univ ≃ Fin 2` given by the value of the subtype. -/
def univFinTwoEquiv : ↥(Finset.univ : Finset (Fin 2)) ≃ Fin 2 where
  toFun p := p.1
  invFun i := ⟨i, Finset.mem_univ i⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-! ## 3. Pinning one side gives rank one -/

/-- **A pinned left support gives rank one.**  With `P` a singleton and `Q`
nonempty, the restricted block is one row of the Hadamard. -/
theorem h2Minor_rank_eq_one_of_card_left (P Q : Finset (Fin 2))
    (hP : P.card = 1) (hQ : Q.Nonempty) : (h2Minor P Q).rank = 1 := by
  classical
  obtain ⟨p₀, rfl⟩ := Finset.card_eq_one.mp hP
  let p₁ : ↥({p₀} : Finset (Fin 2)) := ⟨p₀, Finset.mem_singleton_self p₀⟩
  have hmat : h2Minor {p₀} Q =
      Matrix.vecMulVec (fun _ : ↥({p₀} : Finset (Fin 2)) => (1 : ℂ))
        (fun q : ↥Q => H2 p₀ q.1) := by
    ext x y
    rw [Matrix.vecMulVec_apply, h2Minor_apply]
    have hx : x = p₁ := Subtype.ext (Finset.mem_singleton.mp x.2)
    rw [hx]
    simp [p₁]
  rw [hmat, rank_vecMulVec_eq_one]
  · intro h
    exact one_ne_zero (congrFun h p₁)
  · intro h
    obtain ⟨q, hq⟩ := hQ
    exact H2_apply_ne_zero p₀ q (congrFun h ⟨q, hq⟩)

/-- **A pinned right support gives rank one.**  With `Q` a singleton and `P`
nonempty, the restricted block is one column of the Hadamard. -/
theorem h2Minor_rank_eq_one_of_card_right (P Q : Finset (Fin 2))
    (hQ : Q.card = 1) (hP : P.Nonempty) : (h2Minor P Q).rank = 1 := by
  classical
  obtain ⟨q₀, rfl⟩ := Finset.card_eq_one.mp hQ
  let q₁ : ↥({q₀} : Finset (Fin 2)) := ⟨q₀, Finset.mem_singleton_self q₀⟩
  have hmat : h2Minor P {q₀} =
      Matrix.vecMulVec (fun p : ↥P => H2 p.1 q₀)
        (fun _ : ↥({q₀} : Finset (Fin 2)) => (1 : ℂ)) := by
    ext x y
    rw [Matrix.vecMulVec_apply, h2Minor_apply]
    have hy : y = q₁ := Subtype.ext (Finset.mem_singleton.mp y.2)
    rw [hy]
    simp [q₁]
  rw [hmat, rank_vecMulVec_eq_one]
  · intro h
    obtain ⟨p, hp⟩ := hP
    exact H2_apply_ne_zero p q₀ (congrFun h ⟨p, hp⟩)
  · intro h
    exact one_ne_zero (congrFun h q₁)

/-! ## 4. Freeing both sides gives rank two -/

/-- **Both supports free gives rank two.**  With `P.card = Q.card = 2` the
restricted block is the whole Hadamard. -/
theorem h2Minor_rank_eq_two (P Q : Finset (Fin 2))
    (hP : P.card = 2) (hQ : Q.card = 2) : (h2Minor P Q).rank = 2 := by
  classical
  have hPuniv : P = Finset.univ := Finset.eq_univ_of_card P (by simpa using hP)
  have hQuniv : Q = Finset.univ := Finset.eq_univ_of_card Q (by simpa using hQ)
  subst hPuniv hQuniv
  have hblock : h2Minor Finset.univ Finset.univ =
      Matrix.reindex univFinTwoEquiv.symm univFinTwoEquiv.symm H2 := by
    ext x y
    rfl
  rw [hblock, Matrix.rank_reindex, H2_rank]

/-! ## 5. The combined statement and the requested examples -/

/-- **The rank of a restricted `CZ` block.**  With both supports nonempty (each
a subset of `{0, 1}`), the block has rank two exactly when both sides are free,
and rank one otherwise. -/
theorem h2Minor_rank (P Q : Finset (Fin 2)) (hP : P.Nonempty) (hQ : Q.Nonempty) :
    (h2Minor P Q).rank = if P.card = 2 ∧ Q.card = 2 then 2 else 1 := by
  classical
  have hPle : P.card ≤ 2 := by
    simpa using Finset.card_le_card (Finset.subset_univ P)
  have hQle : Q.card ≤ 2 := by
    simpa using Finset.card_le_card (Finset.subset_univ Q)
  have hPpos : 0 < P.card := Finset.card_pos.mpr hP
  have hQpos : 0 < Q.card := Finset.card_pos.mpr hQ
  by_cases hcase : P.card = 2 ∧ Q.card = 2
  · rw [ite_eq_left hcase]
    exact h2Minor_rank_eq_two P Q hcase.1 hcase.2
  · rw [ite_eq_right hcase]
    have hone : P.card = 1 ∨ Q.card = 1 := by
      by_contra h
      push Not at h
      exact hcase ⟨by omega, by omega⟩
    rcases hone with hP1 | hQ1
    · exact h2Minor_rank_eq_one_of_card_left P Q hP1 hQ
    · exact h2Minor_rank_eq_one_of_card_right P Q hQ1 hP

/-- Example: `P = {0}` pinned, `Q = {0, 1}` free — rank one. -/
theorem h2Minor_rank_left_singleton_pair :
    (h2Minor {0} {0, 1}).rank = 1 := by
  simpa using h2Minor_rank_eq_one_of_card_left {0} {0, 1} (by simp) (by simp)

/-- Example: both supports pinned at different values — rank one. -/
theorem h2Minor_rank_singletons :
    (h2Minor {0} {1}).rank = 1 := by
  simpa using h2Minor_rank_eq_one_of_card_right {0} {1} (by simp) (by simp)

/-- Example: `P = Q = {0, 1}` — the whole Hadamard, rank two. -/
theorem h2Minor_rank_pair_pair :
    (h2Minor {0, 1} {0, 1}).rank = 2 := by
  simpa using h2Minor_rank_eq_two {0, 1} {0, 1} (by simp) (by simp)

end

end QuantumComplexityTheory.Shallow2DBoundary
