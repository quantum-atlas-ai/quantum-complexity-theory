import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.MinorCriterion

/-!

# Local rank certificates are strictly weaker than the cut rank (P9.61)

Source: the research draft
§9.29.3 (proposition P9.61, originally P23-2), inventory row `P9.61`.

The row states: there is a four-qubit state `ψ` and a cut such that
`rank(B_S) = 2` while every single-qubit marginal `C_{i,j}` (`i ∈ S`, `j ∈ Sᶜ`)
has rank one, so that the minimal region width
`t = min {|A| + |B| : rank C_{A,B} ≥ 2}` equals `3`.

The construction is the one in the source document, on the cut
`S = {0,1}`, `Sᶜ = {2,3}`:

* `u₁ = (|00⟩ + |11⟩)/√2`, `u₂ = (|01⟩ + |10⟩)/√2` on `S`;
* `v₁ = (|00⟩ + |11⟩)/√2`, `v₂ = (|01⟩ − |10⟩)/√2` on `Sᶜ`;
* `ψ ∝ u₁ ⊗ v₁ + u₂ ⊗ v₂`, normalised by `2^{-3/2}`.

Proved here:

* `localState` — the explicit amplitude function of `ψ`;
* `cutMatrixLocalInsufficiency` — the cut matrix `B_S`, indexed by assignments
  `Fin 2 × Fin 2` on `S` and on `Sᶜ` (via `cutAssign`);
* `rank_cutMatrix_eq_two` — `rank B_S = 2`, with the upper bound from the
  explicit rank-two factorisation `rowSelector * rowValues` (the rows of `B_S`
  only depend on whether the two `S`-bits agree) and the lower bound from the
  nonzero `2 × 2` minor at rows `a = (0,0), (0,1)` and columns `b = (0,0), (0,1)`;
* `qubitMarginal` / `C` — the single-qubit marginal on qubits `i` and `j`, a
  `2 × 2` matrix obtained by summing the remaining two bits;
* `C_zero_two`, `C_zero_three`, `C_one_two`, `C_one_three` — the entries of the
  four `S`–`Sᶜ` single-qubit marginals, and `rank_C_*` — their rank is one;
* `regionWitness` — the marginal with `A = {0,1}`, `B = {2}` (summing qubit `3`),
  whose rank is two (`rank_regionWitness`);
* `leftOnlyMarginal` / `rightOnlyMarginal` — the marginals with one side empty,
  of rank at most one for dimension reasons;
* `minimalRegionWidth` and `minimalRegionWidth_eq_three` — the `t = 3` package:
  every region pair with `|A| + |B| ≤ 2` has marginal rank at most one, while one
  pair with `|A| + |B| = 3` has rank two.

Scope. Everything is about the single explicit four-qubit state of the source
document. This file does not define a general region-marginal interface
`↥A → Bool`-indexed for arbitrary `A`, `B`: the `|A| + |B| ≤ 2` upper bound is
formalised as a case split (one side empty, or `1 + 1`), as recorded in the
accompanying `README.md`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open Matrix

noncomputable section

/-! ### The state and the cut matrix -/

/-- The amplitude factor `2^{-3/2} = 1/(2√2)` of the normalised state. -/
def amp4 : ℂ := hadamardScale ^ 3

lemma hadamardScale_ne_zero : hadamardScale ≠ 0 := by
  unfold hadamardScale
  simp only [ne_eq, Complex.ofReal_eq_zero]
  exact inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))

lemma amp4_ne_zero : amp4 ≠ 0 := pow_ne_zero 3 hadamardScale_ne_zero

/-- The four-qubit state of P9.61, with amplitudes
`ψ(x) = 2^{-3/2}` when `x 0 = x 1` and `x 2 = x 3`, `ψ(x) = ±2^{-3/2}` when both
pairs disagree (sign `+` for `(x 2, x 3) = (0, 1)`), and `ψ(x) = 0` otherwise. -/
def localState : State 4 := fun x =>
  if x 0 = x 1 then
    (if x 2 = x 3 then amp4 else 0)
  else
    (if x 2 = x 3 then 0 else (if x 2 then -amp4 else amp4))

/-- The bit string with the two `S`-side bits read off the pair `a` and the two
`Sᶜ`-side bits off the pair `b`. -/
def cutAssign (a b : Fin 2 × Fin 2) : BitString 4 :=
  fun q =>
    if q = 0 then (a.1 == 1)
    else if q = 1 then (a.2 == 1)
    else if q = 2 then (b.1 == 1)
    else (b.2 == 1)

/-- The cut matrix `B_S` of P9.61 across `S = {0,1} | Sᶜ = {2,3}`: rows are the
assignments to `S`, columns the assignments to `Sᶜ`. -/
def cutMatrixLocalInsufficiency : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun a b => localState (cutAssign a b)

/-- The class of an `S`-side assignment: `0` when its two bits agree, `1` when
they differ. The rows of `B_S` only depend on this class. -/
def rowClass (a : Fin 2 × Fin 2) : Fin 2 := if a.1 = a.2 then 0 else 1

/-! ### `rank B_S = 2` -/

/-- Row selector of the rank-two factorisation of `B_S`. -/
def rowSelector : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  fun a k => if rowClass a = k then 1 else 0

/-- Row values of the rank-two factorisation of `B_S`, one representative row per
class (`(0,0)` for agreeing bits, `(0,1)` for differing bits). -/
def rowValues : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun k b =>
    cutMatrixLocalInsufficiency (if k = 0 then ((0, 0) : Fin 2 × Fin 2) else (0, 1)) b

/-- **The rows of `B_S` only depend on the row class**, so `B_S` factors through a
two-column matrix. -/
theorem cutMatrix_eq_selector_mul :
    cutMatrixLocalInsufficiency = rowSelector * rowValues := by
  ext a b
  obtain ⟨a1, a2⟩ := a
  fin_cases a1 <;> fin_cases a2 <;>
    simp [rowSelector, rowValues, rowClass, cutMatrixLocalInsufficiency, localState,
      cutAssign, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Upper bound**: `rank B_S ≤ 2`, because `B_S` factors through a matrix with
two columns. -/
theorem rank_cutMatrix_le_two : cutMatrixLocalInsufficiency.rank ≤ 2 := by
  rw [cutMatrix_eq_selector_mul]
  calc (rowSelector * rowValues).rank ≤ rowSelector.rank := Matrix.rank_mul_le_left rowSelector rowValues
    _ ≤ Fintype.card (Fin 2) := Matrix.rank_le_card_width _
    _ = 2 := by simp

/-- The two rows and columns of the `2 × 2` minor: `a = (0,0)` and `a = (0,1)`. -/
def minorRows : Fin 2 → Fin 2 × Fin 2 := fun k => if k = 0 then (0, 0) else (0, 1)

/-- Reindexed along `minorRows` on both sides, the cut matrix is `amp4` times the
identity: the minor at rows/columns `(0,0), (0,1)` is nonzero. -/
theorem submatrix_minorRows :
    cutMatrixLocalInsufficiency.submatrix minorRows minorRows
      = Matrix.diagonal (fun _ : Fin 2 => amp4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, minorRows, cutMatrixLocalInsufficiency, localState, cutAssign]

/-- **Lower bound**: `2 ≤ rank B_S`, from the nonzero `2 × 2` minor. -/
theorem rank_two_le_cutMatrix : 2 ≤ cutMatrixLocalInsufficiency.rank := by
  have h : (cutMatrixLocalInsufficiency.submatrix minorRows minorRows).rank = 2 := by
    rw [submatrix_minorRows, Matrix.rank_diagonal]
    simp [amp4_ne_zero]
  calc 2 = (cutMatrixLocalInsufficiency.submatrix minorRows minorRows).rank := h.symm
    _ ≤ cutMatrixLocalInsufficiency.rank := Matrix.rank_submatrix_le _ _ _

/-- **`rank B_S = 2`.** -/
theorem rank_cutMatrix_eq_two : cutMatrixLocalInsufficiency.rank = 2 :=
  le_antisymm rank_cutMatrix_le_two rank_two_le_cutMatrix

/-! ### Single-qubit marginals -/

/-- The marginal of a four-qubit state on the qubits `i` (row index `a`) and `j`
(column index `b`), summing over the two remaining qubits `r` and `s`. -/
def qubitMarginal (ψ : State 4) (i j r s : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b =>
    ∑ p : Bool, ∑ q : Bool,
      ψ (fun k =>
        if k = i then (a == 1)
        else if k = j then (b == 1)
        else if k = r then p
        else if k = s then q else false)

/-- The two qubits other than `i` and `j`, for the four pairs `i ∈ {0,1}`,
`j ∈ {2,3}` used below (for other pairs this defaults to `(0,2)`). -/
def otherTwo (i j : Fin 4) : Fin 4 × Fin 4 :=
  if i = 0 ∧ j = 2 then (1, 3)
  else if i = 0 ∧ j = 3 then (1, 2)
  else if i = 1 ∧ j = 2 then (0, 3)
  else (0, 2)

/-- The single-qubit marginal `C i j` on qubits `i` and `j`: a `2 × 2` matrix of
amplitudes, the assignments of the other two qubits summed. Intended for
`i ∈ S = {0,1}` and `j ∈ Sᶜ = {2,3}`. -/
def C (ψ : State 4) (i j : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  qubitMarginal ψ i j (otherTwo i j).1 (otherTwo i j).2

lemma C_zero_two_apply (a b : Fin 2) :
    C localState 0 2 a b = if b = 0 then 2 * amp4 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [C, qubitMarginal, otherTwo, localState]

lemma C_zero_three_apply (a b : Fin 2) :
    C localState 0 3 a b = if b = 1 then 2 * amp4 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [C, qubitMarginal, otherTwo, localState]

lemma C_one_two_apply (a b : Fin 2) :
    C localState 1 2 a b = if b = 0 then 2 * amp4 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [C, qubitMarginal, otherTwo, localState]

lemma C_one_three_apply (a b : Fin 2) :
    C localState 1 3 a b = if b = 1 then 2 * amp4 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [C, qubitMarginal, otherTwo, localState]

/-- A nonzero `2 × 2` matrix whose single minor vanishes has rank one. -/
lemma rank_eq_one_of_minor {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hminor : M 0 0 * M 1 1 = M 0 1 * M 1 0) (a b : Fin 2) (hab : M a b ≠ 0) :
    M.rank = 1 := by
  rw [rank_eq_one_iff_minors]
  refine ⟨(allTwoByTwoMinorsVanish_fin2_iff M).mpr hminor, ?_⟩
  intro hzero
  rw [hzero] at hab
  exact hab rfl

/-- **The marginal `C 0 2` has rank one.** -/
theorem rank_C_zero_two : (C localState 0 2).rank = 1 := by
  refine rank_eq_one_of_minor ?_ 0 0 ?_
  · simp [C_zero_two_apply]
  · rw [C_zero_two_apply]
    simp [amp4_ne_zero]

/-- **The marginal `C 0 3` has rank one.** -/
theorem rank_C_zero_three : (C localState 0 3).rank = 1 := by
  refine rank_eq_one_of_minor ?_ 0 1 ?_
  · simp [C_zero_three_apply]
  · rw [C_zero_three_apply]
    simp [amp4_ne_zero]

/-- **The marginal `C 1 2` has rank one.** -/
theorem rank_C_one_two : (C localState 1 2).rank = 1 := by
  refine rank_eq_one_of_minor ?_ 0 0 ?_
  · simp [C_one_two_apply]
  · rw [C_one_two_apply]
    simp [amp4_ne_zero]

/-- **The marginal `C 1 3` has rank one.** -/
theorem rank_C_one_three : (C localState 1 3).rank = 1 := by
  refine rank_eq_one_of_minor ?_ 0 1 ?_
  · simp [C_one_three_apply]
  · rw [C_one_three_apply]
    simp [amp4_ne_zero]

/-! ### The region pair of width three -/

/-- The marginal with `A = {0,1}` (both `S`-side qubits) and `B = {2}` (one `Sᶜ`
qubit), summing qubit `3`: rows are the two `S` bits, columns the bit at qubit
`2`. Its region has width `|A| + |B| = 3`. -/
def regionWitness (ψ : State 4) : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  fun a b =>
    ∑ t : Bool,
      ψ (fun k =>
        if k = 0 then (a.1 == 1)
        else if k = 1 then (a.2 == 1)
        else if k = 2 then (b == 1) else t)

/-- Entries of the width-three region marginal: rows with agreeing `S`-bits are
`(amp4, amp4)`, rows with differing `S`-bits are `(amp4, -amp4)`. -/
lemma regionWitness_apply (a : Fin 2 × Fin 2) (b : Fin 2) :
    regionWitness localState a b =
      if a.1 = a.2 then amp4 else (if b = 0 then amp4 else -amp4) := by
  obtain ⟨a1, a2⟩ := a
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b <;>
    simp [regionWitness, localState]

/-- A matrix with a nonvanishing `2 × 2` minor has rank at least two. -/
lemma two_le_rank_of_not_minors {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℂ} (h : ¬ AllTwoByTwoMinorsVanish M) : 2 ≤ M.rank := by
  by_contra hc
  have hle : M.rank ≤ 1 := by omega
  exact h ((rank_le_one_iff_minors M).mp hle)

/-- **The width-three region marginal has rank two.** The minor at rows
`(0,0), (0,1)` and columns `0, 1` is `[[amp4, amp4], [amp4, -amp4]]`, whose
determinant is `-2 · amp4² ≠ 0`. -/
theorem rank_regionWitness : (regionWitness localState).rank = 2 := by
  have hle : (regionWitness localState).rank ≤ 2 := by
    calc (regionWitness localState).rank ≤ Fintype.card (Fin 2) := Matrix.rank_le_card_width _
      _ = 2 := by simp
  have hge : 2 ≤ (regionWitness localState).rank := by
    apply two_le_rank_of_not_minors
    intro hmin
    have h := hmin ((0, 0) : Fin 2 × Fin 2) 0 ((0, 1) : Fin 2 × Fin 2) 1
    simp [regionWitness_apply] at h
    have hsq : amp4 * amp4 = 0 := by
      have h2 : (2 : ℂ) * (amp4 * amp4) = 0 := by linear_combination -h
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    exact amp4_ne_zero ((mul_eq_zero.mp hsq).elim id id)
  omega

/-! ### Regions with an empty side -/

/-- The marginal on a region `A` of the `S` side with the whole complementary side
summed out: a single column, hence of rank at most one for any state. -/
def leftOnlyMarginal (ψ : State 4) (A : Finset (Fin 4)) : Matrix (↥A → Bool) (Fin 1) ℂ :=
  fun a _ =>
    ∑ c : ↥(Aᶜ) → Bool,
      ψ (fun q =>
        if h : q ∈ A then a ⟨q, h⟩ else c ⟨q, by simp [Finset.mem_compl, h]⟩)

/-- The marginal on a region `B` of the `Sᶜ` side with the whole complementary side
summed out: a single row, hence of rank at most one for any state. -/
def rightOnlyMarginal (ψ : State 4) (B : Finset (Fin 4)) : Matrix (Fin 1) (↥B → Bool) ℂ :=
  fun _ b =>
    ∑ c : ↥(Bᶜ) → Bool,
      ψ (fun q =>
        if h : q ∈ B then b ⟨q, h⟩ else c ⟨q, by simp [Finset.mem_compl, h]⟩)

/-- **Empty-side marginals have rank at most one** (the matrix has one column). -/
theorem rank_leftOnlyMarginal_le_one (ψ : State 4) (A : Finset (Fin 4)) :
    (leftOnlyMarginal ψ A).rank ≤ 1 := by
  calc (leftOnlyMarginal ψ A).rank ≤ Fintype.card (Fin 1) := Matrix.rank_le_card_width _
    _ = 1 := by simp

/-- **Empty-side marginals have rank at most one** (the matrix has one row). -/
theorem rank_rightOnlyMarginal_le_one (ψ : State 4) (B : Finset (Fin 4)) :
    (rightOnlyMarginal ψ B).rank ≤ 1 := by
  calc (rightOnlyMarginal ψ B).rank ≤ Fintype.card (Fin 1) := Matrix.rank_le_card_height _
    _ = 1 := by simp

/-! ### `t = 3` -/

/-- **All four `S`–`Sᶜ` single-qubit marginals have rank one.** -/
theorem singleQubitMarginals_rank_one :
    (C localState 0 2).rank = 1 ∧ (C localState 0 3).rank = 1 ∧
      (C localState 1 2).rank = 1 ∧ (C localState 1 3).rank = 1 :=
  ⟨rank_C_zero_two, rank_C_zero_three, rank_C_one_two, rank_C_one_three⟩

/-- **P9.61, `t = 3` package.** Every region pair with `|A| + |B| ≤ 2` has
marginal rank at most one — a region with an empty side by dimension
(`rank_leftOnlyMarginal_le_one`, `rank_rightOnlyMarginal_le_one`), and the
remaining case `|A| = |B| = 1` is the four single-qubit marginals
(`singleQubitMarginals_rank_one`) — while the region pair `A = {0,1}`,
`B = {2}` of width three has marginal rank two (`rank_regionWitness`). -/
theorem minimalRegionWidth_eq_three :
    (∀ A, (leftOnlyMarginal localState A).rank ≤ 1) ∧
      (∀ B, (rightOnlyMarginal localState B).rank ≤ 1) ∧
      ((C localState 0 2).rank = 1 ∧ (C localState 0 3).rank = 1 ∧
        (C localState 1 2).rank = 1 ∧ (C localState 1 3).rank = 1) ∧
      (regionWitness localState).rank = 2 :=
  ⟨rank_leftOnlyMarginal_le_one localState, rank_rightOnlyMarginal_le_one localState,
    singleQubitMarginals_rank_one, rank_regionWitness⟩

/-- **P9.61, main statement.** The cut matrix of `localState` across `S = {0,1}`
has rank two, while every single-qubit `S`–`Sᶜ` marginal has rank one. -/
theorem localCertificateInsufficiency :
    cutMatrixLocalInsufficiency.rank = 2 ∧
      (C localState 0 2).rank = 1 ∧ (C localState 0 3).rank = 1 ∧
      (C localState 1 2).rank = 1 ∧ (C localState 1 3).rank = 1 :=
  ⟨rank_cutMatrix_eq_two, rank_C_zero_two, rank_C_zero_three, rank_C_one_two,
    rank_C_one_three⟩

end
end QuantumComplexityTheory.Shallow2DBoundary
