/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The cut matrix as a square matrix of fixed size

The cut matrix of a state on `n` qubits across a cut `S` has `2 ^ #S` rows and `2 ^ (n - #S)` columns, so
its size depends on `S`.  The polynomial families of `RankOneMeasureZero.lean` and
`GenericPointDecision.lean` are matrices `Fin a × Fin b` with `a`, `b` fixed for all cuts.  This module
bridges the two: `fullCut ψ S` is a `2 ^ n × 2 ^ n` matrix whose row `r` supplies the bits of `S` and
whose column `c` supplies the bits outside `S` (the other bits of `r` and `c` are ignored), and

    (fullCut ψ S).rank = (cutMatrix ψ S).rank = cutRank ψ S.

The rows of `fullCut` are the rows of the cut matrix, each repeated; formally `fullCut = P * C * Q` with
selectors `P`, `Q` that have a left and a right inverse, so the rank is unchanged.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.CutMatrixEmbedding

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

section Indices

variable {n : ℕ}

/-- The complement of `S`, as the column index type of the cut matrix. -/
abbrev CutCompl (S : Finset (Fin n)) := Finset.univ.filter (fun q : Fin n => q ∉ S)

/-- Membership in the complement, from the proof obligation of the cut matrix. -/
lemma mem_cutCompl {S : Finset (Fin n)} {q : Fin n} (h : ¬ q ∈ S) : q ∈ CutCompl S := by
  simp only [CutCompl, Finset.mem_filter, Finset.mem_univ, true_and]
  exact h

/-- Bit strings of length `n`, indexed by `Fin (2 ^ n)`. -/
def bitsIdx (n : ℕ) : Fin (2 ^ n) ≃ BitString n :=
  (Fintype.equivFinOfCardEq (α := BitString n) (by simp [BitString])).symm

/-- The index of the bit string that is `a` on `S` and `false` elsewhere. -/
def rowRep (S : Finset (Fin n)) (a : S → Bool) : Fin (2 ^ n) :=
  (bitsIdx n).symm (fun q => if h : q ∈ S then a ⟨q, h⟩ else false)

/-- The index of the bit string that is `b` outside `S` and `false` on `S`. -/
def colRep (S : Finset (Fin n)) (b : CutCompl S → Bool) : Fin (2 ^ n) :=
  (bitsIdx n).symm (fun q => if h : q ∈ CutCompl S then b ⟨q, h⟩ else false)

end Indices

section Ring

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The cut matrix across `S`, over any commutative ring (for `R = ℂ` it is `cutMatrix`). -/
def cutMatrixR (ψ : BitString n → R) (S : Finset (Fin n)) : Matrix (S → Bool) (CutCompl S → Bool) R :=
  fun a b => ψ (fun q => if h : q ∈ S then a ⟨q, h⟩ else b ⟨q, mem_cutCompl h⟩)

lemma cutMatrixR_eq (ψ : State n) (S : Finset (Fin n)) : cutMatrixR ψ S = cutMatrix ψ S := rfl

/-- The cut matrix as a square matrix: row `r` supplies the bits in `S`, column `c` the bits outside `S`. -/
def fullCut (ψ : BitString n → R) (S : Finset (Fin n)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R :=
  Matrix.of fun r c =>
    ψ (fun q => if _h : q ∈ S then bitsIdx n r q else bitsIdx n c q)

/-- The assignment on `S` supplied by the index `r`. -/
def rowRestrict (S : Finset (Fin n)) (r : Fin (2 ^ n)) : S → Bool := fun q => bitsIdx n r (q : Fin n)

/-- The assignment outside `S` supplied by the index `c`. -/
def colRestrict (S : Finset (Fin n)) (c : Fin (2 ^ n)) : CutCompl S → Bool :=
  fun q => bitsIdx n c (q : Fin n)

/-- Row selector: `1` exactly for the assignment that `r` supplies on `S`. -/
def rowSel (S : Finset (Fin n)) : Matrix (Fin (2 ^ n)) (S → Bool) R :=
  Matrix.of fun r a => if a = rowRestrict S r then 1 else 0

/-- Column selector: `1` exactly for the assignment that `c` supplies outside `S`. -/
def colSel (S : Finset (Fin n)) : Matrix (CutCompl S → Bool) (Fin (2 ^ n)) R :=
  Matrix.of fun b c => if b = colRestrict S c then 1 else 0

/-- Left inverse of the row selector. -/
def rowInv (S : Finset (Fin n)) : Matrix (S → Bool) (Fin (2 ^ n)) R :=
  Matrix.of fun a r => if r = rowRep S a then (1 : R) else 0

/-- Right inverse of the column selector. -/
def colInv (S : Finset (Fin n)) : Matrix (Fin (2 ^ n)) (CutCompl S → Bool) R :=
  Matrix.of fun c b => if c = colRep S b then (1 : R) else 0

lemma rowRestrict_rowRep (S : Finset (Fin n)) (a : S → Bool) : rowRestrict S (rowRep S a) = a := by
  funext q
  show bitsIdx n ((bitsIdx n).symm (fun q => if h : q ∈ S then a ⟨q, h⟩ else false)) (q : Fin n) = a q
  rw [Equiv.apply_symm_apply]
  exact dite_eq_left q.2

lemma colRestrict_colRep (S : Finset (Fin n)) (b : CutCompl S → Bool) : colRestrict S (colRep S b) = b := by
  funext q
  show bitsIdx n ((bitsIdx n).symm (fun q => if h : q ∈ CutCompl S then b ⟨q, h⟩ else false)) (q : Fin n)
      = b q
  rw [Equiv.apply_symm_apply]
  exact dite_eq_left q.2

lemma rowSel_apply_rowRep (S : Finset (Fin n)) (a a' : S → Bool) :
    rowSel S (rowRep S a) a' = if a' = a then (1 : R) else 0 := by
  simp only [rowSel, Matrix.of_apply, rowRestrict_rowRep]

lemma colSel_apply_colRep (S : Finset (Fin n)) (b b' : CutCompl S → Bool) :
    colSel S b (colRep S b') = if b = b' then (1 : R) else 0 := by
  simp only [colSel, Matrix.of_apply, colRestrict_colRep]

/-- The column selector picks one column. -/
lemma sum_cutMatrixR_mul_colSel (ψ : BitString n → R) (S : Finset (Fin n)) (a : S → Bool)
    (c : Fin (2 ^ n)) :
    ∑ b, cutMatrixR ψ S a b * colSel S b c = cutMatrixR ψ S a (colRestrict S c) := by
  simp only [colSel, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
  rfl

/-- The row selector picks one row. -/
lemma sum_rowSel_mul (S : Finset (Fin n)) (r : Fin (2 ^ n)) (f : (S → Bool) → R) :
    ∑ a, rowSel S r a * f a = f (rowRestrict S r) := by
  simp only [rowSel, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, one_mul]
  rfl

/-- The selectors extract the cut matrix: `rowSel * cutMatrix * colSel = fullCut`. -/
lemma rowSel_mul_cutMatrixR_mul_colSel (ψ : BitString n → R) (S : Finset (Fin n)) :
    rowSel S * cutMatrixR ψ S * colSel S = fullCut ψ S := by
  ext r c
  show (∑ b, (∑ a, rowSel S r a * cutMatrixR ψ S a b) * colSel S b c) = fullCut ψ S r c
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ a, ∑ b, rowSel S r a * cutMatrixR ψ S a b * colSel S b c
      = rowSel S r a * cutMatrixR ψ S a (colRestrict S c) := by
    intro a
    calc ∑ b, rowSel S r a * cutMatrixR ψ S a b * colSel S b c
        = ∑ b, rowSel S r a * (cutMatrixR ψ S a b * colSel S b c) :=
          Finset.sum_congr rfl (fun b _ => mul_assoc _ _ _)
      _ = rowSel S r a * ∑ b, cutMatrixR ψ S a b * colSel S b c := (Finset.mul_sum _ _ _).symm
      _ = rowSel S r a * cutMatrixR ψ S a (colRestrict S c) := by rw [sum_cutMatrixR_mul_colSel]
  rw [Finset.sum_congr rfl (fun a _ => h a), sum_rowSel_mul]
  rfl

/-- The row selector has a left inverse. -/
lemma rowInv_mul_rowSel (S : Finset (Fin n)) :
    rowInv S * rowSel S = (1 : Matrix (S → Bool) (S → Bool) R) := by
  ext a a'
  show (∑ r, (rowInv S a r : R) * rowSel S r a') = if a = a' then (1 : R) else 0
  have hzero : ∀ r ∈ (Finset.univ : Finset (Fin (2 ^ n))), r ≠ rowRep S a →
      (rowInv S a r : R) * rowSel S r a' = 0 := by
    intro r _ hr
    simp only [rowInv, Matrix.of_apply, ite_eq_right hr, zero_mul]
  rw [Finset.sum_eq_single (rowRep S a) hzero (fun hcon => absurd (Finset.mem_univ _) hcon),
    rowSel_apply_rowRep]
  by_cases hh : a = a'
  · simp [rowInv, Matrix.of_apply, hh]
  · rw [ite_eq_right hh]
    simp [rowInv, Matrix.of_apply, Ne.symm hh]

/-- The column selector has a right inverse. -/
lemma colSel_mul_colInv (S : Finset (Fin n)) :
    colSel S * colInv S = (1 : Matrix (CutCompl S → Bool) (CutCompl S → Bool) R) := by
  ext b b'
  show (∑ c, (colSel S b c : R) * colInv S c b') = if b = b' then (1 : R) else 0
  have hzero : ∀ c ∈ (Finset.univ : Finset (Fin (2 ^ n))), c ≠ colRep S b' →
      (colSel S b c : R) * colInv S c b' = 0 := by
    intro c _ hc
    simp only [colInv, Matrix.of_apply, ite_eq_right hc, mul_zero]
  rw [Finset.sum_eq_single (colRep S b') hzero (fun hcon => absurd (Finset.mem_univ _) hcon),
    colSel_apply_colRep S b b']
  by_cases hh : b = b'
  · simp [colInv, Matrix.of_apply, hh]
  · simp [colInv, Matrix.of_apply, hh]

/-- The full cut matrix has the rank of the cut matrix. -/
theorem rank_fullCut [StrongRankCondition R] (ψ : BitString n → R) (S : Finset (Fin n)) :
    (fullCut ψ S).rank = (cutMatrixR ψ S).rank := by
  have hfac : rowSel S * cutMatrixR ψ S * colSel S = fullCut ψ S :=
    rowSel_mul_cutMatrixR_mul_colSel ψ S
  have hleft : rowInv S * rowSel S = (1 : Matrix (S → Bool) (S → Bool) R) := rowInv_mul_rowSel S
  have hright : colSel S * colInv S = (1 : Matrix (CutCompl S → Bool) (CutCompl S → Bool) R) :=
    colSel_mul_colInv S
  have hsplit : rowInv S * fullCut ψ S * colInv S = cutMatrixR ψ S := by
    rw [← hfac]
    simp only [Matrix.mul_assoc, hright, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]
  refine le_antisymm ?_ ?_
  · calc (fullCut ψ S).rank = ((rowSel S * cutMatrixR ψ S) * colSel S).rank := by rw [hfac]
    _ ≤ (rowSel S * cutMatrixR ψ S).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (cutMatrixR ψ S).rank := Matrix.rank_mul_le_right _ _
  · calc (cutMatrixR ψ S).rank = ((rowInv S * fullCut ψ S) * colInv S).rank := by rw [hsplit]
    _ ≤ (rowInv S * fullCut ψ S).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (fullCut ψ S).rank := Matrix.rank_mul_le_right _ _

/-- For a complex state, the full cut matrix has the cut rank. -/
theorem rank_fullCut_state (ψ : State n) (S : Finset (Fin n)) :
    (fullCut ψ S).rank = cutRank ψ S := rank_fullCut ψ S

end Ring

end

end QuantumComplexityTheory.Shallow2DBoundary.CutMatrixEmbedding
