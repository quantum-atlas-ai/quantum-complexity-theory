/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.SingleCrossingFormula

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The column MPS of a strip: bond at most `4` for two rows, `2` for one row

Source: `AFFINE-HULL-GENERAL-P9.md`, lemma 2.2 of the paper (inventory label "P9 引理 2.2").

**The claim of the source.** A strip of two rows (`2 × W`) has a final state that is a column MPS (a
matrix-product state read column by column) with bond dimension `χ ≤ 4`; for one row (`1 × W`) the bond is
`χ ≤ 2`.

**What is formalised.** The bond dimension of a column MPS is the largest rank of the state seen across a cut
between two consecutive columns. In the model of the item `P9.135` (one crossing `CZ` layer on a product input,
the one-qubit gates absorbed into the local vectors) that rank is `2 ^ freeCount`, so:
* `rank_le_two_pow_card` : the rank of the cut matrix is at most `2 ^ (number of crossing edges)`;
* `strip_cross_card_le` : in a strip with `r` rows, at most `r` edges of a matching cross a given cut between
  two columns (one per row);
* `column_bond` : so the rank across every column cut is at most `2 ^ r`: `≤ 4` for `r = 2` (`bond_four`) and
  `≤ 2` for `r = 1` (`bond_two`).

**Not formalised.** The equivalence between "the ranks across the cuts are at most `χ`" and "there is a column
MPS with bond dimension `χ`" (the standard construction of the tensors), the three-layer circuit `H, V, H`
itself (here the layer is given as a matching `M`), and the algorithm of the source (algorithm 3) that uses the
column MPS together with interface transfer matrices.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ColumnMPS

open scoped _root_.Matrix BigOperators
open QuantumComplexityTheory.Shallow2DBoundary (Matching Pu cutMatrix applyCZLayer localProductState
  freeCount)

noncomputable section

variable {n : ℕ}

/-- **The bond is at most `2` to the number of crossing edges.** In the model of the item `P9.135` the rank of
the cut matrix is `2 ^ freeCount`, and the free count is at most the number of crossing edges. -/
theorem rank_le_two_pow_card (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M) (u : Fin n → Bool → ℂ)
    (hu : ∀ q, (Pu u q).Nonempty) :
    (cutMatrix (applyCZLayer M (localProductState u)) S).rank ≤ 2 ^ M.card := by
  rw [rank_cutMatrix_applyCZLayer_localProduct_freeCount S M u hcross hmatch hu]
  have h : freeCount u M ≤ M.card := Finset.card_filter_le _ _
  exact Nat.pow_le_pow_right (by norm_num) h

/-- The column of a qubit in a strip with `r` rows: the qubit `(w, h)` is `w * r + h`. -/
def stripColumn (r : ℕ) {n : ℕ} (q : Fin n) : ℕ := (q : ℕ) / r

/-- The cut between the columns `c` and `c + 1`: the qubits of the first `c + 1` columns. -/
def columnCut (r W c : ℕ) : Finset (Fin (W * r)) :=
  Finset.univ.filter fun q => stripColumn r q < c + 1

/-- The horizontal edges from column `c` to column `c + 1`. -/
def crossSet (r W c : ℕ) : Finset (Fin (W * r) × Fin (W * r)) :=
  Finset.univ.filter fun e => stripColumn r e.1 = c ∧ stripColumn r e.2 = c + 1

lemma mem_columnCut_iff {r W c : ℕ} {q : Fin (W * r)} :
    q ∈ columnCut r W c ↔ stripColumn r q < c + 1 := by
  simp [columnCut]

lemma mem_crossSet_iff {r W c : ℕ} {e : Fin (W * r) × Fin (W * r)} :
    e ∈ crossSet r W c ↔ stripColumn r e.1 = c ∧ stripColumn r e.2 = c + 1 := by
  simp [crossSet]

/-- **At most `r` edges of a matching cross a cut between two columns of a strip with `r` rows**: the left
endpoints lie in the same column and in distinct rows. -/
lemma strip_cross_card_le {r W c : ℕ} (hr : 0 < r) {M : Finset (Fin (W * r) × Fin (W * r))}
    (hmatch : Matching M) : (M ∩ crossSet r W c).card ≤ r := by
  classical
  let rowOf : Fin (W * r) → Fin r := fun q => ⟨(q : ℕ) % r, Nat.mod_lt _ hr⟩
  have hinj : Set.InjOn (fun e : Fin (W * r) × Fin (W * r) => rowOf e.1)
      (↑(M ∩ crossSet r W c) : Set (Fin (W * r) × Fin (W * r))) := by
    intro e he e' he' hrow
    have he2 := (Finset.mem_inter.1 (Finset.mem_coe.1 he)).2
    have he2' := (Finset.mem_inter.1 (Finset.mem_coe.1 he')).2
    rw [mem_crossSet_iff] at he2 he2'
    simp only [rowOf, Fin.mk.injEq] at hrow
    have hd : (e.1 : ℕ) / r = (e'.1 : ℕ) / r := by
      show stripColumn r e.1 = stripColumn r e'.1
      rw [he2.1, he2'.1]
    have hq : e.1 = e'.1 := by
      apply Fin.ext
      have h3 := Nat.div_add_mod (e.1 : ℕ) r
      have h4 := Nat.div_add_mod (e'.1 : ℕ) r
      rw [hd] at h3
      omega
    exact hmatch e (Finset.mem_inter.1 (Finset.mem_coe.1 he)).1 e'
      (Finset.mem_inter.1 (Finset.mem_coe.1 he')).1 (Or.inl hq)
  have hmaps : Set.MapsTo (fun e : Fin (W * r) × Fin (W * r) => rowOf e.1)
      (↑(M ∩ crossSet r W c) : Set (Fin (W * r) × Fin (W * r))) ((Finset.univ : Finset (Fin r)) : Set (Fin r)) :=
    fun e _ => Finset.mem_coe.2 (Finset.mem_univ _)
  have h := Finset.card_le_card_of_injOn (fun e : Fin (W * r) × Fin (W * r) => rowOf e.1) hmaps hinj
  simpa using h

/-- **The bond of the column MPS of a strip with `r` rows is at most `2 ^ r`**: the rank across every cut
between two columns is at most `2 ^ r`, for every matching of horizontal edges and every product input. -/
theorem column_bond {r W c : ℕ} (hr : 0 < r) {M : Finset (Fin (W * r) × Fin (W * r))}
    (hmatch : Matching M) (u : Fin (W * r) → Bool → ℂ) (hu : ∀ q, (Pu u q).Nonempty) :
    (cutMatrix (applyCZLayer (M ∩ crossSet r W c) (localProductState u)) (columnCut r W c)).rank ≤
      2 ^ r := by
  have hsub : M ∩ crossSet r W c ⊆ M := Finset.inter_subset_left
  have hmatch' : Matching (M ∩ crossSet r W c) :=
    fun e he f hf h => hmatch e (hsub he) f (hsub hf) h
  have hcross : ∀ e ∈ M ∩ crossSet r W c, e.1 ∈ columnCut r W c ∧ e.2 ∉ columnCut r W c := by
    intro e he
    have h2 := (Finset.mem_inter.1 he).2
    rw [mem_crossSet_iff] at h2
    constructor
    · rw [mem_columnCut_iff, h2.1]
      omega
    · rw [mem_columnCut_iff, h2.2]
      omega
  refine le_trans (rank_le_two_pow_card _ _ hcross hmatch' u hu) ?_
  exact Nat.pow_le_pow_right (by norm_num) (strip_cross_card_le hr hmatch)

/-- **Two rows: `χ ≤ 4`.** -/
theorem bond_four {W c : ℕ} {M : Finset (Fin (W * 2) × Fin (W * 2))}
    (hmatch : Matching M) (u : Fin (W * 2) → Bool → ℂ) (hu : ∀ q, (Pu u q).Nonempty) :
    (cutMatrix (applyCZLayer (M ∩ crossSet 2 W c) (localProductState u)) (columnCut 2 W c)).rank ≤ 4 :=
  column_bond (r := 2) (by norm_num) hmatch u hu

/-- **One row: `χ ≤ 2`.** -/
theorem bond_two {W c : ℕ} {M : Finset (Fin (W * 1) × Fin (W * 1))}
    (hmatch : Matching M) (u : Fin (W * 1) → Bool → ℂ) (hu : ∀ q, (Pu u q).Nonempty) :
    (cutMatrix (applyCZLayer (M ∩ crossSet 1 W c) (localProductState u)) (columnCut 1 W c)).rank ≤ 2 :=
  column_bond (r := 1) (by norm_num) hmatch u hu

end

end QuantumComplexityTheory.Shallow2DBoundary.ColumnMPS
