import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.Density
import QuantumComplexityTheory.Shallow2DBoundary.Rank

/-!

# shallow-2d formalization: the trivial dimension bound on the cut rank

The cut matrix `cutMatrix ψ S` is a matrix whose rows are the `2 ^ |S|` bit
assignments on `S` and whose columns are the `2 ^ (n - |S|)` bit assignments on
the complementary positions. Consequently its rank is at most the number of rows
and at most the number of columns, for **every** amplitude function `ψ`, with no
hypothesis at all on `ψ`.

Main results:

* `cutRank_le_card_complAssign` — `cutRank ψ S ≤ Fintype.card (ComplAssign S)`,
  the bound by the number of columns (i.e. by the number of assignments on the
  complementary side).
* `cutRank_le_two_pow_card` — `cutRank ψ S ≤ 2 ^ S.card`, the bound by the number
  of rows.
* `cutRank_le_two_pow_card_compl` — `cutRank ψ S ≤ 2 ^ Fintype.card (ComplAssign S)`,
  the crude `2 ^ #columns` form requested alongside the row bound.
* `cutRank_le_two_pow_min` — the combined form
  `cutRank ψ S ≤ 2 ^ min S.card (Fintype.card (ComplAssign S))`.
* `cutRank_le_two_pow_card_compl_card` — the sharper column bound
  `cutRank ψ S ≤ 2 ^ (n - S.card)`, obtained from the row bound at the
  complementary cut via `cutRank_compl`.

Scope. These are trivial dimension bounds valid for arbitrary states; they say
nothing about graph states, about `CZ`/`CPhase` circuits, or about any tight or
matching lower bound. The `2 ^ Fintype.card (ComplAssign S)` form is deliberately
the loose `2 ^ #columns` statement: the exact column count
`Fintype.card (ComplAssign S)` itself is `cutRank_le_card_complAssign`, and
`cutRank_le_two_pow_card_compl_card` records the sharper row-bound-at-the-
complement consequence.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### The number of rows and the number of columns

Both index types of `cutMatrix ψ S` are function types into `Bool`, so their
cardinalities are powers of two: `Fintype.card (↥S → Bool) = 2 ^ S.card` and
`Fintype.card (ComplAssign S) = 2 ^ (Sᶜ).card`. -/

/-- The row index type of the cut matrix has `2 ^ S.card` elements. -/
lemma card_rows_eq_two_pow {n : ℕ} (S : Finset (Fin n)) :
    Fintype.card (↥S → Bool) = 2 ^ S.card := by
  simp

/-- The number of assignments on the complementary side of the cut is `2 ^ Sᶜ.card`. -/
lemma card_complAssign_eq_two_pow {n : ℕ} (S : Finset (Fin n)) :
    Fintype.card (ComplAssign S) = 2 ^ Sᶜ.card := by
  change Fintype.card (↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool)
    = 2 ^ Sᶜ.card
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    ← compl_eq_filter_notMem]

/-- The complement of a finset of an `n`-element register has `n - S.card` elements. -/
lemma card_compl_eq_sub_card {n : ℕ} (S : Finset (Fin n)) : Sᶜ.card = n - S.card := by
  rw [Finset.compl_eq_univ_sdiff, Finset.card_sdiff]
  simp

/-! ### The trivial rank bounds -/

/-- **Rank is at most the number of columns.** The columns of the cut matrix are
indexed by the assignments on the complementary side of the cut. -/
theorem cutRank_le_card_complAssign {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    cutRank ψ S ≤ Fintype.card (ComplAssign S) :=
  Matrix.rank_le_card_width (cutMatrix ψ S)

/-- **The trivial row bound:** the cut rank is at most the number of assignments
on `S`, namely `2 ^ S.card`. This holds for an arbitrary state `ψ`. -/
theorem cutRank_le_two_pow_card {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    cutRank ψ S ≤ 2 ^ S.card :=
  (Matrix.rank_le_card_height (cutMatrix ψ S)).trans_eq (card_rows_eq_two_pow S)

/-- The corresponding statement on the column side: the cut rank is at most
`2 ^ #(assignments on the complement)`. This is the crude `2 ^ #columns` form,
weaker than both `cutRank_le_card_complAssign` and
`cutRank_le_two_pow_card_compl_card`. -/
theorem cutRank_le_two_pow_card_compl {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    cutRank ψ S ≤ 2 ^ Fintype.card (ComplAssign S) := by
  refine (cutRank_le_card_complAssign ψ S).trans ?_
  exact (Nat.lt_two_pow_self (n := Fintype.card (ComplAssign S))).le

/-- **The combined trivial bound:** the cut rank is at most `2` raised to the
smaller of the two index cardinalities. -/
theorem cutRank_le_two_pow_min {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    cutRank ψ S ≤ 2 ^ min S.card (Fintype.card (ComplAssign S)) := by
  rcases le_total S.card (Fintype.card (ComplAssign S)) with h | h
  · rw [min_eq_left h]
    exact cutRank_le_two_pow_card ψ S
  · rw [min_eq_right h]
    exact cutRank_le_two_pow_card_compl ψ S

/-- **The sharp column bound:** the cut rank is at most `2 ^ (n - S.card)`, the
number of assignments on the complementary side. This is the row bound of `Sᶜ`
transported along `cutRank_compl`. -/
theorem cutRank_le_two_pow_card_compl_card {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    cutRank ψ S ≤ 2 ^ (n - S.card) := by
  rw [cutRank_compl ψ S]
  calc cutRank ψ Sᶜ ≤ 2 ^ Sᶜ.card := cutRank_le_two_pow_card ψ Sᶜ
    _ = 2 ^ (n - S.card) := by rw [card_compl_eq_sub_card]

end

end QuantumComplexityTheory.Shallow2DBoundary
