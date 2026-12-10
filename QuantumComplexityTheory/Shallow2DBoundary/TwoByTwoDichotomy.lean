import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

/-!

# shallow-2d formalization: the `2 × 2` unitary dichotomy (P5, Lemma 2)

Lemma 2 of the P5 document records the following elementary fact about a
`2 × 2` unitary matrix `U` over `ℂ`: either `U` is *monomial* (each row and each
column has exactly one nonzero entry) or *full* (all four entries are nonzero).
This dichotomy is the case-splitting base point for the one-qubit criterion: a
monomial one-qubit gate only permutes (and phases) the basis, while a full
one-qubit gate mixes every basis state with every other one.

The statement is phrased directly for `U ∈ Matrix.unitaryGroup (Fin 2) ℂ`,
using the two characterizing equations `U * star U = 1` and `star U * U = 1`
(`Matrix.mem_unitaryGroup_iff`, `Matrix.mem_unitaryGroup_iff'`); for a complex
matrix `star U` is the conjugate transpose `Uᴴ`.

The proof is a case analysis on the two entries `U 0 0` and `U 0 1`. Writing the
unitarity equations out entrywise gives four scalar identities:

* `U 0 0 * conj (U 0 0) + U 0 1 * conj (U 0 1) = 1` (row `0` has norm one);
* `U 0 0 * conj (U 1 0) + U 0 1 * conj (U 1 1) = 0` (rows `0` and `1` are
  orthogonal);
* `conj (U 0 0) * U 0 0 + conj (U 1 0) * U 1 0 = 1` (column `0` has norm one);
* `conj (U 0 1) * U 0 1 + conj (U 1 1) * U 1 1 = 1` (column `1` has norm one).

From these, a nonzero entry forces its partner in the same row or column to be
zero, which yields the monomial patterns `[[a,0],[0,d]]` and `[[0,b],[c,0]]`;
if `U 0 0` and `U 0 1` are both nonzero the same identities force the two
remaining entries to be nonzero as well, i.e. `U` is full.

Not claimed here: the general `n × n` structure theory of unitary matrices, the
one-qubit support/criterion statements built on top of this dichotomy, or any
statement about gates, circuits or states. This file only proves the `2 × 2`
entrywise dichotomy.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-- A `2 × 2` matrix over `ℂ` is **monomial** when every row and every column
has exactly one nonzero entry: each row has a unique nonzero position and each
column has a unique nonzero position. -/
def IsMonomial (U : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ i, ∃! j, U i j ≠ 0) ∧ (∀ j, ∃! i, U i j ≠ 0)

/-- A `2 × 2` matrix over `ℂ` is **full** when all four entries are nonzero. -/
def IsFull (U : Matrix (Fin 2) (Fin 2) ℂ) : Prop := ∀ i j, U i j ≠ 0

/-- If `z * conj z = 0` then `z = 0`: the complex numbers have no zero divisors. -/
private lemma eq_zero_of_mul_star_eq_zero {z : ℂ} (h : z * star z = 0) : z = 0 := by
  rcases mul_eq_zero.mp h with h | h
  · exact h
  · simpa using h

/-- If `z * conj z = 1` then `z ≠ 0`. -/
private lemma ne_zero_of_mul_star_eq_one {z : ℂ} (h : z * star z = 1) : z ≠ 0 := by
  intro hz
  rw [hz] at h
  simp at h

/-- Monomiality from the anti-diagonal pattern `[[0,b],[c,0]]` with `b,c ≠ 0`. -/
private lemma isMonomial_of_antiDiagonal {U : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : U 0 0 = 0) (h11 : U 1 1 = 0)
    (h01 : U 0 1 ≠ 0) (h10 : U 1 0 ≠ 0) : IsMonomial U := by
  constructor
  · intro i
    fin_cases i
    · exact ⟨1, h01, fun j hj => by
        fin_cases j
        · exact absurd hj (by simp [h00])
        · rfl⟩
    · exact ⟨0, h10, fun j hj => by
        fin_cases j
        · rfl
        · exact absurd hj (by simp [h11])⟩
  · intro j
    fin_cases j
    · exact ⟨1, h10, fun i hi => by
        fin_cases i
        · exact absurd hi (by simp [h00])
        · rfl⟩
    · exact ⟨0, h01, fun i hi => by
        fin_cases i
        · rfl
        · exact absurd hi (by simp [h11])⟩

/-- Monomiality from the diagonal pattern `[[a,0],[0,d]]` with `a,d ≠ 0`. -/
private lemma isMonomial_of_diagonal {U : Matrix (Fin 2) (Fin 2) ℂ}
    (h01 : U 0 1 = 0) (h10 : U 1 0 = 0)
    (h00 : U 0 0 ≠ 0) (h11 : U 1 1 ≠ 0) : IsMonomial U := by
  constructor
  · intro i
    fin_cases i
    · exact ⟨0, h00, fun j hj => by
        fin_cases j
        · rfl
        · exact absurd hj (by simp [h01])⟩
    · exact ⟨1, h11, fun j hj => by
        fin_cases j
        · exact absurd hj (by simp [h10])
        · rfl⟩
  · intro j
    fin_cases j
    · exact ⟨0, h00, fun i hi => by
        fin_cases i
        · rfl
        · exact absurd hi (by simp [h10])⟩
    · exact ⟨1, h11, fun i hi => by
        fin_cases i
        · exact absurd hi (by simp [h01])
        · rfl⟩

/-- Fulness from four nonvanishing entries. -/
private lemma isFull_of_ne_zero {U : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : U 0 0 ≠ 0) (h01 : U 0 1 ≠ 0)
    (h10 : U 1 0 ≠ 0) (h11 : U 1 1 ≠ 0) : IsFull U := by
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

/-- **P5, Lemma 2 (the `2 × 2` unitary dichotomy).** A `2 × 2` unitary matrix
over `ℂ` is either monomial (exactly one nonzero entry in every row and every
column) or full (no zero entry at all). -/
theorem unitary_two_by_two_dichotomy {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : IsMonomial U ∨ IsFull U := by
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU'U : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  -- Row `0` has norm one.
  have r00 : U 0 0 * star (U 0 0) + U 0 1 * star (U 0 1) = 1 := by
    have h := congrFun (congrFun hUU 0) 0
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] using h
  -- Rows `0` and `1` are orthogonal.
  have r01 : U 0 0 * star (U 1 0) + U 0 1 * star (U 1 1) = 0 := by
    have h := congrFun (congrFun hUU 0) 1
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] using h
  -- Column `0` has norm one.
  have c00 : star (U 0 0) * U 0 0 + star (U 1 0) * U 1 0 = 1 := by
    have h := congrFun (congrFun hU'U 0) 0
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] using h
  -- Column `1` has norm one.
  have c11 : star (U 0 1) * U 0 1 + star (U 1 1) * U 1 1 = 1 := by
    have h := congrFun (congrFun hU'U 1) 1
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] using h
  by_cases ha : U 0 0 = 0
  · -- `U 0 0 = 0`: the first row forces `U 0 1 ≠ 0`, hence `U 1 1 = 0`.
    have hb : U 0 1 * star (U 0 1) = 1 := by simpa [ha] using r00
    have hb' : U 0 1 ≠ 0 := ne_zero_of_mul_star_eq_one hb
    have hc : star (U 1 0) * U 1 0 = 1 := by simpa [ha] using c00
    have hc' : U 1 0 ≠ 0 := ne_zero_of_mul_star_eq_one (by linear_combination hc)
    have hbd : U 0 1 * star (U 1 1) = 0 := by simpa [ha] using r01
    have hd : U 1 1 = 0 := by
      rcases mul_eq_zero.mp hbd with h | h
      · exact absurd h hb'
      · simpa using h
    exact Or.inl (isMonomial_of_antiDiagonal ha hd hb' hc')
  · by_cases hb : U 0 1 = 0
    · -- `U 0 0 ≠ 0` and `U 0 1 = 0`: diagonal pattern.
      have ha' : U 0 0 * star (U 0 0) = 1 := by simpa [hb] using r00
      have ha'' : star (U 0 0) * U 0 0 = 1 := by linear_combination ha'
      have hc : star (U 1 0) * U 1 0 = 0 := by linear_combination c00 - ha''
      have hc' : U 1 0 = 0 := by
        rcases mul_eq_zero.mp hc with h | h
        · simpa using h
        · simpa using h
      have hd : star (U 1 1) * U 1 1 = 1 := by simpa [hb] using c11
      have hd' : U 1 1 ≠ 0 := ne_zero_of_mul_star_eq_one (by linear_combination hd)
      exact Or.inl (isMonomial_of_diagonal hb hc' (ne_zero_of_mul_star_eq_one ha') hd')
    · -- Both `U 0 0` and `U 0 1` are nonzero: all entries are nonzero.
      have hc' : U 1 0 ≠ 0 := by
        intro h0
        have h00 : star (U 0 0) * U 0 0 = 1 := by simpa [h0] using c00
        have h00' : U 0 0 * star (U 0 0) = 1 := by linear_combination h00
        have h11 : U 0 1 * star (U 0 1) = 0 := by linear_combination r00 - h00'
        exact hb (eq_zero_of_mul_star_eq_zero h11)
      have hd' : U 1 1 ≠ 0 := by
        intro h0
        have h11 : star (U 0 1) * U 0 1 = 1 := by simpa [h0] using c11
        have h11' : U 0 1 * star (U 0 1) = 1 := by linear_combination h11
        have h00 : U 0 0 * star (U 0 0) = 0 := by linear_combination r00 - h11'
        exact ha (eq_zero_of_mul_star_eq_zero h00)
      exact Or.inr (isFull_of_ne_zero ha hb hc' hd')

end

end QuantumComplexityTheory.Shallow2DBoundary
