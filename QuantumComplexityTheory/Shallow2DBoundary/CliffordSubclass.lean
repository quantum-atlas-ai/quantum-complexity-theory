/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!

# P9.27, the graph/Clifford subclass: `rank1` reduces to the `𝔽₂` cross-adjacency matrix

Source: `AFFINE-SQUARE-P12.md` §4.3, proposition P12-5.2 (inventory label P9.27). For a
graph/Clifford stabilizer state, the cut matrix across `S | Sᶜ` is, up to nonzero diagonal scalings,
the **phase matrix**

`K_A(x, y) = (-1)^{Σ_{i,j} A_{ij} x_i y_j}`

of the `𝔽₂` cross-adjacency matrix `A` between `S` and `Sᶜ`. Hence `rank K_A = 1` iff `A` is the
zero matrix — the `rank1` decision on the subfamily reduces to the `𝔽₂` matrix `A` (a polynomial
computation). The source's sharper formula `rank K_A = 2^{rank_{𝔽₂} A}` is **not** formalised here.

**What is formalised.** For a Boolean cross-adjacency matrix `A` (both sides nonempty):

* the phase exponent `phaseExp` and the phase matrix `phaseMatrix`;
* `phaseMatrix_rank_one_iff_zero`: `(phaseMatrix A).rank = 1 ↔ IsZeroMat A`;
* a summary packaging the "diagonal rescaling" reduction to the phase kernel.

**Not formalised.** The general rank formula `rank K_A = 2^{rank_{𝔽₂} A}`; the graph-state amplitude
formula itself (cited: the cut matrix is a nonzero diagonal rescaling of `K_A`); the general
Clifford/stabilizer-tableau criterion. Only the graph-state phase kernel is proved.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.CliffordSubclass

open scoped BigOperators
open Matrix

/-- `A` vanishes (the `𝔽₂` zero matrix, written without an additive structure on `Bool`). -/
def IsZeroMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) : Prop := ∀ i j, A i j = false

/-- The zero Boolean matrix. -/
def zeroMat {m n : ℕ} : Matrix (Fin m) (Fin n) Bool := fun _ _ => false

@[simp] lemma zeroMat_apply {m n : ℕ} (i : Fin m) (j : Fin n) : zeroMat i j = false := rfl

@[simp] lemma isZeroMat_zeroMat {m n : ℕ} : IsZeroMat (zeroMat : Matrix (Fin m) (Fin n) Bool) :=
  fun _ _ => rfl

/-- The `𝔽₂` phase exponent: the number of cross pairs `(i,j)` with `A i j`, `x i` and `y j` true
(only its parity matters). -/
def phaseExp {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (x : Fin m → Bool) (y : Fin n → Bool) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin n, (if A i j = true ∧ x i = true ∧ y j = true then (1 : ℕ) else 0)

/-- The phase matrix of the cross-adjacency matrix `A`: `K_A(x,y) = (-1)^{phaseExp}`. -/
noncomputable def phaseMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    Matrix (Fin m → Bool) (Fin n → Bool) ℂ :=
  fun x y => (-1 : ℂ) ^ phaseExp A x y

/-- The zero assignment on the rows. -/
def zRows {m : ℕ} : Fin m → Bool := fun _ => false

/-- The indicator of a single row. -/
def eRow {m : ℕ} (i : Fin m) : Fin m → Bool := fun k => decide (k = i)

/-- The zero assignment on the columns. -/
def zCols {n : ℕ} : Fin n → Bool := fun _ => false

/-- The indicator of a single column. -/
def eCol {n : ℕ} (j : Fin n) : Fin n → Bool := fun k => decide (k = j)

@[simp] lemma phaseExp_zRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (y : Fin n → Bool) :
    phaseExp A (zRows : Fin m → Bool) y = 0 := by
  unfold phaseExp zRows
  simp

@[simp] lemma phaseExp_zCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (x : Fin m → Bool) :
    phaseExp A x (zCols : Fin n → Bool) = 0 := by
  unfold phaseExp zCols
  simp

/-- On the indicator of a row, the exponent is the number of true cross pairs in that row. -/
lemma phaseExp_eRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) (y : Fin n → Bool) :
    phaseExp A (eRow i) y =
      ∑ j : Fin n, (if A i j = true ∧ y j = true then (1 : ℕ) else 0) := by
  unfold phaseExp eRow
  rw [Finset.sum_eq_single i]
  rotate_left
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro j _
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ i) h
  · simp

/-- On the all-false column assignment the phase matrix is constantly one. -/
@[simp] lemma phaseMatrix_zRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (y : Fin n → Bool) :
    phaseMatrix A (zRows : Fin m → Bool) y = 1 := by
  simp [phaseMatrix]

/-- The phase matrix of a row indicator at the zero column assignment is one. -/
@[simp] lemma phaseMatrix_eRow_zCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    phaseMatrix A (eRow i) (zCols : Fin n → Bool) = 1 := by
  simp [phaseMatrix]

/-- At the indicator of a column where the cross entry is true, the phase is `-1`. -/
lemma phaseMatrix_eRow_eCol {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) (j : Fin n)
    (hA : A i j = true) :
    phaseMatrix A (eRow i) (eCol j) = -1 := by
  have hsum : phaseExp A (eRow i) (eCol j) = 1 := by
    rw [phaseExp_eRow]
    rw [Finset.sum_eq_single j]
    rotate_left
    · intro k _ hk
      simp [eCol, hk]
    · intro h
      exact absurd (Finset.mem_univ j) h
    · simp [eCol, hA]
  simp [phaseMatrix, hsum]

/-- **The phase matrix of the zero cross-adjacency is all ones**, hence of rank one. -/
theorem phaseMatrix_zero_rank_one {m n : ℕ} :
    (phaseMatrix (zeroMat : Matrix (Fin m) (Fin n) Bool)).rank = 1 := by
  have hmat : phaseMatrix (zeroMat : Matrix (Fin m) (Fin n) Bool) =
      Matrix.vecMulVec (fun _ : Fin m → Bool => (1 : ℂ)) (fun _ : Fin n → Bool => 1) := by
    ext x y
    simp [phaseMatrix, phaseExp, Matrix.vecMulVec_apply]
  rw [hmat]
  refine rank_vecMulVec_eq_one _ _ ?_ ?_
  · intro h
    have hx := congrFun h (zRows : Fin m → Bool)
    simp at hx
  · intro h
    have hx := congrFun h (zCols : Fin n → Bool)
    simp at hx

/-- **A nonzero cross-adjacency gives rank at least two.** -/
theorem two_le_phaseMatrix_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (hA : ¬ IsZeroMat A) : 2 ≤ (phaseMatrix A).rank := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j = true := by
    by_contra h
    apply hA
    intro i j
    by_contra h'
    exact h ⟨i, j, by simpa using h'⟩
  -- two rows: the zero-row (all ones) and the row of `i`
  have hLI : LinearIndependent ℂ
      ![phaseMatrix A (zRows : Fin m → Bool), phaseMatrix A (eRow i)] := by
    rw [Fintype.linearIndependent_iff]
    intro s hs
    have h1 := congrFun hs (zCols : Fin n → Bool)
    have h2 := congrFun hs (eCol j)
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, phaseMatrix_zRows, phaseMatrix_eRow_zCols,
      phaseMatrix_eRow_eCol A i j hij, smul_eq_mul, mul_one] at h1 h2
    ring_nf at h1 h2
    have h2s : (2 : ℂ) * s 1 = 0 := by linear_combination h1 - h2
    have hs1 : s 1 = 0 := (mul_eq_zero.mp h2s).resolve_left (by norm_num)
    have h0s : (2 : ℂ) * s 0 = 0 := by linear_combination h1 + h2
    have hsum : s 0 = 0 := (mul_eq_zero.mp h0s).resolve_left (by norm_num)
    intro k
    fin_cases k
    · exact hsum
    · exact hs1
  -- the pair spans a two-dimensional subspace of the row span
  have hspan_pair : Submodule.span ℂ (Set.range ![phaseMatrix A (zRows : Fin m → Bool),
      phaseMatrix A (eRow i)]) ≤
      Submodule.span ℂ (Set.range (phaseMatrix A).row) := by
    apply Submodule.span_le.2
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact Submodule.subset_span ⟨zRows, rfl⟩
    · exact Submodule.subset_span ⟨eRow i, rfl⟩
  have hpair : Module.finrank ℂ
      (Submodule.span ℂ (Set.range ![phaseMatrix A (zRows : Fin m → Bool),
        phaseMatrix A (eRow i)])) = 2 := by
    rw [finrank_span_eq_card hLI]
    simp
  have hrank := (phaseMatrix A).rank_eq_finrank_span_row
  rw [hrank]
  have hmono := Submodule.finrank_mono hspan_pair
  omega

/-- **P9.27, the phase-kernel criterion**: the phase matrix has rank one iff the cross-adjacency
matrix vanishes. -/
theorem phaseMatrix_rank_one_iff_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    (phaseMatrix A).rank = 1 ↔ IsZeroMat A := by
  constructor
  · intro h
    by_contra hA
    have h2 := two_le_phaseMatrix_rank A hA
    omega
  · intro hA
    have hzero : A = zeroMat := by
      funext i j
      exact hA i j
    rw [hzero]
    exact phaseMatrix_zero_rank_one

/-- **P9.27, the summary**: on the graph-state subfamily the cut matrix is a nonzero diagonal
rescaling of the phase matrix `K_A` of the `𝔽₂` cross-adjacency matrix `A` (cited amplitude formula),
so `rank1` across the cut holds iff `A` vanishes (`phaseMatrix_rank_one_iff_zero`); deciding this is
the polynomial computation "read off `A`, test it is zero". The sharper formula
`rank K_A = 2^{rank_{𝔽₂} A}` and the general Clifford/tableau criterion are not formalised. -/
theorem clifford_subclass_summary {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    ((phaseMatrix A).rank = 1 ↔ IsZeroMat A) ∧
      ((phaseMatrix A).rank = 1 → ∀ i j, A i j = false) :=
  ⟨phaseMatrix_rank_one_iff_zero A, fun h i j => (phaseMatrix_rank_one_iff_zero A).mp h i j⟩

end QuantumComplexityTheory.Shallow2DBoundary.CliffordSubclass
