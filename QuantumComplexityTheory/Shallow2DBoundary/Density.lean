import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.FamilyProduct
import QuantumComplexityTheory.Shallow2DBoundary.StripRank
import QuantumComplexityTheory.Shallow2DBoundary.MPSBridge

/-!

# shallow-2d formalization: the reduced density matrix (B-class infrastructure)

The B-class rows of the shallow-2d inventory (conditional mutual information and
entropy statements) need the **reduced density matrix** of a pure state on a
boundary set `S`, not just the cut matrix `cutMatrix ψ S`. This file supplies
that first block of infrastructure:

* `rho ψ S` is the partial trace of `|ψ⟩⟨ψ|` over the complement of `S`,
  written directly as a Gram matrix of the rows of the cut matrix;
* `rho_eq_mul_conjTranspose` identifies it with `cutMatrix ψ S * (cutMatrix ψ S)ᴴ`;
* `rho_isHermitian` (and the pointwise form `rho_swap`) record Hermiticity, and
  `rho_posSemidef` records positive semidefiniteness;
* `rho_trace` records the trace as the diagonal double sum, with the
  manifestly nonnegative-real form `rho_trace_eq_sum_normSq`; reindexing along
  the bijection `cutSplitEquiv` gives **trace = total mass**,
  `rho_trace_eq_coe_sum_normSq : (rho ψ S).trace = ↑(∑ x, ‖ψ x‖²)`;
* `rho_rank_le` bounds the rank by the cut rank, and `rho_rank_eq_cutRank`
  upgrades this to an equality (the reduced density matrix of a *pure* state has
  exactly the Schmidt rank);
* for a product state, `rho_productVec_eq_smul_vecMulVec` exhibits `rho` as a
  scalar multiple of a rank-one outer product and `rho_productVec_rank_le_one`
  bounds its rank by one.

Scope. This file only builds the carrier and its elementary algebraic
properties. It does **not** define the von Neumann entropy, the mutual
information or the conditional mutual information, does not prove
`tr ρ = 1` for normalized states (there is no normalization predicate on
`State n`), and does not touch any inventory row. In particular it makes no
claim about P9.78 or about the shallow-2d problem as a whole.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-! ### Index types of the two sides of a cut -/

/-- Assignments of bits to the sites outside `S` (the traced-out side). -/
abbrev ComplAssign {n : ℕ} (S : Finset (Fin n)) : Type :=
  ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool

/-- **Splitting a bit string across a cut.** A pair of assignments, one on `S`
and one on its complement, glues to a full `n`-bit string (`glueBits`), and every
bit string arises this way exactly once. -/
def cutSplitEquiv {n : ℕ} (S : Finset (Fin n)) :
    (↥S → Bool) × ComplAssign S ≃ BitString n where
  toFun p := glueBits S p.1 p.2
  invFun x :=
    (fun q : ↥S => x q.1,
      fun q : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) => x q.1)
  left_inv p := by
    obtain ⟨a, c⟩ := p
    have h1 : (fun q : ↥S => glueBits S a c (q : Fin n)) = a := by
      funext q
      have hq : (q : Fin n) ∈ S := q.2
      rw [glueBits, dite_eq_left hq]
    have h2 : (fun q : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) =>
        glueBits S a c (q : Fin n)) = c := by
      funext q
      have hq : (q : Fin n) ∉ S := (Finset.mem_filter.mp q.2).2
      rw [glueBits, dite_eq_right hq]
    exact Prod.ext h1 h2
  right_inv x := by
    funext q
    by_cases h : q ∈ S <;> simp [glueBits, h]

/-! ### The reduced density matrix -/

/-- **The reduced density matrix on `S`.** Entry `(a,b)` is the inner product of
the two cut-matrix rows indexed by the assignments `a`, `b` on `S`, i.e. the sum
over all assignments `c` on the complement of `ψ(a·c) * conj ψ(b·c)`.

This is the partial trace of `|ψ⟩⟨ψ|` over the complement of `S`, written
through `glueBits` (the same gluing that defines `cutMatrix`). -/
def rho {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    Matrix (↥S → Bool) (↥S → Bool) ℂ :=
  fun a b => ∑ c : ComplAssign S,
    ψ (glueBits S a c) * star (ψ (glueBits S b c))

@[simp]
lemma rho_apply {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    (a b : ↥S → Bool) :
    rho ψ S a b = ∑ c : ComplAssign S,
      ψ (glueBits S a c) * star (ψ (glueBits S b c)) :=
  rfl

/-- The reduced density matrix is the Gram matrix of the rows of the cut matrix:
`rho ψ S = cutMatrix ψ S * (cutMatrix ψ S)ᴴ`. -/
theorem rho_eq_mul_conjTranspose {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    rho ψ S = cutMatrix ψ S * Matrix.conjTranspose (cutMatrix ψ S) := by
  funext a b
  rw [rho_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Matrix.conjTranspose_apply]
  rfl

/-! ### Hermiticity -/

/-- **The reduced density matrix is Hermitian**, in the pointwise form
`ρ a b = conj (ρ b a)`. -/
theorem rho_swap {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    (a b : ↥S → Bool) :
    rho ψ S a b = star (rho ψ S b a) := by
  rw [rho_apply, rho_apply, star_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [star_mul, star_star, mul_comm]

/-- **The reduced density matrix is Hermitian**: `rho ψ S = (rho ψ S)ᴴ`. -/
theorem rho_hermitian {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    rho ψ S = Matrix.conjTranspose (rho ψ S) := by
  rw [rho_eq_mul_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- `rho ψ S` satisfies `Matrix.IsHermitian`. -/
theorem rho_isHermitian {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    (rho ψ S).IsHermitian :=
  (rho_hermitian ψ S).symm

section ComplexOrderPosSemidef

open scoped ComplexOrder

/-- **The reduced density matrix is positive semidefinite**, `ρ ⪰ 0`: it is
`M * Mᴴ` for the cut matrix `M`. -/
theorem rho_posSemidef {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    (rho ψ S).PosSemidef := by
  rw [rho_eq_mul_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- **The trace of the reduced density matrix is nonnegative** in the order of
`ℂ` (it is a sum of squared norms). -/
theorem rho_trace_nonneg {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    0 ≤ (rho ψ S).trace :=
  (rho_posSemidef ψ S).trace_nonneg

end ComplexOrderPosSemidef

/-! ### The trace -/

/-- **The trace of the reduced density matrix** is the diagonal double sum over
the assignments on `S` and on its complement. -/
theorem rho_trace {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    (rho ψ S).trace = ∑ a : ↥S → Bool, ∑ c : ComplAssign S,
      ψ (glueBits S a c) * star (ψ (glueBits S a c)) := by
  simp [Matrix.trace, rho]

/-- **The trace in nonnegative-real form**: each diagonal entry `z * conj z` is
the (real) squared norm of `z`, cast to `ℂ`. For a normalized state the right
side is the total mass `∑ x, ‖ψ x‖² = 1`. -/
theorem rho_trace_eq_sum_normSq {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    (rho ψ S).trace = ∑ a : ↥S → Bool, ∑ c : ComplAssign S,
      ((Complex.normSq (ψ (glueBits S a c)) : ℝ) : ℂ) := by
  rw [rho_trace]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => ?_))
  simpa using Complex.mul_conj (ψ (glueBits S a c))

/-- The trace of `rho` as a real number: the total squared norm of the state,
split according to the cut. -/
def rhoTraceReal {n : ℕ} (ψ : State n) (S : Finset (Fin n)) : ℝ :=
  ∑ a : ↥S → Bool, ∑ c : ComplAssign S, Complex.normSq (ψ (glueBits S a c))

/-- `trace (rho ψ S)` is the complex cast of the real number `rhoTraceReal ψ S`. -/
theorem rho_trace_eq_coe_rhoTraceReal {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    (rho ψ S).trace = (rhoTraceReal ψ S : ℂ) := by
  rw [rho_trace, rhoTraceReal]
  simp only [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => ?_))
  simpa using Complex.mul_conj (ψ (glueBits S a c))

/-- `rhoTraceReal` is nonnegative (it is a sum of squared norms). -/
theorem rhoTraceReal_nonneg {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    0 ≤ rhoTraceReal ψ S := by
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun c _ => ?_))
  exact Complex.normSq_nonneg _

/-- **The trace of `rho` is the total mass of the state.** Summing the squared
norms over the two sides of the cut reproduces the full sum over `n`-bit
strings; the reindexing is the bijection `cutSplitEquiv` given by `glueBits`. -/
theorem rhoTraceReal_eq_sum_normSq {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    rhoTraceReal ψ S = ∑ x : BitString n, Complex.normSq (ψ x) := by
  rw [rhoTraceReal, ← Finset.sum_product', Finset.univ_product_univ]
  exact Fintype.sum_equiv (cutSplitEquiv S) _ _ (fun p => rfl)

/-- **`trace (rho ψ S)` is the complex cast of the total mass** `∑ x, ‖ψ x‖²`. -/
theorem rho_trace_eq_coe_sum_normSq {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    (rho ψ S).trace = ((∑ x : BitString n, Complex.normSq (ψ x)) : ℂ) := by
  rw [rho_trace_eq_coe_rhoTraceReal, rhoTraceReal_eq_sum_normSq, Complex.ofReal_sum]

/-! ### Rank: the reduced density matrix of a pure state has the Schmidt rank -/

/-- **The rank of `rho` is at most the cut rank.** -/
theorem rho_rank_le {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    (rho ψ S).rank ≤ cutRank ψ S := by
  rw [rho_eq_mul_conjTranspose]
  exact Matrix.rank_mul_le_left _ _

section ComplexOrderRank

open scoped ComplexOrder

/-- **The rank of `rho` equals the cut rank.** For a pure state the reduced
density matrix on either side of a cut has rank equal to the Schmidt rank of the
cut (the rank of the cut matrix). The proof is the Mathlib identity
`Matrix.rank_self_mul_conjTranspose`; the `ComplexOrder` order instances on `ℂ`
are opened only inside this section. -/
theorem rho_rank_eq_cutRank {n : ℕ} (ψ : State n) (S : Finset (Fin n)) :
    (rho ψ S).rank = cutRank ψ S := by
  rw [rho_eq_mul_conjTranspose]
  exact Matrix.rank_self_mul_conjTranspose _

end ComplexOrderRank

/-! ### Product states: `rho` is a scalar multiple of a rank-one outer product -/

/-- The left local factor of a product state, restricted to `S`. -/
def localLeft {n : ℕ} (φ : Fin n → Bool → ℂ) (S : Finset (Fin n)) :
    (↥S → Bool) → ℂ :=
  fun a => ∏ i : ↥S, φ i.1 (a i)

/-- The right local factor of a product state, restricted to the complement of
`S` (the traced-out side). -/
def localCompl {n : ℕ} (φ : Fin n → Bool → ℂ) (S : Finset (Fin n)) :
    ComplAssign S → ℂ :=
  fun c => ∏ j : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)), φ j.1 (c j)

/-- A product state evaluated at a glued bit string is the product of its two
local factors. -/
theorem productVec_glueBits {n : ℕ} (φ : Fin n → Bool → ℂ) (S : Finset (Fin n))
    (a : ↥S → Bool) (c : ComplAssign S) :
    productVec φ (glueBits S a c) = localLeft φ S a * localCompl φ S c := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not
    (Finset.univ : Finset (Fin n)) (fun q : Fin n => q ∈ S)
    (fun q : Fin n => φ q (glueBits S a c q))
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at hsplit
  simp only [productVec, localLeft, localCompl]
  rw [← hsplit]
  congr 1
  · rw [← Finset.prod_coe_sort (s := S)
      (f := fun q : Fin n => φ q (glueBits S a c q))]
    refine Finset.prod_congr rfl (fun q _ => ?_)
    have hq : (q : Fin n) ∈ S := q.2
    simp only [glueBits, dite_eq_left hq]
  · rw [← Finset.prod_coe_sort
      (s := Finset.univ.filter (fun q : Fin n => q ∉ S))
      (f := fun q : Fin n => φ q (glueBits S a c q))]
    refine Finset.prod_congr rfl (fun q _ => ?_)
    have hq : (q : Fin n) ∉ S := (Finset.mem_filter.mp q.2).2
    simp only [glueBits, dite_eq_right hq]

/-- **`rho` of a product state, pointwise**: the complement sum factors out as
the scalar `∑ c, |localCompl c|²`. -/
theorem rho_productVec_apply {n : ℕ} (φ : Fin n → Bool → ℂ) (S : Finset (Fin n))
    (a b : ↥S → Bool) :
    rho (productVec φ) S a b =
      localLeft φ S a * star (localLeft φ S b) *
        (∑ c : ComplAssign S, localCompl φ S c * star (localCompl φ S c)) := by
  rw [rho_apply]
  have hterm : ∀ c : ComplAssign S,
      productVec φ (glueBits S a c) * star (productVec φ (glueBits S b c)) =
        (localLeft φ S a * star (localLeft φ S b)) *
          (localCompl φ S c * star (localCompl φ S c)) := by
    intro c
    rw [productVec_glueBits, productVec_glueBits, star_mul]
    ring
  calc
    (∑ c : ComplAssign S,
        productVec φ (glueBits S a c) * star (productVec φ (glueBits S b c)))
        = ∑ c : ComplAssign S, (localLeft φ S a * star (localLeft φ S b)) *
            (localCompl φ S c * star (localCompl φ S c)) :=
          Finset.sum_congr rfl (fun c _ => hterm c)
    _ = (localLeft φ S a * star (localLeft φ S b)) *
          ∑ c : ComplAssign S, localCompl φ S c * star (localCompl φ S c) := by
          rw [Finset.mul_sum]

/-- **`rho` of a product state is a scalar multiple of an outer product.** -/
theorem rho_productVec_eq_smul_vecMulVec {n : ℕ} (φ : Fin n → Bool → ℂ)
    (S : Finset (Fin n)) :
    rho (productVec φ) S =
      (∑ c : ComplAssign S, localCompl φ S c * star (localCompl φ S c)) •
        Matrix.vecMulVec (localLeft φ S) (fun b => star (localLeft φ S b)) := by
  funext a b
  rw [rho_productVec_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

/-- **The rank of `rho` on a product state is at most one** (it is a scalar
multiple of a rank-one matrix). -/
theorem rho_productVec_rank_le_one {n : ℕ} (φ : Fin n → Bool → ℂ)
    (S : Finset (Fin n)) :
    (rho (productVec φ) S).rank ≤ 1 := by
  have hvec : rho (productVec φ) S = Matrix.vecMulVec
      (fun a => (∑ c : ComplAssign S, localCompl φ S c * star (localCompl φ S c)) *
        localLeft φ S a)
      (fun b => star (localLeft φ S b)) := by
    funext a b
    rw [rho_productVec_apply, Matrix.vecMulVec_apply]
    ring
  rw [hvec]
  exact Matrix.rank_vecMulVec_le _ _

end

end QuantumComplexityTheory.Shallow2DBoundary
