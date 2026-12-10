import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.Rank
import QuantumComplexityTheory.Shallow2DBoundary.StripRank
import QuantumComplexityTheory.Shallow2DBoundary.PiSplit
import QuantumComplexityTheory.Shallow2DBoundary.Density
import QuantumComplexityTheory.Shallow2DBoundary.ReducedStateFactor
import QuantumComplexityTheory.Shallow2DBoundary.KronPartialTrace
import QuantumComplexityTheory.Shallow2DBoundary.TensorWitness

set_option autoImplicit false

/-!

# shallow-2d formalization: the marginal consistency of the reduced state

**Marginal consistency.** For `A ⊆ S`, `B ⊆ Sᶜ` and `Disjoint A B`, tracing out the
`B`-factor of the reduced state `ρ_{A ∪ B}` returns the reduced state `ρ_A`:

`partialTraceRight (rhoUnionSplit ψ S A B hA hB hdisj) = rho ψ A`.

This is the state-level companion of the matrix identity
`KronPartialTrace.partialTraceRight_kron`: reading `ρ_{A ∪ B}` as a matrix indexed by
`(↥A → Bool) × (↥B → Bool)` and summing the diagonal over `B` is exactly the partial
trace over the complement of `A`.

## Contents

* `margAssign A B k c`: fold an assignment `k` on `B` and an assignment `c` off
  `A ∪ B` into an assignment off `A` (`B` wins on its own sites);
* `margEquiv hdisj`: the bijection
  `ComplAssign A ≃ (↥B → Bool) × ComplAssign (A ∪ B)` (restrict an assignment off
  `A` to `B` and to the complement of `A ∪ B`); it is the index bookkeeping behind
  the reordering of the two nested sums;
* `unionRhoRowEquiv_symm_left` / `unionRhoRowEquiv_symm_right`: the reindexing
  `ReducedStateFactor.unionRhoRowEquiv` reads an assignment on `A ∪ B` off the pair
  `(p, k)` on the two pieces;
* `glueBits_margAssign`: the key pointwise identity
  `glueBits (A ∪ B) (e.symm (p, k)) c = glueBits A p (margAssign A B k c)`;
* `partialTraceRight_rhoUnionSplit`: **the marginal consistency**;
* `partialTraceRight_kron_of_rhoUnionSplit`: if `ρ_{A ∪ B} = X ⊗ Y` then
  `ρ_A = trace Y • X` (the product-case corollary, via
  `KronPartialTrace.partialTraceRight_kron`);
* `partialTraceRight_trace`: the partial trace preserves the trace, hence
  `rho_trace_eq_rho_trace_union`: `trace ρ_A = trace ρ_{A ∪ B}` (the marginal keeps
  the total mass).

Scope. This file proves the marginal consistency of `rho` and its product-case
corollary **only**. It does **not** prove any expectation factorisation, does not
define or estimate `t_×`, and does not touch any inventory row: in particular it
makes no claim about P9.116, P9.118 or the shallow-2d simulation problem.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped ComplexConjugate BigOperators

noncomputable section

/-! ### Folding an assignment off `A` from one on `B` and one off `A ∪ B` -/

/-- **Fold `B` into the complement of `A`.** Given an assignment `k` on `B` and an
assignment `c` on the complement of `A ∪ B`, produce an assignment off `A`: on a site
of `B` read `k`, otherwise read `c`. The definition needs `B` and the complement of
`A ∪ B` to be disjoint, which holds by construction. -/
def margAssign {n : ℕ} (A B : Finset (Fin n)) (k : ↥B → Bool)
    (c : ComplAssign (A ∪ B)) : ComplAssign A :=
  fun q =>
    if h : (q : Fin n) ∈ B then k ⟨q.1, h⟩
    else c ⟨q.1, mem_complFilter.mpr (by
      rw [Finset.mem_union, not_or]
      exact ⟨mem_complFilter.mp q.2, h⟩)⟩

/-- On a site of `B`, `margAssign` reads the assignment `k` on `B`. -/
@[simp]
lemma margAssign_apply_mem {n : ℕ} {A B : Finset (Fin n)} (k : ↥B → Bool)
    (c : ComplAssign (A ∪ B)) {i : Fin n} (hiA : i ∉ A) (hiB : i ∈ B) :
    margAssign A B k c ⟨i, mem_complFilter.mpr hiA⟩ = k ⟨i, hiB⟩ := by
  rw [margAssign, dite_eq_left hiB]

/-- Off `B`, `margAssign` reads the assignment `c` on the complement of `A ∪ B`. -/
@[simp]
lemma margAssign_apply_not_mem {n : ℕ} {A B : Finset (Fin n)} (k : ↥B → Bool)
    (c : ComplAssign (A ∪ B)) {i : Fin n} (hiA : i ∉ A) (hiB : i ∉ B) :
    margAssign A B k c ⟨i, mem_complFilter.mpr hiA⟩ =
      c ⟨i, mem_complFilter.mpr (by
        rw [Finset.mem_union, not_or]
        exact ⟨hiA, hiB⟩)⟩ := by
  rw [margAssign, dite_eq_right hiB]

/-! ### The reindexing `ComplAssign A ≃ B × ComplAssign (A ∪ B)` -/

/-- **The complement of `A` splits into `B` and the complement of `A ∪ B`.** This is
the index bookkeeping behind the reordering of the two nested sums in the marginal
consistency. -/
def margEquiv {n : ℕ} (A B : Finset (Fin n)) (hdisj : Disjoint A B) :
    ComplAssign A ≃ ((↥B → Bool) × ComplAssign (A ∪ B)) where
  toFun c' :=
    (fun q => c' ⟨q.1, mem_complFilter.mpr
        (fun hqA => Finset.disjoint_left.mp hdisj hqA q.2)⟩,
      fun q => c' ⟨q.1, mem_complFilter.mpr
        (fun hqA => mem_complFilter.mp q.2 (Finset.mem_union_left B hqA))⟩)
  invFun x := margAssign A B x.1 x.2
  left_inv c' := by
    funext q
    by_cases hqB : (q : Fin n) ∈ B
    · simp only [margAssign, dite_eq_left hqB]
    · simp only [margAssign, dite_eq_right hqB]
  right_inv x := by
    obtain ⟨k, c⟩ := x
    refine Prod.ext ?_ ?_
    · funext q
      have hqA : (q : Fin n) ∉ A :=
        fun h => Finset.disjoint_left.mp hdisj h q.2
      exact margAssign_apply_mem k c hqA q.2
    · funext q
      have hqU : (q : Fin n) ∉ A ∪ B := mem_complFilter.mp q.2
      rw [Finset.mem_union, not_or] at hqU
      exact margAssign_apply_not_mem k c hqU.1 hqU.2

/-- The inverse of `margEquiv` is `margAssign`. -/
@[simp]
lemma margEquiv_symm_apply {n : ℕ} {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (x : (↥B → Bool) × ComplAssign (A ∪ B)) :
    (margEquiv A B hdisj).symm x = margAssign A B x.1 x.2 :=
  rfl

/-! ### Reading `unionRhoRowEquiv` on `A` and on `B` -/

/-- **`unionRhoRowEquiv` reads the `A`-part.** The reindexed assignment on `A ∪ B`
takes the value of `p` at a site of `A`. -/
lemma unionRhoRowEquiv_symm_left {n : ℕ} {S A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B)
    (p : ↥A → Bool) (k : ↥B → Bool) {i : Fin n} (hiA : i ∈ A) :
    (unionRhoRowEquiv hA hB hdisj).symm (p, k)
        ⟨i, Finset.mem_union_left B hiA⟩ = p ⟨i, hiA⟩ := by
  have hiS : i ∈ S := hA hiA
  simp only [unionRhoRowEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, assignSplit_symm_apply, dite_eq_left hiS]
  exact congrArg p (Subtype.ext rfl)

/-- **`unionRhoRowEquiv` reads the `B`-part.** The reindexed assignment on `A ∪ B`
takes the value of `k` at a site of `B`. -/
lemma unionRhoRowEquiv_symm_right {n : ℕ} {S A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B)
    (p : ↥A → Bool) (k : ↥B → Bool) {i : Fin n} (hiB : i ∈ B) :
    (unionRhoRowEquiv hA hB hdisj).symm (p, k)
        ⟨i, Finset.mem_union_right A hiB⟩ = k ⟨i, hiB⟩ := by
  have hiC : i ∈ complFinset S := hB hiB
  have hiS : i ∉ S := mem_complFinset.mp hiC
  simp only [unionRhoRowEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, assignSplit_symm_apply, dite_eq_right hiS]
  exact congrArg k (Subtype.ext rfl)

/-! ### The glued bit string of the split assignment -/

/-- **The glued bit string only depends on the folds.** Gluing the reindexed
assignment `e.symm (p, k)` on `A ∪ B` with `c` off `A ∪ B` gives the same bit string
as gluing `p` on `A` with `margAssign A B k c` off `A`. -/
theorem glueBits_margAssign {n : ℕ} {S A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B)
    (p : ↥A → Bool) (k : ↥B → Bool) (c : ComplAssign (A ∪ B)) :
    glueBits (A ∪ B) ((unionRhoRowEquiv hA hB hdisj).symm (p, k)) c =
      glueBits A p (margAssign A B k c) := by
  funext i
  by_cases hiA : i ∈ A
  · have hiS : i ∈ S := hA hiA
    rw [glueBits, dite_eq_left (Finset.mem_union_left B hiA), glueBits,
      dite_eq_left hiA, unionRhoRowEquiv_symm_left hA hB hdisj p k hiA]
  · by_cases hiB : i ∈ B
    · rw [glueBits, dite_eq_left (Finset.mem_union_right A hiB), glueBits,
        dite_eq_right hiA,
        unionRhoRowEquiv_symm_right hA hB hdisj p k hiB]
      rw [margAssign_apply_mem k c hiA hiB]
    · have hiU : i ∉ A ∪ B := by
        rw [Finset.mem_union, not_or]
        exact ⟨hiA, hiB⟩
      rw [glueBits, dite_eq_right hiU, glueBits, dite_eq_right hiA,
        margAssign_apply_not_mem k c hiA hiB]

/-! ### Marginal consistency -/

/-- **Marginal consistency of the reduced state.** For `A ⊆ S`, `B ⊆ Sᶜ` and
`Disjoint A B`, taking the partial trace of the reindexed reduced state `ρ_{A ∪ B}`
over the `B`-factor returns `ρ_A`.

After unfolding both `rho` definitions the two sides are the same double sum: the
left one runs over `(k, c) ∈ (↥B → Bool) × ComplAssign (A ∪ B)` and the right one over
`ComplAssign A`, and `margEquiv` identifies the two index sets through
`glueBits_margAssign`. -/
theorem partialTraceRight_rhoUnionSplit {n : ℕ} {ψ : State n} {S A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B) :
    partialTraceRight (rhoUnionSplit ψ S A B hA hB hdisj) = rho ψ A := by
  funext p q
  rw [partialTraceRight_apply]
  simp only [rhoUnionSplit, Matrix.submatrix_apply, rho_apply]
  rw [← Fintype.sum_prod_type (f := fun x : (↥B → Bool) × ComplAssign (A ∪ B) =>
    ψ (glueBits (A ∪ B) ((unionRhoRowEquiv hA hB hdisj).symm (p, x.1)) x.2) *
      star (ψ (glueBits (A ∪ B) ((unionRhoRowEquiv hA hB hdisj).symm (q, x.1)) x.2)))]
  refine Fintype.sum_equiv (margEquiv A B hdisj).symm _ _ ?_
  rintro ⟨k, c⟩
  show ψ (glueBits (A ∪ B) ((unionRhoRowEquiv hA hB hdisj).symm (p, k)) c) *
      star (ψ (glueBits (A ∪ B) ((unionRhoRowEquiv hA hB hdisj).symm (q, k)) c)) =
    ψ (glueBits A p (margAssign A B k c)) *
      star (ψ (glueBits A q (margAssign A B k c)))
  rw [glueBits_margAssign hA hB hdisj p k c,
    glueBits_margAssign hA hB hdisj q k c]

/-- **The product case.** If the reduced state `ρ_{A ∪ B}` is the Kronecker product
`X ⊗ Y` across `A | B`, then `ρ_A = trace Y • X`: marginalising a product removes the
second factor up to its trace. -/
theorem partialTraceRight_kron_of_rhoUnionSplit {n : ℕ} {ψ : State n}
    {S A B : Finset (Fin n)} (hA : A ⊆ S) (hB : B ⊆ complFinset S)
    (hdisj : Disjoint A B) {X : Matrix (↥A → Bool) (↥A → Bool) ℂ}
    {Y : Matrix (↥B → Bool) (↥B → Bool) ℂ}
    (h : rhoUnionSplit ψ S A B hA hB hdisj = kron X Y) :
    rho ψ A = (Matrix.trace Y) • X := by
  rw [← partialTraceRight_rhoUnionSplit hA hB hdisj, h, partialTraceRight_kron]

/-! ### The marginal keeps the total mass -/

/-- **The partial trace preserves the trace.** Summing the diagonal of
`partialTraceRight M` over the first factor and over the second factor is the same
double sum as the diagonal of `M`. -/
theorem partialTraceRight_trace {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix (m × n) (m × n) ℂ) :
    (partialTraceRight M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTraceRight_apply]
  rw [← Fintype.sum_prod_type (f := fun x : m × n => M x x)]

/-- The trace is invariant under reindexing a matrix along an equivalence. -/
theorem trace_submatrix_equiv {m m' : Type*} [Fintype m] [Fintype m']
    (M : Matrix m m ℂ) (e : m ≃ m') :
    (M.submatrix e.symm e.symm).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => M i i)

/-- **The marginal consistency preserves the total mass**:
`trace ρ_A = trace ρ_{A ∪ B}`. -/
theorem rho_trace_eq_rho_trace_union {n : ℕ} (ψ : State n) {S A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B) :
    (rho ψ A).trace = (rho ψ (A ∪ B)).trace := by
  rw [← partialTraceRight_rhoUnionSplit hA hB hdisj, partialTraceRight_trace]
  exact trace_submatrix_equiv (rho ψ (A ∪ B)) (unionRhoRowEquiv hA hB hdisj)

end

end QuantumComplexityTheory.Shallow2DBoundary
