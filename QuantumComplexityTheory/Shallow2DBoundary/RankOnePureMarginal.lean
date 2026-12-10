import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.Density
import QuantumComplexityTheory.Shallow2DBoundary.Rank
import QuantumComplexityTheory.Shallow2DBoundary.ReducedStateFactor
import QuantumComplexityTheory.Shallow2DBoundary.ReducedStateFactorNormalized
import QuantumComplexityTheory.Shallow2DBoundary.QubitPurityComplete

set_option autoImplicit false

/-!

# shallow-2d formalization: P26-5.2, cut rank one iff the marginal is pure

Proposition 5.2 of the P26 source document (`VALT-LOWER-P26.md`; paper index
`P26-5.2`) is the definition-level equivalence behind the rank-one decision
problem: for a pure state `ψ` and a boundary set `S`, the cut matrix across
`S | Sᶜ` has rank one **iff** the reduced state on `S` is pure. The informal
statement in the paper is `rank(B_S) = 1 ⟺ ρ_S 纯`.

This file records:

* `IsPureMarginal ψ S`, the formal reading of "the marginal `ρ_S` is pure":
  the reduced density matrix `rho ψ S` of `Density.lean` has rank one;
* `cutRank_eq_one_iff_pureMarginal` (**P26-5.2**), obtained from the
  rank/ Schmidt-rank identity `rho_rank_eq_cutRank` of `Density.lean` by
  unfolding `IsPureMarginal` and rewriting;
* the two one-sided corollaries `pureMarginal_of_cutRank_eq_one` and
  `cutRank_eq_one_of_pureMarginal`, and the transparent identification with the
  bundled predicate `IsRankOneCut` (`pureMarginal_iff_isRankOneCut`);
* `pureMarginal_iff_exists_vecMulVec`: a pure marginal is exactly a rank-one
  dyad `ρ_S = vecMulVec φ (star φ)` with `φ ≠ 0`. The forward direction reads
  the rank-one factorisation of the **cut matrix** (`Basic.exists_vecMulVec_of_rank_eq_one`)
  and pushes it through `rho_eq_mul_conjTranspose`, so that the outer product is
  written with one vector and its conjugate; the normalising scalar
  `∑ c, ‖w c‖²` is a squared norm, hence a nonnegative real and rescaled by its
  square root;
* `trace_mul_self_eq_trace_mul_trace_of_rank_eq_one`: for a rank-one matrix the
  trace of the square is the square of the trace; consequently
  `trace_mul_self_eq_one_of_pureMarginal` says that a **normalised** state with
  a pure marginal satisfies `tr (ρ_S · ρ_S) = 1`, and
  `cutRank_ne_one_of_trace_mul_self_ne_one` is the certificate form: for a
  normalised state, `tr (ρ_S²) ≠ 1` refutes `rank(B_S) = 1`;
* the connection with P9.86 (`ReducedStateFactor`): a pure marginal splits the
  state into a product across `S | Sᶜ`
  (`exists_productState_of_pureMarginal`) and, for normalised `ψ`, the marginal
  of `A ∪ B` factorises as a Kronecker product
  (`rho_union_eq_kron_of_pureMarginal`, the normalised form proved in
  `ReducedStateFactorNormalized`);
* two non-vacuity checks: `isPureMarginal_oneState` (the constant amplitude
  state has pure marginal at every `S`) and
  `not_isPureMarginal_bellZero_zero` (a genuinely mixed single-site marginal).

Scope and honest limits. This is a **definition-level equivalence**: the
mathematical content is the identity `rank (M Mᴴ) = rank M` for the cut matrix
`M`, already available as `Density.rho_rank_eq_cutRank`. No new mathematics
beyond the source statement is claimed, and no inventory row other than
`P26-5.2` is touched. The trace criterion is only proved in the direction
"pure marginal ⇒ `tr ρ² = 1`" (for normalised states); the converse
"`tr ρ² = 1` ⇒ rank one" is **not** formalised here, because it needs either
an eigenvalue argument (`tr ρ² = ∑ λᵢ²` plus `∑ λᵢ = 1`) or the equality case
of the Frobenius Cauchy–Schwarz inequality, neither of which is available in
this repository. The dyad form `∃ φ, ρ = vecMulVec φ (star φ)` is the physical
characterisation that **is** proved.

Nothing here modifies an existing module, and `QuantumComplexityTheory.lean` /
`verification/QuantumComplexityTheoryTests.lean` are untouched.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators ComplexConjugate

noncomputable section

variable {n : ℕ}

/-! ### The definition: a marginal is pure when its reduced state has rank one -/

/-- **A marginal is pure** when its reduced density matrix has rank one.

`rho ψ S` is the partial trace of `|ψ⟩⟨ψ|` over the complement of `S`
(`Density.rho`); rank one is the Schmidt-rank-one condition for the cut
`S | Sᶜ`, i.e. the physical statement that the marginal `ρ_S` is a pure state. -/
def IsPureMarginal (ψ : State n) (S : Finset (Fin n)) : Prop :=
  (rho ψ S).rank = 1

/-! ### P26-5.2: the cut rank is one iff the marginal is pure -/

/-- **P26-5.2.** For a pure state `ψ` and a cut `S`, the cut matrix has rank one
iff the reduced density matrix on `S` is pure (has rank one).

This is a symmetric rewriting of `Density.rho_rank_eq_cutRank`,
`(rho ψ S).rank = cutRank ψ S`: already for a *pure* state the rank of the
marginal is the Schmidt rank of the cut, so "rank one" on either side of the
cut matrix is the same condition. No normalisation of `ψ` is needed (and no
nonvanishing hypothesis: `ψ = 0` gives rank zero on both sides). -/
theorem cutRank_eq_one_iff_pureMarginal (ψ : State n) (S : Finset (Fin n)) :
    cutRank ψ S = 1 ↔ IsPureMarginal ψ S := by
  unfold IsPureMarginal
  rw [rho_rank_eq_cutRank]

/-- P26-5.2, forward direction: a rank-one cut has a pure marginal. -/
theorem pureMarginal_of_cutRank_eq_one {ψ : State n} {S : Finset (Fin n)}
    (h : cutRank ψ S = 1) : IsPureMarginal ψ S :=
  (cutRank_eq_one_iff_pureMarginal ψ S).mp h

/-- P26-5.2, backward direction: a pure marginal has a rank-one cut. -/
theorem cutRank_eq_one_of_pureMarginal {ψ : State n} {S : Finset (Fin n)}
    (h : IsPureMarginal ψ S) : cutRank ψ S = 1 :=
  (cutRank_eq_one_iff_pureMarginal ψ S).mpr h

/-- `IsPureMarginal` is the bundled rank-one-cut predicate `IsRankOneCut` of
`Basic.lean`, read on the marginal instead of the cut matrix. -/
theorem pureMarginal_iff_isRankOneCut (ψ : State n) (S : Finset (Fin n)) :
    IsPureMarginal ψ S ↔ IsRankOneCut ψ S :=
  (cutRank_eq_one_iff_pureMarginal ψ S).symm

/-! ### The dyad form: a pure marginal is a rank-one outer product -/

/-- **A rank-one matrix has a nonzero two-vector factorisation.** This is
`Basic.exists_vecMulVec_of_rank_eq_one` plus the observation that a rank-one
matrix is nonzero, so neither factor can vanish. -/
theorem exists_vecMulVec_ne_zero_of_rank_eq_one {α β : Type*} [Fintype β] [DecidableEq β]
    {A : Matrix α β ℂ} (h : A.rank = 1) :
    ∃ (u : α → ℂ) (v : β → ℂ), u ≠ 0 ∧ v ≠ 0 ∧ A = Matrix.vecMulVec u v := by
  obtain ⟨u, v, rfl⟩ := exists_vecMulVec_of_rank_eq_one A h
  have hne : Matrix.vecMulVec u v ≠ 0 := by
    intro h0
    rw [h0, Matrix.rank_zero] at h
    exact Nat.zero_ne_one h
  refine ⟨u, v, ?_, ?_, rfl⟩
  · intro hu
    apply hne
    rw [hu]
    ext a b
    simp [Matrix.vecMulVec_apply]
  · intro hv
    apply hne
    rw [hv]
    ext a b
    simp [Matrix.vecMulVec_apply]

/-- **Rescaling a vector by the square root of a nonnegative scalar** turns the
outer product `u · (star u)` into the appropriate real multiple: this is the
bookkeeping that rewrites `(k : ℂ) • vecMulVec u (star u)` as a single dyad
`vecMulVec φ (star φ)`. The scalar `k` is the squared norm of the traced-out
factor, hence `0 ≤ k`. -/
theorem vecMulVec_sqrt_smul {ι : Type*} (u : ι → ℂ) {k : ℝ} (hk : 0 ≤ k) :
    Matrix.vecMulVec (fun a => ((Real.sqrt k : ℝ) : ℂ) * u a)
        (fun b => star (((Real.sqrt k : ℝ) : ℂ) * u b)) =
      (k : ℂ) • Matrix.vecMulVec u (star u) := by
  ext a b
  have hstar : star ((Real.sqrt k : ℝ) : ℂ) = ((Real.sqrt k : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hsq : ((Real.sqrt k : ℝ) : ℂ) * ((Real.sqrt k : ℝ) : ℂ) = (k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hk]
  have hb : star (((Real.sqrt k : ℝ) : ℂ) * u b) = ((Real.sqrt k : ℝ) : ℂ) * star (u b) := by
    rw [star_mul, hstar, mul_comm]
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, hb, Pi.star_apply]
  rw [← hsq]
  ring

/-- **A marginal is pure iff its reduced state is a single nonzero dyad.**

The physical form of P26-5.2: `ρ_S` is a pure state exactly when it is an outer
product `vecMulVec φ (star φ)` of a nonzero vector with its conjugate. The
forward direction factors the rank-one **cut matrix** and pushes the
factorisation through `rho_eq_mul_conjTranspose`; the scalar left over is the
squared norm of the traced-out factor, and `vecMulVec_sqrt_smul` absorbs its
square root into `φ`. -/
theorem pureMarginal_iff_exists_vecMulVec (ψ : State n) (S : Finset (Fin n)) :
    IsPureMarginal ψ S ↔
      ∃ φ : (↥S → Bool) → ℂ, φ ≠ 0 ∧
        rho ψ S = Matrix.vecMulVec φ (fun b => star (φ b)) := by
  constructor
  · intro h
    have hM : (cutMatrix ψ S).rank = 1 := by
      show cutRank ψ S = 1
      rw [← rho_rank_eq_cutRank]
      exact h
    obtain ⟨u, w, hu, hw, hMuv⟩ := exists_vecMulVec_ne_zero_of_rank_eq_one hM
    -- The reduced state is the real multiple `(∑ c, ‖w c‖²)` of `u · star u`.
    have hρ : rho ψ S = (dotProduct w (star w)) • Matrix.vecMulVec u (star u) := by
      rw [rho_eq_mul_conjTranspose, hMuv, Matrix.conjTranspose_vecMulVec,
        Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
    have hkcast : dotProduct w (star w) = ((∑ c, Complex.normSq (w c) : ℝ) : ℂ) := by
      rw [dotProduct_star_eq_sum_normSq]
      push_cast
      rfl
    have hknonneg : 0 ≤ ∑ c, Complex.normSq (w c) :=
      Finset.sum_nonneg (fun c _ => Complex.normSq_nonneg (w c))
    have hkpos : 0 < ∑ c, Complex.normSq (w c) := by
      obtain ⟨c0, hc0⟩ : ∃ c, w c ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hw (funext fun c => hc c)
      exact Finset.sum_pos' (fun c _ => Complex.normSq_nonneg (w c))
        ⟨c0, Finset.mem_univ c0, Complex.normSq_pos.mpr hc0⟩
    have hs : ((Real.sqrt (∑ c, Complex.normSq (w c)) : ℝ) : ℂ) ≠ 0 := by
      have hpos : 0 < Real.sqrt (∑ c, Complex.normSq (w c)) := Real.sqrt_pos.mpr hkpos
      exact_mod_cast (ne_of_gt hpos)
    refine ⟨fun a => ((Real.sqrt (∑ c, Complex.normSq (w c)) : ℝ) : ℂ) * u a,
      ?_, ?_⟩
    · intro hφ
      apply hu
      funext a
      have hval := congrFun hφ a
      simp only [Pi.zero_apply] at hval ⊢
      exact (mul_eq_zero.mp hval).resolve_left hs
    · rw [hρ, hkcast]
      exact (vecMulVec_sqrt_smul (k := ∑ c, Complex.normSq (w c)) u hknonneg).symm
  · rintro ⟨φ, hφ, hfac⟩
    unfold IsPureMarginal
    rw [hfac]
    refine rank_vecMulVec_eq_one φ (fun b => star (φ b)) hφ ?_
    intro h
    apply hφ
    funext a
    have hval := congrFun h a
    simpa using hval

/-! ### Trace of the square: a one-sided purity criterion -/

/-- **For a rank-one matrix the trace of the square is the square of the
trace.** If `A = vecMulVec u v` then `A * A = (v ⬝ᵥ u) • vecMulVec u v`, so
`tr (A²) = (v ⬝ᵥ u) * (u ⬝ᵥ v) = (tr A)²`. In particular no positivity is
needed, only the rank-one factorisation. -/
theorem trace_mul_self_eq_trace_mul_trace_of_rank_eq_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℂ} (h : A.rank = 1) :
    Matrix.trace (A * A) = Matrix.trace A * Matrix.trace A := by
  obtain ⟨u, v, rfl⟩ := exists_vecMulVec_of_rank_eq_one A h
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_comm v u]

/-- **The trace of a normalised reduced state is one.** `rho_trace_eq_coe_sum_normSq`
identifies `trace (rho ψ S)` with the total mass of `ψ`. -/
theorem trace_rho_eq_one_of_normalized {ψ : State n} (S : Finset (Fin n))
    (hnorm : ∑ x : BitString n, Complex.normSq (ψ x) = 1) :
    (rho ψ S).trace = 1 := by
  rw [rho_trace_eq_coe_sum_normSq, ← Complex.ofReal_sum, hnorm, Complex.ofReal_one]

/-- **P26-5.2, trace criterion (one direction).** For a normalised state, a pure
marginal satisfies `tr (ρ_S · ρ_S) = 1`: combine
`trace_mul_self_eq_trace_mul_trace_of_rank_eq_one` with `tr ρ_S = 1`.

The converse (`tr ρ_S² = 1` ⇒ rank one) is not formalised in this module; see
the module docstring. -/
theorem trace_mul_self_eq_one_of_pureMarginal {ψ : State n} (S : Finset (Fin n))
    (hnorm : ∑ x : BitString n, Complex.normSq (ψ x) = 1) (h : IsPureMarginal ψ S) :
    Matrix.trace (rho ψ S * rho ψ S) = 1 := by
  have hsq := trace_mul_self_eq_trace_mul_trace_of_rank_eq_one (A := rho ψ S) h
  rw [hsq, trace_rho_eq_one_of_normalized S hnorm, one_mul]

/-- **A refutation certificate for the rank-one decision problem.** For a
normalised state, if the second moment `tr ρ_S²` differs from one, then the cut
`S | Sᶜ` cannot be rank one. This is the contrapositive of
`trace_mul_self_eq_one_of_pureMarginal` and the only complexity-free statement
about the trace criterion that is proved here. -/
theorem cutRank_ne_one_of_trace_mul_self_ne_one {ψ : State n} (S : Finset (Fin n))
    (hnorm : ∑ x : BitString n, Complex.normSq (ψ x) = 1)
    (h : Matrix.trace (rho ψ S * rho ψ S) ≠ 1) :
    cutRank ψ S ≠ 1 := by
  intro hc
  exact h (trace_mul_self_eq_one_of_pureMarginal S hnorm
    ((cutRank_eq_one_iff_pureMarginal ψ S).mp hc))

/-! ### Link with P9.86: a pure marginal factorises the state -/

/-- **A pure marginal exhibits `ψ` as a product state across the cut.**

This is `Rank.isRankOneCut_iff_exists_productState` applied to the cut-rank form
of P26-5.2: rank one across `S | Sᶜ` means the state is `u ⊗ v` with both local
factors nonzero. Note that `ψ = 0` is excluded by the rank-one hypothesis, so
this does not need a separate nonvanishing assumption. -/
theorem exists_productState_of_pureMarginal {ψ : State n} (S : Finset (Fin n))
    (h : IsPureMarginal ψ S) :
    ∃ (u : (↥S → Bool) → ℂ)
      (v : (↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) → ℂ),
      u ≠ 0 ∧ v ≠ 0 ∧ ψ = productState S u v :=
  (isRankOneCut_iff_exists_productState ψ S).mp
    ((pureMarginal_iff_isRankOneCut ψ S).mp h)

/-- **P9.86 from P26-5.2: the marginal of `A ∪ B` factorises.**

For a normalised state with a pure marginal at `S`, and pieces `A ⊆ S`,
`B ⊆ Sᶜ` with `A`, `B` disjoint, the reduced state on `A ∪ B`, reindexed by
`unionRhoRowEquiv`, is the Kronecker product of the marginals on `A` and on
`B`. This is `ReducedStateFactorNormalized.rho_union_eq_kron_of_normalized`
applied to the product-state decomposition supplied by
`exists_productState_of_pureMarginal`. -/
theorem rho_union_eq_kron_of_pureMarginal {ψ : State n} {S A B : Finset (Fin n)}
    (h : IsPureMarginal ψ S) (hA : A ⊆ S) (hB : B ⊆ complFinset S)
    (hdisj : Disjoint A B)
    (hnorm : ∑ x : BitString n, Complex.normSq (ψ x) = 1) :
    (rho ψ (A ∪ B)).submatrix
        (unionRhoRowEquiv hA hB hdisj).symm (unionRhoRowEquiv hA hB hdisj).symm =
      kron (rho ψ A) (rho ψ B) := by
  obtain ⟨u, v, _hu, _hv, hψ⟩ := exists_productState_of_pureMarginal S h
  rw [hψ] at hnorm ⊢
  exact rho_union_eq_kron_of_normalized u v hA hB hdisj hnorm

/-! ### Non-vacuity and a genuinely mixed marginal -/

/-- **Non-vacuity.** The constant amplitude state `oneState` has a pure marginal
at every cut `S`, matching `QubitPurityComplete.cutRank_oneState`. -/
theorem isPureMarginal_oneState (S : Finset (Fin n)) : IsPureMarginal (oneState n) S := by
  unfold IsPureMarginal
  rw [rho_rank_eq_cutRank, cutRank_oneState]

/-- **A mixed marginal.** The three-qubit state `bellZero` of
`QubitPurityIncomplete.lean` has `rank ρ_{0} = 2`, so its single-site marginal
at site `0` is not pure; this is the P9.89 counterexample read through
`IsPureMarginal`. -/
theorem not_isPureMarginal_bellZero_zero :
    ¬ IsPureMarginal bellZero ({0} : Finset (Fin 3)) := by
  unfold IsPureMarginal
  rw [rank_rho_bellZero_zero]
  exact (by decide : (2 : ℕ) ≠ 1)

end

end QuantumComplexityTheory.Shallow2DBoundary
