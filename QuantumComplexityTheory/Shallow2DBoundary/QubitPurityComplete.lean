import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.Density
import QuantumComplexityTheory.Shallow2DBoundary.Rank
import QuantumComplexityTheory.Shallow2DBoundary.QubitPurityIncomplete

/-!

# shallow-2d formalization: the single-qubit purity criterion is complete

Proposition P9.89 (source document P27-4, `PAPER-STRUCTURED-v17.md` §9.33.3) has
two halves. `QubitPurityIncomplete.lean` records the negative half: a mixed
single-site marginal does **not** force the cut rank to be at least two, so the
criterion "some `u ∈ S` has mixed `ρ_u`" is not a sound certificate. This file
records the positive half, which is the **complete** direction of the same
criterion on the no-side of the rank-one decision problem:

for a nonzero pure state `ψ`, if every singleton marginal in `S` is pure
(`(rho ψ {u}).rank = 1`), then the cut `S | Sᶜ` is rank one,
`cutRank ψ S = 1`. Contrapositively,
`cutRank ψ S ≥ 2 → ∃ u ∈ S, (rho ψ {u}).rank ≠ 1`.

## Route

The proof is short because the mathematical content of the induction is already
available as the Boolean closure of the rank-one cut family (P30-1, `Rank.lean`):

1. `rho_rank_eq_cutRank` (from `Density.lean`) identifies the rank of the
   single-site marginal with the cut rank of the singleton,
   `(rho ψ {u}).rank = cutRank ψ {u}`. Hence the hypothesis is exactly
   `∀ u ∈ S, cutRank ψ {u} = 1`.
2. `isRankOneCut_union_of_disjoint` (P30-1(2), `Rank.lean`) says that two
   rank-one cuts with disjoint index sets have a rank-one union; its proof
   carries the nonvanishing-factor construction (`ψ = productState` across the
   union, normalized by a nonzero local value) that the paper's
   "peel one qubit at a time" induction needs.
3. `isRankOneCut_biUnion` packages this as: for a nonzero state, a finite union
   of rank-one cuts is a rank-one cut. Applying it to the singleton family
   `u ↦ {u}` over `S` gives `cutRank ψ S = 1`.

No new linear algebra is required: `rank (M Mᴴ) = rank M` is
`Matrix.rank_self_mul_conjTranspose` and is already consumed by
`rho_rank_eq_cutRank`; the rank-one factorization `exists_vecMulVec_of_rank_eq_one`
is already consumed by `isRankOneCut_iff_exists_productState`.

## Scope and edge cases

* `ψ` need not be normalized, only nonzero; `State n` carries no normalization
  predicate. Nonvanishing is genuinely needed: `ψ = 0` satisfies the hypothesis
  vacuously while `cutRank 0 S = 0 ≠ 1`.
* Both sides of the cut may be empty as site sets: `cutMatrix ψ S` is then a
  single-column (resp. single-row) matrix, and `cutRank ψ ∅ = cutRank ψ univ = 1`
  for nonzero `ψ` (`cutRank_empty`, `isRankOneCut_univ`). Hence no properness
  hypothesis on `S` is needed, unlike the informal reading of the paper.
* The converse is false and is exactly P9.89(ii): `cutRank ψ S = 1` does not
  force the singleton marginals inside `S` to be pure. The witness of
  `QubitPurityIncomplete.lean` is restated here as
  `qubitPurity_complete_not_sound`.
* `rho_rank_pos` records `0 < (rho ψ S).rank` for nonzero `ψ`, so the hypothesis
  may equivalently be read as "rank at most one"
  (`qubitPurity_complete_of_rank_le_one`); the two forms are interchangeable
  because the marginal of a nonzero state never has rank zero.
* `cutRank_oneState` is a non-vacuity check: the constant amplitude state
  satisfies the hypothesis for every `S`.

This file proves P9.89(i) only (plus the one-line restatement of (ii)). It makes
no claim about any other inventory row of the shallow-2d line.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-! ### Bridge: the singleton marginal rank is the singleton cut rank -/

/-- The rank of the single-site marginal at `u` is the cut rank of the
singleton `{u}`: both are the Schmidt rank of `ψ` across `{u} | {u}ᶜ`. -/
theorem rank_rho_singleton_eq_cutRank (ψ : State n) (u : Fin n) :
    (rho ψ {u}).rank = cutRank ψ {u} :=
  rho_rank_eq_cutRank ψ {u}

/-- The same bridge, oriented towards the cut rank. -/
theorem cutRank_singleton_eq_rank_rho (ψ : State n) (u : Fin n) :
    cutRank ψ {u} = (rho ψ {u}).rank :=
  (rho_rank_eq_cutRank ψ {u}).symm

/-- **The marginal of a nonzero state is nonzero.** Its trace is the total mass
`∑ x, ‖ψ x‖²`, which does not vanish for nonzero `ψ`. -/
theorem rho_ne_zero {ψ : State n} (hψ : ψ ≠ 0) (S : Finset (Fin n)) :
    rho ψ S ≠ 0 := by
  intro hzero
  apply hψ
  have htr : (rho ψ S).trace = 0 := by rw [hzero, Matrix.trace_zero]
  rw [rho_trace_eq_coe_sum_normSq] at htr
  have hcast : ((∑ x : BitString n, Complex.normSq (ψ x) : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_sum]
    exact htr
  have hR : (∑ x : BitString n, Complex.normSq (ψ x) : ℝ) = 0 :=
    Complex.ofReal_eq_zero.mp hcast
  have hterm : ∀ x : BitString n, Complex.normSq (ψ x) = 0 := fun x =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Complex.normSq_nonneg (ψ y))).mp hR
      x (Finset.mem_univ x)
  funext x
  exact Complex.normSq_eq_zero.mp (hterm x)

/-- **The marginal of a nonzero state has positive rank**: a nonzero matrix has
nontrivial range, hence positive rank. -/
theorem rho_rank_pos {ψ : State n} (hψ : ψ ≠ 0) (S : Finset (Fin n)) :
    0 < (rho ψ S).rank := by
  rw [Matrix.rank]
  have hnt : Nontrivial ↥(LinearMap.range (rho ψ S).mulVecLin) := by
    rw [Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
    have hne : rho ψ S ≠ 0 := rho_ne_zero hψ S
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
    obtain ⟨b, hab⟩ := Function.ne_iff.mp ha
    have hab' : rho ψ S a b ≠ 0 := hab
    refine ⟨Matrix.mulVec (rho ψ S) (Pi.single b 1), ⟨_, rfl⟩, ?_⟩
    intro h0
    have hcomp := congrFun h0 a
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at hcomp
    exact hab' hcomp
  have := hnt
  exact Module.finrank_pos

/-! ### P9.89(i): purity of every singleton marginal forces cut rank one -/

/-- **P9.89(i), cut-rank form.** If every singleton cut inside `S` is rank one,
then the cut `S | Sᶜ` is rank one. This is `isRankOneCut_biUnion` applied to the
singleton family `u ↦ {u}`, whose union is `S`. -/
theorem cutRank_eq_one_of_forall_singleton_cutRank {ψ : State n} (hψ : ψ ≠ 0)
    (S : Finset (Fin n)) (h : ∀ u ∈ S, cutRank ψ {u} = 1) :
    cutRank ψ S = 1 := by
  have hb : IsRankOneCut ψ S := by
    have hunion := isRankOneCut_biUnion (ψ := ψ) hψ S
      (fun u : Fin n => ({u} : Finset (Fin n))) (fun u _ => h u ‹u ∈ S›)
    rwa [Finset.biUnion_singleton_eq_self] at hunion
  exact hb

/-- **P9.89(i), marginal-rank form (main statement).** If `ψ` is a nonzero pure
state and every single-site marginal inside `S` is pure, then `cutRank ψ S = 1`.
No normalization of `ψ` is assumed and no properness of `S` is needed. -/
theorem qubitPurity_complete {ψ : State n} (hψ : ψ ≠ 0) (S : Finset (Fin n))
    (h : ∀ u ∈ S, (rho ψ {u}).rank = 1) : cutRank ψ S = 1 :=
  cutRank_eq_one_of_forall_singleton_cutRank hψ S
    (fun u hu => by rw [cutRank_singleton_eq_rank_rho, h u hu])

/-- The same statement with the hypothesis read as "rank at most one", the form
matching the informal "the marginal is pure". For nonzero `ψ` the two forms
coincide because `rho_rank_pos` rules out rank zero. -/
theorem qubitPurity_complete_of_rank_le_one {ψ : State n} (hψ : ψ ≠ 0)
    (S : Finset (Fin n)) (h : ∀ u ∈ S, (rho ψ {u}).rank ≤ 1) : cutRank ψ S = 1 :=
  qubitPurity_complete hψ S (fun u hu => by
    have hpos := rho_rank_pos hψ ({u} : Finset (Fin n))
    have hle := h u hu
    omega)

/-- **P9.89(i), no-side form.** If the cut rank is at least two, some single site
of `S` has a mixed marginal. This is the contrapositive of
`qubitPurity_complete`, in the shape used by the source's "no" certificates. -/
theorem qubitPurity_noSide {ψ : State n} (hψ : ψ ≠ 0) (S : Finset (Fin n))
    (h : 2 ≤ cutRank ψ S) : ∃ u ∈ S, (rho ψ {u}).rank ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have h1 : cutRank ψ S = 1 := qubitPurity_complete hψ S hcon
  omega

/-! ### Non-vacuity: the constant amplitude state -/

/-- The unnormalized constant state `x ↦ 1`, the simplest state satisfying the
purity hypothesis for every `S`. -/
def oneState (n : ℕ) : State n := fun _ => 1

/-- The singleton cut of `oneState` is the outer product of the two constant
functions, hence rank one. -/
theorem cutRank_oneState_singleton (u : Fin n) :
    cutRank (oneState n) ({u} : Finset (Fin n)) = 1 := by
  have hmat : cutMatrix (oneState n) ({u} : Finset (Fin n)) =
      Matrix.vecMulVec
        (fun _ : ↥({u} : Finset (Fin n)) → Bool => (1 : ℂ))
        (fun _ : ↥(Finset.univ.filter (fun q : Fin n => q ∉ ({u} : Finset (Fin n))))
          → Bool => (1 : ℂ)) := by
    funext a b
    simp [cutMatrix, oneState, Matrix.vecMulVec_apply]
  have hleft : (fun _ : ↥({u} : Finset (Fin n)) → Bool => (1 : ℂ)) ≠ 0 := by
    intro h
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h (fun _ => false))
  have hright : (fun _ : ↥(Finset.univ.filter
      (fun q : Fin n => q ∉ ({u} : Finset (Fin n)))) → Bool => (1 : ℂ)) ≠ 0 := by
    intro h
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h (fun _ => false))
  unfold cutRank
  rw [hmat]
  exact rank_vecMulVec_eq_one _ _ hleft hright

/-- Every singleton marginal of `oneState` has rank one. -/
theorem rho_oneState_singleton_rank (u : Fin n) :
    (rho (oneState n) ({u} : Finset (Fin n))).rank = 1 := by
  rw [rank_rho_singleton_eq_cutRank, cutRank_oneState_singleton]

/-- **Non-vacuity check.** The purity hypothesis of `qubitPurity_complete` is
satisfiable at every cut, and the conclusion holds: every cut of the constant
state has rank one. -/
theorem cutRank_oneState (S : Finset (Fin n)) : cutRank (oneState n) S = 1 := by
  have hψ : oneState n ≠ 0 := by
    intro h
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [oneState] using congrFun h (fun _ => false))
  exact qubitPurity_complete hψ S (fun u _ => rho_oneState_singleton_rank u)

/-! ### P9.89 as a whole: complete but not sound -/

/-- **P9.89 (complete but not sound), packaged.** The first component is the
completeness statement of this file; the second is the counterexample of
`QubitPurityIncomplete.lean` (`bellZero`, the cut `{0,1} | {2}`, and the mixed
marginal at site `0`) re-expressed as a negation of soundness. Read together: a
mixed single-site marginal at some `u ∈ S` is a *necessary* but not a
*sufficient* condition for `cutRank ψ S ≥ 2`. -/
theorem qubitPurity_complete_not_sound :
    (∀ (n : ℕ) (ψ : State n) (S : Finset (Fin n)), ψ ≠ 0 → 2 ≤ cutRank ψ S →
        ∃ u ∈ S, (rho ψ {u}).rank ≠ 1) ∧
      (∃ (S : Finset (Fin 3)) (u : Fin 3), u ∈ S ∧ (rho bellZero {u}).rank ≠ 1 ∧
        cutRank bellZero S = 1) := by
  refine ⟨fun n ψ S hψ h => qubitPurity_noSide hψ S h, ?_⟩
  exact ⟨{0, 1}, 0, by decide, by rw [rank_rho_bellZero_zero]; decide, cutRank_bellZero⟩

end

end QuantumComplexityTheory.Shallow2DBoundary
