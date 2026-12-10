import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.Density
import QuantumComplexityTheory.Shallow2DBoundary.Rank
import QuantumComplexityTheory.Shallow2DBoundary.StripRank
import QuantumComplexityTheory.Shallow2DBoundary.RankMultiplicativity
import QuantumComplexityTheory.Shallow2DBoundary.ReducedStateFactor
import QuantumComplexityTheory.Shallow2DBoundary.ReducedStateFactorNormalized
import QuantumComplexityTheory.Shallow2DBoundary.RankOnePureMarginal
import QuantumComplexityTheory.Shallow2DBoundary.CMI

set_option autoImplicit false

/-!

# shallow-2d formalization: P9.87, all-cut exactness of the correlation predicate

Proposition P9.87 of `PAPER-STRUCTURED-v20.md` (source `P27-2`) states

> `rank(B_S) ≥ 2 ⟺ corr(S, Sᶜ)`, where `corr(S, Sᶜ)` means
> `ρ_{S,Sᶜ} ≠ ρ_S ⊗ ρ_{Sᶜ}`;

consequently `t_× < ∞` exactly on the non-rank-one instances.

Formally the full pure state is `ρ_{S,Sᶜ} = |ψ⟩⟨ψ|`, i.e. `Density.rho ψ univ`,
and the right side is the Kronecker product of the two reduced states. Since the
two sides live on different index types, `corr` compares them after the canonical
reindexing `allAssignEquiv S` which splits an assignment on all sites into its
restrictions to `S` and `Sᶜ`.

## Contents

* `allAssignEquiv S`: the canonical reindexing
  `(↥S → Bool) × (↥Sᶜ → Bool) ≃ (↥univ → Bool)`;
* `corr ψ S`: the predicate `ρ_{S,Sᶜ} ≠ ρ_S ⊗ ρ_{Sᶜ}`, using that reindexing;
* `rho_univ_rank_eq_one`: for `ψ ≠ 0` the full density matrix has rank one
  (a pure state is a single dyad);
* `rho_submatrix_allAssignEquiv_eq`: comparability of `rho ψ univ` and
  `rho ψ (S ∪ Sᶜ)`, the bridge used by the factorisation direction;
* `cutRank_eq_one_iff_not_corr` and `cutRank_ge_two_iff_corr` (**P9.87**).

## Normalisation

The paper works with **normalised** pure states. The repository has no
normalisation predicate on `State n`, so the main statements carry the explicit
hypothesis `∑ x, ‖ψ x‖² = 1`. This is essential and not cosmetic: without it the
plain equality `ρ_{S,Sᶜ} = ρ_S ⊗ ρ_{Sᶜ}` is *false* even for product states,
where both sides differ exactly by the total mass `‖ψ‖²`
(`ReducedStateFactorNormalized.kron_rho_eq_smul_rho_union_of_productState`).
Section "Un-normalised states" records this failure explicitly.

## What is not done

* Only `rank(B_S) ≥ 2 ⟺ corr(S, Sᶜ)` is formalised. The half of P9.87 about
  `t_× < ∞` would need the definition of the correlation width `t_×`, which this
  repository does not have.
* Nothing here uses complexity, causal cones or the `P9.88` verifier.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators ComplexConjugate

noncomputable section

variable {n : ℕ}

/-! ### The canonical reindexing of an all-site assignment -/

/-- **Splitting an all-site assignment across a cut.**  An assignment on all sites,
seen as a pair consisting of its restrictions to `S` and to `Sᶜ`, is the
reindexing along which `ρ_{S,Sᶜ}` is compared with `ρ_S ⊗ ρ_{Sᶜ}`.

It is `unionRhoRowEquiv` for `A = S`, `B = Sᶜ`, followed by the canonical
identification `S ∪ Sᶜ = univ`. -/
def allAssignEquiv (S : Finset (Fin n)) :
    ((↥S → Bool) × (↥(complFinset S) → Bool)) ≃
      (↥(Finset.univ : Finset (Fin n)) → Bool) :=
  (unionRhoRowEquiv (A := S) (B := complFinset S) (subset_refl S)
      (subset_refl (complFinset S)) (disjoint_complFinset S)).symm.trans
    (bitFunEquivOfEq (S ∪ complFinset S) Finset.univ (union_complFinset_eq_univ S))

/-- **P9.87, the correlation predicate.**  `corr ψ S` says that the full pure
state `ρ_{S,Sᶜ} = rho ψ univ`, reindexed by `allAssignEquiv S`, is not the
Kronecker product of the two reduced states `ρ_S` and `ρ_{Sᶜ}`. -/
def corr (ψ : State n) (S : Finset (Fin n)) : Prop :=
  (rho ψ Finset.univ).submatrix (allAssignEquiv S) (allAssignEquiv S) ≠
    kron (rho ψ S) (rho ψ (complFinset S))

/-! ### The full density matrix of a nonzero pure state has rank one -/

/-- `glueBits` on `univ` does not depend on the (empty) complement assignment. -/
lemma glueBits_univ_apply (a : ↥(Finset.univ : Finset (Fin n)) → Bool)
    (b : ComplAssign (Finset.univ : Finset (Fin n))) :
    glueBits (Finset.univ : Finset (Fin n)) a b =
      fun q => a ⟨q, Finset.mem_univ q⟩ := by
  funext q
  rw [glueBits, dite_eq_left (Finset.mem_univ q)]

/-- **A nonzero pure state has a rank-one full density matrix.**  This is
`CMI.rho_univ_eq_vecMulVec` read through `rank_vecMulVec_eq_one`: the amplitude
vector of a nonzero state is nonzero, and the complement of `univ` is empty so
`rho ψ univ` is a single outer product. -/
theorem rho_univ_rank_eq_one {ψ : State n} (hψ : ψ ≠ 0) :
    (rho ψ Finset.univ).rank = 1 := by
  rw [rho_univ_eq_vecMulVec]
  refine rank_vecMulVec_eq_one
    (fun a : ↥(Finset.univ : Finset (Fin n)) → Bool =>
      ψ (glueBits Finset.univ a complUnivDefault))
    (fun b : ↥(Finset.univ : Finset (Fin n)) → Bool =>
      star (ψ (glueBits Finset.univ b complUnivDefault))) ?_ ?_
  · intro h
    apply hψ
    funext x
    have hx := congrFun h
      (fun q : ↥(Finset.univ : Finset (Fin n)) => x q.1)
    rw [glueBits_univ_apply] at hx
    simpa using hx
  · intro h
    apply hψ
    funext x
    have hx := congrFun h
      (fun q : ↥(Finset.univ : Finset (Fin n)) => x q.1)
    rw [glueBits_univ_apply] at hx
    have hx' : ψ (fun q : Fin n => x q) = 0 := star_eq_zero.mp hx
    simpa using hx'

/-! ### Reindexing `rho` along an equality of the boundary sets -/

/-- Reindexing along a reflexive equality of finsets is the identity on assignments. -/
lemma bitFunEquivOfEq_self {α : Type*} (S : Finset α) (h : S = S)
    (f : ↥S → Bool) : bitFunEquivOfEq S S h f = f := by
  funext x
  rw [bitFunEquivOfEq_apply]

/-- **`rho` only depends on the boundary set.**  If two finsets `S`, `T` are
equal, then `rho ψ T`, reindexed by the canonical `bitFunEquivOfEq`, is
`rho ψ S`. -/
theorem rho_submatrix_bitFunEquivOfEq {ψ : State n} {S T : Finset (Fin n)}
    (h : S = T) :
    (rho ψ T).submatrix (bitFunEquivOfEq S T h) (bitFunEquivOfEq S T h) =
      rho ψ S := by
  subst h
  ext a b
  simp [Matrix.submatrix_apply, bitFunEquivOfEq_self]

/-- **Bridge between `rho ψ univ` and `rho ψ (S ∪ Sᶜ)`.**  Unfolding
`allAssignEquiv` and reindexing along `S ∪ Sᶜ = univ` identifies the all-site
density matrix with the one written on the union of the two cut sides. -/
theorem rho_submatrix_allAssignEquiv_eq (ψ : State n) (S : Finset (Fin n)) :
    (rho ψ Finset.univ).submatrix (allAssignEquiv S) (allAssignEquiv S) =
      (rho ψ (S ∪ complFinset S)).submatrix
        (unionRhoRowEquiv (A := S) (B := complFinset S) (subset_refl S)
          (subset_refl (complFinset S)) (disjoint_complFinset S)).symm
        (unionRhoRowEquiv (A := S) (B := complFinset S) (subset_refl S)
          (subset_refl (complFinset S)) (disjoint_complFinset S)).symm := by
  unfold allAssignEquiv
  simp only [Equiv.coe_trans]
  rw [← Matrix.submatrix_submatrix (rho ψ Finset.univ)
    (bitFunEquivOfEq (S ∪ complFinset S) Finset.univ (union_complFinset_eq_univ S))
    (bitFunEquivOfEq (S ∪ complFinset S) Finset.univ (union_complFinset_eq_univ S))
    (unionRhoRowEquiv (A := S) (B := complFinset S) (subset_refl S)
      (subset_refl (complFinset S)) (disjoint_complFinset S)).symm
    (unionRhoRowEquiv (A := S) (B := complFinset S) (subset_refl S)
      (subset_refl (complFinset S)) (disjoint_complFinset S)).symm]
  rw [rho_submatrix_bitFunEquivOfEq (union_complFinset_eq_univ S)]

/-! ### P9.87: the exact criterion -/

/-- **The factorisation direction of P9.87.**  If the cut `S | Sᶜ` has rank one,
`ψ` is a product state across the cut (P26-5.2), and for **normalised** `ψ` the
all-site density matrix is, after reindexing, the Kronecker product of the two
marginals. -/
theorem submatrix_univ_eq_kron_of_cutRank_eq_one {ψ : State n} {S : Finset (Fin n)}
    (hnorm : ∑ x : BitString n, Complex.normSq (ψ x) = 1)
    (h1 : cutRank ψ S = 1) :
    (rho ψ Finset.univ).submatrix (allAssignEquiv S) (allAssignEquiv S) =
      kron (rho ψ S) (rho ψ (complFinset S)) := by
  have hpm : IsPureMarginal ψ S := (cutRank_eq_one_iff_pureMarginal ψ S).mp h1
  obtain ⟨u, v, _hu, _hv, hψeq⟩ := exists_productState_of_pureMarginal S hpm
  rw [hψeq] at hnorm ⊢
  have hfac := rho_union_eq_kron_of_normalized (S := S) (A := S)
    (B := complFinset S) u v (subset_refl S) (subset_refl (complFinset S))
    (disjoint_complFinset S) hnorm
  rw [rho_submatrix_allAssignEquiv_eq]
  exact hfac

/-- **P9.87, main statement.**  For a nonzero normalised pure state and a cut
`S`, the cut rank is at least two iff the full state does not factor as the
Kronecker product of the two marginals:
`2 ≤ rank(B_S) ⟺ corr(S, Sᶜ)`. -/
theorem cutRank_ge_two_iff_corr (ψ : State n) (hψ : ψ ≠ 0) (S : Finset (Fin n))
    (hnorm : ∑ x : BitString n, Complex.normSq (ψ x) = 1) :
    2 ≤ cutRank ψ S ↔ corr ψ S := by
  constructor
  · intro h2 hcorr
    have hrankL : ((rho ψ Finset.univ).submatrix (allAssignEquiv S)
        (allAssignEquiv S)).rank = 1 := by
      rw [Matrix.rank_submatrix, rho_univ_rank_eq_one hψ]
    have hrankR : (kron (rho ψ S) (rho ψ (complFinset S))).rank =
        cutRank ψ S * cutRank ψ (complFinset S) := by
      rw [rank_kron, rho_rank_eq_cutRank, rho_rank_eq_cutRank]
    have hone : 1 = cutRank ψ S * cutRank ψ (complFinset S) := by
      rw [← hrankL, hcorr, hrankR]
    have hS : cutRank ψ S = 1 := Nat.eq_one_of_mul_eq_one_right hone.symm
    omega
  · intro hcorr
    by_contra hcon
    push Not at hcon
    have hpos : 0 < cutRank ψ S := by
      rw [← rho_rank_eq_cutRank]
      exact rho_rank_pos hψ S
    have h1 : cutRank ψ S = 1 := by omega
    exact hcorr (submatrix_univ_eq_kron_of_cutRank_eq_one hnorm h1)

/-- **P9.87, corollary.**  The cut is rank one iff the correlation predicate
fails.  This is the `t_× = ∞` side of the source statement, stated without
introducing `t_×`. -/
theorem cutRank_eq_one_iff_not_corr (ψ : State n) (hψ : ψ ≠ 0)
    (S : Finset (Fin n))
    (hnorm : ∑ x : BitString n, Complex.normSq (ψ x) = 1) :
    cutRank ψ S = 1 ↔ ¬ corr ψ S := by
  constructor
  · intro h1 hc
    exact hc (submatrix_univ_eq_kron_of_cutRank_eq_one hnorm h1)
  · intro hnc
    by_contra hne
    have hpos : 0 < cutRank ψ S := by
      rw [← rho_rank_eq_cutRank]
      exact rho_rank_pos hψ S
    have h2 : 2 ≤ cutRank ψ S := by omega
    exact hnc ((cutRank_ge_two_iff_corr ψ hψ S hnorm).mp h2)

/-! ### Un-normalised states: the exact scaling -/

/-- **P9.87 without normalisation: the two sides differ by the total mass.**
If the cut has rank one then, for any `ψ` (normalised or not),
`ρ_S ⊗ ρ_{Sᶜ} = ‖ψ‖² • ρ_{S,Sᶜ}` after the canonical reindexing.  Hence the
plain equality `ρ_{S,Sᶜ} = ρ_S ⊗ ρ_{Sᶜ}` used by `corr` holds only for
`‖ψ‖² = 1` (or `ψ = 0`), which is why the main statements above carry the
normalisation hypothesis. -/
theorem kron_eq_smul_submatrix_univ_of_cutRank_eq_one {ψ : State n}
    {S : Finset (Fin n)} (h1 : cutRank ψ S = 1) :
    kron (rho ψ S) (rho ψ (complFinset S)) =
      ((∑ x : BitString n, Complex.normSq (ψ x)) : ℝ) •
        (rho ψ Finset.univ).submatrix (allAssignEquiv S) (allAssignEquiv S) := by
  have hpm : IsPureMarginal ψ S := (cutRank_eq_one_iff_pureMarginal ψ S).mp h1
  obtain ⟨u, v, _hu, _hv, hψeq⟩ := exists_productState_of_pureMarginal S hpm
  rw [hψeq]
  have hscaled := kron_rho_eq_smul_rho_union_of_productState (S := S) (A := S)
    (B := complFinset S) u v (subset_refl S) (subset_refl (complFinset S))
    (disjoint_complFinset S)
  rw [hscaled, rho_submatrix_allAssignEquiv_eq]
  congr 1
  exact (sum_normSq_productState S u v).symm

end

end QuantumComplexityTheory.Shallow2DBoundary
