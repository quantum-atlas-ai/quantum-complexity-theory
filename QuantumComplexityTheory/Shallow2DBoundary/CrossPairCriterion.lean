/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.RhoApply1q
import QuantumComplexityTheory.Shallow2DBoundary.ReducedStateFactorNormalized
import QuantumComplexityTheory.Shallow2DBoundary.LightconeIndependence
import QuantumComplexityTheory.Shallow2DBoundary.TensorWitness

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The crossing-pair criterion: sound, and provably incomplete

The source (`VALT-DECIDE2-P30.md`, the proposition on the crossing-pair criterion; the inventory labels it
P30-7, the file numbers it P30-6) states: if the cut matrix on `S` has rank one, then for every `u ∈ S`
and `v ∉ S` the two-site marginal is the product of the single-site marginals, `ρ_uv = ρ_u ⊗ ρ_v`. So a
crossing pair that does not factorise is a reliable certificate that the rank is not one. The criterion is
not complete: the `I/4` family of `P38-4` has every crossing pair factorised although its cut rank is `2 ^ H`.

* `pairFactorizes_of_isRankOneCut` (**sound**): a rank-one cut of a normalised state has every crossing
  pair factorised. It combines the existing factorisation of a product state (`rho_union_eq_kron_of_normalized`,
  module `ReducedStateFactorNormalized`) with the entrywise reading of the Kronecker product.
* `cutRank_ne_one_of_not_pairFactorizes`: the certificate form (contrapositive).
* `crossPair_criterion_incomplete` (**not complete**): the `I/4` family.
* `p9_110_crossPair_criterion`: both halves in one statement.

`PairFactorizes` is the entrywise form `ρ_uv(a_u a_v, b_u b_v) = ρ_u(a_u, b_u) · ρ_v(a_v, b_v)` of
module `I4FamilyPeel`. For this to be equivalent to "the reindexed reduced state is a Kronecker product"
the state has to be normalised (`IsNormalized`); graph states are (`sum_normSq_graphState`).

Not formalised: the running-time remark of the source (each pair needs only a constant-size light cone).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped _root_.Matrix BigOperators

noncomputable section

section Generic

variable {n : ℕ}

/-- The state is normalised: the total probability is one. -/
def IsNormalized (ψ : State n) : Prop := ∑ x : BitString n, Complex.normSq (ψ x) = 1

/-- A reduced state only depends on the pointwise values of the two assignments. -/
lemma rho_congr' {n : ℕ} (ψ : State n) {T : Finset (Fin n)} {f f' g g' : ↥T → Bool}
    (hf : ∀ x, f x = f' x) (hg : ∀ x, g x = g' x) : rho ψ T f g = rho ψ T f' g' := by
  unfold rho
  refine Finset.sum_congr rfl fun c _ => ?_
  have hgf : glueBits T f c = glueBits T f' c := by
    funext q
    simp only [glueBits]
    split_ifs <;> simp [hf]
  have hgg : glueBits T g c = glueBits T g' c := by
    funext q
    simp only [glueBits]
    split_ifs <;> simp [hg]
  rw [hgf, hgg]

/-- Transport a reduced state along an equality of site sets. -/
lemma rho_congr_finset {n : ℕ} (ψ : State n) {T T' : Finset (Fin n)} (h : T = T')
    (f g : ↥T → Bool) :
    rho ψ T f g =
      rho ψ T' (fun x => f ⟨(x : Fin n), h.symm ▸ x.2⟩)
        (fun x => g ⟨(x : Fin n), h.symm ▸ x.2⟩) := by
  subst h
  rfl

/-- **The crossing-pair criterion is sound.** If the cut `S` has rank one and the state is
normalised, every pair `u ∈ S`, `v ∉ S` factorises: `ρ_uv = ρ_u ⊗ ρ_v`, entry by entry. -/
theorem pairFactorizes_of_isRankOneCut {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (h : IsRankOneCut ψ S) (hnorm : IsNormalized ψ) {u v : Fin n} (hu : u ∈ S) (hv : v ∉ S) :
    PairFactorizes ψ u v := by
  obtain ⟨f, g, _, _, rfl⟩ := (isRankOneCut_iff_exists_productState ψ S).mp h
  have huv : u ≠ v := fun hc => hv (by rw [← hc]; exact hu)
  have hA : ({u} : Finset (Fin n)) ⊆ S := by simp [hu]
  have hB : ({v} : Finset (Fin n)) ⊆ complFinset S := by simp [hv]
  have hdisj : Disjoint ({u} : Finset (Fin n)) {v} := Finset.disjoint_singleton.mpr huv
  have hnorm' : ∑ x : BitString n, Complex.normSq (productState S f g x) = 1 := hnorm
  have hUV : ({u} : Finset (Fin n)) ∪ {v} = {u, v} := by
    ext x
    simp
  intro au av bu bv
  -- the Kronecker product, entry by entry
  have hentry := congrFun (congrFun (rho_union_eq_kron_of_normalized f g hA hB hdisj hnorm')
      ((fun _ : ↥({u} : Finset (Fin n)) => au), fun _ : ↥({v} : Finset (Fin n)) => av))
      ((fun _ : ↥({u} : Finset (Fin n)) => bu), fun _ : ↥({v} : Finset (Fin n)) => bv)
  simp only [Matrix.submatrix_apply, kron_apply, unionRhoRowEquiv_symm_eq_combine] at hentry
  -- the reindexed two-site assignments are `pairAssign`
  have htransport :
      rho (productState S f g) (({u} : Finset (Fin n)) ∪ {v})
          (combine ({u} : Finset (Fin n)) {v} (fun _ : ↥({u} : Finset (Fin n)) => au)
            (fun _ : ↥({v} : Finset (Fin n)) => av))
          (combine ({u} : Finset (Fin n)) {v} (fun _ : ↥({u} : Finset (Fin n)) => bu)
            (fun _ : ↥({v} : Finset (Fin n)) => bv)) =
        rho (productState S f g) ({u, v} : Finset (Fin n)) (pairAssign u v au av)
          (pairAssign u v bu bv) := by
    rw [rho_congr_finset (productState S f g) hUV
      (combine ({u} : Finset (Fin n)) {v} (fun _ : ↥({u} : Finset (Fin n)) => au)
        (fun _ : ↥({v} : Finset (Fin n)) => av))
      (combine ({u} : Finset (Fin n)) {v} (fun _ : ↥({u} : Finset (Fin n)) => bu)
        (fun _ : ↥({v} : Finset (Fin n)) => bv))]
    refine rho_congr' _ (fun x => ?_) (fun x => ?_)
    · simp only [combine, pairAssign, Finset.mem_singleton]
      split_ifs <;> rfl
    · simp only [combine, pairAssign, Finset.mem_singleton]
      split_ifs <;> rfl
  exact htransport.symm.trans hentry

/-- **A crossing pair that does not factorise certifies that the cut rank is not one** (for a
normalised state). -/
theorem cutRank_ne_one_of_not_pairFactorizes {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (hnorm : IsNormalized ψ) {u v : Fin n} (hu : u ∈ S) (hv : v ∉ S)
    (h : ¬ PairFactorizes ψ u v) : cutRank ψ S ≠ 1 := by
  intro hr
  exact h (pairFactorizes_of_isRankOneCut hr hnorm hu hv)
end Generic

/-! ### The criterion is not complete -/

/-- **The crossing-pair criterion is not complete.** In the `I/4` family of `P38-4` (a normalised
graph state) every crossing pair of the cut factorises, although the cut rank is `2 ^ H`, not one. -/
theorem crossPair_criterion_incomplete (H : ℕ) (hH : 1 ≤ H) :
    IsNormalized (graphState (i4Edges H)) ∧
    (∀ u ∈ i4Cut H, ∀ v, v ∉ i4Cut H → PairFactorizes (graphState (i4Edges H)) u v) ∧
    cutRank (graphState (i4Edges H)) (i4Cut H) ≠ 1 := by
  refine ⟨sum_normSq_graphState _, fun u hu v hv => pairFactorizes_i4Family_all hu hv, ?_⟩
  rw [cutRank_i4Family]
  have hlt := Nat.one_lt_pow (show H ≠ 0 by omega) (by norm_num : 1 < (2 : ℕ))
  omega

/-- **`P9.110`: the crossing-pair criterion is sound and provably incomplete.** -/
theorem p9_110_crossPair_criterion (H : ℕ) (hH : 1 ≤ H) :
    (∀ {n : ℕ} (ψ : State n) (S : Finset (Fin n)), IsNormalized ψ → IsRankOneCut ψ S →
      ∀ u ∈ S, ∀ v, v ∉ S → PairFactorizes ψ u v) ∧
    (∀ u ∈ i4Cut H, ∀ v, v ∉ i4Cut H → PairFactorizes (graphState (i4Edges H)) u v) ∧
    cutRank (graphState (i4Edges H)) (i4Cut H) ≠ 1 ∧
    IsNormalized (graphState (i4Edges H)) :=
  ⟨fun _ψ _S hnorm h _u hu _v hv => pairFactorizes_of_isRankOneCut h hnorm hu hv,
   fun u hu v hv => pairFactorizes_i4Family_all hu hv, by
      rw [cutRank_i4Family]
      have hlt := Nat.one_lt_pow (show H ≠ 0 by omega) (by norm_num : 1 < (2 : ℕ))
      omega,
   sum_normSq_graphState _⟩

end

end QuantumComplexityTheory.Shallow2DBoundary
