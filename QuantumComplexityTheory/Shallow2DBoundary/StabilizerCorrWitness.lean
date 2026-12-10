import QuantumComplexityTheory.Shallow2DBoundary.StabilizerProductSubgroup
import QuantumComplexityTheory.Shallow2DBoundary.ProductRhoExpectation
import QuantumComplexityTheory.Shallow2DBoundary.RhoMarginal
import QuantumComplexityTheory.Shallow2DBoundary.TensorWitness
import QuantumComplexityTheory.Shallow2DBoundary.Density
import QuantumComplexityTheory.Shallow2DBoundary.GraphState

set_option autoImplicit false

/-!

# shallow-2d formalization: stabilizer elements outside `𝔄𝔅` give a correlated pair

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It supplies the **key lemma** behind the finite
minimum of `P31-6`:

> if a stabilizer element `g` of the graph state is **not** a product of a
> stabilizer element supported in `S` and one supported in `Sᶜ` (i.e. `g ∉ 𝔄𝔅`),
> then the two halves of its support form a correlated pair across the cut
> `S | Sᶜ`.

The statement proved here is

```
theorem corrPair_of_not_inAB
  (hsimple : ∀ i, IsSimpleGraphAt G i)
  (hg : InStabilizerGroup G g)
  (hnot : ¬ InAB G S g) :
  CorrPair (graphState G) S (pauliSupport g ∩ S) (pauliSupport g ∩ complFinset S)
```

The proof route is the one anticipated by the surrounding infrastructure:

1. `pauliRestrict g S` (resp. `pauliRestrict g Sᶜ`) keeps the `X` and `Z` parts of
   `g` on the region `S` (resp. `Sᶜ`), and the two restrictions multiply back to
   `g` (`pauliMul_pauliRestrict_eq`), because the two intersections split each of
   `g.xset` and `g.zset`;
2. if the reduced state on `A ∪ B` were a single Kronecker product, the
   expectation factorisation
   `pauliExpectation_pauliMul_of_rhoUnionSplit_eq_kron` would give
   `⟨g⟩ = ⟨g|_S⟩ · ⟨g|_{Sᶜ}⟩`;
3. a stabilizer element has expectation `±1`
   (`pauliExpectation_eq_pm_one_of_inStabilizerGroup`), so both factors are
   nonzero; a nonzero expectation forces stabilizer membership
   (`inStabilizerGroup_of_pauliExpectation_ne_zero`);
4. the two restrictions are therefore stabilizer elements supported inside `S`
   and `Sᶜ`, so `g` lies in `𝔄𝔅` (`InAB`), contradicting the hypothesis.

**Boundary.**  This is a **single implication** only.  It does **not** prove the
converse (a correlated pair need not come from a stabilizing element), does
**not** prove the finite-minimum equality of `P31-6`
(`t_×(S) = min { wt(g) : g ∈ G ∖ 𝔄𝔅 }`), and does **not** define or estimate
`t_×`.  Nothing here is claimed as `P9.116`, `P9.117`, `P9.118` or `P9.141`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped symmDiff

noncomputable section

/-! ## 1. Restricting a Pauli string to a region -/

/-- **The restriction of a Pauli string to a region `T`**: keep only the `X` and `Z`
factors supported on `T`.  No global phase is involved, so this is a plain
intersection of the two parts. -/
def pauliRestrict {n : ℕ} (P : PauliString n) (T : Finset (Fin n)) : PauliString n :=
  ⟨P.xset ∩ T, P.zset ∩ T⟩

/-- The `X` part of a restriction is the intersection of the `X` part with `T`. -/
@[simp] lemma pauliRestrict_xset {n : ℕ} (P : PauliString n) (T : Finset (Fin n)) :
    (pauliRestrict P T).xset = P.xset ∩ T := rfl

/-- The `Z` part of a restriction is the intersection of the `Z` part with `T`. -/
@[simp] lemma pauliRestrict_zset {n : ℕ} (P : PauliString n) (T : Finset (Fin n)) :
    (pauliRestrict P T).zset = P.zset ∩ T := rfl

/-- **The support of a restriction is the intersection of the support with `T`.** -/
lemma pauliSupport_pauliRestrict {n : ℕ} (P : PauliString n) (T : Finset (Fin n)) :
    pauliSupport (pauliRestrict P T) = pauliSupport P ∩ T := by
  ext i
  simp only [pauliSupport, pauliRestrict_xset, pauliRestrict_zset,
    Finset.mem_union, Finset.mem_inter]
  tauto

/-- **A set and its complement split it in two**: the symmetric difference of the two
intersections is the set itself. -/
lemma inter_symmDiff_compl {n : ℕ} (a S : Finset (Fin n)) :
    (a ∩ S) ∆ (a ∩ complFinset S) = a := by
  ext i
  simp only [Finset.mem_symmDiff, Finset.mem_inter, mem_complFinset]
  tauto

/-- **Restricting to `S` and to `Sᶜ` and multiplying recovers the string.**  Both the
`X` part and the `Z` part are split by the two intersections
(`inter_symmDiff_compl`), so the product of the two restrictions is `g` itself. -/
theorem pauliMul_pauliRestrict_eq {n : ℕ} (P : PauliString n) (S : Finset (Fin n)) :
    pauliMul (pauliRestrict P S) (pauliRestrict P (complFinset S)) = P := by
  obtain ⟨px, pz⟩ := P
  simp only [pauliRestrict, pauliMul, inter_symmDiff_compl]

/-! ## 2. The main theorem: `g ∉ 𝔄𝔅` gives a correlated pair -/

/-- **A stabilizer element outside `𝔄𝔅` yields a correlated pair.**  The two halves of
its support, `A = pauliSupport g ∩ S` and `B = pauliSupport g ∩ Sᶜ`, are correlated
across the cut `S | Sᶜ`.

Suppose not: then the reduced state on `A ∪ B` is a single Kronecker product
`X ⊗ Y`.  The expectation factorisation gives
`⟨g⟩ = ⟨g|_S⟩ · ⟨g|_{Sᶜ}⟩`, where the two factors are the expectations of the
restrictions of `g` to the two sides.  Since `g` is a stabilizer element its
expectation is `±1`, hence both factors are nonzero, hence both restrictions are
stabilizer elements.  Their supports lie in `S` and `Sᶜ`, and their product is `g`,
so `g ∈ 𝔄𝔅`, contradicting the hypothesis. -/
theorem corrPair_of_not_inAB {n : ℕ} {G : Finset (Fin n × Fin n)}
    {S : Finset (Fin n)} {g : PauliString n}
    (hsimple : ∀ i, IsSimpleGraphAt G i)
    (hg : InStabilizerGroup G g)
    (hnot : ¬ InAB G S g) :
    CorrPair (graphState G) S (pauliSupport g ∩ S) (pauliSupport g ∩ complFinset S) := by
  classical
  set A : Finset (Fin n) := pauliSupport g ∩ S with hAdef
  set B : Finset (Fin n) := pauliSupport g ∩ complFinset S with hBdef
  have hA : A ⊆ S := by
    rw [hAdef]
    exact Finset.inter_subset_right
  have hB : B ⊆ complFinset S := by
    rw [hBdef]
    exact Finset.inter_subset_right
  have hdisj : Disjoint A B := by
    rw [hAdef, hBdef]
    refine Finset.disjoint_left.mpr ?_
    intro i hiA hiB
    exact (mem_complFinset.mp (Finset.mem_inter.mp hiB).2) (Finset.mem_inter.mp hiA).2
  by_contra hcorr
  -- A non-correlated pair is a single Kronecker product over the cut `A | B`.
  obtain ⟨X, Y, hXY⟩ : ∃ (X : Matrix (↥A → Bool) (↥A → Bool) ℂ)
      (Y : Matrix (↥B → Bool) (↥B → Bool) ℂ),
      rhoUnionSplit (graphState G) S A B hA hB hdisj = kron X Y := by
    by_contra h
    exact hcorr ⟨hA, hB, hdisj, h⟩
  -- The two restrictions are supported in `A` and `B`.
  have hPA : pauliSupport (pauliRestrict g S) ⊆ A := by
    rw [pauliSupport_pauliRestrict, hAdef]
  have hQB : pauliSupport (pauliRestrict g (complFinset S)) ⊆ B := by
    rw [pauliSupport_pauliRestrict, hBdef]
  -- The total mass of the reduced state is one.
  have htrace : Matrix.trace (rho (graphState G) (A ∪ B)) = 1 := by
    rw [rho_trace_eq_coe_rhoTraceReal, rhoTraceReal_eq_sum_normSq,
      show (∑ x : BitString n, Complex.normSq (graphState G x)) = 1 from normSq_graphState G]
    norm_num
  -- Expectation factorisation on the product reduced state.
  have hfac := pauliExpectation_pauliMul_of_rhoUnionSplit_eq_kron
    (ψ := graphState G) (S := S) (A := A) (B := B) hA hB hdisj
    (pauliRestrict g S) (pauliRestrict g (complFinset S)) hPA hQB X Y hXY htrace
  -- `E(g)` is the product of the two one-sided expectations.
  have hfactor : pauliExpectation (graphState G) g =
      pauliExpectation (graphState G) (pauliRestrict g S) *
        pauliExpectation (graphState G) (pauliRestrict g (complFinset S)) := by
    rw [← hfac, pauliMul_pauliRestrict_eq]
  -- A stabilizer element has expectation `±1`, so the product is `±1`.
  have hprod :
      pauliExpectation (graphState G) (pauliRestrict g S) *
          pauliExpectation (graphState G) (pauliRestrict g (complFinset S)) = 1 ∨
        pauliExpectation (graphState G) (pauliRestrict g S) *
          pauliExpectation (graphState G) (pauliRestrict g (complFinset S)) = -1 := by
    rcases pauliExpectation_eq_pm_one_of_inStabilizerGroup G hsimple hg with h | h
    · left
      rw [hfactor] at h
      exact h
    · right
      rw [hfactor] at h
      exact h
  -- Both factors are nonzero.
  have hLne : pauliExpectation (graphState G) (pauliRestrict g S) ≠ 0 := by
    intro h0
    rcases hprod with h | h <;>
      · rw [h0, zero_mul] at h
        norm_num at h
  have hRne : pauliExpectation (graphState G) (pauliRestrict g (complFinset S)) ≠ 0 := by
    intro h0
    rcases hprod with h | h <;>
      · rw [h0, mul_zero] at h
        norm_num at h
  -- Nonzero expectation forces stabilizer membership.
  have hLmem : InStabilizerGroup G (pauliRestrict g S) :=
    inStabilizerGroup_of_pauliExpectation_ne_zero G hsimple hLne
  have hRmem : InStabilizerGroup G (pauliRestrict g (complFinset S)) :=
    inStabilizerGroup_of_pauliExpectation_ne_zero G hsimple hRne
  -- Both restrictions are one-sided stabilizer elements.
  have hLon : InStabilizerGroupOn G S (pauliRestrict g S) :=
    ⟨hLmem, by rw [pauliSupport_pauliRestrict]; exact Finset.inter_subset_right⟩
  have hRon : InStabilizerGroupOn G (complFinset S) (pauliRestrict g (complFinset S)) :=
    ⟨hRmem, by rw [pauliSupport_pauliRestrict]; exact Finset.inter_subset_right⟩
  -- Hence `g ∈ 𝔄𝔅`, contradiction.
  exact hnot ⟨pauliRestrict g S, pauliRestrict g (complFinset S), hLon, hRon,
    1, one_ne_zero, by rw [pauliMul_pauliRestrict_eq, one_smul]⟩

end

end QuantumComplexityTheory.Shallow2DBoundary
