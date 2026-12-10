/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.MixedFamilyCounterexample

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# Conditional hardness and being far from AC can coexist: the mixed family

Source: `DSTAR-P21.md`, §5.2, observation C1 (inventory label P21 C1, O9.58).

**The construction.** From a circuit family `ℱ` of depth `L` form `ℱ ⊕`: with probability `1 / 2` an instance of `ℱ`, with
probability `1 / 2` the identity instance padded to depth `L`. The instance space is again `{0, 1} × Θ` with the
half-and-half measure (`MixedFamilyCounterexample.mixProb`), the branch `0` carrying `ℱ`, the branch `1` the identity.

**What is checked.**
* The quantity `Z` of the mixed family is `Z(ℱ ⊕) = Z(ℱ) / 2 + 1 / 2` (`mixVal`), so `Z(ℱ ⊕) ≥ 1 / 2`
  (`mixVal_ge_half`). AC quality requires `Z ≤ 2 Z_H` (the condition `AC_quality` of the item P21-L), so the mixed
  family is not of AC quality as soon as `2 Z_H < 1 / 2` (`not_ac_quality`): it is far from AC.
* **A sampler of the mixed family is a sampler of `ℱ`** (`sampler_restricted`): a sampler that succeeds on a set of
  instances of measure `1 - δ'` of `ℱ ⊕`, and on the identity instance (which is trivial), succeeds, restricted to the
  branch `ℱ`, on a set of `ν`-measure at least `1 - 2 δ'`. The parameter law `ν` is the law of the instances of `ℱ`.
* So if no sampler of `ℱ` succeeds on a set of `ν`-measure `1 - δ` (`0 < δ`), then no sampler of `ℱ ⊕` that handles the
  identity instance succeeds on measure `1 - δ / 2` (`hardness_kept`): conditional hardness at depth `L` and being far
  from AC at depth `L` hold together.

**Not formalised.** That `Z` is additive under the mixture and equals `1` on the identity instance (taken as the
definition of `mixVal`, following the source), and the complexity statement itself (a hypothesis).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.MixedFamilyObservation

open scoped _root_.Matrix BigOperators
open FrontierTheorem (Prob Prob.mass)
open MixedFamilyCounterexample (Inst branch mixProb mixProb_branch)

noncomputable section

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- **The quantity `Z` of the mixed family**: half the value of `ℱ` plus half the value `1` of the identity instance. -/
def mixVal (Zℱ : ℝ) : ℝ := (1 / 2) * Zℱ + (1 / 2)

/-- **`Z(ℱ ⊕) ≥ 1 / 2`** when `Z(ℱ) ≥ 0`. -/
lemma mixVal_ge_half {Zℱ : ℝ} (h : 0 ≤ Zℱ) : 1 / 2 ≤ mixVal Zℱ := by
  unfold mixVal
  linarith

/-- **The mixed family is not of AC quality** as soon as `2 Z_H < 1 / 2`: `Z(ℱ ⊕) ≥ 1 / 2 > 2 Z_H`. -/
lemma not_ac_quality {Zℱ Z_H : ℝ} (h : 0 ≤ Zℱ) (hH : 2 * Z_H < 1 / 2) : ¬ mixVal Zℱ ≤ 2 * Z_H := by
  intro h1
  linarith [mixVal_ge_half h]

/-- The law of the parameters on the branch `ℱ`. -/
def nuProb (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1) : Prob Θ where
  w := ν
  w_nonneg := hν0
  sum_w := hν1

/-- The instances of `ℱ` on which the sampler succeeds. -/
def proj (S : Finset (Inst Θ)) : Finset Θ := Finset.univ.filter fun θ => (false, θ) ∈ S

/-- The elements of the branch `0` whose parameter lies in `A`. -/
def lift (A : Finset Θ) : Finset (Inst Θ) := Finset.univ.filter fun q => q.1 = false ∧ q.2 ∈ A

/-- **The lifted set has half the `ν`-mass.** -/
lemma mass_lift (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1) (A : Finset Θ) :
    (mixProb ν hν0 hν1).mass (lift A) = (1 / 2) * (nuProb ν hν0 hν1).mass A := by
  simp only [Prob.mass, mixProb, lift, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.univ_bool]
  rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [Bool.true_eq_false, false_and, ite_false, Finset.sum_const_zero, true_and]
  rw [zero_add, Finset.mul_sum]
  have h : (∑ x : Θ, if x ∈ A then (1 / 2) * ν x else 0) = ∑ x ∈ A, (1 / 2) * ν x := by
    rw [← Finset.sum_subset (Finset.subset_univ A) (fun x _ hx => by simp [hx])]
    exact Finset.sum_congr rfl fun x hx => by simp [hx]
  rw [h]
  exact Finset.sum_congr rfl fun i _ => rfl

/-- **The instances of `S` off the identity branch are exactly the lifted projection of `S`.** -/
lemma sdiff_eq (S : Finset (Inst Θ)) : S \ branch true = lift (proj S) := by
  ext q
  simp only [Finset.mem_sdiff, lift, branch, Finset.mem_filter, Finset.mem_univ, true_and, proj]
  constructor
  · rintro ⟨hq, hb⟩
    have hf : q.1 = false := by
      cases hb' : q.1
      · rfl
      · exact absurd hb' hb
    refine ⟨hf, ?_⟩
    have hq' : (q.1, q.2) ∈ S := hq
    rw [hf] at hq'
    exact hq'
  · rintro ⟨hq1, hq2⟩
    have hq' : q ∈ S := by
      have : (q.1, q.2) ∈ S := by rw [hq1]; exact hq2
      exact this
    exact ⟨hq', by simp [hq1]⟩

/-- The mass of a disjoint union is the sum of the masses. -/
lemma mass_union_disjoint (μ : Prob (Inst Θ)) {A B : Finset (Inst Θ)} (h : Disjoint A B) :
    μ.mass (A ∪ B) = μ.mass A + μ.mass B := by
  have h1 := μ.mass_inter_add_union A B
  rw [Finset.disjoint_iff_inter_eq_empty.mp h, Prob.mass, Finset.sum_empty] at h1
  linarith

/-- **The mass of a set that contains the identity branch is `1 / 2` plus half the `ν`-mass of its projection.** -/
lemma mass_eq (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1) {S : Finset (Inst Θ)}
    (hS : branch true ⊆ S) :
    (mixProb ν hν0 hν1).mass S = 1 / 2 + (1 / 2) * (nuProb ν hν0 hν1).mass (proj S) := by
  have hd : Disjoint (branch true) (S \ branch true) := by
    rw [Finset.disjoint_right]
    intro a ha hb
    exact (Finset.mem_sdiff.1 ha).2 hb
  conv_lhs => rw [← Finset.union_sdiff_of_subset hS]
  rw [mass_union_disjoint _ hd, sdiff_eq S, mass_lift, mixProb_branch ν hν0 hν1 true]

/-- **A sampler of the mixed family is a sampler of `ℱ`.** -/
theorem sampler_restricted (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1) {S : Finset (Inst Θ)}
    (hS : branch true ⊆ S) {δ' : ℝ} (hδ : 1 - δ' ≤ (mixProb ν hν0 hν1).mass S) :
    1 - 2 * δ' ≤ (nuProb ν hν0 hν1).mass (proj S) := by
  rw [mass_eq ν hν0 hν1 hS] at hδ
  linarith

/-- **Conditional hardness is kept.** If no sampler of `ℱ` succeeds on a set of `ν`-measure `1 - δ`, then no sampler
of `ℱ ⊕` that handles the identity instance succeeds on measure `1 - δ / 2`. -/
theorem hardness_kept (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1) {δ : ℝ}
    (hℱ : ∀ S : Finset Θ, (nuProb ν hν0 hν1).mass S < 1 - δ) :
    ∀ S : Finset (Inst Θ), branch true ⊆ S → (mixProb ν hν0 hν1).mass S < 1 - δ / 2 := by
  intro S hS
  by_contra hcon
  have h1 : 1 - δ / 2 ≤ (mixProb ν hν0 hν1).mass S := by linarith
  have h2 := sampler_restricted ν hν0 hν1 hS h1
  have h3 := hℱ (proj S)
  linarith

end

end QuantumComplexityTheory.Shallow2DBoundary.MixedFamilyObservation
