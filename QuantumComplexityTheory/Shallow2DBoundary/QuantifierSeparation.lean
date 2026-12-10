/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.SingleCrossingFormula

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# Quantifier separation: the worst instances of the decision problem are the rank-one ones

Source: `VALT-LOWER-P26.md`, §5.2, proposition 5.1 (inventory label "P26 命题 5.1").

**The claim of the source.** The worst instances of the decision problem `RANK1 : (ψ, S) ↦ [rank B_S = 1]` are
rank-one: for every `S` there is a member with `B_S` of rank one (all one-qubit gates the identity, `CZ` acting on
`|0⟩`), and such an instance has bond exactly one at the cut. Hence "there is a member with bond `≥ 2 ^ Ω(√n)`"
(theorem 3.4 of the source) and "`RANK1` needs exponential time" neither contradict nor imply each other: the
former is about the worst `(ψ, π)`, the latter about the worst `(ψ, S)`, and the two sets of hard instances are
disjoint (complementary in the rank).

**What is formalised.**
* `rank_one_member` : for every cut `S` and every crossing matching `M`, the member whose one-qubit gates are all
  the identity on the input `|0 ^ n⟩` (the product state `allZero n`) has a cut matrix of rank exactly one: its free
  count is zero (`freeCount_allZero`, no qubit has two-element local support), and the rank formula of the item
  P9.135 gives `rank = 2 ^ 0 = 1`. Its bond at the cut is `cutRank = 1`.
* `coexist` : the two statements have different quantifier orders and are compatible. In a two-member model
  (`false` = the trivial member, `true` = a hard member): every cut has a rank-one instance, a hard member exists,
  and no hard member is a rank-one instance at any cut. So "some member is hard" never gives "every instance is
  hard" and vice versa.

**Not formalised.** The bond lower bound for some member (theorem 3.4 of the source, the item P9.82 and its
neighbours), the complexity of `RANK1` (upper bound `2 ^ (3/2 + o(1)) √n`, membership in `coNP`), and the
multi-layer member `shallowState` (here only the crossing `CZ` layer on a product input is used, which is the
model of the item P9.135).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.QuantifierSeparation

open scoped Matrix
open QuantumComplexityTheory.Shallow2DBoundary (Matching Pu localSupp cutMatrix cutRank applyCZLayer
  localProductState freeCount)

noncomputable section

variable {n : ℕ}

/-- The member with every one-qubit gate the identity and the input `|0 ^ n⟩`: the local state `|0⟩` on
every qubit. -/
def allZero (n : ℕ) : Fin n → Bool → ℂ := fun _ b => if b = false then 1 else 0

/-- **Its local support is a single point.** -/
lemma Pu_allZero (q : Fin n) : Pu (allZero n) q = {false} := by
  ext b
  simp [Pu, localSupp, allZero]

lemma card_Pu_allZero (q : Fin n) : (Pu (allZero n) q).card = 1 := by
  rw [Pu_allZero, Finset.card_singleton]

/-- **No crossing edge has two free endpoints**: the free count of the trivial member is zero. -/
lemma freeCount_allZero (M : Finset (Fin n × Fin n)) : freeCount (allZero n) M = 0 := by
  unfold freeCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _
  simp [card_Pu_allZero]

/-- **For every cut `S` and every crossing matching there is a member whose cut matrix has rank one.** -/
theorem rank_one_member (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M) :
    (cutMatrix (applyCZLayer M (localProductState (allZero n))) S).rank = 1 := by
  have hu : ∀ q, (Pu (allZero n) q).Nonempty := by
    intro q
    rw [Pu_allZero]
    exact ⟨false, by simp⟩
  rw [rank_cutMatrix_applyCZLayer_localProduct_freeCount S M (allZero n) hcross hmatch hu,
    freeCount_allZero, pow_zero]

/-- **The decision problem of the model**: the instance `(ψ, S)` is a yes-instance when the cut rank is one. -/
def RANK1 (ψ : State n) (S : Finset (Fin n)) : Prop := cutRank ψ S = 1

/-- **Every cut has a rank-one instance**, the trivial member. -/
theorem rank_one_instance (S : Finset (Fin n)) : ∃ ψ, RANK1 (n := n) ψ S := by
  refine ⟨applyCZLayer ∅ (localProductState (allZero n)), ?_⟩
  exact rank_one_member S ∅ (by simp) (by intro e he; simp at he)

/-- **The two statements have different quantifier orders and are compatible.** In a two-member model, `false`
is the trivial member (rank one at every cut) and `true` a hard member: every cut has a rank-one instance, a hard
member exists, and no hard member is a rank-one instance at any cut. -/
theorem coexist :
    ∃ (R : Bool → Finset (Fin n) → Prop) (Hard : Bool → Prop),
      (∀ S, ∃ ψ, R ψ S) ∧ (∃ ψ, Hard ψ) ∧ (∀ ψ S, Hard ψ → ¬ R ψ S) :=
  ⟨fun ψ _ => ψ = false, fun ψ => ψ = true,
    ⟨fun _ => ⟨false, rfl⟩, ⟨true, rfl⟩, fun ψ _ hψ hR => by rw [hψ] at hR; exact Bool.noConfusion hR⟩⟩

end

end QuantumComplexityTheory.Shallow2DBoundary.QuantifierSeparation
