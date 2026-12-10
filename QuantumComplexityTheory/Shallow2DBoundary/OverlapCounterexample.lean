/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.Basic

set_option autoImplicit false

/-!

# A finite counterexample to the overlap inference

Source: `C1ENUMI3-P33.md`, §4.4, proposition P33-4 (inventory: P9.128).

**The setup.** A finite probability space with the uniform measure (`umass`), an algorithm given by its set
`ok` of success points (`Fails`, `failureRate`), a heavy set `H`, and a level `η`. A set is a *weak hard set*
when its mass is more than `1 - η` (`WeakHard`). The overlap inference (`OverlapInference`) says: a weak
hard set that meets the heavy set contains a heavy point on which the algorithm fails.

**The counterexample (`p9_128`).** Take 24 points, heavy set `{0, 1}`, an algorithm that succeeds exactly on
the heavy set, and `η = 1/12`. x Every weak hard set (a set of at least 23
points) meets the failure set and the heavy set, and some weak hard set meets the heavy set; but no heavy
point is a failure point, so the overlap inference fails.

**How it is proved.** The source checks the 25 sets of size 23 or 24 by exhaustive search. Here the
statements about all weak hard sets are proved: two sets whose sizes add up to more than the space meet
(`inter_nonempty_of_card_add_card_gt`). The count 25 is computed from the binomial coefficients.

The source's reading is kept: this refutes only the overlap inference, not any statement about families.

The inventory lists `P9.127` (a D-class audit item, not done) as a dependency. The statement of P33-4 does
not use it: the only notion it needs, "weak hard set", is defined here (`WeakHard`).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.OverlapCounterexample

open scoped _root_.Matrix BigOperators

noncomputable section

/-! ### The model, on any finite space -/

section Model

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The uniform mass of a set: its size divided by the size of the space. -/
def umass (A : Finset Ω) : ℚ := (A.card : ℚ) / (Fintype.card Ω : ℚ)

/-- A *weak hard set* at level `η`: a set whose mass is more than `1 - η`. -/
def WeakHard (η : ℚ) (S : Finset Ω) : Prop := 1 - η < umass S

/-- `x` is a failure point of the algorithm whose set of success points is `ok`. -/
def Fails (ok : Finset Ω) (x : Ω) : Prop := x ∉ ok

/-- The failure rate of an algorithm: the mass of its failure set. -/
def failureRate (ok : Finset Ω) : ℚ := umass (okᶜ : Finset Ω)

/-- The *overlap inference*: a weak hard set that meets the heavy set contains a heavy failure point. -/
def OverlapInference (η : ℚ) (H ok : Finset Ω) : Prop :=
  ∀ S : Finset Ω, WeakHard η S → (S ∩ H).Nonempty → ∃ x ∈ S ∩ H, Fails ok x

/-- Two sets whose sizes add up to more than the space must meet. -/
lemma inter_nonempty_of_card_add_card_gt {S A : Finset Ω} (h : Fintype.card Ω < S.card + A.card) :
    (S ∩ A).Nonempty := by
  by_contra h0
  have hinter : (S ∩ A).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h0)
  have hu : S.card + A.card = (S ∪ A).card + (S ∩ A).card :=
    (Finset.card_union_add_card_inter S A).symm
  have hle : (S ∪ A).card ≤ Fintype.card Ω := by
    refine le_trans (Finset.card_le_card (Finset.subset_univ _)) ?_
    exact le_of_eq (Finset.card_univ)
  omega

end Model

/-! ### The 24-point counterexample -/

/-- The space: 24 points. -/
abbrev Space := Fin 24

/-- The heavy set: two points, mass `1/12`. -/
def heavy : Finset Space := {0, 1}

/-- The algorithm succeeds exactly on the heavy set. -/
def okSet : Finset Space := {0, 1}

/-- The level: `η = 1/12`. -/
def eta : ℚ := 1 / 12

lemma card_heavy : heavy.card = 2 := by decide

lemma card_compl_okSet : (okSetᶜ : Finset Space).card = 22 := by decide

lemma heavy_eq_okSet : heavy = okSet := rfl

lemma umass_heavy : umass heavy = 1 / 12 := by
  rw [umass, card_heavy, Fintype.card_fin]
  norm_num

lemma failureRate_okSet : failureRate okSet = 11 / 12 := by
  rw [failureRate, umass, card_compl_okSet, Fintype.card_fin]
  norm_num

/-- The failure rate exceeds the level. -/
lemma eta_lt_failureRate : eta < failureRate okSet := by
  rw [failureRate_okSet]
  norm_num [eta]

/-- On this space the weak hard sets are exactly the sets of at least 23 points. -/
lemma weakHard_iff (S : Finset Space) : WeakHard eta S ↔ 23 ≤ S.card := by
  have h24 : Fintype.card Space = 24 := Fintype.card_fin 24
  have h0 : (0 : ℚ) < (Fintype.card Space : ℚ) := by
    rw [h24]
    decide
  unfold WeakHard eta umass
  rw [lt_div_iff₀ h0, h24]
  norm_num
  norm_cast

/-- Every weak hard set meets the failure set. -/
lemma weakHard_meets_failure (S : Finset Space) (hS : WeakHard eta S) :
    (S ∩ (okSetᶜ : Finset Space)).Nonempty := by
  have h1 : 23 ≤ S.card := (weakHard_iff S).mp hS
  refine inter_nonempty_of_card_add_card_gt ?_
  rw [card_compl_okSet, Fintype.card_fin]
  omega

/-- Every weak hard set meets the heavy set. -/
lemma weakHard_meets_heavy (S : Finset Space) (hS : WeakHard eta S) : (S ∩ heavy).Nonempty := by
  have h1 : 23 ≤ S.card := (weakHard_iff S).mp hS
  refine inter_nonempty_of_card_add_card_gt ?_
  rw [card_heavy, Fintype.card_fin]
  omega

/-- No heavy point is a failure point, so no weak hard set contains a heavy failure point. -/
lemma no_heavy_failure (S : Finset Space) (x : Space) (hx : x ∈ S ∩ heavy) : ¬ Fails okSet x := by
  rw [Finset.mem_inter, heavy_eq_okSet] at hx
  intro h
  exact h hx.2

/-- A weak hard set with 23 points: everything except the point 2. -/
def bigSet : Finset Space := (Finset.univ : Finset Space) \ {2}

lemma card_bigSet : bigSet.card = 23 := by decide

lemma bigSet_weakHard : WeakHard eta bigSet := (weakHard_iff bigSet).mpr (le_of_eq card_bigSet)

lemma bigSet_inter_heavy : bigSet ∩ heavy = {0, 1} := by decide

lemma bigSet_meets_heavy : (bigSet ∩ heavy).Nonempty := by
  rw [bigSet_inter_heavy]
  exact ⟨0, by decide⟩

/-- **The overlap inference fails on this space.** -/
theorem not_overlapInference : ¬ OverlapInference eta heavy okSet := by
  intro h
  obtain ⟨x, hx, hfx⟩ := h bigSet bigSet_weakHard bigSet_meets_heavy
  exact no_heavy_failure bigSet x hx hfx

/-- The weak hard sets are exactly the sets of size 23 or 24. -/
lemma weakHard_powerset (S : Finset Space) :
    WeakHard eta S ↔ S ∈ (Finset.univ.powersetCard 23 ∪ Finset.univ.powersetCard 24 :
      Finset (Finset Space)) := by
  rw [weakHard_iff]
  simp only [Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  have hle : S.card ≤ 24 := by
    have h := Finset.card_le_univ (s := S) (α := Space)
    simpa using h
  omega

/-- There are exactly 25 weak hard sets: 24 of size 23 and one of size 24. -/
lemma card_weakHard :
    (((Finset.univ : Finset Space).powersetCard 23).card +
      ((Finset.univ : Finset Space).powersetCard 24).card : ℕ) = 25 := by
  rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin 24]
  rfl

/-- **`P9.128` (P33-4).** On 24 points with heavy set `{0, 1}`, an algorithm succeeding exactly on the
heavy set, and `η = 1/12`: the failure rate exceeds `η`; every weak hard set meets the failure set and
the heavy set; some weak hard set meets the heavy set; no heavy point is a failure point; so the overlap
inference fails. There are exactly 25 weak hard sets. -/
theorem p9_128 :
    eta < failureRate okSet ∧
    (∀ S : Finset Space, WeakHard eta S → (S ∩ (okSetᶜ : Finset Space)).Nonempty) ∧
    (∀ S : Finset Space, WeakHard eta S → (S ∩ heavy).Nonempty) ∧
    (∃ S : Finset Space, WeakHard eta S ∧ (S ∩ heavy).Nonempty) ∧
    (∀ (S : Finset Space) (x : Space), x ∈ S ∩ heavy → ¬ Fails okSet x) ∧
    ¬ OverlapInference eta heavy okSet ∧
    umass heavy = 1 / 12 ∧
    (((Finset.univ : Finset Space).powersetCard 23).card +
      ((Finset.univ : Finset Space).powersetCard 24).card : ℕ) = 25 ∧
    ∀ S : Finset Space, WeakHard eta S ↔
      S ∈ (Finset.univ.powersetCard 23 ∪ Finset.univ.powersetCard 24 : Finset (Finset Space)) :=
  ⟨eta_lt_failureRate, fun S hS => weakHard_meets_failure S hS, fun S hS => weakHard_meets_heavy S hS,
    ⟨bigSet, bigSet_weakHard, bigSet_meets_heavy⟩, fun _ _ hx => no_heavy_failure _ _ hx,
    not_overlapInference, umass_heavy, card_weakHard, weakHard_powerset⟩

end

end QuantumComplexityTheory.Shallow2DBoundary.OverlapCounterexample
