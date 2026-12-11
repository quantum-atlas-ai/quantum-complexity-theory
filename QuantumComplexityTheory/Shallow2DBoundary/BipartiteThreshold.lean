/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.BipartiteMarginals
import QuantumComplexityTheory.Shallow2DBoundary.KonigLayers

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.BipartiteThreshold

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.BipartiteMarginals
open QuantumComplexityTheory.Shallow2DBoundary.KonigLayers

noncomputable section

/-- `r + 1 = n / 2 + 1` when `n = 2r`. -/
lemma half_add_one (r n : ℕ) (hn : n = 2 * r) : r + 1 = n / 2 + 1 := by omega

/-- **Theorem P31-8, equation (3.4).** For `r ≥ 2`, the graph state of `K_{r,r}` on the cut `L` has
a cut matrix of rank `2`, and its tensor witness is `r + 1 = n / 2 + 1`. -/
theorem p31_8 (r : ℕ) (hr : 2 ≤ r) (n : ℕ) (hn : n = 2 * r) :
    cutRank (kState r) (kL r) = 2 ∧ tx (kState r) (kL r) = ((r + 1 : ℕ) : WithTop ℕ)
      ∧ r + 1 = n / 2 + 1 :=
  ⟨cutRank_kState r (by omega), tx_kState r (by omega), half_add_one r n hn⟩

/-- The graph state of `K_{r,r}` is a depth-`1` circuit in the terms of the repository: one layer
of `CZ` gates, those of `kEdges r`, applied to the product input `plusState (r + r)`. -/
lemma kState_eq_applyCZLayer (r : ℕ) :
    kState r = applyCZLayer (kEdges r) (plusState (r + r)) := rfl

/-- The number of edges of `K_{r,r}`. -/
lemma card_kEdges (r : ℕ) : (kEdges r).card = r * r := by
  classical
  unfold kEdges
  rw [Finset.card_product, card_kL, card_kR]

/-- Every vertex of the left shore has `r` neighbours. -/
lemma degree_kEdges_left (r : ℕ) {v : Fin (r + r)} (hv : v ∈ kL r) : degree (kEdges r) v = r := by
  classical
  unfold degree incident kEdges
  have h : (kL r ×ˢ kR r).filter (fun e : Fin (r + r) × Fin (r + r) => e.1 = v ∨ e.2 = v)
      = (kR r).image (fun w => (v, w)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, hv' | hv'⟩
      · exact ⟨e.2, h2, Prod.ext hv'.symm rfl⟩
      · exact absurd (hv' ▸ hv) (fun hk => Finset.disjoint_left.mp (disjoint_kL_kR r) hk h2)
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨hv, hw⟩, Or.inl rfl⟩
  rw [h, Finset.card_image_of_injective _ (fun w₁ w₂ hh => congrArg Prod.snd hh), card_kR]

/-- Every vertex of the right shore has `r` neighbours. -/
lemma degree_kEdges_right (r : ℕ) {v : Fin (r + r)} (hv : v ∈ kR r) : degree (kEdges r) v = r := by
  classical
  unfold degree incident kEdges
  have h : (kL r ×ˢ kR r).filter (fun e : Fin (r + r) × Fin (r + r) => e.1 = v ∨ e.2 = v)
      = (kL r).image (fun u => (u, v)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, hv' | hv'⟩
      · exact absurd (hv' ▸ hv) (fun hk => Finset.disjoint_right.mp (disjoint_kL_kR r) hk h1)
      · exact ⟨e.1, h1, Prod.ext rfl hv'.symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨hu, hv⟩, Or.inr rfl⟩
  rw [h, Finset.card_image_of_injective _ (fun u₁ u₂ hh => congrArg Prod.fst hh), card_kL]

/-- `K_{r,r}` is `r`-regular. -/
lemma degree_kEdges (r : ℕ) (v : Fin (r + r)) : degree (kEdges r) v = r := by
  by_cases h : v ∈ kL r
  · exact degree_kEdges_left r h
  · have hv' := mem_kL.not.mp h
    exact degree_kEdges_right r (mem_kR.mpr (by omega))

/-- The largest degree of `K_{r,r}` is `r`. -/
lemma maxDegree_kEdges (r : ℕ) : maxDegree (kEdges r) = r := by
  classical
  by_cases hr : r = 0
  · subst hr
    have h0 : kL 0 = ∅ := Finset.card_eq_zero.mp (card_kL 0)
    have h1 : kEdges 0 = ∅ := by
      unfold kEdges
      rw [h0, Finset.empty_product]
    rw [h1, maxDegree_empty]
  · have hv0 : (⟨0, by omega⟩ : Fin (r + r)) ∈ kL r := mem_kL.mpr (by rw [Fin.val_mk]; omega)
    exact maxDegree_eq_of_le_ge _ r (maxDegree_le _ r (fun v => (degree_kEdges r v).le)) _
      (le_of_eq (degree_kEdges_left r hv0).symm)

/-- For `r ≥ 2` the gate set of `K_{r,r}` is not a matching: the two edges `(0, r)` and
`(0, r + 1)` share the vertex `0`. -/
lemma kEdges_not_matching (r : ℕ) (hr : 2 ≤ r) :
    ∃ a b₁ b₂ : Fin (r + r), (a, b₁) ∈ kEdges r ∧ (a, b₂) ∈ kEdges r ∧ b₁ ≠ b₂ := by
  have ha : (⟨0, by omega⟩ : Fin (r + r)) ∈ kL r := mem_kL.mpr (by rw [Fin.val_mk]; omega)
  have h1 : (⟨r, by omega⟩ : Fin (r + r)) ∈ kR r := mem_kR.mpr (by exact le_of_eq rfl)
  have h2 : (⟨r + 1, by omega⟩ : Fin (r + r)) ∈ kR r := mem_kR.mpr (by rw [Fin.val_mk]; omega)
  refine ⟨⟨0, by omega⟩, ⟨r, by omega⟩, ⟨r + 1, by omega⟩, Finset.mem_product.mpr ⟨ha, h1⟩,
    Finset.mem_product.mpr ⟨ha, h2⟩, ?_⟩
  intro h
  have h3 := congrArg (fun v : Fin (r + r) => (v : ℕ)) h
  simp at h3

/-- For `r ≥ 4` the degree `r` of every vertex of `K_{r,r}` is larger than the degree of every
vertex of the target class, which is at most `3` (`degree_le_three`). -/
lemma degree_target_lt (r : ℕ) (hr : 4 ≤ r) (W H : ℕ) (v : GridV W H) :
    degree (target W H) v < r := by
  have h := degree_le_three v
  omega

/-- The family has no constant tensor witness: for every `N`, some instance of the family has
`t_× ≥ N`. -/
lemma tx_unbounded (N : ℕ) : ∃ r : ℕ, 2 ≤ r ∧ ((N : ℕ) : WithTop ℕ) ≤ tx (kState r) (kL r) := by
  refine ⟨max 2 N, by omega, ?_⟩
  rw [tx_kState _ (by omega)]
  exact_mod_cast (show N ≤ max 2 N + 1 by omega)

/-- **P9-118.** The conclusion (3.4) of theorem P31-8, with the facts behind the three remarks that
follow it in the source: the state is a depth-`1` circuit on a product input; the gate set is
`r`-regular and, for `r ≥ 4`, its degree exceeds the degree bound `3` of every vertex of the
target class; and the family has no constant tensor witness. -/
theorem p9_118 (r : ℕ) (hr : 2 ≤ r) (n : ℕ) (hn : n = 2 * r) :
    cutRank (kState r) (kL r) = 2 ∧ tx (kState r) (kL r) = ((r + 1 : ℕ) : WithTop ℕ)
      ∧ r + 1 = n / 2 + 1
      ∧ kState r = applyCZLayer (kEdges r) (plusState (r + r))
      ∧ maxDegree (kEdges r) = r
      ∧ (∀ (W H : ℕ) (v : GridV W H), degree (target W H) v ≤ 3)
      ∧ ∀ N : ℕ, ∃ r' : ℕ, 2 ≤ r' ∧ ((N : ℕ) : WithTop ℕ) ≤ tx (kState r') (kL r') :=
  ⟨p31_8 r hr n hn |>.1, p31_8 r hr n hn |>.2.1, p31_8 r hr n hn |>.2.2, kState_eq_applyCZLayer r,
    maxDegree_kEdges r, fun W H v => degree_le_three v, tx_unbounded⟩

end

end QuantumComplexityTheory.Shallow2DBoundary.BipartiteThreshold
