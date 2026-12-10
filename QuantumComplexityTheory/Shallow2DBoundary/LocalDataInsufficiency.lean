/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.I4FamilyMarginal

set_option autoImplicit false

/-!

# Local data does not decide rank one (P38-5)

The source (`VALT-CLOSURE-P38.md`, Proposition P38-5) compares, in the `I/4` family, the state `χ` before the
crossing layer with the state `ψ` after it:

1. every single-site marginal of `χ` and of `ψ` is `I / 2`;
2. every crossing-pair marginal of `χ` and of `ψ` is `I / 4`;
3. the cut matrix of `χ` has rank 1 and the cut matrix of `ψ` has rank `2 ^ H`.

So any criterion that reads only these marginals sees the same data on `χ` and on `ψ`, yet has to answer
differently. Formally: no predicate of the local data decides "cut rank one" correctly on every state.

## Contents

* `rho_graphState_core`: the reduced state of a graph state on any set `S` as a constant times a product of
  per-site sums (the common core of the `I / 4` criterion of `I4FamilyMarginal`);
* `rho_graphState_self`, `rho_graphState_eq_zero`: the diagonal and the vanishing entry, for any `S`;
* `rho_graphState_single`: a graph state has single-site marginal `I / 2` at every vertex that has a neighbour;
* `localData`, `p38_5_localData_eq`, `p38_5_no_local_criterion`: the statement of `P38-5`.

The source's closing remark (that `peel` reads only the before-layer single-site marginals and the crossing
pairs only the after-layer crossing-pair marginals) is about procedures that are not defined here; it is not
formalized.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

section Generic

variable {n : ℕ}

/-- The product of two graph-state amplitudes, with the constants pulled out. -/
lemma graphState_glue_mul_star (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (a b : ↥S → Bool) (c : ComplAssign S) :
    graphState G (glueBits S a c) * star (graphState G (glueBits S b c)) =
      ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) * (phaseInside G S a * phaseInside G S b) *
        (crossPhase G S a c * crossPhase G S b c) := by
  rw [graphState_glue_eq, graphState_glue_eq]
  have hs : star (phaseInside G S b * phaseOutside G S c * crossPhase G S b c *
      plusState n (glueBits S b c)) =
      phaseInside G S b * phaseOutside G S c * crossPhase G S b c *
        plusState n (glueBits S b c) := by
    rw [star_mul, star_mul, star_mul, star_phaseInside, star_phaseOutside, star_crossPhase,
      star_plusState]
    simp only [mul_comm, mul_assoc]
  rw [hs]
  have h : (phaseInside G S a * phaseOutside G S c * crossPhase G S a c *
        plusState n (glueBits S a c)) *
      (phaseInside G S b * phaseOutside G S c * crossPhase G S b c *
        plusState n (glueBits S b c)) =
      (phaseInside G S a * phaseInside G S b) * (crossPhase G S a c * crossPhase G S b c) *
        (phaseOutside G S c * phaseOutside G S c) *
        (plusState n (glueBits S a c) * plusState n (glueBits S b c)) := by
    ring
  rw [h, phaseOutside_mul_self, plusState_mul_plusState]
  ring

/-- **The reduced state of a graph state on any set `S`**: a constant times a product of per-site sums. -/
lemma rho_graphState_core (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) (a b : ↥S → Bool) :
    rho (graphState G) S a b =
      ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) * (phaseInside G S a * phaseInside G S b) *
        ∏ j : ComplIndex S, ∑ β : Bool, vertFactor G S a b (j : Fin n) β := by
  rw [rho_apply, Finset.sum_congr rfl fun c _ => graphState_glue_mul_star G S a b c,
    ← Finset.mul_sum, Finset.sum_congr rfl fun c _ => crossPhase_mul_eq_prod a b c,
    sum_prod_vertFactor]

/-- `2^{-(n-k)} = 2^k · 2^{-n}`. -/
lemma two_pow_sub_card (n k : ℕ) (hk : k ≤ n) :
    ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) * (((2 : ℝ) ^ (n - k) : ℝ) : ℂ) =
      ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by
  have h : ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (n - k) = ((2 : ℝ) ^ k)⁻¹ := by
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - k) * (2 : ℝ) ^ k := by
      rw [← pow_add]
      congr 1
      omega
    have hA : (2 : ℝ) ^ (n - k) ≠ 0 := by positivity
    have hB : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [hpow]
    field_simp [hA, hB]
  exact_mod_cast h

/-- **A diagonal entry of the reduced state of a graph state** is `2^{-|S|}`. -/
lemma rho_graphState_self {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)} (a : ↥S → Bool)
    (hle : S.card ≤ n) :
    rho (graphState G) S a a = ((((2 : ℝ) ^ S.card)⁻¹ : ℝ) : ℂ) := by
  rw [rho_graphState_core, phaseInside_mul_self, mul_one,
    Finset.prod_congr rfl fun j _ => sum_vertFactor_eq_two fun e _ => crossFactor_diag S a true e,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun i : Fin n => i ∈ S)
  have hf1 : (Finset.univ.filter (fun i : Fin n => i ∈ S)) = S := by
    ext i
    simp
  rw [hf1, Finset.card_univ, Fintype.card_fin] at h1
  have hcompl : (Finset.univ.filter (fun q : Fin n => q ∉ S)).card = n - S.card := by
    omega
  rw [hcompl]
  have hcast : (2 : ℂ) ^ (n - S.card) = (((2 : ℝ) ^ (n - S.card) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_pow]
  rw [hcast, two_pow_sub_card n S.card hle]

/-- **An off-diagonal entry vanishes** when the two assignments differ at a vertex `w` that is joined
to a site `t` outside `S` by an edge, and no two crossing edges share the outside endpoint `t`. -/
lemma rho_graphState_eq_zero {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)} (a b : ↥S → Bool)
    (w : ↥S) (hwne : a w ≠ b w) {t : Fin n} (ht : t ∉ S)
    (he : ((w : Fin n), t) ∈ crossingEdgeSet G S ∨ (t, (w : Fin n)) ∈ crossingEdgeSet G S)
    (hinj : ∀ e ∈ crossingEdgeSet G S, ∀ e' ∈ crossingEdgeSet G S,
      outOf S e = t → outOf S e' = t → e = e') :
    rho (graphState G) S a b = 0 := by
  obtain ⟨e₀, he₀, hout, hin⟩ : ∃ e₀, e₀ ∈ crossingEdgeSet G S ∧ outOf S e₀ = t ∧
      inOf S e₀ = (w : Fin n) := by
    rcases he with he | he
    · exact ⟨(w, t), he, outOf_left w.2, inOf_left w.2⟩
    · exact ⟨(t, w), he, outOf_right ht, inOf_right ht⟩
  have hfib : (crossingEdgeSet G S).filter (fun e => outOf S e = t) = {e₀} :=
    fiber_eq_singleton (by simp [he₀, hout]) fun e heg ho => hinj e heg e₀ he₀ ho hout
  have hv : ∀ β, vertFactor G S a b t β = crossFactor S a b β e₀ := by
    intro β
    unfold vertFactor
    rw [hfib, Finset.prod_singleton]
  have hfalse : crossFactor S a b false e₀ = 1 := crossFactor_false S a b e₀
  have htrue : crossFactor S a b true e₀ = -1 := by
    unfold crossFactor
    rw [hin, dite_eq_left w.2]
    show (if a w = true ∧ true = true then (-1 : ℂ) else 1) *
        (if b w = true ∧ true = true then (-1 : ℂ) else 1) = -1
    simp only [and_true]
    cases ha : a w <;> cases hb : b w <;> simp_all
  have hzero : (∑ β : Bool, vertFactor G S a b t β) = 0 := by
    rw [sum_Bool, hv false, hv true, hfalse, htrue]
    ring
  rw [rho_graphState_core,
    Finset.prod_eq_zero (Finset.mem_univ (⟨t, mem_complFilter.mpr ht⟩ : ComplIndex S)) hzero]
  ring

/-- In a graph that stores one orientation per edge, two crossing edges with the same outside
endpoint coincide as soon as their inside endpoints do. -/
lemma outOf_injective_of_oriented (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (hG : ∀ i j, (i, j) ∈ G → (j, i) ∉ G)
    (hsame : ∀ e ∈ crossingEdgeSet G S, ∀ e' ∈ crossingEdgeSet G S,
      outOf S e = outOf S e' → inOf S e = inOf S e') :
    ∀ ⦃t : Fin n⦄, t ∉ S → ∀ e ∈ crossingEdgeSet G S, ∀ e' ∈ crossingEdgeSet G S,
      outOf S e = t → outOf S e' = t → e = e' := by
  intro t _ e he e' he' ho ho'
  have hw : inOf S e = inOf S e' := hsame e he e' he' (ho.trans ho'.symm)
  have h1 : e = (inOf S e, t) ∨ e = (t, inOf S e) := by
    have hm := mem_crossing_eq_or he
    rw [ho] at hm
    exact hm
  have h2 : e' = (inOf S e, t) ∨ e' = (t, inOf S e) := by
    have hm := mem_crossing_eq_or he'
    rw [ho', ← hw] at hm
    exact hm
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [h1, h2]
  · rw [h1] at he
    rw [h2] at he'
    exact (hG _ _ (mem_crossingEdgeSet.mp he).1 (mem_crossingEdgeSet.mp he').1).elim
  · rw [h1] at he
    rw [h2] at he'
    exact (hG _ _ (mem_crossingEdgeSet.mp he').1 (mem_crossingEdgeSet.mp he).1).elim
  · rw [h1, h2]

/-- The crossing edges of a subgraph are crossing edges. -/
lemma crossingEdgeSet_subset {G G' : Finset (Fin n × Fin n)} {S : Finset (Fin n)} (h : G ⊆ G') :
    crossingEdgeSet G S ⊆ crossingEdgeSet G' S := fun _e he =>
  mem_crossingEdgeSet.mpr ⟨h (mem_crossingEdgeSet.mp he).1, (mem_crossingEdgeSet.mp he).2⟩

/-- **A single-site marginal of a graph state is `I / 2`** at every vertex that has a neighbour, as
soon as no two crossing edges of that vertex share an outside endpoint. -/
theorem rho_graphState_single (G : Finset (Fin n × Fin n)) (v : Fin n)
    (hneigh : ∃ t, (t ∉ ({v} : Finset (Fin n)) ∧ ((v, t) ∈ G ∨ (t, v) ∈ G)))
    (hinj : ∀ ⦃t : Fin n⦄, t ∉ ({v} : Finset (Fin n)) → ∀ e ∈ crossingEdgeSet G {v},
      ∀ e' ∈ crossingEdgeSet G {v}, outOf {v} e = t → outOf {v} e' = t → e = e')
    (a b : ↥({v} : Finset (Fin n)) → Bool) :
    rho (graphState G) {v} a b = if a = b then ((1 / 2 : ℝ) : ℂ) else 0 := by
  have hle : ({v} : Finset (Fin n)).card ≤ n := by
    rw [Finset.card_singleton]
    exact v.pos
  by_cases hab : a = b
  · subst hab
    rw [rho_graphState_self a hle, Finset.card_singleton, ite_eq_left rfl]
    norm_num
  · have hvne : a ⟨v, Finset.mem_singleton_self v⟩ ≠ b ⟨v, Finset.mem_singleton_self v⟩ := by
      intro h
      apply hab
      funext x
      have hx : (x : Fin n) = v := Finset.mem_singleton.mp x.2
      have hxe : x = ⟨v, Finset.mem_singleton_self v⟩ := Subtype.ext hx
      rw [hxe]
      exact h
    obtain ⟨t, ht, hadj⟩ := hneigh
    have hadj' : ((v, t) ∈ crossingEdgeSet G {v} ∨ (t, v) ∈ crossingEdgeSet G {v}) := by
      rcases hadj with hadj | hadj
      · exact Or.inl (mem_crossingEdgeSet_of_mem_left (Finset.mem_singleton_self v) ht hadj)
      · exact Or.inr (mem_crossingEdgeSet_of_mem_right (Finset.mem_singleton_self v) ht hadj)
    rw [rho_graphState_eq_zero a b ⟨v, Finset.mem_singleton_self v⟩ hvne ht hadj'
      (fun e he e' he' ho ho' => hinj ht e he e' he' ho ho'), ite_eq_right hab]

end Generic

/-! ### The `I/4` family: neighbours in the two graphs -/

/-- A horizontal edge of the `4 × H` grid whose endpoints lie on the same side of the cut belongs
to the graph of the before-layer state. -/
lemma i4HorizPair_mem_before (H : ℕ) (h : Fin H) (w : Fin 4) (hw : w.val + 1 < 4)
    (hs : (w.val < 2) = (w.val + 1 < 2)) :
    (i4Vertex H h w, i4Vertex H h ⟨w.val + 1, hw⟩) ∈ i4BeforeEdges H := by
  rw [i4BeforeEdges]
  by_cases hc : w.val < 2
  · refine Finset.mem_union_left _ ?_
    rw [mem_insideEdgeSet, mem_i4Cut, mem_i4Cut, i4Vertex_val_mod, i4Vertex_val_mod]
    exact ⟨i4HorizPair_mem h w hw, hc, hs ▸ hc⟩
  · refine Finset.mem_union_right _ ?_
    rw [mem_outsideEdgeSet, mem_i4Cut, mem_i4Cut, i4Vertex_val_mod, i4Vertex_val_mod]
    exact ⟨i4HorizPair_mem h w hw, fun hmem => hc hmem, fun hmem => hc (by rw [hs]; exact hmem)⟩

/-- **Every site of the full graph has a horizontal neighbour.** -/
lemma i4_neighbour (H : ℕ) (q : Fin (4 * H)) :
    ∃ t, (t ∉ ({q} : Finset (Fin (4 * H))) ∧ ((q, t) ∈ i4Edges H ∨ (t, q) ∈ i4Edges H)) := by
  obtain ⟨h, w, rfl⟩ : ∃ h w, i4Vertex H h w = q :=
    ⟨⟨q.val / 4, by have := q.isLt; omega⟩, ⟨q.val % 4, by have := q.isLt; omega⟩, i4Vertex_eta q⟩
  have h10 : i4Vertex H h (1 : Fin 4) ≠ i4Vertex H h (0 : Fin 4) := i4Vertex_ne (by decide)
  have h32 : i4Vertex H h (3 : Fin 4) ≠ i4Vertex H h (2 : Fin 4) := i4Vertex_ne (by decide)
  fin_cases w
  · exact ⟨i4Vertex H h (1 : Fin 4), by simp [h10],
      Or.inl (i4HorizPair_mem h (0 : Fin 4) (by decide))⟩
  · exact ⟨i4Vertex H h (0 : Fin 4), by simp [Ne.symm h10],
      Or.inr (i4HorizPair_mem h (0 : Fin 4) (by decide))⟩
  · exact ⟨i4Vertex H h (3 : Fin 4), by simp [h32],
      Or.inl (i4HorizPair_mem h (2 : Fin 4) (by decide))⟩
  · exact ⟨i4Vertex H h (2 : Fin 4), by simp [Ne.symm h32],
      Or.inr (i4HorizPair_mem h (2 : Fin 4) (by decide))⟩

/-- **Every site has a horizontal neighbour on its own side of the cut**, in the graph of the
before-layer state. -/
lemma i4Before_neighbour (H : ℕ) (q : Fin (4 * H)) :
    ∃ t, (t ∉ ({q} : Finset (Fin (4 * H))) ∧
      ((q, t) ∈ i4BeforeEdges H ∨ (t, q) ∈ i4BeforeEdges H)) := by
  obtain ⟨h, w, rfl⟩ : ∃ h w, i4Vertex H h w = q :=
    ⟨⟨q.val / 4, by have := q.isLt; omega⟩, ⟨q.val % 4, by have := q.isLt; omega⟩, i4Vertex_eta q⟩
  have h10 : i4Vertex H h (1 : Fin 4) ≠ i4Vertex H h (0 : Fin 4) := i4Vertex_ne (by decide)
  have h32 : i4Vertex H h (3 : Fin 4) ≠ i4Vertex H h (2 : Fin 4) := i4Vertex_ne (by decide)
  fin_cases w
  · exact ⟨i4Vertex H h (1 : Fin 4), by simp [h10],
      Or.inl (i4HorizPair_mem_before H h (0 : Fin 4) (by decide) (by decide))⟩
  · exact ⟨i4Vertex H h (0 : Fin 4), by simp [Ne.symm h10],
      Or.inr (i4HorizPair_mem_before H h (0 : Fin 4) (by decide) (by decide))⟩
  · exact ⟨i4Vertex H h (3 : Fin 4), by simp [h32],
      Or.inl (i4HorizPair_mem_before H h (2 : Fin 4) (by decide) (by decide))⟩
  · exact ⟨i4Vertex H h (2 : Fin 4), by simp [Ne.symm h32],
      Or.inr (i4HorizPair_mem_before H h (2 : Fin 4) (by decide) (by decide))⟩
/-- No two crossing edges at a single site share an outside endpoint. -/
lemma i4_outOf_injective_single (H : ℕ) (q t : Fin (4 * H)) (ht : t ∉ ({q} : Finset (Fin (4 * H))))
    {_e _e' : Fin (4 * H) × Fin (4 * H)} (he : _e ∈ crossingEdgeSet (i4Edges H) {q})
    (he' : _e' ∈ crossingEdgeSet (i4Edges H) {q})
    (ho : outOf {q} _e = t) (ho' : outOf {q} _e' = t) : _e = _e' :=
  outOf_injective_of_oriented _ _ (i4Edges_oriented H)
    (fun _e he _e' he' _ =>
      (Finset.mem_singleton.mp (inOf_mem he)).trans (Finset.mem_singleton.mp (inOf_mem he')).symm)
    ht _e he _e' he' ho ho'

/-! ### The marginals of the two states -/

/-- **`P38-5` (1), after-layer state: every single-site marginal is `I / 2`.** -/
theorem rho_i4Family_single (H : ℕ) (q : Fin (4 * H))
    (a b : ↥({q} : Finset (Fin (4 * H))) → Bool) :
    rho (graphState (i4Edges H)) {q} a b = if a = b then ((1 / 2 : ℝ) : ℂ) else 0 :=
  rho_graphState_single _ q (i4_neighbour H q)
    (fun t ht _e he _e' he' ho ho' => i4_outOf_injective_single H q t ht he he' ho ho') a b

/-- **`P38-5` (1), before-layer state: every single-site marginal is `I / 2`.** -/
theorem rho_i4Before_single (H : ℕ) (q : Fin (4 * H))
    (a b : ↥({q} : Finset (Fin (4 * H))) → Bool) :
    rho (graphState (i4BeforeEdges H)) {q} a b = if a = b then ((1 / 2 : ℝ) : ℂ) else 0 :=
  rho_graphState_single _ q (i4Before_neighbour H q)
    (fun t ht _e he _e' he' ho ho' =>
      i4_outOf_injective_single H q t ht (crossingEdgeSet_subset (i4BeforeEdges_subset H) he)
        (crossingEdgeSet_subset (i4BeforeEdges_subset H) he') ho ho') a b

/-- Each site of a crossing pair has a neighbour outside the pair, in the before-layer graph. -/
lemma i4Before_pair_neighbour (H : ℕ) (h : Fin H) {w : Fin (4 * H)} (hw : w ∈ i4Pair H h) :
    ∃ t, (t ∉ i4Pair H h ∧ ((w, t) ∈ i4BeforeEdges H ∨ (t, w) ∈ i4BeforeEdges H)) := by
  rcases mem_i4Pair.mp hw with rfl | rfl
  · refine ⟨i4Vertex H h (0 : Fin 4), ?_, Or.inr ?_⟩
    · simp only [mem_i4Pair, not_or]
      exact ⟨i4Vertex_ne (w := (0 : Fin 4)) (w' := (1 : Fin 4)) (by decide),
        i4Vertex_ne (w := (0 : Fin 4)) (w' := (2 : Fin 4)) (by decide)⟩
    · exact i4HorizPair_mem_before H h (0 : Fin 4) (by decide) (by decide)
  · refine ⟨i4Vertex H h (3 : Fin 4), ?_, Or.inl ?_⟩
    · simp only [mem_i4Pair, not_or]
      exact ⟨i4Vertex_ne (w := (3 : Fin 4)) (w' := (1 : Fin 4)) (by decide),
        i4Vertex_ne (w := (3 : Fin 4)) (w' := (2 : Fin 4)) (by decide)⟩
    · exact i4HorizPair_mem_before H h (2 : Fin 4) (by decide) (by decide)

/-- **`P38-5` (2), before-layer state: every crossing-pair marginal is `I / 4`.** -/
theorem rho_i4Before_crossingPair (H : ℕ) (h : Fin H) (a b : ↥(i4Pair H h) → Bool) :
    rho (graphState (i4BeforeEdges H)) (i4Pair H h) a b = if a = b then ((1 / 4 : ℝ) : ℂ) else 0 := by
  refine rho_graphState_pair _ _ (i4Pair_card H h)
    (fun t ht e he e' he' ho ho' =>
      i4Pair_outOf_injective ht (crossingEdgeSet_subset (i4BeforeEdges_subset H) he)
        (crossingEdgeSet_subset (i4BeforeEdges_subset H) he') ho ho')
    (fun w hw => i4Before_pair_neighbour H h hw) a b

/-! ### `P38-5` -/

/-- The local data of a state on the `4 × H` grid: all single-site marginals and all crossing-pair
marginals of the cut. -/
def LocalData (H : ℕ) : Type :=
  ((q : Fin (4 * H)) → Matrix (↥({q} : Finset (Fin (4 * H))) → Bool)
      (↥({q} : Finset (Fin (4 * H))) → Bool) ℂ) ×
    ((h : Fin H) → Matrix (↥(i4Pair H h) → Bool) (↥(i4Pair H h) → Bool) ℂ)

/-- Read the local data off a state. -/
def localData {H : ℕ} (ψ : State (4 * H)) : LocalData H :=
  (fun q => rho ψ {q}, fun h => rho ψ (i4Pair H h))

/-- **`P38-5`: the before-layer and the after-layer state have the same local data**, while the cut
ranks are `1` and `2 ^ H`.** -/
theorem p38_5_localData_eq (H : ℕ) :
    localData (graphState (i4BeforeEdges H)) = localData (graphState (i4Edges H)) := by
  refine Prod.ext ?_ ?_
  · funext q
    ext a b
    change rho (graphState (i4BeforeEdges H)) {q} a b = rho (graphState (i4Edges H)) {q} a b
    rw [rho_i4Before_single, rho_i4Family_single]
  · funext h
    ext a b
    change rho (graphState (i4BeforeEdges H)) (i4Pair H h) a b =
      rho (graphState (i4Edges H)) (i4Pair H h) a b
    rw [rho_i4Before_crossingPair, rho_i4Family_crossingPair]

/-- **`P38-5`: no criterion that reads only single-site and crossing-pair marginals decides "the cut
matrix has rank one" correctly on every state.** -/
theorem p38_5_no_local_criterion (H : ℕ) (hH : 1 ≤ H) (F : LocalData H → Prop)
    (hF : ∀ ψ : State (4 * H), F (localData ψ) ↔ cutRank ψ (i4Cut H) = 1) : False := by
  have hχ := hF (graphState (i4BeforeEdges H))
  have hψ := hF (graphState (i4Edges H))
  rw [cutRank_i4BeforeEdges] at hχ
  rw [cutRank_i4Family] at hψ
  rw [← p38_5_localData_eq H] at hψ
  have h1 : F (localData (graphState (i4BeforeEdges H))) := hχ.2 rfl
  have h2 : ¬ F (localData (graphState (i4BeforeEdges H))) := by
    intro hc
    exact (Nat.one_lt_pow (show H ≠ 0 by omega) (by norm_num)).ne' (hψ.1 hc)
  exact h2 h1

/-- The three numbered facts of `P38-5` in one statement. -/
theorem p38_5_localData_insufficient (H : ℕ) :
    localData (graphState (i4BeforeEdges H)) = localData (graphState (i4Edges H)) ∧
      cutRank (graphState (i4BeforeEdges H)) (i4Cut H) = 1 ∧
      cutRank (graphState (i4Edges H)) (i4Cut H) = 2 ^ H :=
  ⟨p38_5_localData_eq H, cutRank_i4BeforeEdges H, cutRank_i4Family H⟩

end

end QuantumComplexityTheory.Shallow2DBoundary
