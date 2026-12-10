/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.I4FamilyPeel

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P38-4: every crossing pair, and `peel` answers `unknown`

The criterion of `I4FamilyMarginal` needs the two sites of a pair to have distinct sets of outside neighbours. In the
`4 × H` family a pair such as `(h, 1)` and `(h, 3)` shares the neighbour `(h, 2)`. This module adds the second argument
and completes parts 4 and 5 of P38-4 (source `VALT-CLOSURE-P38.md`) for the instance without a last one-qubit layer.

* `rho_graphState_eq_zero_of_two` (general): when one site `t` outside the pair is joined to both sites `u` and `v` of
  the pair by crossing edges, and these are the only crossing edges ending at `t`, the factor at `t` is
  `1 + (-1) = 0` as soon as exactly one of `u`, `v` carries different bits in the two assignments.
* `rho_i4Family_crossingPair_all`: **every** pair `u` in the cut and `v` outside has two-site marginal `I / 4`.
* `pairFactorizes_i4Family_all`, `peel_i4Family`: every crossing pair factorises, so the crossing-pair test does not
  answer `no`, and the peeling procedure answers `unknown`.

Not done here: the same statements under a nontrivial last one-qubit layer `L₃`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-! ### A second way for an off-diagonal entry to vanish -/

section Generic

variable {n : ℕ}

/-- The factor of one crossing edge, read at the inside endpoint. -/
lemma crossFactor_of_inOf {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)} {e : Fin n × Fin n}
    (he : e ∈ crossingEdgeSet G S) {w : ↥S} (h : inOf S e = (w : Fin n)) (a b : ↥S → Bool) (β : Bool) :
    crossFactor S a b β e =
      (if a w = true ∧ β = true then (-1 : ℂ) else 1) *
        (if b w = true ∧ β = true then (-1 : ℂ) else 1) := by
  unfold crossFactor
  rw [dite_eq_left (inOf_mem he)]
  have hin : (⟨inOf S e, inOf_mem he⟩ : ↥S) = w := Subtype.ext h
  rw [hin]

/-- A crossing edge of a two-element set `{u, v}` with outside endpoint `t` is one of four ordered pairs. -/
lemma crossing_pair_forms {G : Finset (Fin n × Fin n)} {u v t : Fin n} {f : Fin n × Fin n}
    (hf : f ∈ crossingEdgeSet G ({u, v} : Finset (Fin n))) (hout : outOf {u, v} f = t) :
    f = (u, t) ∨ f = (v, t) ∨ f = (t, u) ∨ f = (t, v) := by
  have h1 : inOf {u, v} f = u ∨ inOf {u, v} f = v := by
    rcases Finset.mem_insert.mp (inOf_mem hf) with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_singleton.mp h)
  have h2 := mem_crossing_eq_or hf
  rw [hout] at h2
  rcases h1 with h1 | h1
  · rw [h1] at h2
    rcases h2 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inl h2))
  · rw [h1] at h2
    rcases h2 with h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr h2))

/-- **The factor at a site joined to both sites of the pair.** If the crossing edges ending at `t` are exactly
`e` (inside endpoint `u`) and `e'` (inside endpoint `v`), the factor is `1 + (-1) = 0` as soon as exactly one of
`u`, `v` carries different bits in the two assignments. -/
lemma sum_vertFactor_eq_zero_of_two {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)} (a b : ↥S → Bool)
    {u v : ↥S} {t : Fin n} {e e' : Fin n × Fin n}
    (he : e ∈ crossingEdgeSet G S) (he' : e' ∈ crossingEdgeSet G S) (hnee : e ≠ e')
    (hin : inOf S e = (u : Fin n)) (hin' : inOf S e' = (v : Fin n))
    (hout : outOf S e = t) (hout' : outOf S e' = t)
    (hfib : ∀ f ∈ crossingEdgeSet G S, outOf S f = t → f = e ∨ f = e')
    (hpar : (a u ≠ b u) ≠ (a v ≠ b v)) :
    ∑ β : Bool, vertFactor G S a b t β = 0 := by
  have hf : (crossingEdgeSet G S).filter (fun f => outOf S f = t) = {e, e'} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      exact hfib f h.1 h.2
    · rintro (rfl | rfl)
      · exact ⟨he, hout⟩
      · exact ⟨he', hout'⟩
  rw [sum_Bool (fun β => vertFactor G S a b t β)]
  unfold vertFactor
  have hprod : ∀ β : Bool, ∏ f ∈ ({e, e'} : Finset (Fin n × Fin n)),
      crossFactor S a b β f = crossFactor S a b β e * crossFactor S a b β e' := fun β => by
    rw [Finset.prod_insert (by simp [hnee]), Finset.prod_singleton]
  rw [hf, hprod false, hprod true]
  rw [crossFactor_of_inOf he hin, crossFactor_of_inOf he hin, crossFactor_of_inOf he' hin',
    crossFactor_of_inOf he' hin']
  cases ha : a u <;> cases hb : b u <;> cases ha' : a v <;> cases hb' : b v <;> simp_all

/-- **An off-diagonal entry vanishes at a site joined to both sites of the pair.** -/
lemma rho_graphState_eq_zero_of_two {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)} (a b : ↥S → Bool)
    {u v : ↥S} {t : Fin n} (ht : t ∉ S) {e e' : Fin n × Fin n}
    (he : e ∈ crossingEdgeSet G S) (he' : e' ∈ crossingEdgeSet G S) (hnee : e ≠ e')
    (hin : inOf S e = (u : Fin n)) (hin' : inOf S e' = (v : Fin n))
    (hout : outOf S e = t) (hout' : outOf S e' = t)
    (hfib : ∀ f ∈ crossingEdgeSet G S, outOf S f = t → f = e ∨ f = e')
    (hpar : (a u ≠ b u) ≠ (a v ≠ b v)) :
    rho (graphState G) S a b = 0 := by
  have hzero : (∑ β : Bool, vertFactor G S a b t β) = 0 :=
    sum_vertFactor_eq_zero_of_two a b he he' hnee hin hin' hout hout' hfib hpar
  rw [rho_graphState_core,
    Finset.prod_eq_zero (Finset.mem_univ (⟨t, mem_complFilter.mpr ht⟩ : ComplIndex S)) hzero]
  ring

set_option linter.unusedVariables false in
/-- Two different assignments on a two-element set differ at one of the two sites. -/
lemma pair_diff_of_ne {n : ℕ} {u v : Fin n} (huv : u ≠ v) {a b : ↥({u, v} : Finset (Fin n)) → Bool}
    (hab : a ≠ b) :
    (a ⟨u, by simp⟩ ≠ b ⟨u, by simp⟩) ∨ (a ⟨v, by simp⟩ ≠ b ⟨v, by simp⟩) := by
  by_contra hcon
  apply hab
  funext x
  rcases Finset.mem_insert.mp x.2 with hx | hx
  · have h1 := (not_or.mp hcon).1
    have hxe : x = ⟨u, by simp⟩ := Subtype.ext hx
    rw [hxe]
    exact not_not.mp h1
  · have h2 := (not_or.mp hcon).2
    have hxe : x = ⟨v, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp hx)
    rw [hxe]
    exact not_not.mp h2

end Generic

/-! ### Neighbours in the `4 × H` grid -/

/-- The value of a vertex in coordinates. -/
lemma i4Vertex_val_eq {H : ℕ} {h k : Fin H} {a b : Fin 4} (heq : i4Vertex H h a = i4Vertex H k b) :
    4 * h.val + a.val = 4 * k.val + b.val := by
  have hv := congrArg (fun q : Fin (4 * H) => q.val) heq
  simpa only [i4Vertex_val, mul_comm] using hv

/-- Vertices in different columns are different. -/
lemma i4Vertex_ne_col {H : ℕ} {h k : Fin H} {c c' : Fin 4} (hne : c.val ≠ c'.val) :
    i4Vertex H h c ≠ i4Vertex H k c' := fun hc => hne (by
  have hv := i4Vertex_val_eq hc
  have h1 := c.isLt
  have h2 := c'.isLt
  omega)
/-- **Adjacency in coordinates.** -/
lemma i4_adjacent_val_iff {H : ℕ} {h : Fin H} {w : Fin 4} {t : Fin (4 * H)} :
    GraphAdj (i4Edges H) (i4Vertex H h w) t ↔
      (t.val = 4 * h.val + w.val + 4 ∧ (h.val + w.val) % 2 = 0) ∨
      (t.val = 4 * h.val + w.val + 1 ∧ w.val + 1 < 4) ∨
      (t.val + 4 = 4 * h.val + w.val ∧ (t.val / 4 + t.val % 4) % 2 = 0) ∨
      (t.val + 1 = 4 * h.val + w.val ∧ t.val % 4 + 1 < 4) := by
  unfold GraphAdj
  simp only [mem_i4Edges]
  have hdiv : (i4Vertex H h w).val / 4 = h.val := by simp only [i4Vertex_val]; omega
  have hmod : (i4Vertex H h w).val % 4 = w.val := by simp only [i4Vertex_val]; omega
  rw [hdiv, hmod]
  have hv : (i4Vertex H h w).val = 4 * h.val + w.val := by simp [i4Vertex_val, mul_comm]
  rw [hv]
  tauto

/-- All neighbours of a site in column 0 are in the cut. -/
lemma i4_adjacent_col0 {H : ℕ} {h : Fin H} {t : Fin (4 * H)}
    (hadj : GraphAdj (i4Edges H) (i4Vertex H h 0) t) : t ∈ i4Cut H := by
  rw [i4_adjacent_val_iff] at hadj
  have e0 : (0 : Fin 4).val = 0 := by decide
  rw [e0] at hadj
  have ht := t.isLt
  rw [mem_i4Cut]
  omega

/-- A neighbour of a site in column 1 is in the cut, unless it is the site to its right. -/
lemma i4_adjacent_col1 {H : ℕ} {h : Fin H} {t : Fin (4 * H)}
    (hadj : GraphAdj (i4Edges H) (i4Vertex H h 1) t) : t ∈ i4Cut H ∨ t = i4Vertex H h 2 := by
  rw [i4_adjacent_val_iff] at hadj
  have e1 : (1 : Fin 4).val = 1 := by decide
  rw [e1] at hadj
  by_cases hc : t ∈ i4Cut H
  · exact Or.inl hc
  · refine Or.inr ?_
    have hc' : ¬ (t.val % 4 < 2) := by rw [← mem_i4Cut]; exact hc
    have ht := t.isLt
    apply Fin.ext
    show t.val = (i4Vertex H h 2).val
    rw [i4Vertex_val]
    have e2 : (2 : Fin 4).val = 2 := by decide
    rw [e2]
    omega

/-- A neighbour of a site in column 2 is outside the cut, unless it is the site to its left. -/
lemma i4_adjacent_col2 {H : ℕ} {h : Fin H} {t : Fin (4 * H)}
    (hadj : GraphAdj (i4Edges H) (i4Vertex H h 2) t) : t ∉ i4Cut H ∨ t = i4Vertex H h 1 := by
  rw [i4_adjacent_val_iff] at hadj
  have e2 : (2 : Fin 4).val = 2 := by decide
  rw [e2] at hadj
  by_cases hc : t ∉ i4Cut H
  · exact Or.inl hc
  · refine Or.inr ?_
    have hc' : t.val % 4 < 2 := mem_i4Cut.mp (not_not.mp hc)
    have ht := t.isLt
    apply Fin.ext
    show t.val = (i4Vertex H h 1).val
    rw [i4Vertex_val]
    have e1 : (1 : Fin 4).val = 1 := by decide
    rw [e1]
    omega

/-- All neighbours of a site in column 3 are outside the cut. -/
lemma i4_adjacent_col3 {H : ℕ} {h : Fin H} {t : Fin (4 * H)}
    (hadj : GraphAdj (i4Edges H) (i4Vertex H h 3) t) : t ∉ i4Cut H := by
  rw [i4_adjacent_val_iff] at hadj
  have e3 : (3 : Fin 4).val = 3 := by decide
  rw [e3] at hadj
  have ht := t.isLt
  rw [mem_i4Cut]
  omega

/-! ### The crossing edges of a pair that end at one site -/

/-- If `t` is not adjacent to `v`, all crossing edges of `{u, v}` ending at `t` coincide. -/
lemma i4_crossPair_fiber_inj_left {H : ℕ} {u v t : Fin (4 * H)} (hno : ¬ GraphAdj (i4Edges H) t v) :
    ∀ f ∈ crossingEdgeSet (i4Edges H) ({u, v} : Finset (Fin (4 * H))),
      ∀ f' ∈ crossingEdgeSet (i4Edges H) ({u, v} : Finset (Fin (4 * H))),
      outOf {u, v} f = t → outOf {u, v} f' = t → f = f' := by
  have key : ∀ g ∈ crossingEdgeSet (i4Edges H) ({u, v} : Finset (Fin (4 * H))),
      outOf {u, v} g = t → g = (u, t) ∨ g = (t, u) := by
    intro g hg hout
    have hmem : g ∈ i4Edges H := (mem_crossingEdgeSet.mp hg).1
    rcases crossing_pair_forms hg hout with h2 | h2 | h2 | h2
    · exact Or.inl h2
    · exfalso
      apply hno
      show (t, v) ∈ i4Edges H ∨ (v, t) ∈ i4Edges H
      exact Or.inr (by rw [← h2]; exact hmem)
    · exact Or.inr h2
    · exfalso
      apply hno
      show (t, v) ∈ i4Edges H ∨ (v, t) ∈ i4Edges H
      exact Or.inl (by rw [← h2]; exact hmem)
  intro f hf f' hf' ho ho'
  have hmem : f ∈ i4Edges H := (mem_crossingEdgeSet.mp hf).1
  have hmem' : f' ∈ i4Edges H := (mem_crossingEdgeSet.mp hf').1
  rcases key f hf ho with h2 | h2 <;> rcases key f' hf' ho' with h2' | h2'
  · rw [h2, h2']
  · exact absurd (i4Edges_oriented H u t (by rw [← h2]; exact hmem) (by rw [← h2']; exact hmem'))
      (by simp)
  · exact absurd (i4Edges_oriented H u t (by rw [← h2']; exact hmem') (by rw [← h2]; exact hmem))
      (by simp)
  · rw [h2, h2']

/-- If `t` is not adjacent to `u`, all crossing edges of `{u, v}` ending at `t` coincide. -/
lemma i4_crossPair_fiber_inj_right {H : ℕ} {u v t : Fin (4 * H)} (hno : ¬ GraphAdj (i4Edges H) t u) :
    ∀ f ∈ crossingEdgeSet (i4Edges H) ({u, v} : Finset (Fin (4 * H))),
      ∀ f' ∈ crossingEdgeSet (i4Edges H) ({u, v} : Finset (Fin (4 * H))),
      outOf {u, v} f = t → outOf {u, v} f' = t → f = f' := by
  have key : ∀ g ∈ crossingEdgeSet (i4Edges H) ({u, v} : Finset (Fin (4 * H))),
      outOf {u, v} g = t → g = (v, t) ∨ g = (t, v) := by
    intro g hg hout
    have hmem : g ∈ i4Edges H := (mem_crossingEdgeSet.mp hg).1
    rcases crossing_pair_forms hg hout with h2 | h2 | h2 | h2
    · exfalso
      apply hno
      show (t, u) ∈ i4Edges H ∨ (u, t) ∈ i4Edges H
      exact Or.inr (by rw [← h2]; exact hmem)
    · exact Or.inl h2
    · exfalso
      apply hno
      show (t, u) ∈ i4Edges H ∨ (u, t) ∈ i4Edges H
      exact Or.inl (by rw [← h2]; exact hmem)
    · exact Or.inr h2
  intro f hf f' hf' ho ho'
  have hmem : f ∈ i4Edges H := (mem_crossingEdgeSet.mp hf).1
  have hmem' : f' ∈ i4Edges H := (mem_crossingEdgeSet.mp hf').1
  rcases key f hf ho with h2 | h2 <;> rcases key f' hf' ho' with h2' | h2'
  · rw [h2, h2']
  · exact absurd (i4Edges_oriented H v t (by rw [← h2]; exact hmem) (by rw [← h2']; exact hmem'))
      (by simp)
  · exact absurd (i4Edges_oriented H v t (by rw [← h2']; exact hmem') (by rw [← h2]; exact hmem))
      (by simp)
  · rw [h2, h2']

/-- If `(u, t)` and `(t, v)` are edges, the crossing edges of `{u, v}` ending at `t` are among them. -/
lemma i4_crossPair_fiber_two {H : ℕ} {u v t : Fin (4 * H)} (he : (u, t) ∈ i4Edges H)
    (he' : (t, v) ∈ i4Edges H) :
    ∀ f ∈ crossingEdgeSet (i4Edges H) ({u, v} : Finset (Fin (4 * H))),
      outOf {u, v} f = t → f = (u, t) ∨ f = (t, v) := by
  intro f hf hout
  have hmem := (mem_crossingEdgeSet.mp hf).1
  rcases crossing_pair_forms hf hout with h2 | h2 | h2 | h2
  · exact Or.inl h2
  · exact absurd (i4Edges_oriented H v t (by rw [← h2]; exact hmem) he') (by simp)
  · exact absurd (i4Edges_oriented H u t he (by rw [← h2]; exact hmem)) (by simp)
  · exact Or.inr h2

/-! ### Two ways to make an off-diagonal entry vanish in the family -/

/-- The assignments differ at `u`, and `u` has a neighbour `t` that is not adjacent to `v`. -/
lemma i4_kill_single_left {H : ℕ} {u v t : Fin (4 * H)} (htu : t ≠ u) (htv : t ≠ v)
    (he : (u, t) ∈ i4Edges H ∨ (t, u) ∈ i4Edges H) (hno : ¬ GraphAdj (i4Edges H) t v)
    {a b : ↥({u, v} : Finset (Fin (4 * H))) → Bool} (hwne : a ⟨u, by simp⟩ ≠ b ⟨u, by simp⟩) :
    rho (graphState (i4Edges H)) {u, v} a b = 0 :=
  rho_graphState_eq_zero a b ⟨u, by simp⟩ hwne (by simp [htu, htv])
    (by rcases he with he | he
        · exact Or.inl (mem_crossingEdgeSet_of_mem_left (by simp) (by simp [htu, htv]) he)
        · exact Or.inr (mem_crossingEdgeSet_of_mem_right (by simp) (by simp [htu, htv]) he))
    (i4_crossPair_fiber_inj_left hno)

/-- The assignments differ at `v`, and `v` has a neighbour `t` that is not adjacent to `u`. -/
lemma i4_kill_single_right {H : ℕ} {u v t : Fin (4 * H)} (htu : t ≠ u) (htv : t ≠ v)
    (he : (v, t) ∈ i4Edges H ∨ (t, v) ∈ i4Edges H) (hno : ¬ GraphAdj (i4Edges H) t u)
    {a b : ↥({u, v} : Finset (Fin (4 * H))) → Bool} (hwne : a ⟨v, by simp⟩ ≠ b ⟨v, by simp⟩) :
    rho (graphState (i4Edges H)) {u, v} a b = 0 :=
  rho_graphState_eq_zero a b ⟨v, by simp⟩ hwne (by simp [htu, htv])
    (by rcases he with he | he
        · exact Or.inl (mem_crossingEdgeSet_of_mem_left (by simp) (by simp [htu, htv]) he)
        · exact Or.inr (mem_crossingEdgeSet_of_mem_right (by simp) (by simp [htu, htv]) he))
    (i4_crossPair_fiber_inj_right hno)

/-- The site `t` is joined to both `u` and `v`, and the assignments differ at exactly one of them. -/
lemma i4_kill_two {H : ℕ} {u v t : Fin (4 * H)} (htu : t ≠ u) (htv : t ≠ v)
    (he : (u, t) ∈ i4Edges H) (he' : (t, v) ∈ i4Edges H)
    {a b : ↥({u, v} : Finset (Fin (4 * H))) → Bool}
    (hpar : (a ⟨u, by simp⟩ ≠ b ⟨u, by simp⟩) ≠ (a ⟨v, by simp⟩ ≠ b ⟨v, by simp⟩)) :
    rho (graphState (i4Edges H)) {u, v} a b = 0 :=
  rho_graphState_eq_zero_of_two a b (by simp [htu, htv])
    (mem_crossingEdgeSet_of_mem_left (by simp) (by simp [htu, htv]) he)
    (mem_crossingEdgeSet_of_mem_right (by simp) (by simp [htu, htv]) he')
    (fun hc => htu (congrArg Prod.fst hc).symm)
    (inOf_left (by simp)) (inOf_right (by simp [htu, htv]))
    (outOf_left (by simp)) (outOf_right (by simp [htu, htv]))
    (i4_crossPair_fiber_two he he') hpar

/-! ### The four column combinations -/

/-- Columns `0` and `3`: the two sites never share a neighbour. -/
lemma rho_i4_crossPair_03 {H : ℕ} {h k : Fin H}
    {a b : ↥({i4Vertex H h 0, i4Vertex H k 3} : Finset (Fin (4 * H))) → Bool} (hab : a ≠ b) :
    rho (graphState (i4Edges H)) {i4Vertex H h 0, i4Vertex H k 3} a b = 0 := by
  have hu : i4Vertex H h 0 ∈ i4Cut H := by simp
  have hv : i4Vertex H k 3 ∉ i4Cut H := by simp
  have huv : i4Vertex H h 0 ≠ i4Vertex H k 3 := i4Vertex_ne_col (by decide)
  rcases pair_diff_of_ne huv hab with hd | hd
  · exact i4_kill_single_left (i4Vertex_ne (w := (1 : Fin 4)) (w' := (0 : Fin 4)) (by decide))
      (i4Vertex_ne_col (by decide)) (Or.inl (i4HorizPair_mem h (0 : Fin 4) (by decide)))
      (by
        intro hadj
        rcases i4_adjacent_col1 hadj with hc | hc
        · exact hv hc
        · have hval := i4Vertex_val_eq hc
          rw [show (3 : Fin 4).val = 3 from by decide, show (2 : Fin 4).val = 2 from by decide] at hval
          omega)
      hd
  · exact i4_kill_single_right (i4Vertex_ne_col (by decide))
      (i4Vertex_ne (w := (2 : Fin 4)) (w' := (3 : Fin 4)) (by decide))
      (Or.inr (i4HorizPair_mem k (2 : Fin 4) (by decide)))
      (by
        intro hadj
        rcases i4_adjacent_col2 hadj with hc | hc
        · exact hc hu
        · have hval := i4Vertex_val_eq hc.symm
          rw [show (0 : Fin 4).val = 0 from by decide, show (1 : Fin 4).val = 1 from by decide] at hval
          omega)
      hd

/-- Columns `1` and `2`: the two sites never share a neighbour. -/
lemma rho_i4_crossPair_12 {H : ℕ} {h k : Fin H}
    {a b : ↥({i4Vertex H h 1, i4Vertex H k 2} : Finset (Fin (4 * H))) → Bool} (hab : a ≠ b) :
    rho (graphState (i4Edges H)) {i4Vertex H h 1, i4Vertex H k 2} a b = 0 := by
  have hu : i4Vertex H h 1 ∈ i4Cut H := by simp
  have hv : i4Vertex H k 2 ∉ i4Cut H := by simp
  have huv : i4Vertex H h 1 ≠ i4Vertex H k 2 := i4Vertex_ne_col (by decide)
  rcases pair_diff_of_ne huv hab with hd | hd
  · exact i4_kill_single_left (i4Vertex_ne (w := (0 : Fin 4)) (w' := (1 : Fin 4)) (by decide))
      (i4Vertex_ne_col (by decide)) (Or.inr (i4HorizPair_mem h (0 : Fin 4) (by decide)))
      (by
        intro hadj
        exact hv (i4_adjacent_col0 hadj))
      hd
  · exact i4_kill_single_right (i4Vertex_ne_col (by decide))
      (Ne.symm (i4Vertex_ne (w := (2 : Fin 4)) (w' := (3 : Fin 4)) (by decide)))
      (Or.inl (i4HorizPair_mem k (2 : Fin 4) (by decide)))
      (by
        intro hadj
        exact (i4_adjacent_col3 hadj) hu)
      hd

/-- Columns `0` and `2` in different rows: the two sites do not share a neighbour. -/
lemma rho_i4_crossPair_02_diff {H : ℕ} {h k : Fin H} (hkh : k ≠ h)
    {a b : ↥({i4Vertex H h 0, i4Vertex H k 2} : Finset (Fin (4 * H))) → Bool} (hab : a ≠ b) :
    rho (graphState (i4Edges H)) {i4Vertex H h 0, i4Vertex H k 2} a b = 0 := by
  have hu : i4Vertex H h 0 ∈ i4Cut H := by simp
  have hv : i4Vertex H k 2 ∉ i4Cut H := by simp
  have huv : i4Vertex H h 0 ≠ i4Vertex H k 2 := i4Vertex_ne_col (by decide)
  rcases pair_diff_of_ne huv hab with hd | hd
  · exact i4_kill_single_left (i4Vertex_ne (w := (1 : Fin 4)) (w' := (0 : Fin 4)) (by decide))
      (i4Vertex_ne_col (by decide)) (Or.inl (i4HorizPair_mem h (0 : Fin 4) (by decide)))
      (by
        intro hadj
        rcases i4_adjacent_col1 hadj with hc | hc
        · exact hv hc
        · have hval := i4Vertex_val_eq hc.symm
          rw [show (2 : Fin 4).val = 2 from by decide] at hval
          exact hkh (Fin.ext (by omega)))
      hd
  · exact i4_kill_single_right (i4Vertex_ne_col (by decide))
      (Ne.symm (i4Vertex_ne (w := (2 : Fin 4)) (w' := (3 : Fin 4)) (by decide)))
      (Or.inl (i4HorizPair_mem k (2 : Fin 4) (by decide)))
      (by
        intro hadj
        exact (i4_adjacent_col3 hadj) hu)
      hd

/-- Columns `1` and `3` in different rows: the two sites do not share a neighbour. -/
lemma rho_i4_crossPair_13_diff {H : ℕ} {h k : Fin H} (hkh : k ≠ h)
    {a b : ↥({i4Vertex H h 1, i4Vertex H k 3} : Finset (Fin (4 * H))) → Bool} (hab : a ≠ b) :
    rho (graphState (i4Edges H)) {i4Vertex H h 1, i4Vertex H k 3} a b = 0 := by
  have hu : i4Vertex H h 1 ∈ i4Cut H := by simp
  have hv : i4Vertex H k 3 ∉ i4Cut H := by simp
  have huv : i4Vertex H h 1 ≠ i4Vertex H k 3 := i4Vertex_ne_col (by decide)
  rcases pair_diff_of_ne huv hab with hd | hd
  · exact i4_kill_single_left (i4Vertex_ne (w := (0 : Fin 4)) (w' := (1 : Fin 4)) (by decide))
      (i4Vertex_ne_col (by decide)) (Or.inr (i4HorizPair_mem h (0 : Fin 4) (by decide)))
      (by
        intro hadj
        exact hv (i4_adjacent_col0 hadj))
      hd
  · exact i4_kill_single_right (i4Vertex_ne_col (by decide))
      (i4Vertex_ne (w := (2 : Fin 4)) (w' := (3 : Fin 4)) (by decide))
      (Or.inr (i4HorizPair_mem k (2 : Fin 4) (by decide)))
      (by
        intro hadj
        rcases i4_adjacent_col2 hadj with hc | hc
        · exact hc hu
        · have hval := i4Vertex_val_eq hc
          rw [show (1 : Fin 4).val = 1 from by decide] at hval
          exact hkh (Fin.ext (by omega)))
      hd

/-- Columns `0` and `2` in the same row: the two sites share the neighbour `(h, 1)`. -/
lemma rho_i4_crossPair_02_same {H : ℕ} {h : Fin H}
    {a b : ↥({i4Vertex H h 0, i4Vertex H h 2} : Finset (Fin (4 * H))) → Bool} (hab : a ≠ b) :
    rho (graphState (i4Edges H)) {i4Vertex H h 0, i4Vertex H h 2} a b = 0 := by
  have hu : i4Vertex H h 0 ∈ i4Cut H := by simp
  have hv : i4Vertex H h 2 ∉ i4Cut H := by simp
  have huv : i4Vertex H h 0 ≠ i4Vertex H h 2 := i4Vertex_ne_col (by decide)
  have hright : a ⟨i4Vertex H h 2, by simp⟩ ≠ b ⟨i4Vertex H h 2, by simp⟩ →
      rho (graphState (i4Edges H)) {i4Vertex H h 0, i4Vertex H h 2} a b = 0 := fun hdv =>
    i4_kill_single_right (i4Vertex_ne (w := (3 : Fin 4)) (w' := (0 : Fin 4)) (by decide))
      (Ne.symm (i4Vertex_ne (w := (2 : Fin 4)) (w' := (3 : Fin 4)) (by decide)))
      (Or.inl (i4HorizPair_mem h (2 : Fin 4) (by decide)))
      (by
        intro hadj
        exact (i4_adjacent_col3 hadj) hu)
      hdv
  rcases pair_diff_of_ne huv hab with hd | hd
  · by_cases hdv : a ⟨i4Vertex H h 2, by simp⟩ = b ⟨i4Vertex H h 2, by simp⟩
    · exact i4_kill_two (i4Vertex_ne (w := (1 : Fin 4)) (w' := (0 : Fin 4)) (by decide))
        (i4Vertex_ne (w := (1 : Fin 4)) (w' := (2 : Fin 4)) (by decide))
        (i4HorizPair_mem h (0 : Fin 4) (by decide)) (i4HorizPair_mem h (1 : Fin 4) (by decide))
        (by simp [hd, hdv])
    · exact hright hdv
  · exact hright hd

/-- Columns `1` and `3` in the same row: the two sites share the neighbour `(h, 2)`. -/
lemma rho_i4_crossPair_13_same {H : ℕ} {h : Fin H}
    {a b : ↥({i4Vertex H h 1, i4Vertex H h 3} : Finset (Fin (4 * H))) → Bool} (hab : a ≠ b) :
    rho (graphState (i4Edges H)) {i4Vertex H h 1, i4Vertex H h 3} a b = 0 := by
  have hu : i4Vertex H h 1 ∈ i4Cut H := by simp
  have hv : i4Vertex H h 3 ∉ i4Cut H := by simp
  have huv : i4Vertex H h 1 ≠ i4Vertex H h 3 := i4Vertex_ne_col (by decide)
  rcases pair_diff_of_ne huv hab with hd | hd
  · exact i4_kill_single_left (i4Vertex_ne (w := (0 : Fin 4)) (w' := (1 : Fin 4)) (by decide))
      (i4Vertex_ne_col (by decide)) (Or.inr (i4HorizPair_mem h (0 : Fin 4) (by decide)))
      (by
        intro hadj
        exact hv (i4_adjacent_col0 hadj))
      hd
  · by_cases hdu : a ⟨i4Vertex H h 1, by simp⟩ = b ⟨i4Vertex H h 1, by simp⟩
    · exact i4_kill_two (i4Vertex_ne (w := (2 : Fin 4)) (w' := (1 : Fin 4)) (by decide))
        (i4Vertex_ne (w := (2 : Fin 4)) (w' := (3 : Fin 4)) (by decide))
        (i4HorizPair_mem h (1 : Fin 4) (by decide)) (i4HorizPair_mem h (2 : Fin 4) (by decide))
        (by simp [hd, hdu])
    · exact i4_kill_single_left (i4Vertex_ne (w := (0 : Fin 4)) (w' := (1 : Fin 4)) (by decide))
        (i4Vertex_ne_col (by decide)) (Or.inr (i4HorizPair_mem h (0 : Fin 4) (by decide)))
        (by
          intro hadj
          exact hv (i4_adjacent_col0 hadj))
        hdu
/-! ### `P38-4` (4) and (5) -/

/-- **`P38-4` (4): every pair `u` in the cut, `v` outside the cut has two-site marginal `I / 4`.** -/
theorem rho_i4Family_crossingPair_all {H : ℕ} {u v : Fin (4 * H)} (hu : u ∈ i4Cut H) (hv : v ∉ i4Cut H)
    (a b : ↥({u, v} : Finset (Fin (4 * H))) → Bool) :
    rho (graphState (i4Edges H)) {u, v} a b = if a = b then ((1 / 4 : ℝ) : ℂ) else 0 := by
  have huv : u ≠ v := fun hc => hv (by rw [← hc]; exact hu)
  by_cases hab : a = b
  · subst hab
    have hle : ({u, v} : Finset (Fin (4 * H))).card ≤ 4 * H := by
      rw [Finset.card_insert_of_notMem (Finset.mem_singleton.not.mpr huv), Finset.card_singleton]
      have hule := u.isLt
      omega
    rw [rho_graphState_self a hle,
      Finset.card_insert_of_notMem (Finset.mem_singleton.not.mpr huv), Finset.card_singleton]
    simp
    all_goals norm_num
  · have h0 : rho (graphState (i4Edges H)) {u, v} a b = 0 := by
      obtain ⟨hc, wc, rfl⟩ : ∃ hc wc, i4Vertex H hc wc = u :=
        ⟨⟨u.val / 4, by have := u.isLt; omega⟩, ⟨u.val % 4, by have := u.isLt; omega⟩,
          i4Vertex_eta u⟩
      obtain ⟨hd, wd, rfl⟩ : ∃ hd wd, i4Vertex H hd wd = v :=
        ⟨⟨v.val / 4, by have := v.isLt; omega⟩, ⟨v.val % 4, by have := v.isLt; omega⟩,
          i4Vertex_eta v⟩
      have hwcu : wc.val < 2 := by have := mem_i4Cut.mp hu; rwa [i4Vertex_val_mod] at this
      have hwdv : ¬ (wd.val < 2) := by
        intro h
        exact hv (mem_i4Cut.mpr (by rwa [i4Vertex_val_mod]))
      rcases (show wc.val = 0 ∨ wc.val = 1 by omega) with e | e
      · have hwc : wc = (0 : Fin 4) := Fin.ext (by simpa using e)
        subst hwc
        rcases (show wd.val = 2 ∨ wd.val = 3 by omega) with e | e
        · have hwd : wd = (2 : Fin 4) := Fin.ext (by simpa using e)
          subst hwd
          by_cases hkh : hd = hc
          · subst hkh
            exact rho_i4_crossPair_02_same hab
          · exact rho_i4_crossPair_02_diff hkh hab
        · have hwd : wd = (3 : Fin 4) := Fin.ext (by simpa using e)
          subst hwd
          exact rho_i4_crossPair_03 hab
      · have hwc : wc = (1 : Fin 4) := Fin.ext (by simpa using e)
        subst hwc
        rcases (show wd.val = 2 ∨ wd.val = 3 by omega) with e | e
        · have hwd : wd = (2 : Fin 4) := Fin.ext (by simpa using e)
          subst hwd
          exact rho_i4_crossPair_12 hab
        · have hwd : wd = (3 : Fin 4) := Fin.ext (by simpa using e)
          subst hwd
          by_cases hkh : hd = hc
          · subst hkh
            exact rho_i4_crossPair_13_same hab
          · exact rho_i4_crossPair_13_diff hkh hab
    rw [h0]
    simp [hab]

/-- The matrix form of `rho_i4Family_crossingPair_all`. -/
theorem rho_i4Family_crossingPair_all_eq_smul_one {H : ℕ} {u v : Fin (4 * H)} (hu : u ∈ i4Cut H)
    (hv : v ∉ i4Cut H) :
    rho (graphState (i4Edges H)) {u, v} = ((1 / 4 : ℝ) : ℂ) • 1 := by
  classical
  ext a b
  rw [rho_i4Family_crossingPair_all hu hv]
  split
  · rename_i hab
    subst hab
    simp [Matrix.smul_apply]
  · rename_i hab
    simp [Matrix.smul_apply, hab]

/-- **Every crossing pair of the after-layer graph state factorises.** -/
theorem pairFactorizes_i4Family_all {H : ℕ} {u v : Fin (4 * H)} (hu : u ∈ i4Cut H) (hv : v ∉ i4Cut H) :
    PairFactorizes (graphState (i4Edges H)) u v := by
  have huv : u ≠ v := fun hc => hv (by rw [← hc]; exact hu)
  intro au av bu bv
  have hsu := rho_i4Family_single H u (fun _ => au) (fun _ => bu)
  have hsv := rho_i4Family_single H v (fun _ => av) (fun _ => bv)
  simp only [funext_iff] at hsu hsv
  rw [rho_i4Family_crossingPair_all hu hv, hsu, hsv]
  simp only [pairAssign_eq_iff huv]
  by_cases h1 : au = bu <;> by_cases h2 : av = bv <;> norm_num [h1, h2]

/-- **`P38-4` (5): the peeling procedure answers `unknown` on the instance with `L₃ = I`.** -/
theorem peel_i4Family (H : ℕ) (hH : 1 ≤ H) :
    peel (plusState (4 * H)) (i4Layers H) (i4Cut H) = PeelAnswer.unknown := by
  rw [peel_i4Family_eq_crossingPairTest H hH]
  unfold crossingPairTest
  split
  · rename_i hex
    rcases hex with ⟨u, hu, v, hv, hnf⟩
    exact (hnf (pairFactorizes_i4Family_all hu hv)).elim
  · rfl

end

end QuantumComplexityTheory.Shallow2DBoundary
