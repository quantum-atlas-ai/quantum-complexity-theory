/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.GraphStateThreshold
import QuantumComplexityTheory.Shallow2DBoundary.I4FamilyCrossPairs
import QuantumComplexityTheory.Shallow2DBoundary.LocalDataInsufficiency
import QuantumComplexityTheory.Shallow2DBoundary.I4FamilyPeel
import QuantumComplexityTheory.Shallow2DBoundary.SingleGateWitnessFinal

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The `4 × 4` instance of proposition P9.91: rank 256 and no witness of size two

Source: `PAPER-STRUCTURED-v19.md`, proposition P9.91 (source doc P27-6), part (iii).

**The graph.** `V_pair` on the `4 × 4` grid (`vPair4`): vertex `(r, c)` is `4 * r + c`; a horizontal edge
between `(r, c)` and `(r, c + 1)` for every row and `c < 3`; a vertical edge between `(r, c)` and `(r + 1, c)`
for the row pairs `r = 0, 2`. So the rows `0, 1` form one `2 × 4` strip and the rows `2, 3` another.
**The cut.** The checkerboard (`checker4`): the vertices with `r + c` even.

**Theorem (`p9_91_part_three`).** On this graph state and this cut, `cutRank = 256` and `2 < t_×`: no pair
`(A, B)`, `A ⊆ S`, `B ⊆ Sᶜ`, of total size at most two is correlated.

**Proof.**
* Every two-site marginal of the graph state is `1/4` times the identity
  (`rho_graphState_pair_of_private`). The reason is combinatorial: for every pair of sites, one of them has a
  neighbour that is not adjacent to the other (a "private" neighbour; checked by `decide` for the instance),
  and every site has two distinct neighbours. For an off-diagonal entry, look at a site where the two
  assignments differ. If it has a private neighbour, summing over that neighbour cancels the entry. If not,
  the other site has a private neighbour; when the assignments also differ there, sum over that one; when
  they agree there, the differing site has a neighbour adjacent to both, and the two-edge cancellation
  applies. These are the lemmas `rho_graphState_eq_zero` and `rho_graphState_eq_zero_of_two` of the earlier
  modules.
* A pair whose reduced state is a multiple of the identity is a Kronecker product, hence not correlated
  (`not_corrPair_of_maximallyMixed`). Pairs of total size at most one are never correlated.
* The `8 × 8` cut matrix over `𝔽₂` has the explicit right inverse `invRow`, so its rank is 8
  (`Matrix.rank_eq_card_of_rightInverse`); the cut rank of the graph state is `2 ^ 8`.

A numerical probe script also shows that the exact value of `t_×` is `3` (the pair
`({0}, {1, 4})` is correlated); that upper bound is not formalised here.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped _root_.Matrix BigOperators

noncomputable section

section Generic

variable {n : ℕ}

/-! ### Crossing edges of a two-site cut -/

/-- The inside endpoint of a crossing edge lies inside. -/
lemma pair_inOf_mem {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)} {e : Fin n × Fin n}
    (he : e ∈ crossingEdgeSet G S) : inOf S e ∈ S := by
  obtain ⟨-, hc⟩ := Finset.mem_filter.mp he
  unfold inOf
  by_cases h : e.1 ∈ S
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]
    rcases hc with hc' | hc'
    · exact absurd hc'.1 h
    · exact hc'.2

/-- The two endpoints of an edge of `G` are adjacent, read in either order. -/
lemma pair_adj_of_mem {G : Finset (Fin n × Fin n)} {S : Finset ( Fin n)} {e : Fin n × Fin n} (he : e ∈ G) :
    GraphAdj G (inOf S e) (outOf S e) := by
  have h : GraphAdj G e.1 e.2 := Or.inl he
  unfold inOf outOf
  by_cases hx : e.1 ∈ S
  · rw [ite_eq_left hx, ite_eq_left hx]; exact h
  · rw [ite_eq_right hx, ite_eq_right hx]; exact h.symm

/-- A stored edge with its first endpoint inside and its second outside belongs to the crossing edge set. -/
lemma pair_mem_crossingEdgeSet {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)} {x y : Fin n}
    (hG : (x, y) ∈ G) (hx : x ∈ S) (hy : y ∉ S) : (x, y) ∈ crossingEdgeSet G S :=
  Finset.mem_filter.mpr ⟨hG, Or.inl ⟨hx, hy⟩⟩

/-- A stored edge with its first endpoint outside and its second inside belongs to the crossing edge set. -/
lemma pair_mem_crossingEdgeSet' {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)} {x y : Fin n}
    (hG : (x, y) ∈ G) (hx : x ∉ S) (hy : y ∈ S) : (x, y) ∈ crossingEdgeSet G S :=
  Finset.mem_filter.mpr ⟨hG, Or.inr ⟨hx, hy⟩⟩

/-- The element of `G` that joins the adjacent sites `u` and `t`. -/
def storedPairEdge (G : Finset (Fin n × Fin n)) (u t : Fin n) : Fin n × Fin n :=
  if (u, t) ∈ G then (u, t) else (t, u)

lemma storedPairEdge_mem_crossingEdgeSet {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)} {u t : Fin n}
    (h : GraphAdj G u t) (hu : u ∈ S) (ht : t ∉ S) : storedPairEdge G u t ∈ crossingEdgeSet G S := by
  unfold storedPairEdge
  split_ifs with h1
  · exact pair_mem_crossingEdgeSet h1 hu ht
  · exact pair_mem_crossingEdgeSet' (h.resolve_left h1) ht hu

lemma inOf_storedPairEdge (S : Finset (Fin n)) (G : Finset (Fin n × Fin n)) (u t : Fin n)
    (_hu : u ∈ S) (_ht : t ∉ S) : inOf S (storedPairEdge G u t) = u := by
  unfold storedPairEdge inOf
  split_ifs <;> rfl

lemma outOf_storedPairEdge (S : Finset (Fin n)) (G : Finset (Fin n × Fin n)) (u t : Fin n)
    (_hu : u ∈ S) (_ht : t ∉ S) : outOf S (storedPairEdge G u t) = t := by
  unfold storedPairEdge outOf
  split_ifs <;> rfl

/-- In a graph that stores each edge once, an edge of `G` with inside endpoint `u` and outside endpoint `t`
is the stored edge joining `u` and `t`. -/
lemma storedPairEdge_unique {G : Finset (Fin n × Fin n)} (hE : ∀ i j, (i, j) ∈ G → (j, i) ∉ G)
    {S : Finset (Fin n)} {u t : Fin n} (_hu : u ∈ S) (_ht : t ∉ S) {e : Fin n × Fin n} (he : e ∈ G)
    (hin : inOf S e = u) (hout : outOf S e = t) : e = storedPairEdge G u t := by
  have key : e = (u, t) ∨ e = (t, u) := by
    cases e with
    | mk a b =>
      by_cases h1 : a ∈ S
      · rw [inOf, ite_eq_left h1] at hin
        rw [outOf, ite_eq_left h1] at hout
        exact Or.inl (by rw [show a = u from hin, show b = t from hout])
      · rw [inOf, ite_eq_right h1] at hin
        rw [outOf, ite_eq_right h1] at hout
        exact Or.inr (by rw [show b = u from hin, show a = t from hout])
  unfold storedPairEdge
  split_ifs with h1
  · rcases key with h2 | h2
    · exact h2
    · exact absurd (h2 ▸ he) (hE u t h1)
  · rcases key with h2 | h2
    · exact absurd (h2 ▸ he) h1
    · exact h2

/-- A crossing edge whose outside endpoint is adjacent to at most one site of the cut is the stored edge
from that site. -/
lemma pair_crossing_eq_of_notAdj {G : Finset (Fin n × Fin n)} (hE : ∀ i j, (i, j) ∈ G → (j, i) ∉ G)
    {S : Finset (Fin n)} {w t : Fin n} (hw : w ∈ S) (ht : t ∉ S) {f : Fin n × Fin n}
    (hf : f ∈ crossingEdgeSet G S) (hfo : outOf S f = t)
    (hn : ∀ z ∈ S, z ≠ w → ¬ GraphAdj G z t) : f = storedPairEdge G w t := by
  have hfin := pair_inOf_mem hf
  have hadj := pair_adj_of_mem (S := S) (Finset.mem_filter.mp hf).1
  rw [hfo] at hadj
  have hw' : inOf S f = w := by
    by_contra hc
    exact hn (inOf S f) hfin hc hadj
  exact storedPairEdge_unique hE hw ht (Finset.mem_filter.mp hf).1 hw' hfo

/-- Two distinct sites of a two-site set exhaust it. -/
lemma pair_sites_eq {u v : Fin n} (w₁ w₂ : ↥({u, v} : Finset (Fin n))) (h : (w₁ : Fin n) ≠ (w₂ : Fin n)) :
    ∀ z ∈ ({u, v} : Finset (Fin n)), z = (w₁ : Fin n) ∨ z = (w₂ : Fin n) := by
  intro z hz
  by_cases hz₁ : z = (w₁ : Fin n)
  · exact Or.inl hz₁
  rcases Finset.mem_insert.mp w₁.2 with h₁ | h₁
  · -- `w₁ = u`, hence `w₂ = v`
    have hw₂ : (w₂ : Fin n) = v := by
      rcases Finset.mem_insert.mp w₂.2 with h₂ | h₂
      · exact absurd (h₁.trans h₂.symm) h
      · exact Finset.mem_singleton.mp h₂
    rcases Finset.mem_insert.mp hz with h' | h'
    · exact absurd (h'.trans h₁.symm) hz₁
    · exact Or.inr ((Finset.mem_singleton.mp h').trans hw₂.symm)
  · -- `w₁ = v`, hence `w₂ = u`
    have hw₁ : (w₁ : Fin n) = v := Finset.mem_singleton.mp h₁
    have hw₂ : (w₂ : Fin n) = u := by
      rcases Finset.mem_insert.mp w₂.2 with h₂ | h₂
      · exact h₂
      · exact absurd (hw₁.trans (Finset.mem_singleton.mp h₂).symm) h
    rcases Finset.mem_insert.mp hz with h' | h'
    · exact Or.inr (h'.trans hw₂.symm)
    · exact absurd ((Finset.mem_singleton.mp h').trans hw₁.symm) hz₁
/-! ### Vanishing entries of two-site marginals -/

/-- **A private neighbour.** On the two-site cut `{u, v}`: if the site `w` is adjacent to `t`, no other site
of the cut is, and the assignments differ at `w`, the entry vanishes. -/
lemma rho_pair_eq_zero_single (G : Finset (Fin n × Fin n)) (hE : ∀ i j, (i, j) ∈ G → (j, i) ∉ G)
    {u v : Fin n} (w : ↥({u, v} : Finset (Fin n))) {t : Fin n} (ht : t ∉ ({u, v} : Finset (Fin n)))
    (hwt : GraphAdj G (w : Fin n) t) (hn : ∀ z ∈ ({u, v} : Finset (Fin n)), z ≠ (w : Fin n) → ¬ GraphAdj G z t)
    (a b : ↥({u, v} : Finset (Fin n)) → Bool) (hwne : a w ≠ b w) :
    rho (graphState G) {u, v} a b = 0 := by
  have he : ((w : Fin n), t) ∈ crossingEdgeSet G ({u, v} : Finset (Fin n)) ∨
      (t, (w : Fin n)) ∈ crossingEdgeSet G ({u, v} : Finset (Fin n)) := by
    rcases hwt with h1 | h1
    · exact Or.inl (pair_mem_crossingEdgeSet h1 w.2 ht)
    · exact Or.inr (pair_mem_crossingEdgeSet' h1 ht w.2)
  refine rho_graphState_eq_zero a b w hwne ht he ?_
  intro e he' e' he'' hout hout'
  rw [pair_crossing_eq_of_notAdj hE w.2 ht he' hout hn, pair_crossing_eq_of_notAdj hE w.2 ht he'' hout' hn]

/-- **A common neighbour.** On the two-site cut `{u, v}`: if `t` is adjacent to both sites and the
assignments differ at exactly one of them, the entry vanishes. -/
lemma rho_pair_eq_zero_two (G : Finset (Fin n × Fin n)) (hE : ∀ i j, (i, j) ∈ G → (j, i) ∉ G)
    {u v : Fin n} (w₁ w₂ : ↥({u, v} : Finset (Fin n))) (hw : (w₁ : Fin n) ≠ (w₂ : Fin n)) {t : Fin n}
    (ht : t ∉ ({u, v} : Finset (Fin n)))
    (h₁ : GraphAdj G (w₁ : Fin n) t) (h₂ : GraphAdj G (w₂ : Fin n) t)
    (a b : ↥({u, v} : Finset (Fin n)) → Bool) (hpar : (a w₁ ≠ b w₁) ≠ (a w₂ ≠ b w₂)) :
    rho (graphState G) {u, v} a b = 0 := by
  have hsites := pair_sites_eq w₁ w₂ hw
  have hc1 : storedPairEdge G (w₁ : Fin n) t ≠ storedPairEdge G (w₂ : Fin n) t := by
    intro hc
    have hc2 := congrArg (inOf ({u, v} : Finset (Fin n))) hc
    rw [inOf_storedPairEdge _ _ _ _ w₁.2 ht, inOf_storedPairEdge _ _ _ _ w₂.2 ht] at hc2
    exact hw hc2
  refine rho_graphState_eq_zero_of_two a b ht (storedPairEdge_mem_crossingEdgeSet h₁ w₁.2 ht)
    (storedPairEdge_mem_crossingEdgeSet h₂ w₂.2 ht) hc1 (inOf_storedPairEdge _ _ _ _ w₁.2 ht)
    (inOf_storedPairEdge _ _ _ _ w₂.2 ht) (outOf_storedPairEdge _ _ _ _ w₁.2 ht)
    (outOf_storedPairEdge _ _ _ _ w₂.2 ht) ?_ hpar
  intro f hf hfo
  have hfin := pair_inOf_mem hf
  have h1 : f = storedPairEdge G (inOf {u, v} f) t :=
    storedPairEdge_unique hE hfin ht (Finset.mem_filter.mp hf).1 rfl hfo
  rcases hsites (inOf {u, v} f) hfin with h | h
  · exact Or.inl (by rw [h1, h])
  · exact Or.inr (by rw [h1, h])
/-- **A two-site marginal of a graph state is `1/4` times the identity** as soon as, for the two sites, one
of them has a neighbour that is not adjacent to the other, and every site of the pair has two distinct
neighbours. -/
theorem rho_graphState_pair_of_private (G : Finset (Fin n × Fin n)) (hE : ∀ i j, (i, j) ∈ G → (j, i) ∉ G)
    {u v : Fin n} (huv : u ≠ v)
    (hP : (∃ t, t ≠ u ∧ t ≠ v ∧ GraphAdj G u t ∧ ¬ GraphAdj G v t) ∨
      (∃ t, t ≠ u ∧ t ≠ v ∧ GraphAdj G v t ∧ ¬ GraphAdj G u t))
    (hdeg : ∀ w ∈ ({u, v} : Finset (Fin n)), ∃ p q, p ≠ q ∧ GraphAdj G w p ∧ GraphAdj G w q)
    (a b : ↥({u, v} : Finset (Fin n)) → Bool) :
    rho (graphState G) {u, v} a b = if a = b then (1 / 4 : ℂ) else 0 := by
  by_cases hab : a = b
  · subst hab
    have hle : ({u, v} : Finset (Fin n)).card ≤ n := by
      rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr huv), Finset.card_singleton]
      have h1 : u.val < n := u.isLt
      have h2 : v.val ≠ u.val := fun h => huv (Fin.ext h.symm)
      omega
    rw [ite_eq_left rfl, rho_graphState_self a hle, Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr huv),
      Finset.card_singleton]
    norm_num
  rw [ite_eq_right hab]
  -- no loops
  have noloop : ∀ w : Fin n, ¬ GraphAdj G w w := by
    intro w hwr
    rcases hwr with h | h <;> exact hE w w h h
  have huS : u ∈ ({u, v} : Finset (Fin n)) := Finset.mem_insert_self u {v}
  have hvS : v ∈ ({u, v} : Finset (Fin n)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  -- a site where the assignments differ, and the other site of the pair
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hab
  obtain ⟨z, hwz⟩ : ∃ z : ↥({u, v} : Finset (Fin n)), (w : Fin n) ≠ (z : Fin n) := by
    rcases Finset.mem_insert.mp w.2 with h | h
    · exact ⟨⟨v, hvS⟩, by rw [h]; exact huv⟩
    · exact ⟨⟨u, huS⟩, fun hc => huv (((Finset.mem_singleton.mp h).symm.trans hc).symm)⟩
  have hsites := pair_sites_eq w z hwz
  -- private neighbours, for any two distinct sites of the pair
  have hpriv : ∀ (x y : ↥({u, v} : Finset (Fin n))), (x : Fin n) ≠ (y : Fin n) →
      (∃ t, t ≠ (x : Fin n) ∧ t ≠ (y : Fin n) ∧ GraphAdj G (x : Fin n) t ∧ ¬ GraphAdj G (y : Fin n) t) ∨
      (∃ t, t ≠ (x : Fin n) ∧ t ≠ (y : Fin n) ∧ GraphAdj G (y : Fin n) t ∧ ¬ GraphAdj G (x : Fin n) t) := by
    intro x y hxy
    rcases Finset.mem_insert.mp x.2 with hx | hx
    · have hy : (y : Fin n) = v := by
        rcases Finset.mem_insert.mp y.2 with hy' | hy'
        · exact absurd (hx.trans hy'.symm) hxy
        · exact Finset.mem_singleton.mp hy'
      rw [hx, hy]
      exact hP
    · have hxv : (x : Fin n) = v := Finset.mem_singleton.mp hx
      have hy : (y : Fin n) = u := by
        rcases Finset.mem_insert.mp y.2 with hy' | hy'
        · exact hy'
        · exact absurd (hxv.trans (Finset.mem_singleton.mp hy').symm) hxy
      rw [hxv, hy]
      rcases hP with ⟨t, h1, h2, h3, h4⟩ | ⟨t, h1, h2, h3, h4⟩
      · exact Or.inr ⟨t, h2, h1, h3, h4⟩
      · exact Or.inl ⟨t, h2, h1, h3, h4⟩
  -- the site where the assignments differ: does it have a private neighbour?
  by_cases hpw : ∃ t, t ≠ (w : Fin n) ∧ t ≠ (z : Fin n) ∧ GraphAdj G (w : Fin n) t ∧
      ¬ GraphAdj G (z : Fin n) t
  · obtain ⟨t, htw, htz, hwt, hnzt⟩ := hpw
    refine rho_pair_eq_zero_single G hE w (fun hc => ?_) hwt (fun z' hz'mem hz' => ?_) a b hw
    · rcases hsites t hc with h | h
      · exact htw h
      · exact htz h
    · rcases hsites z' ‹_› with h | h
      · exact absurd h hz'
      · rw [h]; exact hnzt
  · -- it has none; the other site has one
    obtain ⟨t, htw, htz, hzt, hnwt⟩ := (hpriv w z hwz).resolve_left hpw
    by_cases hdz : a z = b z
    · -- the other site agrees: the differing site has a neighbour adjacent to both
      obtain ⟨p, q, hpq, hwp, hwq⟩ := hdeg w w.2
      have hzp : (z : Fin n) ≠ p ∨ (z : Fin n) ≠ q := by
        by_cases h1 : (z : Fin n) = p
        · by_cases h2 : (z : Fin n) = q
          · exact absurd (h1.symm.trans h2) hpq
          · exact Or.inr h2
        · exact Or.inl h1
      obtain ⟨t', ht'w, ht'z, hwt', hzt'⟩ : ∃ t', t' ≠ (w : Fin n) ∧ t' ≠ (z : Fin n) ∧
          GraphAdj G (w : Fin n) t' ∧ GraphAdj G (z : Fin n) t' := by
        rcases hzp with hc | hc
        · refine ⟨p, fun hr => noloop w (hr ▸ hwp), Ne.symm hc, hwp, ?_⟩
          by_contra hn
          exact hpw ⟨p, fun hr => noloop w (hr ▸ hwp), Ne.symm hc, hwp, hn⟩
        · refine ⟨q, fun hr => noloop w (hr ▸ hwq), Ne.symm hc, hwq, ?_⟩
          by_contra hn
          exact hpw ⟨q, fun hr => noloop w (hr ▸ hwq), Ne.symm hc, hwq, hn⟩
      have ht'S : t' ∉ ({u, v} : Finset (Fin n)) := by
        intro hc
        rcases hsites t' hc with h | h
        · exact ht'w h
        · exact ht'z h
      exact rho_pair_eq_zero_two G hE w z hwz ht'S hwt' hzt' a b (by simp [hdz, hw])
    · refine rho_pair_eq_zero_single G hE z (fun hc => ?_) hzt (fun z' hz'mem hz' => ?_) a b hdz
      · rcases hsites t hc with h | h
        · exact htw h
        · exact htz h
      · rcases hsites z' hz'mem with h | h
        · rw [h]; exact hnwt
        · exact absurd h hz'
/-! ### Correlation -/

/-- Transport of "multiple of the identity" along an equality of site sets: what holds on `T'` holds on
the equal set `T`. -/
lemma maximallyMixed_congr {ψ : State n} {T T' : Finset (Fin n)} (hT : T = T') {c : ℂ}
    (h : ∀ p q : ↥T' → Bool, rho ψ T' p q = if p = q then c else 0) :
    ∀ p q : ↥T → Bool, rho ψ T p q = if p = q then c else 0 := by
  subst hT
  exact h

lemma combine_injective_of_disjoint {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    {a a' : ↥A → Bool} {b b' : ↥B → Bool}
    (h : combine A B a b = combine A B a' b') : a = a' ∧ b = b' := by
  have h1 : restrictT A B (combine A B a b) = restrictT A B (combine A B a' b') := by rw [h]
  have h2 : restrictU A B (combine A B a b) = restrictU A B (combine A B a' b') := by rw [h]
  rw [restrictT_of_combine hdisj, restrictT_of_combine hdisj] at h1
  rw [restrictU_of_combine hdisj, restrictU_of_combine hdisj] at h2
  exact ⟨h1, h2⟩

/-- A reduced state that is a multiple of the identity is a Kronecker product, so the pair is not correlated. -/
theorem not_corrPair_of_maximallyMixed {ψ : State n} {S A B : Finset (Fin n)} (hA : A ⊆ S)
    (hB : B ⊆ complFinset S) (hdisj : Disjoint A B) (c : ℂ)
    (h : ∀ p q : ↥(A ∪ B) → Bool, rho ψ (A ∪ B) p q = if p = q then c else 0) :
    ¬ CorrPair ψ S A B := by
  rintro ⟨_hA', _hB', _hd', hcorr⟩
  refine hcorr ⟨fun a a' => if a = a' then c else 0, fun b b' => if b = b' then 1 else 0, ?_⟩
  funext p
  funext q
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  have hentry : rhoUnionSplit ψ S A B hA hB hdisj (a, b) (a', b') =
      rho ψ (A ∪ B) (combine A B a b) (combine A B a' b') := by
    simp only [rhoUnionSplit, Matrix.submatrix_apply, unionRhoRowEquiv_symm_eq_combine]
  show rhoUnionSplit ψ S A B hA hB hdisj (a, b) (a', b') = _
  rw [hentry, h]
  show (if combine A B a b = combine A B a' b' then c else 0) =
    (fun a a' => if a = a' then c else 0) a a' * (fun b b' => if b = b' then 1 else 0) b b'
  by_cases hab : combine A B a b = combine A B a' b'
  · obtain ⟨h1, h2⟩ := combine_injective_of_disjoint hdisj hab
    simp [h1, h2]
  · have hd : ¬(a = a' ∧ b = b') := fun hc => hab (by rw [hc.1, hc.2])
    rcases not_and_or.mp hd with h1 | h2
    · simp [hab, h1]
    · simp [hab, h2]

/-! ### Rank of a matrix with a right inverse -/

/-- A matrix over `𝔽₂` with a right inverse has rank equal to its number of rows. -/
lemma Matrix.rank_eq_card_of_rightInverse {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n (ZMod 2)) (N : Matrix n m (ZMod 2)) (h : M * N = 1) :
    M.rank = Fintype.card m := by
  have hsur : Function.Surjective M.mulVecLin := by
    intro y
    refine ⟨N.mulVec y, ?_⟩
    show M.mulVec (N.mulVec y) = y
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  show Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) = _
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_pi (ZMod 2)]

end Generic

/-! ### The instance -/

/-- The `4 × 4` pair graph `V_pair`: vertex `(r, c)` is `4 * r + c`; horizontal edges inside every row
and vertical edges inside the row pairs `(0, 1)` and `(2, 3)`. -/
def vPair4 : Finset (Fin 16 × Fin 16) :=
  {(0, 1), (1, 2), (2, 3), (4, 5), (5, 6), (6, 7), (8, 9), (9, 10), (10, 11), (12, 13), (13, 14), (14, 15),
    (0, 4), (1, 5), (2, 6), (3, 7), (8, 12), (9, 13), (10, 14), (11, 15)}

/-- The checkerboard cut: the vertices `(r, c)` with `r + c` even. -/
def checker4 : Finset (Fin 16) := {0, 2, 5, 7, 8, 10, 13, 15}

/-- The entries of a right inverse of the `8 × 8` cut matrix over `𝔽₂`: `invRow j i = 1` when the row `j`
(a vertex of the complement of the cut) and the column `i` (a vertex of the cut) are among the following
pairs. (The product itself is checked by `decide` in `cutRank_vPair4_checker4`.) -/
def invRow : ℕ → ℕ → ZMod 2
  | 1, 2 => 1 | 1, 7 => 1
  | 3, 0 => 1 | 3, 5 => 1 | 3, 7 => 1
  | 4, 0 => 1 | 4, 2 => 1 | 4, 7 => 1
  | 6, 0 => 1 | 6, 5 => 1
  | 9, 10 => 1 | 9, 15 => 1
  | 11, 8 => 1 | 11, 13 => 1 | 11, 15 => 1
  | 12, 8 => 1 | 12, 10 => 1 | 12, 15 => 1
  | 14, 8 => 1 | 14, 13 => 1
  | _, _ => 0

/-- The right inverse as a matrix: rows indexed by the complement of the cut, columns by the cut. -/
def invMat4 : Matrix ↥(checker4ᶜ) ↥checker4 (ZMod 2) := fun j i => invRow (j : ℕ) (i : ℕ)

/-- **`P9.91` (iii), the rank: 256.** -/
theorem cutRank_vPair4_checker4 : cutRank (graphState vPair4) checker4 = 256 := by
  have hE : ∀ i j : Fin 16, (i, j) ∈ vPair4 → (j, i) ∉ vPair4 := by decide
  have hcard : Fintype.card ↥checker4 = 8 := by decide
  have hmul : cutMat vPair4 checker4 * invMat4 = 1 := by decide
  have hr : graphCutRank vPair4 checker4 = 8 := by
    unfold graphCutRank
    rw [Matrix.rank_eq_card_of_rightInverse _ _ hmul, hcard]
  rw [cutRank_graphState_eq_two_pow_graphCutRank vPair4 hE checker4, hr]
  norm_num

/-- **`P9.91` (iii), the witness: no correlated pair of total size at most two.** -/
theorem not_corrPair_card_le_two_vPair4 (A B : Finset (Fin 16)) (hAS : A ⊆ checker4)
    (hBS : B ⊆ complFinset checker4) (hcard : A.card + B.card ≤ 2) :
    ¬ CorrPair (graphState vPair4) checker4 A B := by
  have hE : ∀ i j : Fin 16, (i, j) ∈ vPair4 → (j, i) ∉ vPair4 := by decide
  have hP : ∀ x y : Fin 16, x ≠ y →
      (∃ t, t ≠ x ∧ t ≠ y ∧ GraphAdj vPair4 x t ∧ ¬ GraphAdj vPair4 y t) ∨
      (∃ t, t ≠ x ∧ t ≠ y ∧ GraphAdj vPair4 y t ∧ ¬ GraphAdj vPair4 x t) := by decide
  have hdeg : ∀ x : Fin 16, ∃ p q, p ≠ q ∧ GraphAdj vPair4 x p ∧ GraphAdj vPair4 x q := by decide
  -- every two-site marginal of this graph state is `1/4` times the identity
  have mixed : ∀ x y : Fin 16, x ≠ y → ∀ p q : ↥({x, y} : Finset (Fin 16)) → Bool,
      rho (graphState vPair4) ({x, y} : Finset (Fin 16)) p q = if p = q then (1 / 4 : ℂ) else 0 := by
    intro x y hxy
    exact rho_graphState_pair_of_private vPair4 hE hxy (hP x y hxy) (fun w _ => hdeg w)
  -- the possible sizes
  have eA : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  have eB : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 := by omega
  rcases eA with h0 | h1 | h2 <;> rcases eB with h0' | h1' | h2' <;> try omega
  · exact not_corrPair_card_le_one (by omega)
  · exact not_corrPair_card_le_one (by omega)
  · -- sizes (0, 2)
    obtain ⟨y, z, hyz, hB⟩ := Finset.card_eq_two.mp h2'
    subst hB
    have hA0 : A = ∅ := Finset.card_eq_zero.mp h0
    subst hA0
    exact not_corrPair_of_maximallyMixed (by simp) hBS (by simp) (1 / 4)
      (maximallyMixed_congr (ψ := graphState vPair4) (c := (1 / 4 : ℂ)) (T := ∅ ∪ {y, z}) (T' := {y, z}) (Finset.empty_union _) (mixed y z hyz))
  · exact not_corrPair_card_le_one (by omega)
  · -- sizes (1, 1)
    obtain ⟨x, hA⟩ := Finset.card_eq_one.mp h1
    subst hA
    obtain ⟨y, hB⟩ := Finset.card_eq_one.mp h1'
    subst hB
    have hxy : x ≠ y := fun hc =>
      (mem_complFinset.mp (hBS (hc ▸ Finset.mem_singleton_self x))) (hAS (Finset.mem_singleton_self x))
    exact not_corrPair_of_maximallyMixed hAS hBS (Finset.disjoint_singleton.mpr hxy) (1 / 4)
      (maximallyMixed_congr (ψ := graphState vPair4) (c := (1 / 4 : ℂ)) (T := {x} ∪ {y}) (T' := {x, y}) (by rw [Finset.union_comm, Finset.union_singleton]) (mixed x y hxy))
  · -- sizes (2, 0)
    obtain ⟨x, y, hxy, hA⟩ := Finset.card_eq_two.mp h2
    subst hA
    have hB0 : B = ∅ := Finset.card_eq_zero.mp h0'
    subst hB0
    exact not_corrPair_of_maximallyMixed hAS (by simp) (by simp) (1 / 4)
      (maximallyMixed_congr (ψ := graphState vPair4) (c := (1 / 4 : ℂ)) (T := {x, y} ∪ ∅) (T' := {x, y}) (Finset.union_empty _) (mixed x y hxy))
/-- **`P9.91` (iii): on the `4 × 4` instance, `cutRank = 256` and `t_×(S) ≥ 3`.** -/
theorem p9_91_part_three :
    cutRank (graphState vPair4) checker4 = 256 ∧ 2 < tx (graphState vPair4) checker4 := by
  refine ⟨cutRank_vPair4_checker4, lt_of_not_ge fun h => ?_⟩
  obtain ⟨A, B, hc, hle⟩ := (tx_le_iff_hasWitnessLe _ _ _).mp h
  obtain ⟨hAS, hBS, -, -⟩ := id hc
  exact not_corrPair_card_le_two_vPair4 A B hAS hBS hle hc

/-- **`P9.91`, all three parts.** (i) The cut-rank formula of the graph state (`T9.64`); (ii) `t_×(S) ≤ 1 + Δ`
on every cut of rank at least two, for any degree bound `Δ` (so `≤ 5` on a grid); (iii) the `4 × 4` instance:
`cutRank = 256` and `2 < t_×(S)`. -/
theorem p9_91 {n : ℕ} (G : Finset (Fin n × Fin n)) (hG : ∀ i, IsSimpleGraphAt G i)
    (hE : ∀ i j, (i, j) ∈ G → (j, i) ∉ G) (S : Finset (Fin n)) :
    cutRank (graphState G) S = 2 ^ f2Rank G S ∧
      (∀ Δ : ℕ, (∀ i, ((stabilizerPauli G i).zset).card ≤ Δ) →
        2 ≤ cutRank (graphState G) S → tx (graphState G) S ≤ ((1 + Δ : ℕ) : WithTop ℕ)) ∧
    cutRank (graphState vPair4) checker4 = 256 ∧ 2 < tx (graphState vPair4) checker4 :=
  ⟨(p9_91_parts_one_two G hG hE S).1, (p9_91_parts_one_two G hG hE S).2, p9_91_part_three⟩

end

end QuantumComplexityTheory.Shallow2DBoundary
