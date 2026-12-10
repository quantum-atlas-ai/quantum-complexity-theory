/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.I4FamilyLayers
import QuantumComplexityTheory.Shallow2DBoundary.Density

set_option autoImplicit false

/-!

# The two-site reduced state of a graph state: when is it `I / 4`?

The source (`VALT-CLASS-P34.md`, Theorem P34-6; checklist `P38-4`) claims that in the `I/4` family every
crossing pair of the cut has two-qubit reduced state `I / 4`. This module proves a general criterion and
applies it to the family.

**Criterion (`rho_graphState_pair`).** Let `G` be a graph and `S` a set of two vertices such that

* no two distinct edges of `G` cross the cut `S | Sᶜ` with the same outside endpoint, and
* every vertex of `S` has a neighbour outside `S`.

Then the reduced state of the graph state on `S` is `I / 4`.

**Why.** The reduced state is `2^{-n}` times a sum over the assignments `c` off `S` of a product of two
crossing phases. Grouping the crossing edges by their outside endpoint makes the summand a product of
per-site factors. For a site `t`, the factor sums to `2` when the two `S`-side assignments agree on the
inside endpoint of the edge ending at `t`, and to `1 + (-1) = 0` when they differ. So the sum vanishes
unless the two assignments agree everywhere, and then it is `2^{n-2}`.

**Application (`rho_i4Family_crossingPair`).** In the `4 × H` family the crossing pair `(h, 1)-(h, 2)`
of every row satisfies both hypotheses: the sites of the pair lie in different columns from each of their
other neighbours, and each has a horizontal neighbour `(h, 0)` or `(h, 3)`.

Not done here: `peel = unknown` and `U ∉ Z` (the other two parts of `P38-4`).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-! ### Signs -/

lemma sum_Bool (f : Bool → ℂ) : ∑ b : Bool, f b = f false + f true := by
  have hu : (Finset.univ : Finset Bool) = {false, true} := by
    ext b
    cases b <;> simp
  rw [hu, Finset.sum_insert (by simp), Finset.sum_singleton]

lemma prod_mul_self_eq_one {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (h : ∀ e ∈ s, f e * f e = 1) : (∏ e ∈ s, f e) * (∏ e ∈ s, f e) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one h

/-- The inside phase is a product of signs. -/
lemma phaseInside_mul_self {n : ℕ} (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (a : ↥S → Bool) : phaseInside G S a * phaseInside G S a = 1 := by
  unfold phaseInside
  refine prod_mul_self_eq_one _ _ fun e _ => ?_
  split_ifs <;> norm_num

/-- The outside phase is a product of signs. -/
lemma phaseOutside_mul_self {n : ℕ} (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (c : ComplAssign S) : phaseOutside G S c * phaseOutside G S c = 1 := by
  unfold phaseOutside
  refine prod_mul_self_eq_one _ _ fun e _ => ?_
  split_ifs <;> norm_num

/-- The inside phase is real. -/
lemma star_phaseInside {n : ℕ} (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) (a : ↥S → Bool) :
    star (phaseInside G S a) = phaseInside G S a := by
  unfold phaseInside
  rw [star_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  split_ifs <;> simp

/-- The outside phase is real. -/
lemma star_phaseOutside {n : ℕ} (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (c : ComplAssign S) : star (phaseOutside G S c) = phaseOutside G S c := by
  unfold phaseOutside
  rw [star_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  split_ifs <;> simp

/-- The crossing phase is real. -/
lemma star_crossPhase {n : ℕ} (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (a : ↥S → Bool) (c : ComplAssign S) :
    star (crossPhase G S a c) = crossPhase G S a c := by
  unfold crossPhase
  rw [star_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  split_ifs <;> simp

/-- The uniform amplitude is real. -/
lemma star_plusState {n : ℕ} (x : BitString n) : star (plusState n x) = plusState n x := by
  rw [plusState_apply_eq, star_inv₀]
  have hs : star (((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)) =
      starRingEnd ℂ (((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)) := rfl
  rw [hs, Complex.conj_ofReal, ← Complex.ofReal_inv]

/-- The product of two uniform amplitudes is `2^{-n}`. -/
lemma plusState_mul_star {n : ℕ} (x y : BitString n) :
    plusState n x * star (plusState n y) = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by
  rw [star_plusState, plusState_apply_eq, plusState_apply_eq, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity), Complex.ofReal_inv]

lemma plusState_mul_plusState {n : ℕ} (x y : BitString n) :
    plusState n x * plusState n y = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by
  rw [← star_plusState y]
  exact plusState_mul_star x y

/-- `2^{-(n-2)} = 4 · 2^{-n}`. -/
lemma two_pow_sub_two (n : ℕ) (hn : 2 ≤ n) :
    ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) * (((2 : ℝ) ^ (n - 2) : ℝ) : ℂ) = (((1 / 4 : ℝ) : ℝ) : ℂ) := by
  have h : ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (n - 2) = 1 / 4 := by
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 2) * 4 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      have hn2 : (n - 2) + 2 = n := by omega
      rw [h4, ← pow_add, hn2]
    have hA : (2 : ℝ) ^ (n - 2) ≠ 0 := by positivity
    rw [hpow]
    field_simp [hA]
  exact_mod_cast h

/-! ### Endpoints of a crossing edge -/

section Generic

variable {n : ℕ}

/-- The sign carried by one edge at a bit string. -/
def edgeSign (x : BitString n) (e : Fin n × Fin n) : ℂ :=
  (if x e.1 = true ∧ x e.2 = true then (-1 : ℂ) else 1)

/-- The crossing phase as a product of edge signs. -/
lemma crossPhase_eq_prod_edgeSign {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)}
    (a : ↥S → Bool) (c : ComplAssign S) :
    crossPhase G S a c = ∏ e ∈ crossingEdgeSet G S, edgeSign (glueBits S a c) e :=
  Finset.prod_coe_sort (crossingEdgeSet G S) (fun e => edgeSign (glueBits S a c) e)

/-- The outside endpoint of an edge, reading `S` as the inside. -/
def outOf (S : Finset (Fin n)) (e : Fin n × Fin n) : Fin n := if e.1 ∈ S then e.2 else e.1

/-- The inside endpoint of an edge, reading `S` as the inside. -/
def inOf (S : Finset (Fin n)) (e : Fin n × Fin n) : Fin n := if e.1 ∈ S then e.1 else e.2

/-- The endpoints of `(w, t)` and of `(t, w)`, for `w ∈ S` and `t ∉ S`. -/
lemma outOf_left {S : Finset (Fin n)} {w t : Fin n} (hw : w ∈ S) : outOf S (w, t) = t :=
  dite_eq_left hw

lemma outOf_right {S : Finset (Fin n)} {w t : Fin n} (ht : t ∉ S) : outOf S (t, w) = t :=
  dite_eq_right ht

lemma inOf_left {S : Finset (Fin n)} {w t : Fin n} (hw : w ∈ S) : inOf S (w, t) = w :=
  dite_eq_left hw

lemma inOf_right {S : Finset (Fin n)} {w t : Fin n} (ht : t ∉ S) : inOf S (t, w) = w :=
  dite_eq_right ht
lemma outOf_not_mem {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)} {e : Fin n × Fin n}
    (he : e ∈ crossingEdgeSet G S) : outOf S e ∉ S := by
  rw [mem_crossingEdgeSet] at he
  rcases he with ⟨_, ⟨h1, h2⟩ | ⟨h1, -⟩⟩
  · simp [outOf, h1, h2]
  · simp [outOf, h1]

lemma inOf_mem {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)} {e : Fin n × Fin n}
    (he : e ∈ crossingEdgeSet G S) : inOf S e ∈ S := by
  rw [mem_crossingEdgeSet] at he
  rcases he with ⟨_, ⟨h1, -⟩ | ⟨h1, h2⟩⟩
  · simp [inOf, h1]
  · simp [inOf, h1, h2]

lemma mem_crossingEdgeSet_of_mem_left {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)}
    {w t : Fin n} (hw : w ∈ S) (ht : t ∉ S) (h : (w, t) ∈ G) :
    (w, t) ∈ crossingEdgeSet G S := by
  rw [mem_crossingEdgeSet]
  exact ⟨h, Or.inl ⟨hw, ht⟩⟩

lemma mem_crossingEdgeSet_of_mem_right {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)}
    {w t : Fin n} (hw : w ∈ S) (ht : t ∉ S) (h : (t, w) ∈ G) :
    (t, w) ∈ crossingEdgeSet G S := by
  rw [mem_crossingEdgeSet]
  exact ⟨h, Or.inr ⟨ht, hw⟩⟩

/-- A crossing edge is `(inside, outside)` or `(outside, inside)`. -/
lemma mem_crossing_eq_or {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)}
    {e : Fin n × Fin n} (he : e ∈ crossingEdgeSet G S) :
    e = (inOf S e, outOf S e) ∨ e = (outOf S e, inOf S e) := by
  rw [mem_crossingEdgeSet] at he
  rcases he with ⟨_, ⟨h1, -⟩ | ⟨h1, -⟩⟩
  · exact Or.inl (by simp [inOf, outOf, h1])
  · exact Or.inr (by simp [inOf, outOf, h1])

/-- A crossing edge joins its inside endpoint to its outside endpoint. -/
lemma adj_of_mem_crossing {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)}
    {e : Fin n × Fin n} (he : e ∈ crossingEdgeSet G S) :
    GraphAdj G (inOf S e) (outOf S e) := by
  have hG : e ∈ G := (mem_crossingEdgeSet.mp he).1
  unfold GraphAdj
  rcases mem_crossing_eq_or he with h | h
  · refine Or.inl ?_
    rw [← h]
    exact hG
  · refine Or.inr ?_
    rw [← h]
    exact hG

/-! ### The product of two crossing phases, grouped by outside endpoint -/

/-- The factor carried by a crossing edge `e` in the product of two crossing phases, as a
function `β` of the bit assigned to the outside endpoint of `e`. -/
def crossFactor (S : Finset (Fin n)) (a b : ↥S → Bool) (β : Bool) (e : Fin n × Fin n) : ℂ :=
  if h : inOf S e ∈ S then
    ((if a ⟨inOf S e, h⟩ = true ∧ β = true then (-1 : ℂ) else 1) *
      (if b ⟨inOf S e, h⟩ = true ∧ β = true then (-1 : ℂ) else 1))
  else 1

lemma crossFactor_false (S : Finset (Fin n)) (a b : ↥S → Bool) (e : Fin n × Fin n) :
    crossFactor S a b false e = 1 := by
  unfold crossFactor
  split_ifs <;> simp_all

lemma crossFactor_diag (S : Finset (Fin n)) (a : ↥S → Bool) (β : Bool) (e : Fin n × Fin n) :
    crossFactor S a a β e = 1 := by
  unfold crossFactor
  split_ifs <;> norm_num

lemma edgeSign_glue_mul {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)} {e : Fin n × Fin n}
    (he : e ∈ crossingEdgeSet G S) (a b : ↥S → Bool) (c : ComplAssign S) :
    edgeSign (glueBits S a c) e * edgeSign (glueBits S b c) e =
      crossFactor S a b (c ⟨outOf S e, mem_complFilter.mpr (outOf_not_mem he)⟩) e := by
  rcases e with ⟨u, v⟩
  obtain ⟨-, hd⟩ := mem_crossingEdgeSet.mp he
  rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hb : (⟨outOf S (u, v), mem_complFilter.mpr (outOf_not_mem he)⟩ : ComplIndex S) =
          ⟨v, mem_complFilter.mpr h2⟩ := Subtype.ext (outOf_left h1)
    rw [hb, edgeSign, edgeSign]
    show (if glueBits S a c u = true ∧ glueBits S a c v = true then (-1 : ℂ) else 1) *
        (if glueBits S b c u = true ∧ glueBits S b c v = true then (-1 : ℂ) else 1) = _
    rw [glueBits_of_mem h1, glueBits_of_mem h1, glueBits_of_not_mem h2, glueBits_of_not_mem h2]
    unfold crossFactor
    rw [inOf_left h1, dite_eq_left (show u ∈ S from h1)]
  · have hb : (⟨outOf S (u, v), mem_complFilter.mpr (outOf_not_mem he)⟩ : ComplIndex S) =
          ⟨u, mem_complFilter.mpr h1⟩ := Subtype.ext (outOf_right h1)
    rw [hb, edgeSign, edgeSign]
    show (if glueBits S a c u = true ∧ glueBits S a c v = true then (-1 : ℂ) else 1) *
        (if glueBits S b c u = true ∧ glueBits S b c v = true then (-1 : ℂ) else 1) = _
    rw [glueBits_of_not_mem h1, glueBits_of_not_mem h1, glueBits_of_mem h2, glueBits_of_mem h2]
    unfold crossFactor
    rw [inOf_right h1, dite_eq_left (show v ∈ S from h2)]
    simp only [and_comm]

/-- The factor carried by all the crossing edges with outside endpoint `t`. -/
def vertFactor (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) (a b : ↥S → Bool)
    (t : Fin n) (β : Bool) : ℂ :=
  ∏ e ∈ (crossingEdgeSet G S).filter (fun e => outOf S e = t), crossFactor S a b β e

lemma vertFactor_eq_one {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)} {a b : ↥S → Bool}
    {t : Fin n} {β : Bool}
    (h : ∀ e ∈ (crossingEdgeSet G S).filter (fun e => outOf S e = t),
      crossFactor S a b β e = 1) : vertFactor G S a b t β = 1 :=
  Finset.prod_eq_one h

/-- The product of the two crossing phases, as a product of per-site factors. -/
lemma crossPhase_mul_eq_prod {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)}
    (a b : ↥S → Bool) (c : ComplAssign S) :
    crossPhase G S a c * crossPhase G S b c =
      ∏ j : ComplIndex S, vertFactor G S a b (j : Fin n) (c j) := by
  rw [crossPhase_eq_prod_edgeSign, crossPhase_eq_prod_edgeSign, ← Finset.prod_mul_distrib]
  have hper : ∀ e ∈ crossingEdgeSet G S,
      edgeSign (glueBits S a c) e * edgeSign (glueBits S b c) e =
        crossFactor S a b (glueBits S a c (outOf S e)) e := by
    intro e he
    rw [edgeSign_glue_mul he a b c, glueBits_of_not_mem (outOf_not_mem he)]
  rw [Finset.prod_congr rfl hper]
  have hfib := Finset.prod_fiberwise_of_maps_to (s := crossingEdgeSet G S) (t := Finset.univ)
    (g := outOf S) (f := fun e => crossFactor S a b (glueBits S a c (outOf S e)) e)
    (fun e _ => Finset.mem_univ _)
  rw [← hfib]
  have hfiber : (∏ t ∈ Finset.univ, ∏ e ∈ (crossingEdgeSet G S).filter (fun e => outOf S e = t),
      crossFactor S a b (glueBits S a c (outOf S e)) e) =
      ∏ t ∈ Finset.univ, vertFactor G S a b t (glueBits S a c t) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    unfold vertFactor
    exact Finset.prod_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
  rw [hfiber]
  rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun t : Fin n => t ∉ S)
    (f := fun t => vertFactor G S a b t (glueBits S a c t))]
  have hempty : (∏ t ∈ Finset.univ.filter (fun t : Fin n => ¬ t ∉ S),
      vertFactor G S a b t (glueBits S a c t)) = 1 := by
    refine Finset.prod_eq_one fun t ht => ?_
    unfold vertFactor
    have hf : (crossingEdgeSet G S).filter (fun e => outOf S e = t) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun e he hout => (Finset.mem_filter.mp ht).2 (hout ▸ outOf_not_mem he)
    rw [hf, Finset.prod_empty]
  rw [hempty, mul_one]
  rw [← Finset.prod_coe_sort (Finset.univ.filter (fun q : Fin n => q ∉ S))
    (fun t => vertFactor G S a b t (glueBits S a c t))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [glueBits_of_not_mem (mem_complFilter.mp j.2)]

/-- The sum over the assignments off `S` factorises site by site. -/
lemma sum_prod_vertFactor {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)} (a b : ↥S → Bool) :
    (∑ c : ComplAssign S, ∏ j : ComplIndex S, vertFactor G S a b (j : Fin n) (c j)) =
      ∏ j : ComplIndex S, ∑ β : Bool, vertFactor G S a b (j : Fin n) β :=
  (Fintype.prod_sum (ι := ComplIndex S) (κ := fun _ => Bool) (R := ℂ)
    (fun j β => vertFactor G S a b (j : Fin n) β)).symm

/-- When the factors are all one, the site sums to `2`. -/
lemma sum_vertFactor_eq_two {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)} {a b : ↥S → Bool}
    {t : Fin n}
    (h : ∀ e ∈ (crossingEdgeSet G S).filter (fun e => outOf S e = t),
      crossFactor S a b true e = 1) :
    ∑ β : Bool, vertFactor G S a b t β = 2 := by
  rw [sum_Bool, vertFactor_eq_one (fun e _ => crossFactor_false S a b e), vertFactor_eq_one h]
  norm_num

/-- Under injectivity of the outside endpoint, the fiber of `t` is a singleton once nonempty. -/
lemma fiber_eq_singleton {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)} {t : Fin n}
    {e₀ : Fin n × Fin n}
    (he₀ : e₀ ∈ (crossingEdgeSet G S).filter (fun e => outOf S e = t))
    (hinj : ∀ e ∈ crossingEdgeSet G S, outOf S e = t → e = e₀) :
    (crossingEdgeSet G S).filter (fun e => outOf S e = t) = {e₀} :=
  Finset.eq_singleton_iff_unique_mem.mpr
    ⟨he₀, fun e he => hinj e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2⟩

/-! ### The criterion -/

/-- A two-site graph-state marginal is maximally mixed when each off-diagonal entry
has an exterior site whose two phase factors cancel. -/
private theorem rho_graphState_pair_of_cancelled (G : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) (hcard : S.card = 2) (a b : ↥S → Bool)
    (cancel : a ≠ b → ∃ t : ComplIndex S,
      (∑ β : Bool, vertFactor G S a b (t : Fin n) β) = 0) :
    rho (graphState G) S a b = if a = b then ((1 / 4 : ℝ) : ℂ) else 0 := by
  classical
  -- pull the constants out of the defining sum
  rw [rho_apply]
  have hterm : ∀ c : ComplAssign S,
      graphState G (glueBits S a c) * star (graphState G (glueBits S b c)) =
        ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) * (phaseInside G S a * phaseInside G S b) *
          (crossPhase G S a c * crossPhase G S b c) := by
    intro c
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
  rw [Finset.sum_congr rfl fun c _ => hterm c, ← Finset.mul_sum,
    Finset.sum_congr rfl fun c _ => crossPhase_mul_eq_prod a b c, sum_prod_vertFactor]
  have hn : 2 ≤ n := by
    have hle := Finset.card_le_univ (s := S)
    simpa [hcard] using hle
  by_cases hab : a = b
  · rw [hab]
    have hfac : ∀ j : ComplIndex S, ∑ β : Bool, vertFactor G S b b (j : Fin n) β = 2 :=
      fun j => sum_vertFactor_eq_two fun e _ => crossFactor_diag S b true e
    rw [Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, phaseInside_mul_self, mul_one, ite_eq_left rfl]
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin n => i ∈ S)
    have hf1 : (Finset.univ.filter (fun i : Fin n => i ∈ S)) = S := by
      ext i
      simp
    rw [hf1, Finset.card_univ, Fintype.card_fin] at h1
    have hcompl : (Finset.univ.filter (fun q : Fin n => q ∉ S)).card = n - S.card := by
      omega
    rw [hcompl, hcard]
    have hcast : (2 : ℂ) ^ (n - 2) = (((2 : ℝ) ^ (n - 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_pow]
    rw [hcast, two_pow_sub_two n hn]
  · obtain ⟨t, hz⟩ := cancel hab
    rw [Finset.prod_eq_zero (Finset.mem_univ t) hz]
    simp [hab]

/-- **The two-site reduced state of a graph state is `I / 4`** as soon as no two crossing edges
share an outside endpoint and every vertex of `S` has an outside neighbour. -/
theorem rho_graphState_pair (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) (hcard : S.card = 2)
    (hinj : ∀ ⦃t : Fin n⦄, t ∉ S → ∀ e ∈ crossingEdgeSet G S, ∀ e' ∈ crossingEdgeSet G S,
      outOf S e = t → outOf S e' = t → e = e')
    (hneigh : ∀ w ∈ S, ∃ t, (t ∉ S ∧ ((w, t) ∈ G ∨ (t, w) ∈ G)))
    (a b : ↥S → Bool) :
    rho (graphState G) S a b = if a = b then ((1 / 4 : ℝ) : ℂ) else 0 := by
  classical
  apply rho_graphState_pair_of_cancelled G S hcard a b
  intro hab
  -- the two assignments differ somewhere
  obtain ⟨w, hwne⟩ : ∃ w : ↥S, a w ≠ b w := by
    by_contra hcon
    apply hab
    funext u
    by_contra hu
    exact hcon ⟨u, hu⟩
  obtain ⟨t, ht, hadj⟩ := hneigh w w.2
  have key : ∀ e₀ ∈ crossingEdgeSet G S, outOf S e₀ = t → inOf S e₀ = (w : Fin n) →
      (∑ β : Bool, vertFactor G S a b t β) = 0 := by
    intro e₀ he₀ hout hin
    have hfib : (crossingEdgeSet G S).filter (fun e => outOf S e = t) = {e₀} :=
      fiber_eq_singleton (by simp [he₀, hout]) fun e he ho => hinj ht e he e₀ he₀ ho hout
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
    rw [sum_Bool, hv false, hv true, hfalse, htrue]
    ring
  have hzero : (∑ β : Bool, vertFactor G S a b t β) = 0 := by
    rcases hadj with hadj | hadj
    · exact key (w, t) (mem_crossingEdgeSet_of_mem_left w.2 ht hadj)
        (outOf_left w.2) (inOf_left w.2)
    · exact key (t, w) (mem_crossingEdgeSet_of_mem_right w.2 ht hadj)
        (outOf_right ht) (inOf_right ht)
  exact ⟨⟨t, mem_complFilter.mpr ht⟩, hzero⟩

end Generic

/-! ### The crossing pairs of the `I/4` family -/

/-- The two sites of the crossing pair in row `h`. -/
def i4Pair (H : ℕ) (h : Fin H) : Finset (Fin (4 * H)) := {i4Vertex H h 1, i4Vertex H h 2}

lemma mem_i4Pair {H : ℕ} {h : Fin H} {q : Fin (4 * H)} :
    q ∈ i4Pair H h ↔ q = i4Vertex H h 1 ∨ q = i4Vertex H h 2 := by
  simp [i4Pair]

lemma i4Vertex_ne {H : ℕ} {h : Fin H} {w w' : Fin 4} (hwv : w.val ≠ w'.val) :
    i4Vertex H h w ≠ i4Vertex H h w' := by
  intro hc
  apply hwv
  have hv := congrArg (fun v : Fin (4 * H) => v.val) hc
  simp only [i4Vertex_val] at hv
  omega

lemma i4Pair_card (H : ℕ) (h : Fin H) : (i4Pair H h).card = 2 := by
  have hne : i4Vertex H h 1 ∉ ({i4Vertex H h 2} : Finset (Fin (4 * H))) := by
    simp [i4Vertex_ne (w := (1 : Fin 4)) (w' := (2 : Fin 4)) (by decide)]
  rw [i4Pair, Finset.card_insert_of_notMem hne, Finset.card_singleton]

/-- The value of a vertex adjacent to `(h, w)`. -/
lemma i4_adjacent_val {H : ℕ} {h : Fin H} {w : Fin 4} {t : Fin (4 * H)}
    (hadj : GraphAdj (i4Edges H) (i4Vertex H h w) t) :
    t.val + 1 = 4 * h.val + w.val ∨ t.val + 4 = 4 * h.val + w.val ∨
      t.val = 4 * h.val + w.val + 1 ∨ t.val = 4 * h.val + w.val + 4 := by
  unfold GraphAdj at hadj
  simp only [mem_i4Edges, i4Vertex_val] at hadj
  omega

/-- **No vertex is adjacent to both sites of a crossing pair.** The two sites lie in columns 1
and 2, and each of their neighbours lies in a single one of the other columns. -/
lemma i4_no_common_neighbor {H : ℕ} {h : Fin H} {t : Fin (4 * H)}
    (h1 : GraphAdj (i4Edges H) (i4Vertex H h 1) t)
    (h2 : GraphAdj (i4Edges H) (i4Vertex H h 2) t) : False := by
  have e1 : (1 : Fin 4).val = 1 := by decide
  have e2 : (2 : Fin 4).val = 2 := by decide
  have v1 := i4_adjacent_val h1
  have v2 := i4_adjacent_val h2
  rw [e1] at v1
  rw [e2] at v2
  omega

private theorem i4_edges_eq_of_endpoints {H : ℕ} {S : Finset (Fin (4 * H))}
    {e e' : Fin (4 * H) × Fin (4 * H)}
    (he : e ∈ crossingEdgeSet (i4Edges H) S) (he' : e' ∈ crossingEdgeSet (i4Edges H) S)
    (hsame : inOf S e = inOf S e') (hout : outOf S e = outOf S e') : e = e' := by
  let t := outOf S e
  have ho : outOf S e = t := rfl
  have ho' : outOf S e' = t := hout.symm
  have he2 : e = (inOf S e, t) ∨ e = (t, inOf S e) := by
    have hm := mem_crossing_eq_or he
    rw [ho] at hm
    exact hm
  have he2' : e' = (inOf S e', t) ∨ e' = (t, inOf S e') := by
    have hm := mem_crossing_eq_or he'
    rw [ho'] at hm
    exact hm
  rw [← hsame] at he2'
  rcases he2 with he2 | he2 <;> rcases he2' with he2' | he2'
  · rw [he2, he2']
  · rw [he2] at he
    rw [he2'] at he'
    exact (i4Edges_oriented H _ _ (mem_crossingEdgeSet.mp he).1 (mem_crossingEdgeSet.mp he').1).elim
  · rw [he2] at he
    rw [he2'] at he'
    exact (i4Edges_oriented H _ _ (mem_crossingEdgeSet.mp he').1 (mem_crossingEdgeSet.mp he).1).elim
  · rw [he2, he2']

/-- **No two crossing edges of a crossing pair share an outside endpoint.** -/
lemma i4Pair_outOf_injective {H : ℕ} {h : Fin H} {t : Fin (4 * H)} (_ht : t ∉ i4Pair H h)
    {e e' : Fin (4 * H) × Fin (4 * H)} (he : e ∈ crossingEdgeSet (i4Edges H) (i4Pair H h))
    (he' : e' ∈ crossingEdgeSet (i4Edges H) (i4Pair H h))
    (ho : outOf (i4Pair H h) e = t) (ho' : outOf (i4Pair H h) e' = t) : e = e' := by
  classical
  have hadj : GraphAdj (i4Edges H) (inOf (i4Pair H h) e) t := by
    rw [← ho]
    exact adj_of_mem_crossing he
  have hadj' : GraphAdj (i4Edges H) (inOf (i4Pair H h) e') t := by
    rw [← ho']
    exact adj_of_mem_crossing he'
  have hsame : inOf (i4Pair H h) e = inOf (i4Pair H h) e' := by
    rcases mem_i4Pair.mp (inOf_mem he) with hw | hw
    · rw [hw] at hadj
      rcases mem_i4Pair.mp (inOf_mem he') with hw' | hw'
      · exact hw.trans hw'.symm
      · rw [hw'] at hadj'
        exact absurd (i4_no_common_neighbor hadj hadj') (by simp)
    · rw [hw] at hadj
      rcases mem_i4Pair.mp (inOf_mem he') with hw' | hw'
      · rw [hw'] at hadj'
        exact absurd (i4_no_common_neighbor hadj' hadj) (by simp)
      · exact hw.trans hw'.symm
  exact i4_edges_eq_of_endpoints he he' hsame (ho.trans ho'.symm)

/-- **Every site of a crossing pair has a neighbour outside the pair.** -/
lemma i4Pair_neighbour {H : ℕ} {h : Fin H} {w : Fin (4 * H)} (hw : w ∈ i4Pair H h) :
    ∃ t, (t ∉ i4Pair H h ∧ ((w, t) ∈ i4Edges H ∨ (t, w) ∈ i4Edges H)) := by
  have hne0 : i4Vertex H h (0 : Fin 4) ≠ i4Vertex H h (1 : Fin 4) := i4Vertex_ne (by decide)
  have hne02 : i4Vertex H h (0 : Fin 4) ≠ i4Vertex H h (2 : Fin 4) := i4Vertex_ne (by decide)
  have hne31 : i4Vertex H h (3 : Fin 4) ≠ i4Vertex H h (1 : Fin 4) := i4Vertex_ne (by decide)
  have hne32 : i4Vertex H h (3 : Fin 4) ≠ i4Vertex H h (2 : Fin 4) := i4Vertex_ne (by decide)
  rcases mem_i4Pair.mp hw with rfl | rfl
  · refine ⟨i4Vertex H h (0 : Fin 4), ?_, Or.inr ?_⟩
    · simp only [mem_i4Pair, not_or]
      exact ⟨hne0, hne02⟩
    · exact i4HorizPair_mem h (0 : Fin 4) (by decide)
  · refine ⟨i4Vertex H h (3 : Fin 4), ?_, Or.inl ?_⟩
    · simp only [mem_i4Pair, not_or]
      exact ⟨hne31, hne32⟩
    · exact i4HorizPair_mem h (2 : Fin 4) (by decide)

/-- **`P38-4`, two-point marginal: every crossing pair of the `I/4` family has reduced state
`I / 4`.** -/
theorem rho_i4Family_crossingPair {H : ℕ} {h : Fin H} (a b : ↥(i4Pair H h) → Bool) :
    rho (graphState (i4Edges H)) (i4Pair H h) a b = if a = b then ((1 / 4 : ℝ) : ℂ) else 0 := by
  refine rho_graphState_pair _ _ (i4Pair_card H h)
    (fun _t ht _e he _e' he' ho ho' => i4Pair_outOf_injective ht he he' ho ho')
    (fun w hw => i4Pair_neighbour hw) a b

/-- The matrix form of `rho_i4Family_crossingPair`: the reduced state is `I / 4`. -/
theorem rho_i4Family_crossingPair_eq_smul_one {H : ℕ} {h : Fin H} :
    rho (graphState (i4Edges H)) (i4Pair H h) = ((1 / 4 : ℝ) : ℂ) • 1 := by
  classical
  ext a b
  rw [rho_i4Family_crossingPair]
  simp [Matrix.smul_apply, Matrix.one_apply]

/-- The horizontal neighbour obtained by swapping columns 0 and 1, or columns 2 and 3. -/
private def i4Mate {H : ℕ} (q : Fin (4 * H)) : Fin (4 * H) :=
  if h : q.val % 2 = 0 then ⟨q.val + 1, by have := q.isLt; omega⟩
  else ⟨q.val - 1, by have := q.isLt; omega⟩

private theorem i4Mate_columns {H : ℕ} (q : Fin (4 * H)) :
    (q.val % 4 = 0 ∧ (i4Mate q).val % 4 = 1) ∨
    (q.val % 4 = 1 ∧ (i4Mate q).val % 4 = 0) ∨
    (q.val % 4 = 2 ∧ (i4Mate q).val % 4 = 3) ∨
    (q.val % 4 = 3 ∧ (i4Mate q).val % 4 = 2) := by
  by_cases h : q.val % 2 = 0
  · simp only [i4Mate, dite_eq_left h]
    omega
  · simp only [i4Mate, dite_eq_right h]
    omega

private theorem i4Mate_adjacent {H : ℕ} (q : Fin (4 * H)) :
    GraphAdj (i4Edges H) q (i4Mate q) := by
  unfold GraphAdj
  simp only [mem_i4Edges]
  by_cases h : q.val % 2 = 0
  · simp only [i4Mate, dite_eq_left h]
    left
    right
    exact ⟨trivial, by omega⟩
  · simp only [i4Mate, dite_eq_right h]
    right
    right
    exact ⟨by omega, by omega⟩

private theorem i4_adjacent_columns {H : ℕ} {q t : Fin (4 * H)}
    (h : GraphAdj (i4Edges H) q t) :
    t.val % 4 = q.val % 4 ∨ t.val % 4 + 1 = q.val % 4 ∨
      t.val % 4 = q.val % 4 + 1 := by
  unfold GraphAdj at h
  simp only [mem_i4Edges] at h
  omega

/-- If the assignments disagree at precisely one neighbour of the exterior site, its factors
sum to zero. Equal assignments at other neighbours need not be excluded from the graph. -/
private theorem i4_cancel_at_site {H : ℕ} (S : Finset (Fin (4 * H))) (a b : ↥S → Bool)
    (w : ↥S) (t : Fin (4 * H)) (outside : t ∉ S) (differs : a w ≠ b w)
    (adjacent : GraphAdj (i4Edges H) w t)
    (agrees : ∀ z : ↥S, z ≠ w → GraphAdj (i4Edges H) z t → a z = b z) :
    (∑ β : Bool, vertFactor (i4Edges H) S a b t β) = 0 := by
  classical
  unfold GraphAdj at adjacent
  obtain ⟨edge, edgeMem, edgeInside, edgeOutside⟩ :
      ∃ e ∈ crossingEdgeSet (i4Edges H) S, inOf S e = (w : Fin (4 * H)) ∧ outOf S e = t := by
    rcases adjacent with h | h
    · exact ⟨(w, t), mem_crossingEdgeSet_of_mem_left w.2 outside h, inOf_left w.2, outOf_left w.2⟩
    · exact ⟨(t, w), mem_crossingEdgeSet_of_mem_right w.2 outside h, inOf_right outside,
        outOf_right outside⟩
  have edgeSelected : edge ∈ (crossingEdgeSet (i4Edges H) S).filter (fun e => outOf S e = t) :=
    Finset.mem_filter.mpr ⟨edgeMem, edgeOutside⟩
  have edgeFactor : crossFactor S a b true edge = -1 := by
    unfold crossFactor
    rw [edgeInside, dite_eq_left w.2]
    simp only [and_true]
    cases ha : a w <;> cases hb : b w <;> simp_all
  have others : ∀ e ∈ (crossingEdgeSet (i4Edges H) S).filter (fun e => outOf S e = t),
      e ≠ edge → crossFactor S a b true e = 1 := by
    intro e he hne
    obtain ⟨mem, ht⟩ := Finset.mem_filter.mp he
    let z : ↥S := ⟨inOf S e, inOf_mem mem⟩
    have different : z ≠ w := by
      intro eq
      apply hne
      exact i4_edges_eq_of_endpoints mem edgeMem
        ((congrArg Subtype.val eq).trans edgeInside.symm) (ht.trans edgeOutside.symm)
    have adj : GraphAdj (i4Edges H) z t := by
      rw [← ht]
      exact adj_of_mem_crossing mem
    have same := agrees z different adj
    unfold crossFactor
    rw [dite_eq_left (inOf_mem mem)]
    change ((if a z = true ∧ true = true then (-1 : ℂ) else 1) *
      (if b z = true ∧ true = true then (-1 : ℂ) else 1)) = 1
    rw [same]
    split_ifs <;> norm_num
  have atTrue : vertFactor (i4Edges H) S a b t true = -1 := by
    unfold vertFactor
    rw [Finset.prod_eq_single edge others (fun h => (h edgeSelected).elim), edgeFactor]
  rw [sum_Bool, vertFactor_eq_one (fun e _ => crossFactor_false S a b e), atTrue]
  ring

/-- Any two vertices on opposite sides of the four-column cut have marginal \(I/4\).
The pair may share an exterior neighbour; the differing assignments still have an
exterior site with odd phase. -/
theorem rho_pair_i4Family (H : ℕ) (u v : Fin (4 * H)) (hu : u ∈ i4Cut H)
    (hv : v ∉ i4Cut H) :
    rho (graphState (i4Edges H)) {u, v} = (1 / 4 : ℂ) • 1 := by
  classical
  let S : Finset (Fin (4 * H)) := {u, v}
  let left : ↥S := ⟨u, by simp [S]⟩
  let right : ↥S := ⟨v, by simp [S]⟩
  have huCol := mem_i4Cut.mp hu
  have hvCol : ¬ v.val % 4 < 2 := fun h => hv (mem_i4Cut.mpr h)
  have uv : u ≠ v := fun h => hv (h ▸ hu)
  have card : S.card = 2 := Finset.card_pair uv
  have mateU := i4Mate_columns u
  have mateV := i4Mate_columns v
  have outsideU : i4Mate u ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro eq <;> have vals := congrArg Fin.val eq <;> omega
  have outsideV : i4Mate v ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro eq <;> have vals := congrArg Fin.val eq <;> omega
  have opposite {z : ↥S} : z = left ∨ z = right := by
    have h : z.val = u ∨ z.val = v := by
      simpa only [S, Finset.mem_insert, Finset.mem_singleton] using z.2
    exact h.imp Subtype.ext Subtype.ext
  ext a b
  have entry := rho_graphState_pair_of_cancelled (i4Edges H) S card a b (by
    intro hab
    by_cases ul : a left = b left
    · have vd : a right ≠ b right := by
        intro vr
        apply hab
        funext z
        rcases opposite (z := z) with rfl | rfl
        · exact ul
        · exact vr
      exact ⟨⟨i4Mate v, mem_complFilter.mpr outsideV⟩,
        i4_cancel_at_site S a b right (i4Mate v) outsideV vd (i4Mate_adjacent v)
          (fun z h _ => by
            rcases opposite (z := z) with rfl | rfl
            · exact ul
            · exact (h rfl).elim)⟩
    by_cases vr : a right = b right
    · exact ⟨⟨i4Mate u, mem_complFilter.mpr outsideU⟩,
        i4_cancel_at_site S a b left (i4Mate u) outsideU ul (i4Mate_adjacent u)
          (fun z h _ => by
            rcases opposite (z := z) with rfl | rfl
            · exact (h rfl).elim
            · exact vr)⟩
    by_cases one : u.val % 4 = 1
    · exact ⟨⟨i4Mate u, mem_complFilter.mpr outsideU⟩,
        i4_cancel_at_site S a b left (i4Mate u) outsideU ul (i4Mate_adjacent u)
          (fun z h adj => by
            rcases opposite (z := z) with rfl | rfl
            · exact (h rfl).elim
            · change GraphAdj (i4Edges H) v (i4Mate u) at adj
              have cols := i4_adjacent_columns adj
              exfalso
              omega)⟩
    · exact ⟨⟨i4Mate v, mem_complFilter.mpr outsideV⟩,
        i4_cancel_at_site S a b right (i4Mate v) outsideV vr (i4Mate_adjacent v)
          (fun z h adj => by
            rcases opposite (z := z) with rfl | rfl
            · change GraphAdj (i4Edges H) u (i4Mate v) at adj
              have cols := i4_adjacent_columns adj
              exfalso
              omega
            · exact (h rfl).elim)⟩)
  change rho (graphState (i4Edges H)) S a b = _
  rw [entry]
  simp [Matrix.smul_apply, Matrix.one_apply, Complex.ofReal_div]

end

end QuantumComplexityTheory.Shallow2DBoundary
