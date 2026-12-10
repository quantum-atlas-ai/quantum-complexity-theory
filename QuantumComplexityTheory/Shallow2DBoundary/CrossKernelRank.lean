/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.GraphStateCutMatrix
import QuantumComplexityTheory.Shallow2DBoundary.CharacterRank

set_option autoImplicit false

/-!

# shallow-2d formalization: the rank of the crossing kernel

This file is **infrastructure** for the graph-state line of the shallow-2d
formalization (`T9.24` in the research notes).  It closes
the *last* algebraic step left open by `GraphStateCutMatrix.lean`: identifying the
crossing kernel `crossKernel G S` with the `F₂` character matrix of
`CharacterRank.lean`, and deducing that its rank is the size of the image of the
crossing map.

* §1 encodes `Bool` into `ZMod 2`, defines the bipartite adjacency
  `bipAdj G S : ↥S → ↥Sᶜ → ZMod 2` and the crossing map
  `crossMap G S : (↥Sᶜ → Bool) → (↥S → ZMod 2)`.
* §2 proves the pointwise identity
  `crossPhase G S a b = f2Char (crossMap G S b) (fun i => boolToF2 (a i))`.
* §3 proves `(crossKernel G S).rank = (univ.image (crossMap G S)).card`.

**Hypothesis on the graph.**  The identities below assume
`hG : ∀ i j, (i, j) ∈ G → (j, i) ∉ G`, i.e. that the finite edge set `G` stores
*one orientation* of every undirected edge.  This is the Lean encoding of a simple
undirected graph used here; it is genuinely needed.  `crossPhase` multiplies one
factor per *oriented* edge of `G ∩ crossingEdgeSet`, whereas the disjunctive
`bipAdj` counts an underlying edge once.  If both `(i, j)` and `(j, i)` lie in `G`
for a crossing pair, then `crossPhase` gains the factor
`(-1)^{a_i b_j} · (-1)^{a_i b_j} = 1` while `bipAdj i j = 1`, so the pointwise
identity fails.  `hG` also excludes loops.

**Boundary.**  This file does **not** identify the image size with
`2 ^ rank_F₂ Γ[S, Sᶜ]` for a matrix `Γ` written down from `G`; it only proves
that the crossing-kernel rank is the number of distinct vectors in the image of
`crossMap`.  It therefore does not claim `T9.24` or any inventory row.

A companion note, `CrossKernelRank.README.md` in this directory, records the
statements, the proof strategy and the remaining gap towards `T9.24`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped Matrix BigOperators

variable {n : ℕ}

/-! ## 1. Boolean/F₂ conversion, the bipartite adjacency and the crossing map -/

/-- The Boolean-to-`F₂` conversion, `false ↦ 0`, `true ↦ 1`. -/
def boolToF2 (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] lemma boolToF2_false : boolToF2 false = 0 := rfl

@[simp] lemma boolToF2_true : boolToF2 true = 1 := rfl

lemma boolToF2_injective : Function.Injective boolToF2 := by
  intro a b h
  cases a <;> cases b <;> simp_all [boolToF2]

/-- Every element of `ZMod 2` is `0` or `1`. -/
private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h : x.val < 2 := ZMod.val_lt x
  have h01 : x.val = 0 ∨ x.val = 1 := by omega
  rcases h01 with h0 | h1
  · exact Or.inl ((ZMod.val_eq_zero x).mp h0)
  · exact Or.inr ((ZMod.val_eq_one (by norm_num) x).mp h1)

/-- Boolean equivalence between `Bool` and `ZMod 2`. -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun := boolToF2
  invFun := fun x => decide (x = 1)
  left_inv := by
    intro b
    cases b <;> simp [boolToF2]
  right_inv := by
    intro x
    rcases zmod2_eq_zero_or_one x with h | h <;> simp [boolToF2, h]

/-- Pointwise conversion of an `S`-side bit assignment into an `F₂`-valued vector. -/
def assignEquiv (S : Finset (Fin n)) : (↥S → Bool) ≃ (↥S → ZMod 2) :=
  Equiv.piCongrRight (fun _ => boolEquivZMod2)

@[simp] lemma assignEquiv_apply (S : Finset (Fin n)) (a : ↥S → Bool) (i : ↥S) :
    assignEquiv S a i = boolToF2 (a i) := rfl

/-- The `F₂`-valued bipartite adjacency matrix of the cut `S | Sᶜ`: an entry is `1`
whenever the underlying undirected edge appears in `G` in either orientation. -/
def bipAdj (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    ↥S → ComplIndex S → ZMod 2 :=
  fun i j => if (i.1, j.1) ∈ G ∨ (j.1, i.1) ∈ G then 1 else 0

/-- The crossing map: apply the bipartite adjacency to a `Bool`-valued assignment
on the `Sᶜ` side. -/
def crossMap (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (b : ComplIndex S → Bool) : ↥S → ZMod 2 :=
  fun i => ∑ j : ComplIndex S, bipAdj G S i j * boolToF2 (b j)

/-- Under the "one orientation per edge" hypothesis, `bipAdj` is the `F₂` sum of
the two orientation indicators. -/
lemma bipAdj_eq_add (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (hG : ∀ i j, (i, j) ∈ G → (j, i) ∉ G) (i : ↥S) (j : ComplIndex S) :
    bipAdj G S i j =
      (if (i.1, j.1) ∈ G then (1 : ZMod 2) else 0) +
        (if (j.1, i.1) ∈ G then (1 : ZMod 2) else 0) := by
  unfold bipAdj
  by_cases h1 : (i.1, j.1) ∈ G
  · have h2 : (j.1, i.1) ∉ G := hG i.1 j.1 h1
    simp [h1, h2]
  · by_cases h2 : (j.1, i.1) ∈ G
    · simp [h1, h2]
    · simp [h1, h2]

/-! ## 2. The crossing phase as an `F₂` character -/

/-- The `0/1` exponent of the crossing-edge factor in the `CZ` phase. -/
def crossEdgeExp (S : Finset (Fin n)) (a : ↥S → Bool) (b : ComplIndex S → Bool)
    (e : Fin n × Fin n) : ℕ :=
  if glueBits S a b e.1 = true ∧ glueBits S a b e.2 = true then 1 else 0

/-- The `crossPhase` product, written as a product of powers of `-1`. -/
lemma crossPhase_eq_prod_pow (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    crossPhase G S a b =
      ∏ e ∈ crossingEdgeSet G S, ((-1 : ℂ) ^ crossEdgeExp S a b e) := by
  unfold crossPhase crossEdgeExp
  rw [← Finset.prod_coe_sort (s := crossingEdgeSet G S)]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  split <;> simp

/-- The crossing phase as a single power of `-1`. -/
lemma crossPhase_eq_pow_sum (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    crossPhase G S a b =
      (-1 : ℂ) ^ (∑ e ∈ crossingEdgeSet G S, crossEdgeExp S a b e) := by
  rw [crossPhase_eq_prod_pow]
  exact Finset.prod_pow_eq_pow_sum (crossingEdgeSet G S) (crossEdgeExp S a b) (-1)

/-- A `Bool` conjunction indicator is the product of the `F₂` encodings. -/
lemma indicator_and_eq_mul (p q : Bool) :
    (if p = true ∧ q = true then (1 : ZMod 2) else 0) = boolToF2 p * boolToF2 q := by
  cases p <;> cases q <;> simp [boolToF2]

/-! ### Reindexing the crossing-edge sums by the underlying pair -/

/-- Summing over the `S → Sᶜ`-oriented edges of `G` is the same as summing over the
underlying pairs `(i, j) ∈ ↥S × ↥Sᶜ` with `(i, j) ∈ G`. -/
lemma sum_filter_forward (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (f : Fin n → Fin n → ZMod 2) :
    (∑ e ∈ G.filter (fun e : Fin n × Fin n => e.1 ∈ S ∧ e.2 ∉ S), f e.1 e.2)
      = ∑ i : ↥S, ∑ j : ComplIndex S,
          (if (i.1, j.1) ∈ G then f i.1 j.1 else 0) := by
  classical
  let A : Finset (Fin n × Fin n) := G.filter (fun e => e.1 ∈ S ∧ e.2 ∉ S)
  let Q : Finset (↥S × ComplIndex S) :=
    Finset.univ.filter (fun p => (p.1.1, p.2.1) ∈ G)
  have h := Finset.sum_bij'
    (s := A) (t := Q)
    (f := fun e : Fin n × Fin n => f e.1 e.2)
    (g := fun p : ↥S × ComplIndex S => f p.1.1 p.2.1)
    (fun e he => (⟨e.1, (Finset.mem_filter.mp he).2.1⟩,
                  ⟨e.2, mem_complFilter.mpr (Finset.mem_filter.mp he).2.2⟩))
    (fun p _ => (p.1.1, p.2.1))
    (by
      intro e he
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp he).1)
    (by
      intro p hp
      simp only [A, Finset.mem_filter]
      refine ⟨?_, p.1.2, mem_complFilter.mp p.2.2⟩
      simpa only [Q, Finset.mem_filter, Finset.mem_univ, true_and] using hp)
    (by intro e he; rfl)
    (by intro p hp; simp)
    (by intro e he; rfl)
  rw [h, Finset.sum_filter, Fintype.sum_prod_type]

/-- Summing over the `Sᶜ → S`-oriented edges of `G` is the same as summing over the
underlying pairs `(i, j) ∈ ↥S × ↥Sᶜ` with `(j, i) ∈ G`. -/
lemma sum_filter_backward (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (f : Fin n → Fin n → ZMod 2) :
    (∑ e ∈ G.filter (fun e : Fin n × Fin n => e.1 ∉ S ∧ e.2 ∈ S), f e.1 e.2)
      = ∑ i : ↥S, ∑ j : ComplIndex S,
          (if (j.1, i.1) ∈ G then f j.1 i.1 else 0) := by
  classical
  let A : Finset (Fin n × Fin n) := G.filter (fun e => e.1 ∉ S ∧ e.2 ∈ S)
  let Q : Finset (↥S × ComplIndex S) :=
    Finset.univ.filter (fun p => (p.2.1, p.1.1) ∈ G)
  have h := Finset.sum_bij'
    (s := A) (t := Q)
    (f := fun e : Fin n × Fin n => f e.1 e.2)
    (g := fun p : ↥S × ComplIndex S => f p.2.1 p.1.1)
    (fun e he => (⟨e.2, (Finset.mem_filter.mp he).2.2⟩,
                  ⟨e.1, mem_complFilter.mpr (Finset.mem_filter.mp he).2.1⟩))
    (fun p _ => (p.2.1, p.1.1))
    (by
      intro e he
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp he).1)
    (by
      intro p hp
      simp only [A, Finset.mem_filter]
      refine ⟨?_, mem_complFilter.mp p.2.2, p.1.2⟩
      simpa only [Q, Finset.mem_filter, Finset.mem_univ, true_and] using hp)
    (by intro e he; rfl)
    (by intro p hp; simp)
    (by intro e he; rfl)
  rw [h, Finset.sum_filter, Fintype.sum_prod_type]

/-- The crossing edge set is the disjoint union of the two orientations. -/
lemma crossingEdgeSet_eq_union (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    crossingEdgeSet G S =
      G.filter (fun e : Fin n × Fin n => e.1 ∈ S ∧ e.2 ∉ S) ∪
        G.filter (fun e : Fin n × Fin n => e.1 ∉ S ∧ e.2 ∈ S) := by
  ext e
  simp only [mem_crossingEdgeSet, Finset.mem_union, Finset.mem_filter]
  tauto

lemma disjoint_forward_backward (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    Disjoint (G.filter (fun e : Fin n × Fin n => e.1 ∈ S ∧ e.2 ∉ S))
      (G.filter (fun e : Fin n × Fin n => e.1 ∉ S ∧ e.2 ∈ S)) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [Finset.mem_filter] at h1 h2
  exact h2.2.1 h1.2.1

/-- The sum of the crossing exponents over the `S → Sᶜ` edges. -/
lemma sum_forward_exp (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    (∑ e ∈ G.filter (fun e : Fin n × Fin n => e.1 ∈ S ∧ e.2 ∉ S),
        (crossEdgeExp S a b e : ZMod 2))
      = ∑ i : ↥S, ∑ j : ComplIndex S,
          (if (i.1, j.1) ∈ G then boolToF2 (a i) * boolToF2 (b j) else 0) := by
  have hglue : (∑ e ∈ G.filter (fun e : Fin n × Fin n => e.1 ∈ S ∧ e.2 ∉ S),
        (crossEdgeExp S a b e : ZMod 2))
      = ∑ e ∈ G.filter (fun e : Fin n × Fin n => e.1 ∈ S ∧ e.2 ∉ S),
          (boolToF2 (glueBits S a b e.1) * boolToF2 (glueBits S a b e.2)) := by
    refine Finset.sum_congr rfl (fun e he => ?_)
    unfold crossEdgeExp
    rw [glueBits_of_mem (Finset.mem_filter.mp he).2.1,
      glueBits_of_not_mem (Finset.mem_filter.mp he).2.2]
    push_cast
    exact indicator_and_eq_mul _ _
  rw [hglue, sum_filter_forward G S
    (fun x y => boolToF2 (glueBits S a b x) * boolToF2 (glueBits S a b y))]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases h : (i.1, j.1) ∈ G
  · simp [h]
    rw [glueBits_of_mem i.2, glueBits_of_not_mem (mem_complFilter.mp j.2)]
  · simp [h]

/-- The sum of the crossing exponents over the `Sᶜ → S` edges. -/
lemma sum_backward_exp (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    (∑ e ∈ G.filter (fun e : Fin n × Fin n => e.1 ∉ S ∧ e.2 ∈ S),
        (crossEdgeExp S a b e : ZMod 2))
      = ∑ i : ↥S, ∑ j : ComplIndex S,
          (if (j.1, i.1) ∈ G then boolToF2 (b j) * boolToF2 (a i) else 0) := by
  have hglue : (∑ e ∈ G.filter (fun e : Fin n × Fin n => e.1 ∉ S ∧ e.2 ∈ S),
        (crossEdgeExp S a b e : ZMod 2))
      = ∑ e ∈ G.filter (fun e : Fin n × Fin n => e.1 ∉ S ∧ e.2 ∈ S),
          (boolToF2 (glueBits S a b e.1) * boolToF2 (glueBits S a b e.2)) := by
    refine Finset.sum_congr rfl (fun e he => ?_)
    unfold crossEdgeExp
    rw [glueBits_of_not_mem (Finset.mem_filter.mp he).2.1,
      glueBits_of_mem (Finset.mem_filter.mp he).2.2]
    push_cast
    exact indicator_and_eq_mul _ _
  rw [hglue, sum_filter_backward G S
    (fun x y => boolToF2 (glueBits S a b x) * boolToF2 (glueBits S a b y))]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases h : (j.1, i.1) ∈ G
  · simp [h]
    rw [glueBits_of_not_mem (mem_complFilter.mp j.2), glueBits_of_mem i.2]
  · simp [h]

/-- The crossing exponents, summed over all crossing edges, as the two oriented
`G`-edge sums over the pair type `↥S × ↥Sᶜ`. -/
lemma sum_crossing_exp (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    (∑ e ∈ crossingEdgeSet G S, (crossEdgeExp S a b e : ZMod 2))
      = ∑ i : ↥S, ∑ j : ComplIndex S,
          ((if (i.1, j.1) ∈ G then (1 : ZMod 2) else 0) * boolToF2 (a i) *
              boolToF2 (b j) +
            (if (j.1, i.1) ∈ G then (1 : ZMod 2) else 0) * boolToF2 (b j) *
              boolToF2 (a i)) := by
  rw [crossingEdgeSet_eq_union, Finset.sum_union (disjoint_forward_backward G S),
    sum_forward_exp, sum_backward_exp]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h1 : (i.1, j.1) ∈ G <;> by_cases h2 : (j.1, i.1) ∈ G <;>
    simp [h1, h2]

/-- The same sum written with `bipAdj`, under the one-orientation hypothesis. -/
lemma sum_crossing_exp_bipAdj (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (hG : ∀ i j, (i, j) ∈ G → (j, i) ∉ G)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    (∑ e ∈ crossingEdgeSet G S, (crossEdgeExp S a b e : ZMod 2))
      = ∑ i : ↥S, ∑ j : ComplIndex S,
          bipAdj G S i j * boolToF2 (b j) * boolToF2 (a i) := by
  rw [sum_crossing_exp]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [bipAdj_eq_add G S hG i j]
  ring

/-- **The crossing phase is an `F₂` character of the crossing map.** -/
theorem crossPhase_eq_f2Char (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (hG : ∀ i j, (i, j) ∈ G → (j, i) ∉ G)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    crossPhase G S a b = f2Char (crossMap G S b) (fun i => boolToF2 (a i)) := by
  rw [crossPhase_eq_pow_sum]
  set N : ℕ := ∑ e ∈ crossingEdgeSet G S, crossEdgeExp S a b e
  have hN : (-1 : ℂ) ^ N = (-1 : ℂ) ^ ((N : ZMod 2)).val := by
    rw [ZMod.val_natCast, neg_one_pow_mod_two]
  rw [hN]
  have hNcast : ((N : ZMod 2)) =
      ∑ e ∈ crossingEdgeSet G S, (crossEdgeExp S a b e : ZMod 2) := by
    rw [Nat.cast_sum]
  have hdot : (∑ i : ↥S, ∑ j : ComplIndex S,
        bipAdj G S i j * boolToF2 (b j) * boolToF2 (a i))
      = f2Dot (crossMap G S b) (fun i => boolToF2 (a i)) := by
    unfold f2Dot crossMap
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
  rw [hNcast, sum_crossing_exp_bipAdj G S hG, hdot]
  rfl

/-! ## 3. The rank of the crossing kernel is the size of the image of `crossMap` -/

/-- The scalar `(√(2^n))⁻¹` multiplying `crossPhase` in `crossKernel` is nonzero. -/
lemma sqrt_inv_ne_zero {n : ℕ} : (((Real.sqrt ((2 : ℝ) ^ n) : ℝ)) : ℂ)⁻¹ ≠ 0 := by
  refine inv_ne_zero ?_
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))

/-- **The rank of the crossing kernel is the number of distinct crossing vectors.**
The kernel is a nonzero scalar times the `F₂` character matrix of `crossMap`, and
the character matrix has rank equal to the cardinality of the image of its family
(`rank_charMatrix`). -/
theorem rank_crossKernel_eq_image_card (G : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) (hG : ∀ i j, (i, j) ∈ G → (j, i) ∉ G) :
    (crossKernel G S).rank = (Finset.univ.image (crossMap G S)).card := by
  classical
  set c : ℂ := (((Real.sqrt ((2 : ℝ) ^ n) : ℝ)) : ℂ)⁻¹ with hc_def
  set M : Matrix (↥S → Bool) (ComplIndex S → Bool) ℂ :=
    fun a b => crossPhase G S a b with hM_def
  have hK : crossKernel G S = c • M := by
    ext a b
    rfl
  rw [hK, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (sqrt_inv_ne_zero (n := n)))]
  set A : (ComplIndex S → Bool) → (↥S → ZMod 2) := fun b => crossMap G S b with hA_def
  have hsub : M = (charMatrix A).submatrix (assignEquiv S) (Equiv.refl _) := by
    ext a b
    rw [Matrix.submatrix_apply]
    show crossPhase G S a b = f2Char (crossMap G S b) (assignEquiv S a)
    rw [crossPhase_eq_f2Char G S hG]
    rfl
  rw [hsub, Matrix.rank_submatrix, rank_charMatrix, hA_def]

end

end QuantumComplexityTheory.Shallow2DBoundary
