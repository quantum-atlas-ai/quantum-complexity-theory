/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.CircuitOverRing
import QuantumComplexityTheory.Shallow2DBoundary.GenericPromiseAlgorithm
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The locality hypothesis for the brickwork polynomial family

`GenericPointDecision.lean` assumes, for a polynomial cut-matrix family `B`, that on every cut that no
edge crosses the evaluated matrix has rank at most one (`hloc`).  For the family `cutFamily` of
`CircuitOverRing.lean` this is proved here: if no edge of a `CZ` layer crosses `S`, the one-qubit gates
and the `CZ` layers preserve the factorisation of the state across `S`, the initial state factorises, so
the output is a product state across `S` and its cut matrix has rank at most one.

Definitions: `productStateR` (`productState` of `Basic.lean` over a ring).  Main results:
`applyOne_productStateR_of_mem`, `applyOne_productStateR_of_notMem`,
`applyAllOnes_productStateR`, `applyCZLayerR_productStateR`, `brickworkR_productStateR`,
`cutMatrixR_brickworkR_le_one`, and for the polynomial family
`rank_polyMat_cutFamily_le_one_of_not_crosses`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.BrickworkFactorization

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.CutMatrixEmbedding
open QuantumComplexityTheory.Shallow2DBoundary.CircuitOverRing
open QuantumComplexityTheory.Shallow2DBoundary.RankOneMeasureZero
open QuantumComplexityTheory.Shallow2DBoundary.GenericPromiseAlgorithm

noncomputable section

variable {n : ℕ} {R : Type*} [CommRing R]

/-! ### Product states across a cut -/

/-- Product state across the cut `S ∣ Sᶜ`, over any commutative ring. -/
def productStateR (S : Finset (Fin n)) (u : (S → Bool) → R) (v : (CutCompl S → Bool) → R) : BitString n → R :=
  fun x => u (fun q => x (q : Fin n)) * v (fun q => x (q : Fin n))

/-- The assignment on `S` read from a bit string. -/
def restrictIn (S : Finset (Fin n)) (x : BitString n) : S → Bool := fun q => x (q : Fin n)

/-- The assignment outside `S` read from a bit string. -/
def restrictOut (S : Finset (Fin n)) (x : BitString n) : CutCompl S → Bool := fun q => x (q : Fin n)

lemma restrictIn_apply (S : Finset (Fin n)) (x : BitString n) (q : Fin n) (h : q ∈ S) :
    restrictIn S x ⟨q, h⟩ = x q := rfl

lemma restrictOut_apply (S : Finset (Fin n)) (x : BitString n) (q : Fin n) (h : q ∈ CutCompl S) :
    restrictOut S x ⟨q, h⟩ = x q := rfl

/-- The cut matrix of a product state is `u vᵀ`. -/
lemma cutMatrixR_productStateR (S : Finset (Fin n)) (u : (S → Bool) → R) (v : (CutCompl S → Bool) → R) :
    cutMatrixR (productStateR S u v) S = Matrix.vecMulVec u v := by
  funext a b
  simp only [cutMatrixR, productStateR, Matrix.vecMulVec_apply]
  have hleft : (fun q : ↥S => (fun q : Fin n =>
      if h : q ∈ S then a ⟨q, h⟩ else b ⟨q, mem_cutCompl h⟩) (q : Fin n)) = a := by
    funext q
    exact dite_eq_left q.2
  have hright : (fun q : ↥(CutCompl S) => (fun q : Fin n =>
      if h : q ∈ S then a ⟨q, h⟩ else b ⟨q, mem_cutCompl h⟩) (q : Fin n)) = b := by
    funext q
    have hnot : ¬ ((q : Fin n) ∈ S) := by
      have h := q.2
      simpa only [CutCompl, Finset.mem_filter, Finset.mem_univ, true_and] using h
    exact dite_eq_right hnot
  simp only [hleft, hright]

/-! ### One-qubit gates preserve the factorisation -/

/-- A one-qubit gate on a qubit of `S` acts on the `S`-factor only. -/
lemma applyOne_productStateR_of_mem (S : Finset (Fin n)) {i : Fin n} (hi : i ∈ S)
    (U : Matrix (Fin 2) (Fin 2) R) (u : (S → Bool) → R) (v : (CutCompl S → Bool) → R) :
    applyOne i U (productStateR S u v) = productStateR S
      (fun a => ∑ b : Bool, U (bitIdx (a ⟨i, hi⟩)) (bitIdx b) * u (Function.update a ⟨i, hi⟩ b)) v := by
  funext x
  have hv : ∀ b : Bool, v (fun q : ↥(CutCompl S) => Function.update x i b (q : Fin n))
      = v (fun q : ↥(CutCompl S) => x (q : Fin n)) := by
    intro b
    apply congrArg v
    funext q
    have hq : (q : Fin n) ∉ S := by
      have hmem := q.2
      simpa only [CutCompl, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
    have hqi : (q : Fin n) ≠ i := by
      intro h
      exact hq (by rw [h]; exact hi)
    simp only [Function.update_of_ne hqi]
  have hu : ∀ b : Bool, u (fun q : ↥S => Function.update x i b (q : Fin n))
      = u (Function.update (fun q : ↥S => x (q : Fin n)) ⟨i, hi⟩ b) := by
    intro b
    apply congrArg u
    funext q
    by_cases hq : (q : Fin n) = i
    · have hq' : q = ⟨i, hi⟩ := Subtype.ext hq
      subst hq'
      simp
    · have hne : q ≠ ⟨i, hi⟩ := by
        intro h
        exact hq (by simpa using congrArg (fun q : ↥S => (q : Fin n)) h)
      simp only [Function.update_of_ne hq, Function.update_of_ne hne]
  simp only [applyOne, productStateR]
  have hterm : ∀ b : Bool,
      U (bitIdx (x i)) (bitIdx b) * (u (fun q : ↥S => Function.update x i b (q : Fin n)) *
          v (fun q : ↥(CutCompl S) => Function.update x i b (q : Fin n)))
        = (U (bitIdx (x i)) (bitIdx b) *
            u (Function.update (fun q : ↥S => x (q : Fin n)) ⟨i, hi⟩ b)) *
          v (fun q : ↥(CutCompl S) => x (q : Fin n)) := by
    intro b
    rw [hu b, hv b]
    ring
  rw [Finset.sum_congr rfl (fun b _ => hterm b)]
  exact (Finset.sum_mul _ _ _).symm

/-- A one-qubit gate on a qubit outside `S` acts on the `Sᶜ`-factor only. -/
lemma applyOne_productStateR_of_notMem (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S)
    (U : Matrix (Fin 2) (Fin 2) R) (u : (S → Bool) → R) (v : (CutCompl S → Bool) → R) :
    applyOne i U (productStateR S u v) = productStateR S u
      (fun b => ∑ c : Bool, U (bitIdx (b ⟨i, mem_cutCompl hi⟩)) (bitIdx c) *
        v (Function.update b ⟨i, mem_cutCompl hi⟩ c)) := by
  funext x
  have hu : ∀ c : Bool, u (fun q : ↥S => Function.update x i c (q : Fin n))
      = u (fun q : ↥S => x (q : Fin n)) := by
    intro c
    apply congrArg u
    funext q
    have hqi : (q : Fin n) ≠ i := by
      intro h
      exact hi (by rw [← h]; exact q.2)
    simp only [Function.update_of_ne hqi]
  have hv : ∀ c : Bool, v (fun q : ↥(CutCompl S) => Function.update x i c (q : Fin n))
      = v (Function.update (fun q : ↥(CutCompl S) => x (q : Fin n)) ⟨i, mem_cutCompl hi⟩ c) := by
    intro c
    apply congrArg v
    funext q
    by_cases hq : (q : Fin n) = i
    · have hq' : q = ⟨i, mem_cutCompl hi⟩ := Subtype.ext hq
      subst hq'
      simp
    · have hne : q ≠ ⟨i, mem_cutCompl hi⟩ := by
        intro h
        exact hq (by simpa using congrArg (fun q : ↥(CutCompl S) => (q : Fin n)) h)
      simp only [Function.update_of_ne hq, Function.update_of_ne hne]
  simp only [applyOne, productStateR]
  have hterm : ∀ c : Bool,
      U (bitIdx (x i)) (bitIdx c) * (u (fun q : ↥S => Function.update x i c (q : Fin n)) *
          v (fun q : ↥(CutCompl S) => Function.update x i c (q : Fin n)))
        = u (fun q : ↥S => x (q : Fin n)) *
          (U (bitIdx (x i)) (bitIdx c) *
            v (Function.update (fun q : ↥(CutCompl S) => x (q : Fin n)) ⟨i, mem_cutCompl hi⟩ c)) := by
    intro c
    rw [hu c, hv c]
    ring
  rw [Finset.sum_congr rfl (fun c _ => hterm c)]
  exact (Finset.mul_sum _ _ _).symm

/-- A layer of one-qubit gates maps a product state across `S` to a product state across `S`. -/
lemma applyAllOnes_productStateR (l : List (Fin n)) (u : Fin n → Matrix (Fin 2) (Fin 2) R)
    (S : Finset (Fin n)) (u₀ : (S → Bool) → R) (v₀ : (CutCompl S → Bool) → R) :
    ∃ u' v', applyAllOnes l u (productStateR S u₀ v₀) = productStateR S u' v' := by
  induction l with
  | nil => exact ⟨u₀, v₀, rfl⟩
  | cons i l ih =>
    obtain ⟨u₁, v₁, h1⟩ := ih
    have hcons : applyAllOnes (i :: l) u (productStateR S u₀ v₀)
        = applyOne i (u i) (applyAllOnes l u (productStateR S u₀ v₀)) := rfl
    by_cases hi : i ∈ S
    · exact ⟨fun a => ∑ b : Bool, (u i) (bitIdx (a ⟨i, hi⟩)) (bitIdx b) *
          u₁ (Function.update a ⟨i, hi⟩ b), v₁, by
        rw [hcons, h1]
        exact applyOne_productStateR_of_mem S hi (u i) u₁ v₁⟩
    · exact ⟨u₁, fun b => ∑ c : Bool, (u i) (bitIdx (b ⟨i, mem_cutCompl hi⟩)) (bitIdx c) *
          v₁ (Function.update b ⟨i, mem_cutCompl hi⟩ c), by
        rw [hcons, h1]
        exact applyOne_productStateR_of_notMem S hi (u i) u₁ v₁⟩

/-! ### A `CZ` layer without crossing edges preserves the factorisation -/

/-- The bit string that is `a` on `S` and `false` elsewhere. -/
def extendIn (S : Finset (Fin n)) (a : S → Bool) : BitString n :=
  fun q => if h : q ∈ S then a ⟨q, h⟩ else false

/-- The bit string that is `b` outside `S` and `false` on `S`. -/
def extendOut (S : Finset (Fin n)) (b : CutCompl S → Bool) : BitString n :=
  fun q => if h : q ∈ CutCompl S then b ⟨q, h⟩ else false

lemma extendIn_restrictIn (S : Finset (Fin n)) (x : BitString n) (q : Fin n) (h : q ∈ S) :
    extendIn S (restrictIn S x) q = x q := dite_eq_left h

lemma extendOut_restrictOut (S : Finset (Fin n)) (x : BitString n) (q : Fin n) (h : q ∈ CutCompl S) :
    extendOut S (restrictOut S x) q = x q := dite_eq_left h

/-- If no edge of `E` crosses `S`, the `CZ` layer acts on the two factors separately. -/
lemma applyCZLayerR_productStateR (E : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (hE : ∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) (u : (S → Bool) → R) (v : (CutCompl S → Bool) → R) :
    ∃ u' v', applyCZLayerR E (productStateR S u v) = productStateR S u' v' := by
  refine ⟨fun a => (∏ e ∈ E.filter (fun e => e.1 ∈ S),
      if extendIn S a e.1 = true ∧ extendIn S a e.2 = true then (-1 : R) else 1) * u a,
    fun b => (∏ e ∈ E.filter (fun e => ¬ e.1 ∈ S),
      if extendOut S b e.1 = true ∧ extendOut S b e.2 = true then (-1 : R) else 1) * v b, ?_⟩
  funext x
  simp only [applyCZLayerR, productStateR]
  have hsplit := Finset.prod_filter_mul_prod_filter_not E (fun e => e.1 ∈ S)
    (fun e => if x e.1 = true ∧ x e.2 = true then (-1 : R) else 1)
  rw [← hsplit]
  have hfirst : (∏ e ∈ E.filter (fun e => e.1 ∈ S), if x e.1 = true ∧ x e.2 = true then (-1 : R) else 1)
      = ∏ e ∈ E.filter (fun e => e.1 ∈ S),
        if extendIn S (fun q : ↥S => x (q : Fin n)) e.1 = true ∧
          extendIn S (fun q : ↥S => x (q : Fin n)) e.2 = true then (-1 : R) else 1 := by
    refine Finset.prod_congr rfl fun e he => ?_
    simp only [Finset.mem_filter] at he
    simp only [extendIn]
    rw [dite_eq_left he.2, dite_eq_left ((hE e he.1).mp he.2)]
  have hsecond : (∏ e ∈ E.filter (fun e => ¬ e.1 ∈ S), if x e.1 = true ∧ x e.2 = true then (-1 : R) else 1)
      = ∏ e ∈ E.filter (fun e => ¬ e.1 ∈ S),
        if extendOut S (fun q : ↥(CutCompl S) => x (q : Fin n)) e.1 = true ∧
          extendOut S (fun q : ↥(CutCompl S) => x (q : Fin n)) e.2 = true then (-1 : R) else 1 := by
    refine Finset.prod_congr rfl fun e he => ?_
    simp only [Finset.mem_filter] at he
    simp only [extendOut]
    rw [dite_eq_left (mem_cutCompl he.2), dite_eq_left (mem_cutCompl ((Iff.not (hE e he.1)).mp he.2))]
  rw [hfirst, hsecond]
  ring

/-- The initial state is a product state across every cut. -/
lemma initStateR_productStateR (S : Finset (Fin n)) :
    initStateR n R = productStateR S (fun a => if ∀ q, a q = false then 1 else 0)
      (fun b => if ∀ q, b q = false then 1 else 0) := by
  funext x
  simp only [initStateR, productStateR]
  by_cases h : ∀ i, x i = false
  · simp [h]
  · have hif : (if ∀ i, x i = false then (1 : R) else 0) = 0 := by simp [h]
    rw [hif]
    push Not at h
    obtain ⟨i, hi⟩ := h
    by_cases his : i ∈ S
    · have h1 : ¬ ∀ a ∈ S, x a = false := fun hall => hi (hall i his)
      simp [h1]
    · have h2 : ¬ ∀ a ∉ S, x a = false := fun hall => hi (hall i his)
      simp [h2]

/-- If no edge of any `CZ` layer crosses `S`, the output of the brickwork circuit is a product state
across `S`. -/
theorem brickworkR_productStateR (u : Fin 4 → Fin n → Matrix (Fin 2) (Fin 2) R)
    (E : Fin 3 → Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (hE : ∀ k, ∀ e ∈ E k, e.1 ∈ S ↔ e.2 ∈ S) :
    ∃ u' v', brickworkR u E (initStateR n R) = productStateR S u' v' := by
  obtain ⟨u0, v0, h0⟩ : ∃ u0 v0, initStateR n R = productStateR S u0 v0 :=
    ⟨_, _, initStateR_productStateR (R := R) S⟩
  obtain ⟨u1, v1, h1⟩ := applyAllOnes_productStateR (List.finRange n) (u 0) S u0 v0
  obtain ⟨u2, v2, h2⟩ := applyCZLayerR_productStateR (E 0) S (hE 0) u1 v1
  obtain ⟨u3, v3, h3⟩ := applyAllOnes_productStateR (List.finRange n) (u 1) S u2 v2
  obtain ⟨u4, v4, h4⟩ := applyCZLayerR_productStateR (E 1) S (hE 1) u3 v3
  obtain ⟨u5, v5, h5⟩ := applyAllOnes_productStateR (List.finRange n) (u 2) S u4 v4
  obtain ⟨u6, v6, h6⟩ := applyCZLayerR_productStateR (E 2) S (hE 2) u5 v5
  obtain ⟨u7, v7, h7⟩ := applyAllOnes_productStateR (List.finRange n) (u 3) S u6 v6
  refine ⟨u7, v7, ?_⟩
  simp only [brickworkR]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- If no edge of any `CZ` layer crosses `S`, the cut matrix of the output has rank at most one. -/
theorem cutMatrixR_brickworkR_le_one [StrongRankCondition R] (u : Fin 4 → Fin n → Matrix (Fin 2) (Fin 2) R)
    (E : Fin 3 → Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (hE : ∀ k, ∀ e ∈ E k, e.1 ∈ S ↔ e.2 ∈ S) :
    (cutMatrixR (brickworkR u E (initStateR n R)) S).rank ≤ 1 := by
  obtain ⟨u', v', h⟩ := brickworkR_productStateR u E S hE
  rw [h, cutMatrixR_productStateR]
  exact Matrix.rank_vecMulVec_le u' v'

/-- No crossing edge: the form in which the hypothesis is used. -/
lemma forall_mem_iff_of_not_crosses {E : Finset (Fin n × Fin n)} {S : Finset (Fin n)}
    (h : ¬ GenericPromiseAlgorithm.Crosses E S) : ∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S := by
  intro e he
  by_contra hcon
  push Not at hcon
  rcases hcon with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h ⟨e.1, h1, e.2, h2, Or.inl he⟩
  · exact h ⟨e.2, h2, e.1, h1, Or.inr he⟩

/-- **The locality hypothesis for the brickwork family.**  If no edge of the three `CZ` layers crosses
`S`, the cut matrix of the output has rank at most one, for every gate assignment. -/
theorem cutMatrixR_brickworkR_le_one_of_not_crosses [StrongRankCondition R]
    (u : Fin 4 → Fin n → Matrix (Fin 2) (Fin 2) R) (E : Fin 3 → Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (h : ¬ GenericPromiseAlgorithm.Crosses (E 0 ∪ E 1 ∪ E 2) S) :
    (cutMatrixR (brickworkR u E (initStateR n R)) S).rank ≤ 1 := by
  refine cutMatrixR_brickworkR_le_one u E S fun k e he => ?_
  have hmem : e ∈ E 0 ∪ E 1 ∪ E 2 := by
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl <;> simp [he]
  exact (forall_mem_iff_of_not_crosses h) e hmem

/-! ### For the polynomial family -/

variable {m : ℕ}

/-- **The hypothesis `hloc` of `GenericPointDecision.lean` holds for the family `cutFamily`**: on a cut
that no edge crosses, the evaluated matrix has rank at most one. -/
theorem rank_polyMat_cutFamily_le_one_of_not_crosses
    (u : Fin 4 → Fin n → Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin m) ℂ))
    (E : Fin 3 → Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (h : ¬ GenericPromiseAlgorithm.Crosses (E 0 ∪ E 1 ∪ E 2) S) (p : Fin m → ℝ) :
    (polyMat (CircuitOverRing.cutFamily u E S) p).rank ≤ 1 := by
  rw [rank_polyMat_cutFamily]
  exact cutMatrixR_brickworkR_le_one_of_not_crosses (circuitAt p u E) E S h

end

end QuantumComplexityTheory.Shallow2DBoundary.BrickworkFactorization
