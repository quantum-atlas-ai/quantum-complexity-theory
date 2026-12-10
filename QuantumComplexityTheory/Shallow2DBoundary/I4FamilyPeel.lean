/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.LocalDataInsufficiency

set_option autoImplicit false

/-!

# P38-4, continued: the ranks on every cut and the peeling procedure

The source (`VALT-CLOSURE-P38.md`, Theorem P38-4) states five facts about the `4 × H` instance
`L₃ CZ₂ L₂ CZ₁ L₁ CZ₀ L₀ |0⟩` with `L₀ = H^{⊗n}`, `L₁ = L₂ = I` and an arbitrary one-qubit layer `L₃`.

1. `cutRank_apply1qList_i4Family_anyCut`: on every cut `T` the cut rank is `2 ^ ρ(T)`.
2. `two_le_cutRank_apply1qList_i4Family_of_notNoCrossing`, `i4Family_not_inZ`: every cut with a crossing
   edge has rank at least 2, so the instance is outside the exceptional set `Z` of the source
   (`InZ`: some cut with a crossing edge has rank one).
3. The rank on the cut itself is `2 ^ H` (`cutRank_apply1qList_i4Family`, module `I4FamilyLayers`).
4. Every pair `u ∈ S`, `v ∉ S` has two-site marginal `I / 4`. Only the matched pairs
   `(h, 1)-(h, 2)` are proved (`I4FamilyMarginal`).
5. The peeling procedure returns `unknown`. This module defines the procedure
   (`VALT-DECIDE2-P30.md`, P30-5) and proves that on this instance the top layer cannot be peeled, so
   the procedure does not answer `yes` and hands over to the crossing-pair test.

**The peeling procedure.** For a cut `S`, look at the `CZ` layers. A layer can be peeled when it has no
edge across the cut (rule 1), or when every crossing edge of the layer has an endpoint at which the state
entering the layer is a computational basis state (rule 2). If every layer can be peeled the answer is
`yes`. Otherwise the crossing-pair test is applied to the final state: if some pair `u ∈ S`, `v ∉ S`
has `ρ_uv ≠ ρ_u ⊗ ρ_v` the answer is `no`, and otherwise it is `unknown`.

**Not done here.**

* Part 4 for the pairs that are not matched: two sites such as `(h, 1)` and `(h, 3)` share the neighbour
  `(h, 2)`, and the criterion of `I4FamilyMarginal` needs two crossing edges with distinct outside
  endpoints. A second criterion is needed for a site joined to both sites of the pair.
* The last step of part 5 (`unknown` rather than `no`): it needs part 4 for all pairs.
* Parts 4 and 5 for a nontrivial last one-qubit layer `L₃`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-! ### Parts 1 and 2: the ranks on every cut -/

/-- **`P38-4` (1):** on every cut `T`, the cut rank is `2 ^ ρ(T)`; the last one-qubit layer does not
change it. -/
theorem cutRank_apply1qList_i4Family_anyCut (H : ℕ) (L : List (Fin (4 * H) × Matrix2))
    (hL : ∀ p ∈ L, IsUnit p.2.det) (T : Finset (Fin (4 * H))) :
    cutRank (apply1qList L (graphState (i4Edges H))) T = 2 ^ graphCutRank (i4Edges H) T := by
  rw [cutRank_apply1qList_eq L _ _ hL]
  exact cutRank_graphState_eq_two_pow_graphCutRank _ (i4Edges_oriented H) T

/-- **`P38-4` (2):** every cut with a crossing edge has rank at least 2. -/
theorem two_le_cutRank_i4Family_of_notNoCrossing (H : ℕ) (T : Finset (Fin (4 * H)))
    (hT : ¬ NoCrossing (i4Edges H) T) : 2 ≤ cutRank (graphState (i4Edges H)) T := by
  rw [cutRank_graphState_eq_two_pow_graphCutRank _ (i4Edges_oriented H) T]
  have h1 : graphCutRank (i4Edges H) T ≠ 0 := fun h0 => hT (graphCutRank_eq_zero_iff _ _ |>.mp h0)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1
  have hpos : 0 < (2 : ℕ) ^ k := by positivity
  rw [hk, pow_succ]
  exact Nat.le_mul_of_pos_left 2 hpos

/-- **`P38-4` (2), with the last one-qubit layer.** -/
theorem two_le_cutRank_apply1qList_i4Family_of_notNoCrossing (H : ℕ)
    (L : List (Fin (4 * H) × Matrix2)) (hL : ∀ p ∈ L, IsUnit p.2.det)
    (T : Finset (Fin (4 * H))) (hT : ¬ NoCrossing (i4Edges H) T) :
    2 ≤ cutRank (apply1qList L (graphState (i4Edges H))) T := by
  rw [cutRank_apply1qList_eq L _ _ hL]
  exact two_le_cutRank_i4Family_of_notNoCrossing H T hT

/-- The exceptional set `Z` of the source: some cut with a crossing edge has rank one. -/
def InZ {n : ℕ} (Γ : Finset (Fin n × Fin n)) (ψ : State n) : Prop :=
  ∃ S, ¬ NoCrossing Γ S ∧ cutRank ψ S = 1

/-- **`P38-4` (2): the instance is outside `Z`**, for every last one-qubit layer. -/
theorem i4Family_not_inZ (H : ℕ) (L : List (Fin (4 * H) × Matrix2))
    (hL : ∀ p ∈ L, IsUnit p.2.det) :
    ¬ InZ (i4Edges H) (apply1qList L (graphState (i4Edges H))) := by
  rintro ⟨S, hS, hr⟩
  have h2 := two_le_cutRank_apply1qList_i4Family_of_notNoCrossing H L hL S hS
  omega

/-! ### The peeling procedure -/

/-- Answer of the peeling procedure. -/
inductive PeelAnswer
  | yes
  | no
  | unknown
  deriving Repr, DecidableEq

/-- The single-site marginal at `q` is a computational basis state `|c⟩⟨c|`. -/
def IsBasisMarginal {n : ℕ} (ψ : State n) (q : Fin n) : Prop :=
  ∃ c : Bool, ∀ x y : ↥({q} : Finset (Fin n)) → Bool,
    rho ψ {q} x y = if x = (fun _ => c) ∧ y = (fun _ => c) then (1 : ℂ) else 0

/-- A single-site marginal equal to `I / 2` is not a computational basis state. -/
lemma not_isBasisMarginal_of_half {n : ℕ} {ψ : State n} {q : Fin n}
    (h : ∀ x y : ↥({q} : Finset (Fin n)) → Bool,
      rho ψ {q} x y = if x = y then ((1 / 2 : ℝ) : ℂ) else 0) :
    ¬ IsBasisMarginal ψ q := by
  rintro ⟨c, hc⟩
  have h1 := hc (fun _ => c) (fun _ => c)
  have h2 := h (fun _ => c) (fun _ => c)
  rw [h2] at h1
  norm_num at h1

/-- Rule 1 (no edge across the cut) or rule 2 (every crossing edge has an endpoint at which the state
`χ` entering the layer is a basis state) peels the layer `M`. -/
def LayerPeelable {n : ℕ} (M : Finset (Fin n × Fin n)) (S : Finset (Fin n)) (χ : State n) : Prop :=
  NoCrossing M S ∨ ∀ e ∈ crossingEdgeSet M S, IsBasisMarginal χ e.1 ∨ IsBasisMarginal χ e.2

/-- The assignment on `{u, v}` with the bit `au` at `u` and the bit `av` at `v`. -/
def pairAssign {n : ℕ} (u v : Fin n) (au av : Bool) : ↥({u, v} : Finset (Fin n)) → Bool :=
  fun x => if (x : Fin n) = u then au else av

lemma pairAssign_left {n : ℕ} {u v : Fin n} (au av : Bool) (h : u ∈ ({u, v} : Finset (Fin n))) :
    pairAssign u v au av ⟨u, h⟩ = au := by
  simp [pairAssign]

lemma pairAssign_right {n : ℕ} {u v : Fin n} (huv : u ≠ v) (au av : Bool)
    (h : v ∈ ({u, v} : Finset (Fin n))) : pairAssign u v au av ⟨v, h⟩ = av := by
  simp [pairAssign, Ne.symm huv]

lemma pairAssign_eq_iff {n : ℕ} {u v : Fin n} (huv : u ≠ v) (au av bu bv : Bool) :
    pairAssign u v au av = pairAssign u v bu bv ↔ au = bu ∧ av = bv := by
  constructor
  · intro h
    have h1 := congrFun h (⟨u, Finset.mem_insert_self u {v}⟩ : ↥({u, v} : Finset (Fin n)))
    have h2 := congrFun h (⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩ :
      ↥({u, v} : Finset (Fin n)))
    rw [pairAssign_left, pairAssign_left] at h1
    rw [pairAssign_right huv, pairAssign_right huv] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The two-site marginal of `u, v` factorises: `ρ_uv = ρ_u ⊗ ρ_v`, entry by entry. -/
def PairFactorizes {n : ℕ} (ψ : State n) (u v : Fin n) : Prop :=
  ∀ au av bu bv : Bool,
    rho ψ ({u, v} : Finset (Fin n)) (pairAssign u v au av) (pairAssign u v bu bv) =
      rho ψ {u} (fun _ => au) (fun _ => bu) * rho ψ {v} (fun _ => av) (fun _ => bv)

open Classical in
/-- The crossing-pair test on the final state: `no` if some pair across the cut does not factorise. -/
def crossingPairTest {n : ℕ} (ψ : State n) (S : Finset (Fin n)) : PeelAnswer :=
  if ∃ u ∈ S, ∃ v, v ∉ S ∧ ¬ PairFactorizes ψ u v then PeelAnswer.no else PeelAnswer.unknown

/-- Apply `CZ` layers, from the first element of the list (the bottom layer) upwards. -/
def applyCZLayers {n : ℕ} : (Ms : List (Finset (Fin n × Fin n))) → State n → State n
  | [], ψ => ψ
  | M :: rest, ψ => applyCZLayers rest (applyCZLayer M ψ)

open Classical in
/-- **The peeling procedure** (source `VALT-DECIDE2-P30.md`, P30-5). `Ms` lists the `CZ` layers from
the bottom up and `init` is the state entering the lowest one. A layer is peeled when it satisfies
rule 1 or rule 2, read at the state entering that layer. If every layer is peeled the answer is `yes`;
otherwise the crossing-pair test is applied to the final state. -/
def peel {n : ℕ} (init : State n) (Ms : List (Finset (Fin n × Fin n))) (S : Finset (Fin n)) :
    PeelAnswer :=
  if ∀ k : ℕ, (hk : k < Ms.length) →
      LayerPeelable (Ms.get ⟨k, hk⟩) S (applyCZLayers (Ms.take k) init)
  then PeelAnswer.yes
  else crossingPairTest (applyCZLayers Ms init) S

/-! ### The instance as a layered circuit -/

/-- The first `CZ` layer: the horizontal edges that do not cross the cut. -/
def i4H0 (H : ℕ) : Finset (Fin (4 * H) × Fin (4 * H)) :=
  (i4BeforeEdges H).filter fun e => e.1.val / 4 = e.2.val / 4

/-- The second `CZ` layer: the vertical edges. -/
def i4Valt (H : ℕ) : Finset (Fin (4 * H) × Fin (4 * H)) :=
  (i4BeforeEdges H).filter fun e => e.1.val / 4 ≠ e.2.val / 4

/-- The three `CZ` layers of the instance, from the bottom up. -/
def i4Layers (H : ℕ) : List (Finset (Fin (4 * H) × Fin (4 * H))) :=
  [i4H0 H, i4Valt H, i4CrossingEdges H]

lemma i4H0_union_i4Valt (H : ℕ) : i4H0 H ∪ i4Valt H = i4BeforeEdges H := by
  ext e
  simp only [i4H0, i4Valt, Finset.mem_union, Finset.mem_filter]
  tauto

lemma disjoint_i4H0_i4Valt (H : ℕ) : Disjoint (i4H0 H) (i4Valt H) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [i4H0, i4Valt, Finset.mem_filter] at h1 h2
  exact h2.2 h1.2

/-- Two disjoint `CZ` layers commute. -/
lemma applyCZLayer_comm_of_disjoint {n : ℕ} (A B : Finset (Fin n × Fin n)) (h : Disjoint A B)
    (ψ : State n) : applyCZLayer A (applyCZLayer B ψ) = applyCZLayer B (applyCZLayer A ψ) := by
  rw [← applyCZLayer_union_of_disjoint A B h, Finset.union_comm,
    applyCZLayer_union_of_disjoint B A (Disjoint.symm h)]

/-- The state entering the last layer is the before-layer graph state. -/
lemma applyCZLayers_i4_before (H : ℕ) :
    applyCZLayers [i4H0 H, i4Valt H] (plusState (4 * H)) = graphState (i4BeforeEdges H) := by
  show applyCZLayer (i4Valt H) (applyCZLayer (i4H0 H) (plusState (4 * H))) = _
  rw [← applyCZLayer_comm_of_disjoint _ _ (disjoint_i4H0_i4Valt H),
    ← applyCZLayer_union_of_disjoint _ _ (disjoint_i4H0_i4Valt H), i4H0_union_i4Valt]
  rfl

/-- **`P38-4` (5), first half: the last `CZ` layer cannot be peeled.** It has an edge across the cut
(rule 1 fails), and at both endpoints of that edge the state entering the layer has marginal `I / 2`,
which is not a basis state (rule 2 fails). -/
theorem i4CrossingLayer_not_peelable (H : ℕ) (hH : 1 ≤ H) :
    ¬ LayerPeelable (i4CrossingEdges H) (i4Cut H) (graphState (i4BeforeEdges H)) := by
  intro hL
  have he : (i4Vertex H ⟨0, hH⟩ 1, i4Vertex H ⟨0, hH⟩ 2) ∈ i4CrossingEdges H :=
    mem_i4Crossing_iff.mpr ⟨⟨0, hH⟩, rfl, rfl⟩
  have hmem1 : i4Vertex H ⟨0, hH⟩ 1 ∈ i4Cut H := by simp
  have hmem2 : i4Vertex H ⟨0, hH⟩ 2 ∉ i4Cut H := by simp
  have hcr : (i4Vertex H ⟨0, hH⟩ 1, i4Vertex H ⟨0, hH⟩ 2) ∈
      crossingEdgeSet (i4CrossingEdges H) (i4Cut H) :=
    mem_crossingEdgeSet.mpr ⟨he, Or.inl ⟨hmem1, hmem2⟩⟩
  rcases hL with hnc | hr2
  · have hc := hnc _ he
    simp [hmem1, hmem2] at hc
  · have hb := hr2 _ hcr
  -- hb : IsBasisMarginal χ e.1 ∨ IsBasisMarginal χ e.2
    rcases hb with hb | hb
    · exact not_isBasisMarginal_of_half (rho_i4Before_single H _) hb
    · exact not_isBasisMarginal_of_half (rho_i4Before_single H _) hb

/-- **`P38-4` (5), second half so far: the peeling procedure does not answer `yes` on the instance.**
Its answer is whatever the crossing-pair test gives on the after-layer graph state. -/
theorem peel_i4Family_eq_crossingPairTest (H : ℕ) (hH : 1 ≤ H) :
    peel (plusState (4 * H)) (i4Layers H) (i4Cut H) =
      crossingPairTest (graphState (i4Edges H)) (i4Cut H) := by
  have hlen : 2 < (i4Layers H).length := by simp [i4Layers]
  have ht : (i4Layers H).take 2 = [i4H0 H, i4Valt H] := rfl
  have hχ : applyCZLayers ((i4Layers H).take 2) (plusState (4 * H)) =
      graphState (i4BeforeEdges H) := ht ▸ applyCZLayers_i4_before H
  have hψ : applyCZLayers (i4Layers H) (plusState (4 * H)) = graphState (i4Edges H) := by
    show applyCZLayer (i4CrossingEdges H) (applyCZLayers [i4H0 H, i4Valt H] (plusState (4 * H))) = _
    rw [applyCZLayers_i4_before, graphState_i4_eq_applyCZLayer]
  have htop : ¬ LayerPeelable ((i4Layers H).get ⟨2, hlen⟩) (i4Cut H)
      (applyCZLayers ((i4Layers H).take 2) (plusState (4 * H))) := by
    show ¬ LayerPeelable (i4CrossingEdges H) (i4Cut H) _
    rw [hχ]
    exact i4CrossingLayer_not_peelable H hH
  rw [peel]
  split
  · rename_i hall
    exact absurd (hall 2 hlen) htop
  · rw [hψ]

end

end QuantumComplexityTheory.Shallow2DBoundary
