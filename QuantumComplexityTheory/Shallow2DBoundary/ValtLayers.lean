/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.BrickworkSpecializes
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The three `CZ` layers of `V_alt`, and the decision theorem for the `V_alt` circuit

The brickwork circuit of the source has three `CZ` layers: `H₀` (horizontal edges inside a column pair
`{2k, 2k+1}`), `V_alt` (the staggered vertical edges) and `H₁` (horizontal edges inside a column pair
`{2k+1, 2k+2}`).  On the indices `Fin (W * H)` these are the three filters `layerH0`, `layerV`, `layerH1`
of the edge set `gAltEdgeFinset W H` of `G_alt`.  They are pairwise disjoint and their union is the whole
edge set (`disjoint_layerH0_layerV`, `disjoint_layerH0_layerH1`, `disjoint_layerV_layerH1`,
`union_layers`).

With them, `generic_point_decision_valt` is the decision theorem at a generic parameter point for the
`V_alt` brickwork circuit itself: the one-qubit gates are arbitrary (parametrised as
`[[a + ib, c + id], [-c + id, a - ib]]`), and no hypothesis is left.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ValtLayers

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.CircuitOverRing
open QuantumComplexityTheory.Shallow2DBoundary.RankOneMeasureZero
open QuantumComplexityTheory.Shallow2DBoundary.GenericPromiseAlgorithm
open QuantumComplexityTheory.Shallow2DBoundary.GenericPointDecision
open QuantumComplexityTheory.Shallow2DBoundary.BrickworkSpecializes

open Classical

noncomputable section

/-- The grid cell behind an index of `Fin (W * H)`. -/
def cell (W H : ℕ) (a : Fin (W * H)) : GridV W H := (gridEquiv W H).symm a

/-- `H₀`: the edges of `G_alt` inside a column pair `{2k, 2k+1}`. -/
def layerH0 (W H : ℕ) : Finset (Fin (W * H) × Fin (W * H)) :=
  (gAltEdgeFinset W H).filter (fun e => hAdjM1 (cell W H e.1) (cell W H e.2))

/-- `V_alt`: the staggered vertical edges, in either orientation. -/
def layerV (W H : ℕ) : Finset (Fin (W * H) × Fin (W * H)) :=
  (gAltEdgeFinset W H).filter (fun e =>
    vAltAdj W H (cell W H e.1) (cell W H e.2) ∨ vAltAdj W H (cell W H e.2) (cell W H e.1))

/-- `H₁`: the edges of `G_alt` inside a column pair `{2k+1, 2k+2}`. -/
def layerH1 (W H : ℕ) : Finset (Fin (W * H) × Fin (W * H)) :=
  (gAltEdgeFinset W H).filter (fun e => hAdjM3 (cell W H e.1) (cell W H e.2))

/-! ### The three kinds of edges exclude each other -/

lemma hAdjM1_symm {W H : ℕ} {u v : GridV W H} (h : hAdjM1 u v) : hAdjM1 v u :=
  ⟨h.1.symm, h.2.1.symm, Ne.symm h.2.2⟩

lemma hAdjM3_symm {W H : ℕ} {u v : GridV W H} (h : hAdjM3 u v) : hAdjM3 v u :=
  ⟨h.1.symm, h.2.1.symm, Ne.symm h.2.2⟩

/-! ### The three kinds of edges exclude each other -/

lemma not_hAdjM1_and_vAltAdj {W H : ℕ} {u v : GridV W H} :
    ¬ (hAdjM1 u v ∧ (vAltAdj W H u v ∨ vAltAdj W H v u)) := by
  rintro ⟨⟨h1, h2, h3⟩, h4 | h4⟩
  · exact h3 h4.1
  · exact h3 h4.1.symm

lemma not_hAdjM3_and_vAltAdj {W H : ℕ} {u v : GridV W H} :
    ¬ (hAdjM3 u v ∧ (vAltAdj W H u v ∨ vAltAdj W H v u)) := by
  intro h
  obtain ⟨⟨h1, h2, h3⟩, h4 | h4⟩ := h
  · exact h3 h4.1
  · exact h3 h4.1.symm

lemma not_hAdjM1_and_hAdjM3 {W H : ℕ} {u v : GridV W H} : ¬ (hAdjM1 u v ∧ hAdjM3 u v) := by
  intro h
  obtain ⟨⟨h1, h2, h3⟩, h1', h2', h3'⟩ := h
  exact h3 (Fin.ext (by omega))

/-! ### The layers are pairwise disjoint -/

theorem disjoint_layerH0_layerV (W H : ℕ) : Disjoint (layerH0 W H) (layerV W H) := by
  rw [Finset.disjoint_iff_ne]
  intro a ha b hb hab
  subst hab
  simp only [layerH0, layerV, Finset.mem_filter] at ha hb
  exact not_hAdjM1_and_vAltAdj ⟨ha.2, hb.2⟩

theorem disjoint_layerH0_layerH1 (W H : ℕ) : Disjoint (layerH0 W H) (layerH1 W H) := by
  rw [Finset.disjoint_iff_ne]
  intro a ha b hb hab
  subst hab
  simp only [layerH0, layerH1, Finset.mem_filter] at ha hb
  exact not_hAdjM1_and_hAdjM3 ⟨ha.2, hb.2⟩

theorem disjoint_layerV_layerH1 (W H : ℕ) : Disjoint (layerV W H) (layerH1 W H) := by
  rw [Finset.disjoint_iff_ne]
  intro a ha b hb hab
  subst hab
  simp only [layerV, layerH1, Finset.mem_filter] at ha hb
  exact not_hAdjM3_and_vAltAdj ⟨hb.2, ha.2⟩

/-! ### The layers cover the edge set -/

theorem union_layers (W H : ℕ) :
    layerH0 W H ∪ layerV W H ∪ layerH1 W H = gAltEdgeFinset W H := by
  ext e
  by_cases he : e ∈ gAltEdgeFinset W H
  · obtain ⟨hlt, hadj⟩ := (mem_gAltEdgeFinset).mp he
    unfold gAltGraph at hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h | h
    · rw [gAltAdj] at h
      rcases h with h | h | h
      · have hmem : e ∈ layerH0 W H := Finset.mem_filter.mpr ⟨he, h⟩
        exact iff_of_true (Finset.mem_union_left (layerH1 W H) (Finset.mem_union_left (layerV W H) hmem)) he
      · have hmem : e ∈ layerV W H := Finset.mem_filter.mpr ⟨he, Or.inl h⟩
        exact iff_of_true (Finset.mem_union_left (layerH1 W H)
          (Finset.mem_union_right (layerH0 W H) hmem)) he
      · have hmem : e ∈ layerH1 W H := Finset.mem_filter.mpr ⟨he, h⟩
        exact iff_of_true (Finset.mem_union_right (layerH0 W H ∪ layerV W H) hmem) he
    · rw [gAltAdj] at h
      rcases h with h | h | h
      · have hmem : e ∈ layerH0 W H := Finset.mem_filter.mpr ⟨he, hAdjM1_symm h⟩
        exact iff_of_true (Finset.mem_union_left (layerH1 W H) (Finset.mem_union_left (layerV W H) hmem)) he
      · have hmem : e ∈ layerV W H := Finset.mem_filter.mpr ⟨he, Or.inr h⟩
        exact iff_of_true (Finset.mem_union_left (layerH1 W H)
          (Finset.mem_union_right (layerH0 W H) hmem)) he
      · have hmem : e ∈ layerH1 W H := Finset.mem_filter.mpr ⟨he, hAdjM3_symm h⟩
        exact iff_of_true (Finset.mem_union_right (layerH0 W H ∪ layerV W H) hmem) he
  · simp [layerH0, layerV, layerH1, Finset.mem_filter, he]

/-- The three layers as the `CZ` layers of the brickwork circuit. -/
def valtLayers (W H : ℕ) : Fin 3 → Finset (Fin (W * H) × Fin (W * H)) :=
  ![layerH0 W H, layerV W H, layerH1 W H]

lemma valtLayers_zero (W H : ℕ) : valtLayers W H 0 = layerH0 W H := rfl

lemma valtLayers_one (W H : ℕ) : valtLayers W H 1 = layerV W H := rfl

lemma valtLayers_two (W H : ℕ) : valtLayers W H 2 = layerH1 W H := rfl

lemma union_valtLayers (W H : ℕ) :
    valtLayers W H 0 ∪ valtLayers W H 1 ∪ valtLayers W H 2 = gAltEdgeFinset W H := union_layers W H

/-! ### The decision theorem for the `V_alt` circuit -/

/-- **The decision at a generic parameter point for the `V_alt` brickwork circuit** (theorem P34-5 for
the circuit itself; no hypothesis is left). -/
theorem generic_point_decision_valt (W H : ℕ) (hW : 2 ≤ W) (hH : 2 ≤ H) :
    (∀ S ∈ nontrivialCuts (n := W * H),
        IsClosed (rankOneLocus (CircuitOverRing.cutFamily su2Poly (valtLayers W H)) S) ∧
          interior (rankOneLocus (CircuitOverRing.cutFamily su2Poly (valtLayers W H)) S) = ∅ ∧
          rankOneLocus (CircuitOverRing.cutFamily su2Poly (valtLayers W H)) S ≠ Set.univ ∧
          p₀ ∉ rankOneLocus (CircuitOverRing.cutFamily su2Poly (valtLayers W H)) S) ∧
    (IsClosed (core (CircuitOverRing.cutFamily su2Poly (valtLayers W H)) nontrivialCuts) ∧
        interior (core (CircuitOverRing.cutFamily su2Poly (valtLayers W H)) nontrivialCuts) = ∅ ∧
        core (CircuitOverRing.cutFamily su2Poly (valtLayers W H)) nontrivialCuts ≠ Set.univ ∧
        IsOpen (core (CircuitOverRing.cutFamily su2Poly (valtLayers W H)) nontrivialCuts)ᶜ ∧
        Dense (core (CircuitOverRing.cutFamily su2Poly (valtLayers W H)) nontrivialCuts)ᶜ ∧
        (∃ Q : MvPolynomial (Fin (16 * (W * H))) ℂ, Q ≠ 0 ∧
          core (CircuitOverRing.cutFamily su2Poly (valtLayers W H)) nontrivialCuts ⊆
            {p : Fin (16 * (W * H)) → ℝ | evalAt p Q = 0})) ∧
    (∀ p ∉ core (CircuitOverRing.cutFamily su2Poly (valtLayers W H)) nontrivialCuts,
        ∀ S : Finset (Fin (W * H)),
          (polyMat (CircuitOverRing.cutFamily su2Poly (valtLayers W H) S) p).rank ≤ 1 ↔
            ¬ GenericPromiseAlgorithm.Crosses (gAltEdgeFinset W H) S) ∧
    (∀ S : Finset (Fin (W * H)), ¬ GenericPromiseAlgorithm.Crosses (gAltEdgeFinset W H) S ↔
        ∀ u v : Fin (W * H), (gAltGraphFin W H).Reachable u v → (u ∈ S ↔ v ∈ S)) ∧
    (gAltEdgeFinset W H).card ≤ 2 * (W * H) :=
  generic_point_decision_brickwork W H hW hH (valtLayers W H)
    (disjoint_layerH0_layerV W H) (disjoint_layerH0_layerH1 W H) (disjoint_layerV_layerH1 W H)
    (union_valtLayers W H)

end

end QuantumComplexityTheory.Shallow2DBoundary.ValtLayers
