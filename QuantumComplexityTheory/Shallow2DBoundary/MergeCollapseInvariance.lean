/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.DiagonalCPhase
import QuantumComplexityTheory.Shallow2DBoundary.I4FamilyPeel
import QuantumComplexityTheory.Shallow2DBoundary.CPhaseRankCounterexample

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# Merge / collapse: phase invariance on mergeable layers

Source: `PAPER-STRUCTURED-v19.md`, proposition P9.93 (source doc P27-8). If every two-qubit gate of the
circuit is diagonal in the computational basis and every one-qubit layer **between** two two-qubit layers
is the identity, then

`|ψ⟩ = W_out · D_E · |φ⟩`,

with `D_E` one diagonal operator, `E` the support of all two-qubit gates, and `W_out`, `|φ⟩` product.
The cut rank is then determined by `E` alone: it does not depend on the values of the one-qubit gates.

This file gives the minimal model of that statement.

* `applyCZLayers_eq`: a list of `CZ` layers is the single `CZ` layer on the merged edge set
  (`mergedCZLayers`), where an edge that occurs twice cancels (symmetric difference).
* `cutRank_mergeable_cz`: with a fully supported product input and a final one-qubit layer of unitaries,
  the cut rank is `2 ^ f2Rank (merged edge set) S` for every choice of the input amplitudes and of the gates.
* `cutRank_mergeable_cphase`: the `CPhase` form with arbitrary angles, at the level of rank one:
  the rank is one exactly when every crossing edge carries a cumulative angle that is a multiple of `2π`.
* `p9_93_merge_collapse`: the three facts together with the counterexample below.

**The literal statement of the proposition is false.** It claims the rank formula `2 ^ rk_F2` for diagonal
gates in general (`CZ`, `CPhase`, …). For arbitrary `CPhase` angles this fails: on the `K_{2,2}` cut with four
`CPhase (π / 2)` gates the phase matrix has rank at least three while the formula predicts `2`
(`CPhaseRankCounterexample.p9_93_rank_formula_fails`). For `CZ` (phases `± 1`) the formula holds, and for
arbitrary angles only the rank-one criterion survives. The checklist item is therefore recorded as
*partial*, not complete.

Boundaries, as for `FieldPhaseInvariance` (T9.64) and `DiagonalCPhase` (P9.107):

* the product input must have all amplitudes nonzero (a qubit fixed to a basis state is not covered);
* the merged `CZ` edge set must not contain both orientations of an edge;
* the claim that phase invariance **fails** when a non-trivial one-qubit layer sits between two
  diagonal layers is not formalised here (the source gives numerics, E7).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped _root_.Matrix BigOperators

noncomputable section

section Generic

variable {n : ℕ}

/-- For factors that are `± 1`, a product over a symmetric difference is the product of the two
products: an element of both sets contributes twice, and the two contributions cancel. -/
lemma prod_symmDiff_of_pm_one {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℂ)
    (hf : ∀ e, f e = 1 ∨ f e = -1) : (∏ e ∈ symmDiff A B, f e) = (∏ e ∈ A, f e) * (∏ e ∈ B, f e) := by
  classical
  have hd1 : Disjoint (A \ B) (A ∩ B) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hb).2
  have hd2 : Disjoint (A ∩ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ha).1
  have hd3 : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  have hA : (∏ e ∈ A, f e) = (∏ e ∈ A \ B, f e) * (∏ e ∈ A ∩ B, f e) := by
    conv_lhs => rw [show A = A \ B ∪ A ∩ B from (Finset.sdiff_union_inter A B).symm,
      Finset.prod_union hd1]
  have hB : (∏ e ∈ B, f e) = (∏ e ∈ B \ A, f e) * (∏ e ∈ A ∩ B, f e) := by
    conv_lhs => rw [show B = A ∩ B ∪ B \ A from by ext x; by_cases h : x ∈ A <;> simp [h],
      Finset.prod_union hd2]
    exact mul_comm _ _
  have hsq : (∏ e ∈ A ∩ B, f e) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro e _
    rw [pow_two]
    rcases hf e with h | h <;> rw [h] <;> ring
  rw [Finset.symmDiff_def, Finset.prod_union hd3]
  calc (∏ e ∈ A \ B, f e) * (∏ e ∈ B \ A, f e)
      = ((∏ e ∈ A \ B, f e) * (∏ e ∈ B \ A, f e)) * 1 := (mul_one _).symm
    _ = ((∏ e ∈ A \ B, f e) * (∏ e ∈ B \ A, f e)) * ((∏ e ∈ A ∩ B, f e) ^ 2) := by rw [hsq]
    _ = ((∏ e ∈ A \ B, f e) * (∏ e ∈ A ∩ B, f e)) *
          ((∏ e ∈ B \ A, f e) * (∏ e ∈ A ∩ B, f e)) := by ring
    _ = (∏ e ∈ A, f e) * (∏ e ∈ B, f e) := by rw [← hA, ← hB]

/-- Two `CZ` layers compose to the `CZ` layer on the symmetric difference of their edge sets. -/
lemma czPhase_symmDiff (A B : Finset (Fin n × Fin n)) (x : BitString n) :
    czPhase (symmDiff A B) x = czPhase A x * czPhase B x :=
  prod_symmDiff_of_pm_one A B _ (fun e => by
    by_cases h : x e.1 = true ∧ x e.2 = true <;> simp [h])

lemma applyCZLayer_symmDiff (A B : Finset (Fin n × Fin n)) (ψ : State n) :
    applyCZLayer B (applyCZLayer A ψ) = applyCZLayer (symmDiff A B) ψ := by
  funext x
  show czPhase B x * (czPhase A x * ψ x) = czPhase (symmDiff A B) x * ψ x
  rw [czPhase_symmDiff]
  ring

/-- The edges on which the `CZ` layers `Es` act an odd number of times. -/
def mergedCZLayers (Es : List (Finset (Fin n × Fin n))) : Finset (Fin n × Fin n) :=
  Es.foldr (fun a b => symmDiff a b) ∅

/-- **Collapse of `CZ` layers.** A list of `CZ` layers is the single `CZ` layer on the merged edges. -/
lemma applyCZLayers_eq (Es : List (Finset (Fin n × Fin n))) (ψ : State n) :
    applyCZLayers Es ψ = applyCZLayer (mergedCZLayers Es) ψ := by
  induction Es generalizing ψ with
  | nil =>
      rw [show mergedCZLayers ([] : List (Finset (Fin n × Fin n))) = ∅ from rfl]
      exact (applyCZLayer_empty ψ).symm
  | cons E rest ih =>
      show applyCZLayers rest (applyCZLayer E ψ) = _
      rw [ih, applyCZLayer_symmDiff]
      rfl

/-- The two spellings of a `CZ` layer in the repository coincide. -/
lemma czState_eq_applyCZLayer (E : Finset (Fin n × Fin n)) (ψ : State n) :
    czState E ψ = applyCZLayer E ψ := by
  funext x
  show ψ x * (∏ e ∈ E, (if x e.1 = true ∧ x e.2 = true then (-1 : ℂ) else 1)) =
    czPhase E x * ψ x
  simp [czPhase, mul_comm]

/-- **`P9.93`, `CZ` form.** For a list of `CZ` layers applied to a fully supported product state and
followed by a one-qubit layer, the cut rank on `S` is `2 ^ f2Rank E S` with `E` the merged edge set,
for every choice of the input amplitudes and of the one-qubit gates. -/
theorem cutRank_mergeable_cz (Es : List (Finset (Fin n × Fin n)))
    (hE : ∀ i j : Fin n, (i, j) ∈ mergedCZLayers Es → (j, i) ∉ mergedCZLayers Es)
    (f : Fin n → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0)
    (L : List (Fin n × Matrix2)) (hL : ∀ p ∈ L, IsUnit p.2.det) (S : Finset (Fin n)) :
    cutRank (apply1qList L (applyCZLayers Es (productAmplitude f))) S =
      2 ^ f2Rank (mergedCZLayers Es) S := by
  rw [applyCZLayers_eq, ← czState_eq_applyCZLayer]
  exact cutRank_fieldPhase_invariant _ hE f hf L hL S

/-- **`P9.93`, collapse in display form.** A list of `CPhase` layers applied to `ψ` is one phase
diagonal on the union `E` of the edge sets, with the cumulative angle of each edge. -/
lemma applyCPhaseCircuit_eq_phaseDiagonal (E : Finset (Fin n × Fin n))
    (Ls : List (Finset (Fin n × Fin n) × ℝ)) (hsub : ∀ p ∈ Ls, p.1 ⊆ E) (ψ : State n) :
    applyCPhaseCircuit Ls ψ = applyCPhaseLayerE E (totalPhase Ls) ψ :=
  applyCPhaseCircuit_eq E Ls hsub ψ

/-- **`P9.93`, `CPhase` form.** With arbitrary angles, the cut rank of the collapsed circuit followed by
a one-qubit layer is one exactly when every edge of `E` carries a cumulative angle that is a multiple
of `2π` (here all edges of `E` cross `S`). Again the one-qubit gates and the input amplitudes do not
enter. -/
theorem cutRank_mergeable_cphase (E : Finset (Fin n × Fin n))
    (Ls : List (Finset (Fin n × Fin n) × ℝ)) (hsub : ∀ p ∈ Ls, p.1 ⊆ E)
    (f : Fin n → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0)
    (L : List (Fin n × Matrix2)) (hL : ∀ p ∈ L, IsUnit p.2.det) (S : Finset (Fin n))
    (hcross : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∉ S) :
    cutRank (apply1qList L (applyCPhaseCircuit Ls (productAmplitude f))) S = 1 ↔
      ∀ e ∈ E, IsTrivialCPhaseAngle (totalPhase Ls e) := by
  rw [cutRank_apply1qList_eq L _ S hL, cutRank_applyCPhaseCircuit_eq_one_iff E Ls hsub f hf S hcross]

end Generic

/-- **`P9.93`: merge / collapse.** A diagonal circuit with no one-qubit layer between its two-qubit
layers collapses to one diagonal operator between two product factors, and its cut rank does not depend
on the values of the one-qubit gates:

* (`CZ`) a list of `CZ` layers is one `CZ` layer on the merged edges, and the cut rank on any `S` is
  `2 ^ f2Rank E S`;
* (`CPhase`) a list of `CPhase` layers is one phase diagonal with the cumulative angles;
* (`CPhase`, rank one) the cut rank is one exactly when all crossing cumulative angles are multiples
  of `2π`;
* **the literal rank formula of the proposition fails** for arbitrary angles: the `K_{2,2}` phase matrix
  with four `CPhase (π / 2)` gates has rank at least three, not `2`.

See the module docstring for the status of the proposition and the boundaries of this model. -/
theorem p9_93_merge_collapse :
    (∀ {n : ℕ} (Es : List (Finset (Fin n × Fin n)))
        (_hE : ∀ i j : Fin n, (i, j) ∈ mergedCZLayers Es → (j, i) ∉ mergedCZLayers Es)
        (f : Fin n → Bool → ℂ) (_hf : ∀ i b, f i b ≠ 0)
        (L : List (Fin n × Matrix2)) (_hL : ∀ p ∈ L, IsUnit p.2.det) (S : Finset (Fin n)),
        apply1qList L (applyCZLayers Es (productAmplitude f)) =
            apply1qList L (applyCZLayer (mergedCZLayers Es) (productAmplitude f)) ∧
        cutRank (apply1qList L (applyCZLayers Es (productAmplitude f))) S =
          2 ^ f2Rank (mergedCZLayers Es) S) ∧
    (∀ {n : ℕ} (E : Finset (Fin n × Fin n)) (Ls : List (Finset (Fin n × Fin n) × ℝ))
        (_hsub : ∀ p ∈ Ls, p.1 ⊆ E) (ψ : State n),
        applyCPhaseCircuit Ls ψ = applyCPhaseLayerE E (totalPhase Ls) ψ) ∧
    (∀ {n : ℕ} (E : Finset (Fin n × Fin n)) (Ls : List (Finset (Fin n × Fin n) × ℝ))
        (_hsub : ∀ p ∈ Ls, p.1 ⊆ E) (f : Fin n → Bool → ℂ) (_hf : ∀ i b, f i b ≠ 0)
        (L : List (Fin n × Matrix2)) (_hL : ∀ p ∈ L, IsUnit p.2.det) (S : Finset (Fin n))
        (_hcross : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∉ S),
        cutRank (apply1qList L (applyCPhaseCircuit Ls (productAmplitude f))) S = 1 ↔
          ∀ e ∈ E, IsTrivialCPhaseAngle (totalPhase Ls e)) ∧
    3 ≤ phaseK22.rank ∧ phaseK22.rank ≠ 2 ^ 1 :=
  ⟨fun Es hE f hf L hL S =>
    ⟨by rw [applyCZLayers_eq], cutRank_mergeable_cz Es hE f hf L hL S⟩,
   fun E Ls hsub ψ => applyCPhaseCircuit_eq_phaseDiagonal E Ls hsub ψ,
   fun E Ls hsub f hf L hL S hcross => cutRank_mergeable_cphase E Ls hsub f hf L hL S hcross,
   ⟨rank_phaseK22_ge_three, p9_93_rank_formula_fails⟩⟩

end

end QuantumComplexityTheory.Shallow2DBoundary
