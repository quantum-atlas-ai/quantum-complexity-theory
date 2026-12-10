import QuantumComplexityTheory.Shallow2DBoundary.SingleGateWitnessFinal
import QuantumComplexityTheory.Shallow2DBoundary.EvenBond

/-!

# shallow-2d formalization: the single-gate crossing is forced by the rank

`SingleGateWitnessFinal.tx_eq_two_singleGate` proves `t_×(S) = 2` for the single-gate
state `applyCZLayer {(u,v)} (localProductState w)` under the explicit hypothesis
`hcross : u ∈ S ∧ v ∉ S` (the gate straddles the cut).  Mathematically that hypothesis
is redundant: a `CZ` supported entirely on one side of the cut does not change the cut
rank, so `cutRank ≥ 2` already forces the gate to cross.

This file formalizes that step.

* §1 records that the `CZ` layer is a computational-basis diagonal phase
  (`applyCZLayer_eq_smul`) and that a `CZ` on one side of the cut leaves the cut rank
  unchanged.  Both directions (`u,v ∈ S` and `u,v ∉ S`) are covered; the
  outside case is reduced to the inside case with `cutRank_compl`.
* §2 shows that a product input has cut rank at most one
  (`cutRank_localProductState_le_one`), so applying a local gate cannot produce a
  rank-two cut.
* §3 removes the hypothesis: `tx_eq_two_singleGate_of_rank` derives
  `t_×(S) = 2` from `2 ≤ cutRank` alone.  A rank at least two rules out both
  "local" placements, leaving exactly one of `u ∈ S, v ∉ S` or `v ∈ S, u ∉ S`; the
  second is the first after swapping the two endpoints of the (symmetric) gate.

## Boundary

Only the single-`CZ` state on a product input is covered.  The statement is about the
cut rank of the state *after* the gate; no claim is made about the surrounding
single-qubit layers, multi-gate circuits, the causal cone, or simulation costs.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. A local `CZ` layer preserves the cut rank -/

/-- **The `CZ` layer is a computational-basis diagonal phase.**  This is the defining
equation of `applyCZLayer`, recorded as a named lemma. -/
lemma applyCZLayer_eq_smul {n : ℕ} (M : Finset (Fin n × Fin n)) (ψ : State n)
    (x : BitString n) :
    applyCZLayer M ψ x = czPhase M x * ψ x :=
  rfl

/-- A one-edge `CZ` layer is the corresponding `applyCZ` gate. -/
lemma applyCZLayer_singleton {n : ℕ} (u v : Fin n) (ψ : State n) :
    applyCZLayer ({(u, v)} : Finset (Fin n × Fin n)) ψ = applyCZ u v ψ := by
  have he : (u, v) ∉ (∅ : Finset (Fin n × Fin n)) := by simp
  rw [show ({(u, v)} : Finset (Fin n × Fin n)) = insert (u, v) ∅ by simp,
    applyCZLayer_insert _ _ he, applyCZLayer_empty]

/-- **A `CZ` with both endpoints on the `S` side preserves the cut rank.**  The
forward inequality is `cutRank_applyCZ_of_mem_mem_le`; the reverse one applies the
same bound to the inverse gate, using `applyCZ_involutive`. -/
lemma cutRank_applyCZ_of_mem_mem {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) :
    cutRank (applyCZ i j ψ) S = cutRank ψ S := by
  refine le_antisymm (cutRank_applyCZ_of_mem_mem_le ψ S hi hj) ?_
  have h := cutRank_applyCZ_of_mem_mem_le (applyCZ i j ψ) S hi hj
  rwa [applyCZ_involutive] at h

/-- **A `CZ` with both endpoints outside `S` preserves the cut rank.**  Passing to
the complementary cut turns it into the previous, inside case. -/
lemma cutRank_applyCZ_of_notMem_notMem {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    {i j : Fin n} (hi : i ∉ S) (hj : j ∉ S) :
    cutRank (applyCZ i j ψ) S = cutRank ψ S := by
  have hi' : i ∈ Sᶜ := by rw [compl_eq_filter_notMem]; simp [hi]
  have hj' : j ∈ Sᶜ := by rw [compl_eq_filter_notMem]; simp [hj]
  calc cutRank (applyCZ i j ψ) S = cutRank (applyCZ i j ψ) Sᶜ := cutRank_compl _ S
    _ = cutRank ψ Sᶜ := cutRank_applyCZ_of_mem_mem ψ Sᶜ hi' hj'
    _ = cutRank ψ S := (cutRank_compl ψ S).symm

/-- **A one-edge `CZ` layer with both endpoints in `S` preserves the cut rank.** -/
theorem cutRank_applyCZLayer_single_mem {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) :
    cutRank (applyCZLayer ({(u, v)} : Finset (Fin n × Fin n)) ψ) S = cutRank ψ S := by
  rw [applyCZLayer_singleton]
  exact cutRank_applyCZ_of_mem_mem ψ S hu hv

/-- **A one-edge `CZ` layer with both endpoints outside `S` preserves the cut
rank.** -/
theorem cutRank_applyCZLayer_single_notMem {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    {u v : Fin n} (hu : u ∉ S) (hv : v ∉ S) :
    cutRank (applyCZLayer ({(u, v)} : Finset (Fin n × Fin n)) ψ) S = cutRank ψ S := by
  rw [applyCZLayer_singleton]
  exact cutRank_applyCZ_of_notMem_notMem ψ S hu hv

/-! ## 2. A product input has cut rank at most one -/

/-- The cut matrix of a product input is the rank-one matrix `rowAmp · colAmp`. -/
lemma cutMatrix_localProductState_eq_vecMulVec {n : ℕ} (S : Finset (Fin n))
    (u : (q : Fin n) → Bool → ℂ) :
    cutMatrix (localProductState u) S =
      Matrix.vecMulVec (fun a : ↥S → Bool => rowAmp S u a)
        (fun b : ComplIndex S → Bool => colAmp S u b) := by
  ext a b
  rw [cutMatrix_apply_eq, localProductState_glue, Matrix.vecMulVec_apply]

/-- **A product input has cut rank at most one.** -/
lemma cutRank_localProductState_le_one {n : ℕ} (S : Finset (Fin n))
    (u : (q : Fin n) → Bool → ℂ) :
    cutRank (localProductState u) S ≤ 1 := by
  unfold cutRank
  rw [cutMatrix_localProductState_eq_vecMulVec]
  exact Matrix.rank_vecMulVec_le _ _

/-! ## 3. The single-gate tensor witness without the crossing hypothesis -/

/-- `CZ` is symmetric in the two endpoints of the edge. -/
lemma czPhase_singleton_swap {n : ℕ} (u v : Fin n) (x : BitString n) :
    czPhase ({(u, v)} : Finset (Fin n × Fin n)) x =
      czPhase ({(v, u)} : Finset (Fin n × Fin n)) x := by
  rw [czPhase_singleton, czPhase_singleton]
  unfold czKernel
  by_cases hu : x u = true <;> by_cases hv : x v = true <;> simp [hu, hv]

/-- The one-edge `CZ` layer is symmetric in its two endpoints. -/
lemma applyCZLayer_singleton_swap {n : ℕ} (u v : Fin n) (ψ : State n) :
    applyCZLayer ({(u, v)} : Finset (Fin n × Fin n)) ψ =
      applyCZLayer ({(v, u)} : Finset (Fin n × Fin n)) ψ := by
  funext x
  rw [applyCZLayer_eq_smul, applyCZLayer_eq_smul, czPhase_singleton_swap]

/-- **P9.90 without the crossing hypothesis.**  For the single-gate state on a product
input, `2 ≤ cutRank` alone forces `t_×(S) = 2`.

A gate that is local to one side (`u,v ∈ S` or `u,v ∉ S`) preserves the cut rank of
the product input, which is at most one, so it cannot give rank at least two.  The
gate therefore straddles the cut; if it does so with `v ∈ S, u ∉ S`, swap its
endpoints (`applyCZLayer_singleton_swap`) and apply `tx_eq_two_singleGate`. -/
theorem tx_eq_two_singleGate_of_rank {n : ℕ} {S : Finset (Fin n)} {u v : Fin n}
    (w : (q : Fin n) → Bool → ℂ)
    (hrank : 2 ≤ cutRank (applyCZLayer ({(u, v)} : Finset (Fin n × Fin n))
      (localProductState w)) S) :
    tx (applyCZLayer ({(u, v)} : Finset (Fin n × Fin n)) (localProductState w)) S = 2 := by
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · exfalso
      have h := cutRank_applyCZLayer_single_mem (localProductState w) S hu hv
      have hle := cutRank_localProductState_le_one S w
      omega
    · exact tx_eq_two_singleGate w ⟨hu, hv⟩ hrank
  · by_cases hv : v ∈ S
    · rw [applyCZLayer_singleton_swap u v] at hrank ⊢
      exact tx_eq_two_singleGate w ⟨hv, hu⟩ hrank
    · exfalso
      have h := cutRank_applyCZLayer_single_notMem (localProductState w) S hu hv
      have hle := cutRank_localProductState_le_one S w
      omega

end

end QuantumComplexityTheory.Shallow2DBoundary
