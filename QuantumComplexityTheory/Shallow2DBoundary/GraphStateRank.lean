/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.CrossKernelRank
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

/-!

# shallow-2d formalization: the rank formula for graph states

This file is **infrastructure** for the graph-state line of the shallow-2d
formalization (`T9.24` in the research notes).  It closes
the algebraic gap left open by `CrossKernelRank.lean`: the crossing map is linear
over `F₂`, its image is the underlying set of a finite-dimensional `F₂`-subspace,
and a finite `F₂`-vector space of dimension `d` has exactly `2 ^ d` elements.

* §1 turns the Boolean crossing map `crossMap G S` into an `F₂`-linear map
  `crossLin G S` and shows that the two have the same image and the same range.
* §2 identifies `f2Rank G S` with the `F₂`-dimension of `LinearMap.range (crossLin G S)`.
* §3 proves `card_image_crossMap G S :
  (univ.image (crossMap G S)).card = 2 ^ f2Rank G S`.
* §4 deduces the rank formula
  `cutRank (graphState G) S = 2 ^ f2Rank G S`
  from `rank_crossKernel_eq_image_card` and
  `cutRank_graphState_eq_rank_crossKernel`, together with the conditional form
  `cutRank_graphState_eq_two_pow_of_image_card`.

**Hypothesis on the graph.**  As in `CrossKernelRank.lean`, the rank formula uses
`hG : ∀ i j, (i, j) ∈ G → (j, i) ∉ G`, i.e. that the finite edge set `G` stores
one orientation of every undirected edge.  The purely linear-algebraic statements
about `crossMap` / `crossLin` and the cardinality formula do *not* need `hG`.

**Boundary.**  This file proves the rank formula for an arbitrary cut `S` of an
oriented simple graph, with the `F₂` rank taken to be the dimension of the span of
the crossing map.  It does not identify that dimension with the rank of an explicit
adjacency submatrix `Γ[S, Sᶜ]`; that identification is the remaining step towards
the full inventory statement `T9.24`.

A companion note, `GraphStateRank.README.md` in this directory, records the
statements, the proof strategy and the remaining gap towards `T9.24`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped BigOperators

variable {n : ℕ}

/-! ## 1. The crossing map as an `F₂`-linear map -/

/-- The `F₂`-linear crossing map: `crossLin G S c i = ∑ j, bipAdj G S i j * c j`. -/
def crossLin (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    (ComplIndex S → ZMod 2) →ₗ[ZMod 2] (↥S → ZMod 2) where
  toFun c := fun i => ∑ j : ComplIndex S, bipAdj G S i j * c j
  map_add' c d := by
    ext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring

@[simp] lemma crossLin_apply (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (c : ComplIndex S → ZMod 2) (i : ↥S) :
    crossLin G S c i = ∑ j : ComplIndex S, bipAdj G S i j * c j := rfl

/-- Pointwise `Bool → ZMod 2` conversion of an `Sᶜ`-side assignment. -/
def assignEquivCompl (S : Finset (Fin n)) :
    (ComplIndex S → Bool) ≃ (ComplIndex S → ZMod 2) :=
  Equiv.piCongrRight (fun _ => boolEquivZMod2)

@[simp] lemma assignEquivCompl_apply (S : Finset (Fin n))
    (b : ComplIndex S → Bool) (j : ComplIndex S) :
    assignEquivCompl S b j = boolToF2 (b j) := rfl

/-- The Boolean crossing map is the linear crossing map precomposed with the
pointwise `Bool → ZMod 2` conversion. -/
lemma crossMap_eq_crossLin_comp (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    crossMap G S = crossLin G S ∘ assignEquivCompl S := by
  funext b
  rfl

/-- The range of the Boolean crossing map is the range of the linear crossing map. -/
lemma range_crossMap_eq_range_crossLin (G : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) :
    Set.range (crossMap G S) = Set.range (crossLin G S) := by
  rw [crossMap_eq_crossLin_comp, Set.range_comp,
    (assignEquivCompl S).surjective.range_eq, Set.image_univ]

/-- The image finset of the Boolean crossing map is the image finset of the linear
crossing map. -/
lemma image_crossMap_eq_image_crossLin (G : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) :
    Finset.univ.image (crossMap G S) = Finset.univ.image (crossLin G S) := by
  classical
  rw [crossMap_eq_crossLin_comp, Finset.image_comp, Finset.image_univ_equiv]

/-! ## 2. The `F₂` rank as the dimension of the range -/

/-- The `F₂` rank of the cut: the dimension of the span of the crossing image. -/
def f2Rank (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) : ℕ :=
  Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (crossMap G S)))

/-- The range of a linear map is the span of its range. -/
lemma range_eq_span_range {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (L : M →ₗ[R] N) :
    LinearMap.range L = Submodule.span R (Set.range L) := by
  apply le_antisymm
  · intro x hx
    exact Submodule.subset_span (LinearMap.coe_range L ▸ hx)
  · rw [Submodule.span_le]
    intro x hx
    exact LinearMap.mem_range.mpr (Set.mem_range.mp hx)

/-- **The `F₂` rank is the dimension of the range of the linear crossing map.** -/
lemma f2Rank_eq_finrank_range (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    f2Rank G S = Module.finrank (ZMod 2) (LinearMap.range (crossLin G S)) := by
  unfold f2Rank
  rw [range_crossMap_eq_range_crossLin, range_eq_span_range]

/-- The cardinality of the range is the cardinality of the image finset. -/
lemma card_range_eq_image_card (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    Fintype.card (LinearMap.range (crossLin G S)) =
      (Finset.univ.image (crossLin G S)).card := by
  classical
  rw [← Fintype.card_coe (Finset.univ.image (crossLin G S))]
  refine Fintype.card_congr (Set.equivOfEq ?_)
  rw [LinearMap.coe_range, Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-! ## 3. The image cardinality is `2 ^ f2Rank` -/

/-- **The crossing image has `2 ^ f2Rank` elements.**  The crossing map is
`F₂`-linear, its image is the range of a finite-dimensional `F₂`-vector space, and
a finite `F₂`-vector space of dimension `d` has `2 ^ d` elements. -/
theorem card_image_crossMap (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    (Finset.univ.image (crossMap G S)).card = 2 ^ f2Rank G S := by
  classical
  rw [image_crossMap_eq_image_crossLin, ← card_range_eq_image_card,
    Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.range (crossLin G S)),
    ZMod.card, f2Rank_eq_finrank_range]

/-! ## 4. The cut-rank formula for graph states -/

/-- **T9.24, rank formula for graph states.**  For a finite edge set `G` storing one
orientation of every undirected edge and any cut `S`, the cut rank of the graph state
is `2 ^ f2Rank G S`. -/
theorem cutRank_graphState_eq_two_pow_f2Rank (G : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) (hG : ∀ i j, (i, j) ∈ G → (j, i) ∉ G) :
    cutRank (graphState G) S = 2 ^ f2Rank G S := by
  rw [cutRank_graphState_eq_rank_crossKernel, rank_crossKernel_eq_image_card G S hG,
    card_image_crossMap]

/-- **Conditional form of the rank formula.**  If the crossing image has cardinality
`2 ^ k`, then the cut rank is `2 ^ k`. -/
theorem cutRank_graphState_eq_two_pow_of_image_card (G : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) (k : ℕ) (hG : ∀ i j, (i, j) ∈ G → (j, i) ∉ G)
    (h : (Finset.univ.image (crossMap G S)).card = 2 ^ k) :
    cutRank (graphState G) S = 2 ^ k := by
  rw [cutRank_graphState_eq_rank_crossKernel, rank_crossKernel_eq_image_card G S hG, h]

end

end QuantumComplexityTheory.Shallow2DBoundary
