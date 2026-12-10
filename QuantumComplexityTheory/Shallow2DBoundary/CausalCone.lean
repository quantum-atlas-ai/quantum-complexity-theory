/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.Shallow2DModel
import QuantumComplexityTheory.Shallow2DBoundary.DeltaStarGrid

set_option autoImplicit false

/-!

# Causal cones of shallow circuits

For a list of layers (last applied first), `coneAt v ls` is the set of input cells
that can influence the output cell `v` through those layers: going backwards, the head
of the list is the last layer applied and is met first. Every cell in the cone is within
grid distance `ls.length` of `v`, provided every gate connects grid neighbours.

Correction (2026-11-25). An earlier version composed the layers in the opposite order
(`neighborsOf E (coneAt v rest)`), which computes the set of *output* cells influenced by
`v`, not the backward cone. With that reading the light-cone independence statement is
false (33 counterexamples in 4000 circuits of a targeted family, see
the research notes notes). The size and distance bounds proved
here were unaffected, and are re-proved below for the corrected definition.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

/-- Triangle inequality for `Nat.dist`. -/
lemma nat_dist_triangle (a b c : ℕ) :
    Nat.dist a c ≤ Nat.dist a b + Nat.dist b c := by
  unfold Nat.dist
  omega

/-- The Chebyshev distance satisfies the triangle inequality. -/
theorem cheb_triangle {W H : ℕ} (u v w : GridV W H) :
    cheb u w ≤ cheb u v + cheb v w := by
  unfold cheb
  rw [max_le_iff]
  constructor
  · refine (nat_dist_triangle u.1 v.1 w.1).trans ?_
    exact Nat.add_le_add (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  · refine (nat_dist_triangle u.2 v.2 w.2).trans ?_
    exact Nat.add_le_add (Nat.le_max_right _ _) (Nat.le_max_right _ _)

/-- The grid distance satisfies the triangle inequality. -/
theorem gridDist_triangle {W H : ℕ} (u v w : Fin (W * H)) :
    gridDist W H u w ≤ gridDist W H u v + gridDist W H v w :=
  cheb_triangle (gridOf W H u) (gridOf W H v) (gridOf W H w)

/-- One backward step: add the other endpoint of every edge touching `S`. -/
def neighborsOf {N : ℕ} (E : Finset (Fin N × Fin N)) (S : Finset (Fin N)) : Finset (Fin N) :=
  S ∪ (E.filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)).image
    (fun e => if e.1 ∈ S then e.2 else e.1)

/-- One backward step adds at most one cell per edge. -/
lemma card_neighborsOf_le {N : ℕ} (E : Finset (Fin N × Fin N)) (S : Finset (Fin N)) :
    (neighborsOf E S).card ≤ S.card + E.card := by
  unfold neighborsOf
  refine (Finset.card_union_le _ _).trans ?_
  refine Nat.add_le_add_left ?_ _
  exact (Finset.card_image_le.trans (Finset.card_filter_le _ _))

/-- **The backward cone of a set of cells.** The layers are listed last applied first;
going backwards, the head layer is met first: it enlarges the set by the partner of every
edge that touches it, and the remaining layers are then processed. -/
def coneFrom {N : ℕ} : Finset (Fin N) → List (Finset (Fin N × Fin N)) → Finset (Fin N)
  | S, [] => S
  | S, E :: rest => coneFrom (neighborsOf E S) rest

/-- **The backward cone of a cell**: the input cells that can influence `v`. -/
def coneAt {N : ℕ} (v : Fin N) (ls : List (Finset (Fin N × Fin N))) : Finset (Fin N) :=
  coneFrom {v} ls

/-- **Distance bound for the cone from a set**: if every cell of `S` is within distance
`K` of `v`, every cell of the backward cone of `S` is within distance `K + ls.length`. -/
theorem gridDist_coneFrom_le {W H : ℕ} (v : Fin (W * H)) (K : ℕ) (S : Finset (Fin (W * H)))
    (hS : ∀ s ∈ S, gridDist W H v s ≤ K) :
    ∀ (ls : List (Finset (Fin (W * H) × Fin (W * H)))),
      (∀ E ∈ ls, ∀ e ∈ E, gridDist W H e.1 e.2 = 1) →
      ∀ u ∈ coneFrom S ls, gridDist W H v u ≤ K + ls.length := by
  intro ls
  induction ls generalizing S K with
  | nil =>
      intro _ u hu
      simp only [coneFrom] at hu
      simpa using hS u hu
  | cons E rest ih =>
      intro hE u hu
      have hErest : ∀ E' ∈ rest, ∀ e ∈ E', gridDist W H e.1 e.2 = 1 :=
        fun E' hE' e he => hE E' (List.mem_cons_of_mem _ hE') e he
      have hEhead : ∀ e ∈ E, gridDist W H e.1 e.2 = 1 :=
        fun e he => hE E (List.mem_cons_self ..) e he
      have hS' : ∀ s ∈ neighborsOf E S, gridDist W H v s ≤ K + 1 := by
        intro s hs
        simp only [neighborsOf, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hs
        rcases hs with hs | ⟨e, ⟨heE, htouch⟩, rfl⟩
        · exact Nat.le_succ_of_le (hS s hs)
        · by_cases h1 : e.1 ∈ S
          · have hw : gridDist W H v e.1 ≤ K := hS e.1 h1
            rw [ite_eq_left h1]
            have ht := gridDist_triangle (W := W) (H := H) v e.1 e.2
            rw [hEhead e heE] at ht
            omega
          · have h2 : e.2 ∈ S := by
              rcases htouch with h | h
              · exact absurd h h1
              · exact h
            have hw : gridDist W H v e.2 ≤ K := hS e.2 h2
            rw [ite_eq_right h1]
            have ht := gridDist_triangle (W := W) (H := H) v e.2 e.1
            rw [gridDist_comm (W := W) (H := H) e.2 e.1, hEhead e heE] at ht
            omega
      have hbound := ih (K := K + 1) (S := neighborsOf E S) hS' hErest u hu
      simp only [List.length_cons] at hbound ⊢
      omega

/-- **Distance bound for the cone**: every cell in the backward cone of `v` is within
distance `ls.length` of `v`, provided all gates are nearest-neighbour. -/
theorem gridDist_coneAt_le {W H : ℕ} (v : Fin (W * H)) :
    ∀ (ls : List (Finset (Fin (W * H) × Fin (W * H)))),
      (∀ E ∈ ls, ∀ e ∈ E, gridDist W H e.1 e.2 = 1) →
      ∀ u ∈ coneAt v ls, gridDist W H v u ≤ ls.length := by
  intro ls hE u hu
  have h := gridDist_coneFrom_le v 0 {v} (fun s hs => by rw [Finset.mem_singleton.mp hs]; simp) ls hE u hu
  simpa [coneAt] using h

/-- **The cone from a set has at most the size of the set plus the number of gates.** -/
theorem card_coneFrom_le {N : ℕ} (S : Finset (Fin N)) (ls : List (Finset (Fin N × Fin N))) :
    (coneFrom S ls).card ≤ S.card + (ls.map Finset.card).sum := by
  induction ls generalizing S with
  | nil => simp [coneFrom]
  | cons E rest ih =>
      rw [coneFrom, List.map_cons, List.sum_cons]
      have h1 := card_neighborsOf_le E S
      have h2 := ih (neighborsOf E S)
      omega

/-- **Cone size is bounded by one plus the number of gates.** -/
theorem card_coneAt_le {N : ℕ} (v : Fin N) :
    ∀ (ls : List (Finset (Fin N × Fin N))),
      (coneAt v ls).card ≤ 1 + (ls.map Finset.card).sum
  := by
  intro ls
  have h := card_coneFrom_le ({v} : Finset (Fin N)) ls
  simpa [coneAt] using h

/-- The backward causal cone of an output cell of a shallow circuit. The layers are
applied from `0` to `D - 1`, so the reversed list is last applied first. -/
noncomputable def circuitCone (C : Shallow2DCircuit)
    (v : Fin (C.W * C.H)) : Finset (Fin (C.W * C.H)) :=
  coneAt v (List.ofFn C.layers).reverse

/-- **The circuit cone has at most one plus the total number of gates.** -/
theorem card_circuitCone_le (C : Shallow2DCircuit) (v : Fin (C.W * C.H)) :
    (circuitCone C v).card ≤
      1 + ∑ d : Fin C.D, (C.layers d).card := by
  have h := card_coneAt_le v (List.ofFn C.layers).reverse
  simpa [circuitCone, List.sum_reverse, List.sum_ofFn] using h

/-- **Every input cell in the causal cone is within distance `D`.** -/
theorem circuitCone_gridDist_le (C : Shallow2DCircuit)
    (hC : IsNearestNeighbor C) (v : Fin (C.W * C.H)) :
    ∀ u ∈ circuitCone C v, gridDist C.W C.H v u ≤ C.D := by
  intro u hu
  have hlen : (List.ofFn C.layers).reverse.length = C.D := by simp
  have hE : ∀ E ∈ (List.ofFn C.layers).reverse,
      ∀ e ∈ E, gridDist C.W C.H e.1 e.2 = 1 := by
    intro E hE e he
    rw [List.mem_reverse, List.mem_ofFn] at hE
    obtain ⟨d, rfl⟩ := hE
    exact hC d e he
  have hbound := gridDist_coneAt_le (W := C.W) (H := C.H) v _ hE u hu
  simpa [circuitCone, hlen] using hbound

end QuantumComplexityTheory.Shallow2DBoundary
