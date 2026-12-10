/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.CausalCone

set_option autoImplicit false

/-!

# The geometric bound on causal cones

A cell within Chebyshev distance `r` of `v` has each coordinate in an interval of
length `2r+1`. Hence the grid ball has at most `(2r+1)^2` cells, and the causal
cone of a nearest-neighbour circuit of depth `D` has at most `(2D+1)^2` cells.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

/-- One coordinate window: values within `r` of `v`. -/
def coordWindow {W : ℕ} (v : Fin W) (r : ℕ) : Finset (Fin W) :=
  Finset.univ.filter (fun u => v.val - r ≤ u.val ∧ u.val ≤ v.val + r)

/-- A coordinate window has at most `2r+1` values. -/
lemma coordWindow_card_le {W : ℕ} (v : Fin W) (r : ℕ) :
    (coordWindow v r).card ≤ 2 * r + 1 := by
  let f : ↥(coordWindow v r) → Fin (2 * r + 1) := fun u =>
    ⟨u.1.val - (v.val - r), by
      have hu := u.2
      simp only [coordWindow, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have ha := a.2
    have hb := b.2
    simp only [coordWindow, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have h := congrArg Fin.val hab
    simp only [f] at h
    omega
  have h := Fintype.card_le_of_injective f hf
  simpa using h

/-- From `Nat.dist a b ≤ r` get `a ≤ b + r`. -/
lemma le_add_of_nat_dist_le {a b r : ℕ} (h : Nat.dist a b ≤ r) : a ≤ b + r := by
  unfold Nat.dist at h
  omega

/-- From `Nat.dist a b ≤ r` get `b ≤ a + r`. -/
lemma le_add_of_nat_dist_le' {a b r : ℕ} (h : Nat.dist a b ≤ r) : b ≤ a + r := by
  unfold Nat.dist at h
  omega

/-- The grid ball of radius `r` around `v`. -/
def ballV {W H : ℕ} (v : GridV W H) (r : ℕ) : Finset (GridV W H) :=
  Finset.univ.filter (fun u => cheb v u ≤ r)

/-- The ball is contained in the product of the two coordinate windows. -/
lemma ballV_subset_product {W H : ℕ} (v : GridV W H) (r : ℕ) :
    ballV v r ⊆ (coordWindow v.1 r).product (coordWindow v.2 r) := by
  rintro ⟨a, b⟩ hu
  simp only [ballV, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  change (a, b) ∈ coordWindow v.1 r ×ˢ coordWindow v.2 r
  rw [Finset.mem_product]
  simp only [coordWindow, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold cheb at hu
  rw [max_le_iff] at hu
  change Nat.dist v.1 a ≤ r ∧ Nat.dist v.2 b ≤ r at hu
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact Nat.sub_le_iff_le_add.mpr (le_add_of_nat_dist_le hu.1)
  · exact le_add_of_nat_dist_le' hu.1
  · exact Nat.sub_le_iff_le_add.mpr (le_add_of_nat_dist_le hu.2)
  · exact le_add_of_nat_dist_le' hu.2

/-- **The grid ball has at most `(2r+1)^2` cells.** -/
lemma ballV_card_le {W H : ℕ} (v : GridV W H) (r : ℕ) :
    (ballV v r).card ≤ (2 * r + 1) ^ 2 := by
  calc (ballV v r).card ≤ ((coordWindow v.1 r).product (coordWindow v.2 r)).card :=
        Finset.card_le_card (ballV_subset_product v r)
    _ = (coordWindow v.1 r).card * (coordWindow v.2 r).card := Finset.card_product _ _
    _ ≤ (2 * r + 1) * (2 * r + 1) :=
        Nat.mul_le_mul (coordWindow_card_le v.1 r) (coordWindow_card_le v.2 r)
    _ = (2 * r + 1) ^ 2 := by ring

/-- The row-major indexing map from grid cells to positions is injective. -/
lemma gridOf_injective {W H : ℕ} : Function.Injective (gridOf W H) := by
  intro a b h
  calc a = gridIdx W H (gridOf W H a) := (gridIdx_gridOf W H a).symm
    _ = gridIdx W H (gridOf W H b) := by rw [h]
    _ = b := gridIdx_gridOf W H b

/-- **The geometric bound**: a nearest-neighbour circuit of depth `D` has a
causal cone of at most `(2D+1)^2` cells. -/
theorem circuitCone_card_le (C : Shallow2DCircuit)
    (hC : IsNearestNeighbor C) (v : Fin (C.W * C.H)) :
    (circuitCone C v).card ≤ (2 * C.D + 1) ^ 2 := by
  classical
  have hinj : Function.Injective (gridOf C.W C.H) := gridOf_injective
  have himg : (circuitCone C v).image (gridOf C.W C.H) ⊆
      ballV (gridOf C.W C.H v) C.D := by
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    simp only [ballV, Finset.mem_filter, Finset.mem_univ, true_and]
    exact circuitCone_gridDist_le C hC v x hx
  calc (circuitCone C v).card = ((circuitCone C v).image (gridOf C.W C.H)).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (ballV (gridOf C.W C.H v) C.D).card := Finset.card_le_card himg
    _ ≤ (2 * C.D + 1) ^ 2 := ballV_card_le _ _

/-- **Strict locality**: if `(2D+1)^2` is smaller than the grid, some input cell is
outside the causal cone of every fixed output cell. -/
theorem exists_not_mem_circuitCone (C : Shallow2DCircuit)
    (hC : IsNearestNeighbor C) (v : Fin (C.W * C.H))
    (h : (2 * C.D + 1) ^ 2 < C.W * C.H) :
    ∃ u, u ∉ circuitCone C v := by
  by_contra hnot
  simp only [not_exists, not_not] at hnot
  have hsub : (Finset.univ : Finset (Fin (C.W * C.H))) ⊆ circuitCone C v :=
    fun u _ => hnot u
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hbound := circuitCone_card_le C hC v
  omega

end QuantumComplexityTheory.Shallow2DBoundary
