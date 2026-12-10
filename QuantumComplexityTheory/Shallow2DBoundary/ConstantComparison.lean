/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.InducedMatchingExtraction

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P26-3.6, the constant comparison: `12 t ≥ E` on every cut along every order

Source: `VALT-LOWER-P26.md`, proposition 3.6 (constant comparison) and §4.1 (the audit A1);
inventory `P26-3.6`.

**Minimal model.** An order of the `W × H` grid is a list `π` of its vertices; the cut after position
`k` is the cutPrefix `cutPrefix π k`; `E` is the number of edges of `G_alt` crossing it; `t` is the size of an
induced matching inside the crossing edges (the repository's `IsInducedMatching`).

**What is proved.**

*`prefix_induced_matching`*: for every grid, every order and every position, there is an induced matching
`M` inside the crossing edges of the cutPrefix with `12 |M| ≥ E`. `prefix_matching_ge_div_twelve` is the
same with the fraction `t ≥ E / 12` of the source. This is the theorem of `P9.82`
(`exists_induced_matching_ge_div_twelve`), which holds for every set of vertices, read along the cuts of
an order.

*`worst_cut`*: along every order there is a position where `E` is largest, the `k*` of the source;
`worst_cut_induced_matching`: the constant comparison holds there.

**The audit of the source.** A1 runs the constant comparison on 14 shapes × 10 orders (row, column,
snake row, snake column, diagonal, anti-diagonal, three random orders of fixed seeds), at the worst cut
of each order: 126 of 126 rows satisfy `12 t ≥ E`. By `worst_cut_induced_matching` no computation is
needed for that count: the inequality holds for every shape, every order and every cut. The checker
A probe script reproduces the audit anyway: the 126 rows with the
orders of the source, the construction of the repository at every cut and the greedy construction of the
source at the worst cut.

**What is not a theorem here.** The diagnostic numbers that follow the count in the source — the median
`E / rank = 1.556` over the rows, the bond `2^{E/1.56}`, the failures `rank < matching` on two rows, the
typical rows — are statistics of the audit. They are recomputed by the checker and labelled as numbers.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ConstantComparison

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary

/-- The cut after position `k` along the order `π`: the first `k` vertices. -/
def cutPrefix {W H : ℕ} (π : List (GridV W H)) (k : ℕ) : Finset (GridV W H) := (π.take k).toFinset

/-- `E`: the number of edges of `G_alt` crossing the cut after position `k`. -/
def cutEdgesCard {W H : ℕ} (π : List (GridV W H)) (k : ℕ) : ℕ :=
  (cutCrossingEdges (gAltEdges W H) (cutPrefix π k)).card

/-- **The constant comparison along an order.** For every grid, every order and every position there is
an induced matching inside the crossing edges of the cutPrefix with `12 |M| ≥ E`. -/
theorem prefix_induced_matching (W H : ℕ) (π : List (GridV W H)) (k : ℕ) :
    ∃ M : Finset (GridEdge W H),
      IsInducedMatching (gAltEdges W H) (cutPrefix π k) M ∧ 12 * M.card ≥ cutEdgesCard π k :=
  exists_induced_matching_ge_div_twelve W H (cutPrefix π k)

/-- The same with the fraction of the source: `t ≥ E / 12`. -/
theorem prefix_matching_ge_div_twelve (W H : ℕ) (π : List (GridV W H)) (k : ℕ) :
    ∃ M : Finset (GridEdge W H),
      IsInducedMatching (gAltEdges W H) (cutPrefix π k) M ∧ cutEdgesCard π k / 12 ≤ M.card := by
  obtain ⟨M, hM, h⟩ := prefix_induced_matching W H π k
  have hdiv := Nat.div_add_mod (cutEdgesCard π k) 12
  have step : 12 * (cutEdgesCard π k / 12) ≤ 12 * M.card := by
    have h' : 12 * M.card ≥ cutEdgesCard π k := h
    omega
  exact ⟨M, hM, Nat.le_of_mul_le_mul_left step (by norm_num : (0 : ℕ) < 12)⟩

/-- Along every order there is a worst cut: a position `k ≤ |π|` where `E` is largest. -/
theorem worst_cut {W H : ℕ} (π : List (GridV W H)) :
    ∃ k : ℕ, k ≤ π.length ∧ ∀ j ≤ π.length, cutEdgesCard π j ≤ cutEdgesCard π k := by
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range (π.length + 1)) (cutEdgesCard π)
    (by simp : (Finset.range (π.length + 1)).Nonempty)
  refine ⟨k, by have := Finset.mem_range.1 hk; omega, fun j hj => ?_⟩
  exact hmax j (Finset.mem_range.2 (by omega))

/-- **The constant comparison at the worst cut of an order**, the `k*` of the source. -/
theorem worst_cut_induced_matching (W H : ℕ) (π : List (GridV W H)) :
    ∃ k : ℕ, (∀ j ≤ π.length, cutEdgesCard π j ≤ cutEdgesCard π k) ∧
      ∃ M : Finset (GridEdge W H),
        IsInducedMatching (gAltEdges W H) (cutPrefix π k) M ∧ 12 * M.card ≥ cutEdgesCard π k := by
  obtain ⟨k, -, hmax⟩ := worst_cut (W := W) (H := H) π
  exact ⟨k, hmax, prefix_induced_matching W H π k⟩

end QuantumComplexityTheory.Shallow2DBoundary.ConstantComparison
