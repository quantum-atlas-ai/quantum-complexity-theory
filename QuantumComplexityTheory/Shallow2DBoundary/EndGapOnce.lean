/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.InterfaceCounting

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.97, the end gaps pay only one cut

Source: `DELTA2D-P25.md` §9.35.2 (lemma P9.97, source label P29-1a). Refinement of the interface
counting of `P9.76`: with the gaps `G_0 < C_1 < G_1 < ... < C_{k_C} < G_{k_C}` of the column order,

  `I_p(A : C | B) ≤ (2 g_int + g_end) log D`,

where `g_int` is the number of **interior** gaps (`1 ≤ j ≤ k_C - 1`) that contain `A` and `g_end` the
number of **end** gaps (`j = 0` and `j = k_C`) that contain `A`. Compared with `P9.76`'s
`2 (k_C + 1) log D`: an end gap sees all of `C` on one side, so one interface bound suffices; and a
gap with no `A` contributes `0` (the term of the chain rule is the CMI of an empty set).

**What is formalised.** The list `s0 :: (mid ++ [sk])` represents the gaps: `s0` is the left end gap,
`mid` the interior gaps, `sk` the right end gap. Then
* `chainSum_append`: the chain sum splits over concatenation;
* `chainSum_le_indicator`: each piece bounded by `2 log D` (for every conditioning set) gives the
  chain sum bounded by `Σ_j (if A_j ≠ ∅ then 2 log D else 0)` (empty pieces contribute exactly `0`);
* `map_indicator_sum`: that sum is `#{j : A_j ≠ ∅} · (2 log D)`;
* `end_piece_bound`: an end piece bounded by `log D` costs `(if A_j ≠ ∅ then 1 else 0) log D`;
* `end_cost_algebra`: the arithmetic combination;
* `end_gap_counting`: the main statement, `I ≤ (2 g_int + g_end) log D`.

**Not formalised.** The interface bound `log D` itself is a hypothesis on each piece (the bridge from
the rank argument of `P9.75` is not built, as in `P9.76`). The geometric bookkeeping — identifying
the gaps with the maximal contiguous segments of the column set of `C`, and the width accounting
`(2l-1) g_int + l g_end + k_C ≤ W` of `P9.98` — is not formalised: the list structure encodes the role
of each gap.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.EndGapOnce

open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.InterfaceCounting
open scoped BigOperators

variable {n : ℕ}

/-- The number of nonempty pieces of a list of sets. -/
def nonemptyCount : List (Finset (Fin n)) → ℕ
  | [] => 0
  | s :: l => (if s.Nonempty then 1 else 0) + nonemptyCount l

/-! ## 1. Splitting the chain sum -/

/-- **The chain sum splits over concatenation**: the second list is conditioned on the union of the
first. -/
theorem chainSum_append (p : Prob n) (B C : Finset (Fin n)) (l1 l2 : List (Finset (Fin n))) :
    chainSum p B C (l1 ++ l2) = chainSum p B C l1 + chainSum p (B ∪ unionAll l1) C l2 := by
  induction l1 generalizing B with
  | nil =>
      simp only [List.nil_append, chainSum_nil, unionAll_nil, Finset.union_empty]
      ring
  | cons s l ih =>
      simp only [List.cons_append, chainSum_cons, unionAll_cons]
      rw [ih (B ∪ s), Finset.union_assoc]
      ring

/-! ## 2. Bounding the chain sum by the indicator of the nonempty pieces -/

/-- **A chain sum is bounded by the sum of the per-piece costs.** If every piece is bounded by
`2 log D` (for every conditioning set), then the chain sum is at most the sum over the pieces of
`2 log D` for nonempty pieces and `0` for empty ones (an empty piece contributes exactly `0`). -/
theorem chainSum_le_indicator (p : Prob n) (B C : Finset (Fin n)) (As : List (Finset (Fin n)))
    {D : ℝ} (h : ∀ s ∈ As, ∀ B' : Finset (Fin n), classicalCMI p s B' C ≤ 2 * Real.log D) :
    chainSum p B C As ≤ (As.map (fun s => if s.Nonempty then 2 * Real.log D else 0)).sum := by
  induction As generalizing B with
  | nil => simp
  | cons s l ih =>
      rw [chainSum_cons, List.map_cons, List.sum_cons]
      have hs : classicalCMI p s B C ≤ if s.Nonempty then 2 * Real.log D else 0 := by
        split_ifs with hne
        · exact h s List.mem_cons_self B
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
          exact le_of_eq (classicalCMI_empty_left p B C)
      have hl : chainSum p (B ∪ s) C l
          ≤ (l.map (fun t => if t.Nonempty then 2 * Real.log D else 0)).sum :=
        ih (B ∪ s) (fun t ht B' => h t (List.mem_cons_of_mem s ht) B')
      linarith

/-- **Counting the nonempty pieces**: the sum of the indicator costs is `#{nonempty} · c`. -/
theorem map_indicator_sum (l : List (Finset (Fin n))) (c : ℝ) :
    (l.map (fun s => if s.Nonempty then c else 0)).sum = (nonemptyCount l : ℝ) * c := by
  induction l with
  | nil => simp [nonemptyCount]
  | cons s l ih =>
      rw [List.map_cons, List.sum_cons, ih,
        show nonemptyCount (s :: l) = (if s.Nonempty then 1 else 0) + nonemptyCount l from rfl]
      split_ifs with hne
      · push_cast
        ring
      · push_cast
        ring

/-! ## 3. End gaps pay only one cut -/

/-- **An end piece costs one cut**: a piece bounded by `log D` costs
`(if A_j ≠ ∅ then 1 else 0) log D`; empty pieces cost exactly `0`. -/
theorem end_piece_bound (p : Prob n) (B C s : Finset (Fin n)) {D : ℝ}
    (h : classicalCMI p s B C ≤ Real.log D) :
    classicalCMI p s B C ≤ (if s.Nonempty then (1 : ℝ) else 0) * Real.log D := by
  split_ifs with hne
  · rw [one_mul]; exact h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, zero_mul]
    exact le_of_eq (classicalCMI_empty_left p B C)

/-- **The arithmetic combination of the gap costs.** -/
theorem end_cost_algebra (nc : ℕ) (i0 ik : ℝ) (L a0 am ak : ℝ)
    (ha0 : a0 ≤ i0 * L) (ham : am ≤ (nc : ℝ) * (2 * L)) (hak : ak ≤ ik * L) :
    a0 + (am + ak) ≤ (2 * (nc : ℝ) + i0 + ik) * L := by
  nlinarith

/-- **P9.97, end gaps pay only one cut.** The gaps are `s0` (left end), `mid` (interior) and `sk`
(right end). Each interior piece costs at most `2 log D`, each end piece at most `log D` (one
interface bound), and empty pieces cost `0`; hence

  `I_p(A : C | B) ≤ (2 g_int + g_end) log D`,

where `g_int` counts the nonempty interior gaps and `g_end` the nonempty end gaps. -/
theorem end_gap_counting (p : Prob n) (B C : Finset (Fin n)) (s0 : Finset (Fin n))
    (mid : List (Finset (Fin n))) (sk : Finset (Fin n)) {D : ℝ} (hD : 1 ≤ D)
    (h0 : classicalCMI p s0 B C ≤ Real.log D)
    (hm : ∀ s ∈ mid, ∀ B' : Finset (Fin n), classicalCMI p s B' C ≤ 2 * Real.log D)
    (hk : classicalCMI p sk ((B ∪ s0) ∪ unionAll mid) C ≤ Real.log D) :
    classicalCMI p (unionAll (s0 :: (mid ++ [sk]))) B C ≤
      (2 * (nonemptyCount mid : ℝ) + (if s0.Nonempty then 1 else 0)
        + (if sk.Nonempty then 1 else 0)) * Real.log D := by
  have hlog : 0 ≤ Real.log D := Real.log_nonneg hD
  -- expand the chain sum over the gaps
  have hexp : chainSum p B C (s0 :: (mid ++ [sk]))
      = classicalCMI p s0 B C
        + (chainSum p (B ∪ s0) C mid + classicalCMI p sk ((B ∪ s0) ∪ unionAll mid) C) := by
    rw [show (s0 :: (mid ++ [sk])) = [s0] ++ (mid ++ [sk]) from rfl,
      chainSum_append p B C [s0] (mid ++ [sk]),
      chainSum_append p (B ∪ unionAll [s0]) C mid [sk]]
    simp only [chainSum_cons, chainSum_nil, unionAll_cons, unionAll_nil, Finset.union_empty,
      add_zero]
  -- the three bounds
  have h1 : classicalCMI p s0 B C ≤ (if s0.Nonempty then (1 : ℝ) else 0) * Real.log D :=
    end_piece_bound p B C s0 h0
  have h2 : chainSum p (B ∪ s0) C mid ≤ (nonemptyCount mid : ℝ) * (2 * Real.log D) := by
    rw [← map_indicator_sum mid (2 * Real.log D)]
    exact chainSum_le_indicator p (B ∪ s0) C mid hm
  have h3 : classicalCMI p sk ((B ∪ s0) ∪ unionAll mid) C
      ≤ (if sk.Nonempty then (1 : ℝ) else 0) * Real.log D :=
    end_piece_bound p ((B ∪ s0) ∪ unionAll mid) C sk hk
  rw [classicalCMI_chain, hexp]
  exact end_cost_algebra (nonemptyCount mid) (if s0.Nonempty then (1 : ℝ) else 0)
    (if sk.Nonempty then (1 : ℝ) else 0) (Real.log D) _ _ _ h1 h2 h3

end QuantumComplexityTheory.Shallow2DBoundary.EndGapOnce
