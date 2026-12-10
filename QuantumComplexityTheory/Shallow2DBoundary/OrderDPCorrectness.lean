/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.TakeDrop
import QuantumComplexityTheory.Shallow2DBoundary.CutRankDegenerate
import QuantumComplexityTheory.Shallow2DBoundary.ValtGraphStateRank

set_option autoImplicit false

/-!

# shallow-2d formalization: correctness of the all-order DP (`P9.57`)

This file isolates the **combinatorial** content of the all-order dynamic programme
of `P9.57` (`§9.28.3` of
the research draft).  Everything is
stated for an abstract weight function

`r : Finset (Fin n) → ℕ`

on subsets, so no graph-state specifics enter: the graph-state specialisation
`r S = f2Rank (gAltEdgeFinset W H) S` is only instantiated in §4 as an interface.

The two quantities compared are:

* `dp r S`, the subset DP
  `dp r ∅ = 0`, `dp r S = max (r S) (min_{v ∈ S} dp r (S \ {v}))` for `S ≠ ∅`;
* `orderMax r l`, the maximum of `r` over the prefixes of a linear order `l`
  (the empty prefix and the full list both count).

The formal content of `P9.57` is then a pair of inequalities:

* `dp_le_orderMax` — **every** order `l` of `S` has `dp r S ≤ orderMax r l`
  (peel the last element of `l` and use the induction hypothesis);
* `exists_order_orderMax_eq_dp` — **some** order of `S` attains
  `orderMax r l = dp r S` (choose the last element `v` minimising
  `dp r (S.erase v)`, then append `v` to the order obtained by induction).

Together they say that `dp r S` is the least value of `orderMax` over the orders of
`S` (`isLeast_orderMax`): no "minimum over all orders" object is defined, the two
sides are related through the recursive DP and the two inequalities instead.

## Hypothesis `r ∅ = 0`

The empty order has value `orderMax r [] = r ∅`, while the DP starts at `dp r ∅ = 0`.
The upper bound `dp_le_orderMax` therefore holds unconditionally, but the
attainment statement (and hence `isLeast_orderMax`) needs `hr0 : r ∅ = 0`.  This is
exactly the situation of the graph-state member, where `f2Rank G ∅ = 0`
(`gAltCutRank_empty`).

## Boundary

This is the **general correctness** of the all-order DP, not a complexity claim:
nothing here asserts the `O(2^n n^2 / 64)` bit-parallel running time recorded in
`P9.57`, nothing asserts the shape table `P9.58` or the cutwidth characterisation
`P9.56`, and the graph-state rank formula `cutRank = 2 ^ f2Rank` is only quoted
(`cutRank_gAltGraph_eq_two_pow_f2Rank`, `T9.31`), not reproved.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

variable {n : ℕ}

/-! ## 1. Linear orders of a finite set -/

/-- **A linear order of `S`**: a repetition-free list whose entries are exactly the
elements of `S`. -/
def IsOrder (l : List (Fin n)) (S : Finset (Fin n)) : Prop :=
  l.Nodup ∧ l.toFinset = S

namespace IsOrder

variable {l : List (Fin n)} {S : Finset (Fin n)}

lemma nodup (h : IsOrder l S) : l.Nodup := h.1

lemma toFinset (h : IsOrder l S) : l.toFinset = S := h.2

/-- **An order of the empty set is the empty list.** -/
lemma eq_nil_iff {l : List (Fin n)} : IsOrder l (∅ : Finset (Fin n)) ↔ l = [] := by
  constructor
  · intro h
    exact (List.toFinset_eq_empty_iff l).mp h.toFinset
  · rintro rfl
    exact ⟨List.nodup_nil, rfl⟩

/-- **An order of `S` is nonempty exactly when `S` is nonempty.** -/
lemma ne_nil_iff (h : IsOrder l S) : l ≠ [] ↔ S ≠ ∅ := by
  constructor
  · intro hl hS
    exact hl ((List.toFinset_eq_empty_iff l).mp (h.toFinset.trans hS))
  · intro hS hl
    exact hS (h.toFinset.symm.trans ((List.toFinset_eq_empty_iff l).mpr hl))

/-- **The last element of an order of `S` lies in `S`.** -/
lemma getLast_mem (h : IsOrder l S) (hl : l ≠ []) : l.getLast hl ∈ S := by
  rw [← h.toFinset]
  exact List.mem_toFinset.mpr (List.getLast_mem hl)

/-- **Peeling the last element**: dropping the last entry of an order of `S` gives an
order of `S` with that entry removed. -/
lemma dropLast (h : IsOrder l S) (hl : l ≠ []) :
    IsOrder l.dropLast (S.erase (l.getLast hl)) := by
  have hsplit : l.dropLast ++ [l.getLast hl] = l := List.dropLast_append_getLast hl
  have hnodup' : (l.dropLast ++ [l.getLast hl]).Nodup := by
    rw [hsplit]
    exact h.nodup
  have hdisj : ∀ a ∈ l.dropLast, ∀ b ∈ [l.getLast hl], a ≠ b :=
    (List.nodup_append.mp hnodup').2.2
  have hnot : l.getLast hl ∉ l.dropLast.toFinset := by
    rw [List.mem_toFinset]
    intro hmem
    exact hdisj _ hmem _ (List.mem_singleton_self _) rfl
  refine ⟨(List.nodup_append.mp hnodup').1, ?_⟩
  have hset : l.toFinset = insert (l.getLast hl) l.dropLast.toFinset := by
    conv_lhs => rw [← hsplit]
    simp [List.toFinset_append]
  rw [← h.toFinset, hset, Finset.erase_insert hnot]

end IsOrder

/-! ## 2. The maximum of `r` over the prefixes of a list -/

/-- **Prefix maximum**: `orderMax r l` is the maximum of the cut weight `r` over the
prefixes of `l` of length `k = 0, 1, …, l.length`.  The empty prefix and the full
list are both included. -/
def orderMax (r : Finset (Fin n) → ℕ) (l : List (Fin n)) : ℕ :=
  (Finset.range (l.length + 1)).sup fun k => r (l.take k).toFinset

/-- The value of the empty order is the weight of the empty set. -/
@[simp] lemma orderMax_nil (r : Finset (Fin n) → ℕ) :
    orderMax r ([] : List (Fin n)) = r ∅ := by
  simp [orderMax]

/-- **Every prefix weight is at most the order value.** -/
lemma le_orderMax (r : Finset (Fin n) → ℕ) (l : List (Fin n)) {k : ℕ}
    (hk : k ≤ l.length) : r (l.take k).toFinset ≤ orderMax r l :=
  Finset.le_sup (f := fun k => r (l.take k).toFinset)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- **The full list is one of the prefixes**: the weight of `S` is at most the value
of any order of `S`. -/
lemma le_orderMax_self (r : Finset (Fin n) → ℕ) (l : List (Fin n)) :
    r l.toFinset ≤ orderMax r l := by
  have := le_orderMax r l (le_refl l.length)
  rwa [List.take_length] at this

/-- **Appending one element**: the prefixes of `l ++ [v]` are the prefixes of `l`
together with the full list `l ++ [v]`. -/
lemma orderMax_append_singleton (r : Finset (Fin n) → ℕ) (l : List (Fin n))
    (v : Fin n) :
    orderMax r (l ++ [v]) = max (orderMax r l) (r ((l ++ [v]).toFinset)) := by
  unfold orderMax
  have hlen : (l ++ [v]).length = l.length + 1 := by simp
  rw [hlen, Finset.range_add_one, Finset.sup_insert]
  have htake : (l ++ [v]).take (l.length + 1) = l ++ [v] :=
    List.take_of_length_le (by simp)
  have hcongr :
      (Finset.range (l.length + 1)).sup (fun k => r ((l ++ [v]).take k).toFinset) =
        (Finset.range (l.length + 1)).sup (fun k => r (l.take k).toFinset) := by
    refine Finset.sup_congr rfl ?_
    intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    rw [List.take_append_of_le_length hk]
  rw [htake, hcongr]
  exact sup_comm _ _

/-! ## 3. The all-order DP and its correctness -/

/-- **The subset DP of `P9.57`**: `dp r ∅ = 0` and, for nonempty `S`,
`dp r S = max (r S) (min_{v ∈ S} dp r (S \ {v}))`, the minimum running over
`S.attach` so that the recursive calls are manifestly on smaller sets. -/
def dp (r : Finset (Fin n) → ℕ) (S : Finset (Fin n)) : ℕ :=
  if h : S = ∅ then 0
  else
    max (r S)
      (S.attach.inf' (Finset.attach_nonempty_iff.mpr (Finset.nonempty_iff_ne_empty.mpr h))
        fun v => dp r (S.erase v.1))
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem v.2

/-- The DP value at the empty set is zero. -/
@[simp] lemma dp_empty (r : Finset (Fin n) → ℕ) : dp r ∅ = 0 := by
  rw [dp]
  simp

/-- **The DP recursion** at a nonempty set. -/
lemma dp_eq_max (r : Finset (Fin n) → ℕ) {S : Finset (Fin n)} (hS : S.Nonempty) :
    dp r S = max (r S)
      (S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) fun v => dp r (S.erase v.1)) := by
  rw [dp]
  rw [dite_eq_right (Finset.nonempty_iff_ne_empty.mp hS)]

/-- **The minimum in the DP recursion is a lower bound** for every one-element
deletion. -/
lemma inf_le_dp_erase (r : Finset (Fin n) → ℕ) {S : Finset (Fin n)} (hS : S.Nonempty)
    {v : Fin n} (hv : v ∈ S) :
    S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) (fun w => dp r (S.erase w.1)) ≤
      dp r (S.erase v) :=
  Finset.inf'_le _ (Finset.mem_attach S ⟨v, hv⟩)

/-- **The minimum in the DP recursion is attained** at some `v ∈ S`. -/
lemma exists_dp_erase_eq_inf (r : Finset (Fin n) → ℕ) {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    ∃ v ∈ S,
      dp r (S.erase v) =
        S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) (fun w => dp r (S.erase w.1)) := by
  obtain ⟨w, _hw, hwmin⟩ :=
    Finset.exists_mem_eq_inf' (Finset.attach_nonempty_iff.mpr hS)
      (fun w : ↥S => dp r (S.erase w.1))
  exact ⟨w.1, w.2, hwmin.symm⟩

/-- **Upper bound (any order)**: every order `l` of `S` has value at least the DP
value of `S`.  This direction needs no hypothesis on `r` at the empty set. -/
theorem dp_le_orderMax (r : Finset (Fin n) → ℕ) :
    ∀ (S : Finset (Fin n)) (l : List (Fin n)), IsOrder l S → dp r S ≤ orderMax r l := by
  intro S
  refine Finset.strongInductionOn S ?_
  intro S ih l h
  by_cases hS : S.Nonempty
  · have hl : l ≠ [] := (IsOrder.ne_nil_iff h).mpr (Finset.nonempty_iff_ne_empty.mp hS)
    have hv : l.getLast hl ∈ S := IsOrder.getLast_mem h hl
    have hdrop : IsOrder l.dropLast (S.erase (l.getLast hl)) := IsOrder.dropLast h hl
    have hih : dp r (S.erase (l.getLast hl)) ≤ orderMax r l.dropLast :=
      ih _ (Finset.erase_ssubset hv) l.dropLast hdrop
    have hmin : S.attach.inf' (Finset.attach_nonempty_iff.mpr hS)
        (fun w => dp r (S.erase w.1)) ≤ dp r (S.erase (l.getLast hl)) :=
      inf_le_dp_erase r hS hv
    have hstep : dp r S ≤ max (r S) (orderMax r l.dropLast) := by
      calc dp r S
          = max (r S) (S.attach.inf' (Finset.attach_nonempty_iff.mpr hS)
              (fun w => dp r (S.erase w.1))) := dp_eq_max r hS
        _ ≤ max (r S) (dp r (S.erase (l.getLast hl))) := max_le_max_left (r S) hmin
        _ ≤ max (r S) (orderMax r l.dropLast) := max_le_max_left (r S) hih
    have hlast : orderMax r l = max (orderMax r l.dropLast) (r S) := by
      have hsplit : l.dropLast ++ [l.getLast hl] = l := List.dropLast_append_getLast hl
      conv_lhs => rw [← hsplit]
      rw [orderMax_append_singleton, hsplit, h.toFinset]
    calc dp r S ≤ max (r S) (orderMax r l.dropLast) := hstep
      _ ≤ max (orderMax r l.dropLast) (r S) :=
        le_of_eq (max_comm (r S) (orderMax r l.dropLast))
      _ = orderMax r l := hlast.symm
  · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst hSe
    have hl : l = [] := IsOrder.eq_nil_iff.mp h
    subst hl
    rw [dp_empty, orderMax_nil]
    exact Nat.zero_le _

/-- **Attainment (some order)**: for `r ∅ = 0` there is an order of `S` whose value is
exactly the DP value of `S`. -/
theorem exists_order_orderMax_eq_dp (r : Finset (Fin n) → ℕ) (hr0 : r ∅ = 0) :
    ∀ S : Finset (Fin n),
      ∃ l : List (Fin n), IsOrder l S ∧ orderMax r l = dp r S := by
  intro S
  refine Finset.strongInductionOn S ?_
  intro S ih
  by_cases hS : S.Nonempty
  · obtain ⟨v, hv, hmin⟩ := exists_dp_erase_eq_inf r hS
    obtain ⟨l', hl', hl'max⟩ := ih (S.erase v) (Finset.erase_ssubset hv)
    have hset : (l' ++ [v]).toFinset = S := by
      rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty,
        Finset.union_singleton, hl'.toFinset, Finset.insert_erase hv]
    have hnodup : (l' ++ [v]).Nodup := by
      refine List.nodup_append.mpr ⟨hl'.nodup, List.nodup_singleton v, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton] at hb
      have hmem : a ∈ S.erase v := by
        rw [← hl'.toFinset]
        exact List.mem_toFinset.mpr ha
      rw [hab, hb] at hmem
      exact Finset.notMem_erase v S hmem
    refine ⟨l' ++ [v], ⟨hnodup, hset⟩, ?_⟩
    rw [orderMax_append_singleton, hset, hl'max, hmin, max_comm, ← dp_eq_max r hS]
  · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst hSe
    exact ⟨[], IsOrder.eq_nil_iff.mpr rfl, by rw [orderMax_nil, dp_empty, hr0]⟩

/-- **`P9.57`, minimum form**: the DP value at the full vertex set is the least value
of `orderMax` over all linear orders of `Fin n`. -/
theorem isLeast_orderMax (r : Finset (Fin n) → ℕ) (hr0 : r ∅ = 0) :
    IsLeast {m : ℕ | ∃ l : List (Fin n), IsOrder l Finset.univ ∧ orderMax r l = m}
      (dp r Finset.univ) := by
  constructor
  · obtain ⟨l, hl, hmax⟩ := exists_order_orderMax_eq_dp r hr0 Finset.univ
    exact ⟨l, hl, hmax⟩
  · rintro m ⟨l, hl, rfl⟩
    exact dp_le_orderMax r Finset.univ l hl

/-! ## 4. The graph-state interface

The graph-state member of `P9.57` uses the cut rank `r S = f2Rank (gAltEdgeFinset W H) S`
as its weight.  The rank formula `cutRank = 2 ^ f2Rank` (`T9.31`) is quoted from
`ValtGraphStateRank.lean`; since `2 ^ ·` is monotone, `dp` computes the optimal
**bond exponent** `g(W, H)`, i.e. the order whose bond `2 ^ orderMax` is minimal. -/

/-- **The graph-state weight of a cut in `G_alt`**: the `𝔽₂`-rank of the crossing
matrix of `gAltEdgeFinset W H`. -/
def gAltCutRank (W H : ℕ) (S : Finset (Fin (W * H))) : ℕ :=
  f2Rank (gAltEdgeFinset W H) S

/-- The empty cut of the graph-state member has weight zero. -/
lemma gAltCutRank_empty (W H : ℕ) : gAltCutRank W H ∅ = 0 :=
  f2Rank_empty (gAltEdgeFinset W H)

/-- **`T9.31` interface**: the bond at a cut of the graph-state member is
`2 ^ gAltCutRank`. -/
theorem cutRank_gAltGraph_eq_two_pow_cutRank (W H : ℕ) (S : Finset (Fin (W * H))) :
    cutRank (graphState (gAltEdgeFinset W H)) S = 2 ^ gAltCutRank W H S :=
  cutRank_gAltGraph_eq_two_pow_f2Rank W H S

/-- **`P9.57` for the graph-state member**: some order of all vertices has bond
`2 ^ dp`, i.e. the minimal bond exponent is attained. -/
theorem gAlt_exists_order_two_pow (W H : ℕ) :
    ∃ l : List (Fin (W * H)), IsOrder l Finset.univ ∧
      2 ^ orderMax (gAltCutRank W H) l = 2 ^ dp (gAltCutRank W H) Finset.univ := by
  obtain ⟨l, hl, hmax⟩ :=
    exists_order_orderMax_eq_dp (gAltCutRank W H) (gAltCutRank_empty W H) Finset.univ
  exact ⟨l, hl, by rw [hmax]⟩

end

end QuantumComplexityTheory.Shallow2DBoundary
