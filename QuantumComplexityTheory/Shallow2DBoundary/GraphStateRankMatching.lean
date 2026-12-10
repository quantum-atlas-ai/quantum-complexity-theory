/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.GraphStateRank

set_option autoImplicit false

/-!

# shallow-2d formalization: the matching graph attains `2 ^ (n / 2)`

This file records the **attainment half** of the graph-state line of the shallow-2d
formalization (`T9.24` in the research notes, §9.21.5): on
`n = 2 * m` vertices, the perfect matching `(i, i + m)` has a cut whose graph-state cut
rank is exactly `2 ^ m = 2 ^ (n / 2)`.  This is a clean, parameterised instance of the
`2 ^ (n / 2)` endpoint of `T9.24`: the cut leaves `m` vertices on each side and the
crossing `F₂` adjacency is the identity matrix, so the cut rank saturates its trivial
size bound `2 ^ m`.

* §1 defines the matching edge set `matchG m` and the first-half cut `firstHalf m`,
  and proves the membership characterisation `mem_matchG`, the "one orientation per
  edge" property `matchG_oriented`, and the vertex count `card_firstHalf`.
* §2 proves that the crossing bipartite adjacency `bipAdj (matchG m) (firstHalf m)` is
  the identity matching `i ↦ i + m` (`bipAdj_matchG_firstHalf`), that the linear
  crossing map is therefore composition with the index equivalence `matchIdxEquiv`
  (`crossLin_matchG_firstHalf_apply`), and that it is surjective
  (`crossLin_matchG_surjective`).
* §3 computes the `F₂` rank, `f2Rank (matchG m) (firstHalf m) = m`, and feeds it into
  `cutRank_graphState_eq_two_pow_f2Rank` to obtain the main theorem
  `cutRank_graphState_matchG m : cutRank (graphState (matchG m)) (firstHalf m) = 2 ^ m`,
  together with the exponent form `2 ^ (2 * m / 2)`.

**Boundary.**  This file proves attainment for one explicit matching graph and one
explicit cut.  It does not prove the matching upper bound for arbitrary shallow
circuits; that is the other half of `T9.24` and is not proved in this file.

A companion note, `GraphStateRankMatching.README.md` in this directory, records the
statements, the proof strategy and how to reproduce the build.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped BigOperators

/-! ## 1. The matching graph and its first-half cut -/

/-- The perfect matching on `Fin (2 * m)` with edges `(i, i + m)` for `i : Fin m`. -/
def matchG (m : ℕ) : Finset (Fin (2 * m) × Fin (2 * m)) :=
  Finset.univ.image fun i : Fin m =>
    ((⟨i.val, by omega⟩ : Fin (2 * m)), (⟨i.val + m, by omega⟩ : Fin (2 * m)))

/-- The cut keeping the first `m` vertices, `firstHalf m = {q | q.val < m}`. -/
def firstHalf (m : ℕ) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun q => q.val < m

@[simp] lemma mem_firstHalf {m : ℕ} {q : Fin (2 * m)} :
    q ∈ firstHalf m ↔ q.val < m := by
  simp [firstHalf]

/-- A vertex of the first half has value below `m`. -/
lemma val_lt_of_mem_firstHalf {m : ℕ} {q : Fin (2 * m)} (h : q ∈ firstHalf m) :
    q.val < m := mem_firstHalf.mp h

/-- A vertex outside the first half has value at least `m`. -/
lemma le_val_of_notMem_firstHalf {m : ℕ} {q : Fin (2 * m)} (h : q ∉ firstHalf m) :
    m ≤ q.val := by
  have h' : ¬ q.val < m := fun hlt => h (mem_firstHalf.mpr hlt)
  omega

/-- The complement index set consists of vertices outside the first half. -/
lemma notMem_of_compl {m : ℕ} (j : ComplIndex (firstHalf m)) : j.1 ∉ firstHalf m :=
  (Finset.mem_filter.mp j.2).2

/-- **Membership in the matching**: `(a, b)` is an edge iff `a` is in the first half
and `b = a + m`. -/
lemma mem_matchG {m : ℕ} {a b : Fin (2 * m)} :
    (a, b) ∈ matchG m ↔ a.val < m ∧ b.val = a.val + m := by
  simp only [matchG, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨i, h1, h2⟩
    have hv : a.val = i.val := (congrArg Fin.val h1).symm
    have hb : i.val + m = b.val := congrArg Fin.val h2
    omega
  · rintro ⟨ha, hb⟩
    refine ⟨⟨a.val, ha⟩, ?_, ?_⟩
    · exact Fin.ext rfl
    · exact Fin.ext (by simp [hb])

/-- **The matching stores one orientation per edge**, as required by
`cutRank_graphState_eq_two_pow_f2Rank`. -/
lemma matchG_oriented (m : ℕ) :
    ∀ i j, (i, j) ∈ matchG m → (j, i) ∉ matchG m := by
  intro i j hij hji
  rw [mem_matchG] at hij hji
  omega

/-- **The matching has no loops**: no vertex is matched to itself. -/
lemma matchG_no_loop (m : ℕ) (i : Fin (2 * m)) : (i, i) ∉ matchG m := by
  rw [mem_matchG]
  omega

/-- **Each vertex has at most one partner**: two edges of the matching with a common
first endpoint share their second endpoint. -/
lemma matchG_partner_unique {m : ℕ} {a b c d : Fin (2 * m)}
    (h1 : (a, b) ∈ matchG m) (h2 : (c, d) ∈ matchG m) (hac : a.val = c.val) :
    b.val = d.val := by
  rw [mem_matchG] at h1 h2
  omega

/-- **The matching has exactly `m` edges.** -/
lemma card_matchG (m : ℕ) : (matchG m).card = m := by
  rw [matchG, Finset.card_image_of_injective]
  · simp
  · intro i j h
    have h1 : ((⟨i.val, by omega⟩ : Fin (2 * m))) = (⟨j.val, by omega⟩ : Fin (2 * m)) :=
      congrArg Prod.fst h
    exact Fin.ext (congrArg (fun q : Fin (2 * m) => q.val) h1)

/-- The first half is the image of `Fin m` under `i ↦ i`. -/
lemma firstHalf_eq_image (m : ℕ) :
    firstHalf m = Finset.univ.image (fun i : Fin m => (⟨i.val, by omega⟩ : Fin (2 * m))) := by
  ext q
  simp only [mem_firstHalf, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hq
    exact ⟨⟨q.val, hq⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact i.isLt

/-- The first half has exactly `m` vertices. -/
lemma card_firstHalf (m : ℕ) : Fintype.card ↥(firstHalf m) = m := by
  rw [Fintype.card_coe, firstHalf_eq_image, Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact Fin.ext (congrArg (fun q : Fin (2 * m) => q.val) h)

/-! ## 2. The crossing map of the matching is the identity matching -/

/-- The index map `i ↦ i + m` from the first half onto the complement. -/
def matchIdx (m : ℕ) (i : ↥(firstHalf m)) : ComplIndex (firstHalf m) :=
  ⟨⟨i.1.val + m, by have h := val_lt_of_mem_firstHalf i.2; omega⟩, by
    have h := val_lt_of_mem_firstHalf i.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_firstHalf]
    omega⟩

/-- The inverse index map `j ↦ j - m` from the complement back to the first half. -/
def matchIdxInv (m : ℕ) (j : ComplIndex (firstHalf m)) : ↥(firstHalf m) :=
  ⟨⟨j.1.val - m, by have h := le_val_of_notMem_firstHalf (notMem_of_compl j); omega⟩, by
    have h := le_val_of_notMem_firstHalf (notMem_of_compl j)
    simp only [mem_firstHalf]
    omega⟩

/-- **The index equivalence** between the first half and the complement, `i ↦ i + m`. -/
def matchIdxEquiv (m : ℕ) : ↥(firstHalf m) ≃ ComplIndex (firstHalf m) where
  toFun := matchIdx m
  invFun := matchIdxInv m
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    simp only [matchIdxInv, matchIdx, Fin.val_mk]
    omega
  right_inv j := by
    apply Subtype.ext
    apply Fin.ext
    simp only [matchIdxInv, matchIdx, Fin.val_mk]
    have h := le_val_of_notMem_firstHalf (notMem_of_compl j)
    omega

/-- **The crossing bipartite adjacency is the identity matching.** -/
lemma bipAdj_matchG_firstHalf (m : ℕ) (i : ↥(firstHalf m))
    (j : ComplIndex (firstHalf m)) :
    bipAdj (matchG m) (firstHalf m) i j =
      if j.1.val = i.1.val + m then 1 else 0 := by
  have hi := val_lt_of_mem_firstHalf i.2
  have hj := le_val_of_notMem_firstHalf (notMem_of_compl j)
  have hiff :
      ((i.1, j.1) ∈ matchG m ∨ (j.1, i.1) ∈ matchG m) ↔ j.1.val = i.1.val + m := by
    have h1 : (i.1, j.1) ∈ matchG m ↔ j.1.val = i.1.val + m := by
      rw [mem_matchG]
      exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
    have h2 : (j.1, i.1) ∉ matchG m := by
      rw [mem_matchG]
      omega
    simp only [h2, or_false, h1]
  unfold bipAdj
  exact if_congr hiff rfl rfl

/-- **The linear crossing map of the matching is composition with `matchIdx`.** -/
lemma crossLin_matchG_firstHalf_apply (m : ℕ)
    (c : ComplIndex (firstHalf m) → ZMod 2) (i : ↥(firstHalf m)) :
    crossLin (matchG m) (firstHalf m) c i = c (matchIdx m i) := by
  rw [crossLin_apply]
  have hzero : ∀ j ∈ (Finset.univ : Finset (ComplIndex (firstHalf m))),
      j ≠ matchIdx m i → bipAdj (matchG m) (firstHalf m) i j * c j = 0 := by
    intro j _ hj
    rw [bipAdj_matchG_firstHalf]
    have hv : ¬ (j.1.val = i.1.val + m) := fun he =>
      hj (Subtype.ext (Fin.ext he))
    simp only [hv, ite_false, zero_mul]
  rw [Finset.sum_eq_single (matchIdx m i) hzero (fun h => absurd (Finset.mem_univ _) h)]
  rw [bipAdj_matchG_firstHalf, show (matchIdx m i).1.val = i.1.val + m by simp [matchIdx]]
  simp

/-- **The crossing map of the matching is surjective.**  Every assignment on the first
half is the crossing image of the assignment `i ↦ g (i - m)` on the complement. -/
lemma crossLin_matchG_surjective (m : ℕ) :
    Function.Surjective (crossLin (matchG m) (firstHalf m)) := by
  intro g
  refine ⟨fun j => g ((matchIdxEquiv m).symm j), ?_⟩
  funext i
  rw [crossLin_matchG_firstHalf_apply]
  exact congrArg g ((matchIdxEquiv m).symm_apply_apply i)

/-! ## 3. The `F₂` rank and the cut rank -/

/-- **The `F₂` rank of the matching cut is `m`.**  The crossing map is surjective onto
the `m`-dimensional space of assignments on the first half. -/
theorem f2Rank_matchG_firstHalf (m : ℕ) :
    f2Rank (matchG m) (firstHalf m) = m := by
  rw [f2Rank_eq_finrank_range,
    LinearMap.range_eq_top.mpr (crossLin_matchG_surjective m),
    finrank_top, Module.finrank_fintype_fun_eq_card, card_firstHalf]

/-- **T9.24, attainment of `2 ^ (n / 2)` by the matching graph.**  On `n = 2 * m`
vertices, the cut rank of the matching graph state across the first half is `2 ^ m`. -/
theorem cutRank_graphState_matchG (m : ℕ) :
    cutRank (graphState (matchG m)) (firstHalf m) = 2 ^ m := by
  rw [cutRank_graphState_eq_two_pow_f2Rank (matchG m) (firstHalf m) (matchG_oriented m),
    f2Rank_matchG_firstHalf]

/-- **Exponent form**: with `n = 2 * m`, the matching cut rank is `2 ^ (n / 2)`. -/
theorem cutRank_graphState_matchG_eq_two_pow_half (m : ℕ) :
    cutRank (graphState (matchG m)) (firstHalf m) = 2 ^ (2 * m / 2) := by
  rw [cutRank_graphState_matchG]
  congr 1
  omega

/-- The matching cut rank is `2 ^ (2 * m / 2)`, i.e. `2 ^ (n / 2)` for `n = 2 * m`. -/
theorem cutRank_graphState_matchG_eq_two_pow_nat_half (m : ℕ) :
    cutRank (graphState (matchG m)) (firstHalf m) = 2 ^ (2 * m / 2) ∧ 2 * m / 2 = m := by
  refine ⟨cutRank_graphState_matchG_eq_two_pow_half m, by omega⟩

end

end QuantumComplexityTheory.Shallow2DBoundary
