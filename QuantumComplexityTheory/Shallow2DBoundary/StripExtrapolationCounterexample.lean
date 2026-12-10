/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ValtGraphStateRank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

/-!

# shallow-2d formalization: the strip-formula extrapolation counterexample (`T9.30`)

Source: the research draft, item
`T9.30` (P15 theorem 2.3): take the graph state of the staggered vertical layer
`V_alt`, the first row-pair strip `S = R₀ = {(w,h) : h ∈ {0,1}}` and `W ≥ 2`,
`H ≥ 4`.  Then the true cut rank is `2 ^ (W / 2)`, while the strip product
computed from the induced sub-circuit in every strip is `1`.  The counterexample
refutes the **extrapolation** of the T9.19 strip-product formula beyond its
hypothesis "no gate crosses a strip"; it does not refute T9.19 itself.

Contents:

* §1 `firstStrip W H`: the two bottom rows, as qubits of the register numbering
  `gridEquiv W H` used by `gAltEdgeFinset W H`.
* §2 `gAltGraphFin_adj_cross_iff`: the only edges of `G_alt` crossing the cut
  `firstStrip | firstStripᶜ` are the rungs `(w,1) — (w,2)` of the odd columns.
* §3 `bipAdj_firstStrip_apply`, `crossLin_firstStrip_apply_of_rung`,
  `crossLin_firstStrip_apply_of_not_rung`: the crossing map reads off the value on
  the partner rung and vanishes elsewhere; `rungEmbed` embeds the functions
  supported on the lower rungs, `range_crossLin_firstStrip` identifies the range of
  the crossing map with it, and `card_rungLowers` counts the lower rungs,
  `(rungLowers W H).card = W / 2`.
* §4 **the true-rank half** `cutRank_gAltGraph_firstStrip`:
  `cutRank (graphState (gAltEdgeFinset W H)) (firstStrip W H) = 2 ^ (W / 2)`.
* §5 **the strip-product half** `stripProduct_firstStrip_eq_one`: the product over
  the row pairs of the cut ranks of the **induced-subgraph graph states**
  (`stripEdgeFinset W H j`, the edges of `G_alt` with both endpoints in `R_j`) at
  the cuts `firstStrip ∩ R_j` is `1`.
* §6 `stripExtrapolationCounterexample` assembles the two halves and records
  `2 ^ (W / 2) ≠ 1` for `W ≥ 2`.

**Hypotheses.**  The true-rank half needs `H ≥ 3` (row `2` must exist) and no
hypothesis on `W`; the paper states `H ≥ 4`.  At `H = 2` the first strip is the
whole register, so the cut rank is `1` and the formula `2 ^ (W / 2)` is false:
the hypothesis `H ≥ 2` alone is not enough, and `3 ≤ H` is the honest boundary
(the paper's `4 ≤ H` implies it).  This is recorded again in the companion
`StripExtrapolationCounterexample.README.md`.

**Boundary.**  §4 proves the true-rank half through the `V_alt` graph-state rank
formula `cutRank_gAltGraph_eq_two_pow_f2Rank` (`T9.31`) and the explicit `F₂` rank
`f2Rank = W / 2`.  §5 is the strip-product side at the level of the **induced
sub-circuit**: T9.19's interface `cutRank_familyProductState_general` /
`cutRankOn` is *not* used, because the `V_alt` graph state is not a strip product
state — that failure is exactly the content of the counterexample.  The product is
taken over the row-pair index set `range ((H + 1) / 2)` and every factor is `1`
because inside a strip the local cut is trivial (full for `j = 0`, empty for
`j ≥ 1`) and the strip-local edge set never leaves the strip.  No statement is
made about T9.19 itself, about path/tree width (`P9.32`) or about any circuit-level
claim beyond the gate graph `G_alt`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped BigOperators

variable {W H : ℕ}

/-! ## 1. The first strip `R₀ = {h < 2}` -/

/-- **The first strip**: the qubits of the two bottom rows `h ∈ {0,1}` of the
`W × H` grid, read in the register numbering `gridEquiv W H` of `gAltEdgeFinset`. -/
def firstStrip (W H : ℕ) : Finset (Fin (W * H)) :=
  (stripCells W H 0).image (gridEquiv W H)

/-- The register index of the grid cell `(w, h)` is `h + H * w`. -/
lemma gridEquiv_apply_val (w : Fin W) (h : Fin H) :
    (gridEquiv W H (w, h)).val = h.val + H * w.val := rfl

/-- Membership in the first strip, in the row coordinate `q.val % H`. -/
lemma mem_firstStrip {q : Fin (W * H)} :
    q ∈ firstStrip W H ↔ q.val % H / 2 = 0 := by
  rw [firstStrip, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [gridEquiv_apply_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.2.isLt]
    rw [mem_stripCells] at hv
    exact hv
  · intro h
    refine ⟨(gridEquiv W H).symm q, ?_, (gridEquiv W H).apply_symm_apply q⟩
    rw [mem_stripCells]
    exact h

/-- Membership in the first strip: the row of `q` is `0` or `1`. -/
lemma mem_firstStrip_iff {q : Fin (W * H)} :
    q ∈ firstStrip W H ↔ q.val % H < 2 := by
  rw [mem_firstStrip]
  exact ⟨fun h => by omega, fun h => Nat.div_eq_of_lt h⟩

/-- The first strip contains a qubit of row `< 2`. -/
lemma row_lt_two_of_mem_firstStrip {q : Fin (W * H)}
    (hq : q ∈ firstStrip W H) : q.val % H < 2 :=
  mem_firstStrip_iff.mp hq

/-- A qubit outside the first strip has row `≥ 2`. -/
lemma row_ge_two_of_not_mem_firstStrip {q : Fin (W * H)}
    (hq : q ∉ firstStrip W H) : 2 ≤ q.val % H := by
  rw [mem_firstStrip_iff] at hq
  omega

/-- The row of the cell `q`. -/
lemma gridEquiv_symm_snd (q : Fin (W * H)) :
    ((gridEquiv W H).symm q).2.val = q.val % H := rfl

/-- The column of the cell `q`. -/
lemma gridEquiv_symm_fst (q : Fin (W * H)) :
    ((gridEquiv W H).symm q).1.val = q.val / H := rfl

/-! ## 2. The only edges crossing the cut `firstStrip | firstStripᶜ`

The staggered layer connects rows `h` and `h+1` in column `w` only when `w + h` is
even, so the edges leaving the two bottom rows are the **rungs**
`(w,1) — (w,2)` in the **odd** columns `w`. -/

/-- The adjacency of `G_alt` is symmetric: it is the undirected graph generated by
the directed relation `gAltAdj`. -/
lemma gAltGraph_adj_iff {u v : GridV W H} :
    (gAltGraph W H).Adj u v ↔ u ≠ v ∧ (gAltAdj W H u v ∨ gAltAdj W H v u) :=
  SimpleGraph.fromRel_adj (gAltAdj W H) u v

/-- The strip index `stripOfRow` of a cell of the first strip is `0`. -/
lemma stripOfRow_eq_zero_of_mem_firstStrip {a : Fin (W * H)}
    (ha : a ∈ firstStrip W H) :
    stripOfRow ((gridEquiv W H).symm a).2 = 0 := by
  rw [stripOfRow, gridEquiv_symm_snd]
  exact Nat.div_eq_of_lt (row_lt_two_of_mem_firstStrip ha)

/-- The strip index `stripOfRow` of a cell outside the first strip is nonzero. -/
lemma stripOfRow_ne_zero_of_not_mem_firstStrip {b : Fin (W * H)}
    (hb : b ∉ firstStrip W H) :
    stripOfRow ((gridEquiv W H).symm b).2 ≠ 0 := by
  rw [stripOfRow, gridEquiv_symm_snd]
  have h := row_ge_two_of_not_mem_firstStrip hb
  omega

/-- **The crossing edges of the first-strip cut, in register coordinates.**  An edge
of `G_alt` joins a cell `a` of the first strip to a cell `b` outside it exactly when
`b = a + 1`, `a` lies in row `1` and in an odd column. -/
lemma gAltGraphFin_adj_cross_iff (hH : 2 < H) {a b : Fin (W * H)}
    (ha : a ∈ firstStrip W H) (hb : b ∉ firstStrip W H) :
    (gAltGraphFin W H).Adj a b ↔
      b.val = a.val + 1 ∧ a.val % H = 1 ∧ (a.val / H) % 2 = 1 := by
  rw [gAltGraphFin_adj, gAltGraph_adj_iff]
  have hu_row : ((gridEquiv W H).symm a).2.val < 2 := by
    rw [gridEquiv_symm_snd]; exact row_lt_two_of_mem_firstStrip ha
  have hv_row : 2 ≤ ((gridEquiv W H).symm b).2.val := by
    rw [gridEquiv_symm_snd]; exact row_ge_two_of_not_mem_firstStrip hb
  constructor
  · rintro ⟨-, hdir | hdir⟩
    · -- the directed edge goes from `a` to `b`, so it is a `V_alt` step
      have hcross : crossesStrip ((gridEquiv W H).symm a) ((gridEquiv W H).symm b) := by
        unfold crossesStrip
        rw [stripOfRow_eq_zero_of_mem_firstStrip ha]
        intro h
        exact stripOfRow_ne_zero_of_not_mem_firstStrip hb h.symm
      obtain ⟨hc, hr, hpar⟩ := vAltAdj_of_gAltAdj_of_crossesStrip hdir hcross
      have hrow : ((gridEquiv W H).symm a).2.val = 1 := by omega
      have hcol : ((gridEquiv W H).symm a).1.val % 2 = 1 := by
        have := hpar
        rw [hrow] at this
        omega
      have haval : a.val = 1 + H * ((gridEquiv W H).symm a).1.val := by
        conv_lhs => rw [← (gridEquiv W H).apply_symm_apply a]
        rw [gridEquiv_apply_val, hrow]
      have hbval : b.val = 2 + H * ((gridEquiv W H).symm a).1.val := by
        conv_lhs => rw [← (gridEquiv W H).apply_symm_apply b]
        rw [gridEquiv_apply_val, ← hc, hr, hrow]
      refine ⟨by omega, ?_, ?_⟩
      · rw [haval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      · rw [haval, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega),
          Nat.zero_add]
        exact hcol
    · -- the reverse directed edge would have to climb two rows at once
      exfalso
      rcases hdir with h1 | h2 | h3
      · have := congrArg Fin.val h1.1
        omega
      · obtain ⟨-, hr, -⟩ := h2
        omega
      · have := congrArg Fin.val h3.1
        omega
  · rintro ⟨hbval, hrow, hodd⟩
    have haval : a.val = 1 + H * (a.val / H) := by
      have h := Nat.mod_add_div a.val H
      omega
    have hbval' : b.val = 2 + H * (a.val / H) := by omega
    have hu_row : ((gridEquiv W H).symm a).2.val = 1 := by
      rw [gridEquiv_symm_snd]; exact hrow
    have hv_row : ((gridEquiv W H).symm b).2.val = 2 := by
      rw [gridEquiv_symm_snd, hbval', Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    have hcol : ((gridEquiv W H).symm a).1.val = a.val / H := gridEquiv_symm_fst a
    have hcol' : ((gridEquiv W H).symm b).1.val = a.val / H := by
      rw [gridEquiv_symm_fst, hbval', Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hne : ((gridEquiv W H).symm a) ≠ ((gridEquiv W H).symm b) := by
      intro h
      have hv := congrArg (fun p : GridV W H => p.2.val) h
      rw [hu_row, hv_row] at hv
      omega
    refine ⟨hne, Or.inl ?_⟩
    refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
    · apply Fin.ext
      rw [hcol, hcol']
    · rw [hv_row, hu_row]
    · rw [hu_row, hcol]
      omega

/-! ## 3. The `F₂` rank across the first-strip cut

The crossing bipartite adjacency is the identity matching between the lower rungs
`(w,1)` and the upper rungs `(w,2)` of the odd columns, so its image is the space of
functions on the first strip supported on the lower rungs. -/

/-- A **lower rung** of the first-strip cut: a cell of row `1` in an odd column. -/
def IsRungLower (W H : ℕ) (q : Fin (W * H)) : Prop :=
  q.val % H = 1 ∧ (q.val / H) % 2 = 1

/-- An **upper rung**: a cell of row `2` in an odd column. -/
def IsRungUpper (W H : ℕ) (q : Fin (W * H)) : Prop :=
  q.val % H = 2 ∧ (q.val / H) % 2 = 1

instance decidableIsRungLower (W H : ℕ) : DecidablePred (IsRungLower W H) :=
  fun q => by unfold IsRungLower; infer_instance

instance decidableIsRungUpper (W H : ℕ) : DecidablePred (IsRungUpper W H) :=
  fun q => by unfold IsRungUpper; infer_instance

/-- The lower rungs inside the first strip. -/
def rungLowers (W H : ℕ) : Finset ↥(firstStrip W H) :=
  Finset.univ.filter fun i => IsRungLower W H i.1

@[simp] lemma mem_rungLowers {i : ↥(firstStrip W H)} :
    i ∈ rungLowers W H ↔ IsRungLower W H i.1 := by
  simp [rungLowers]

/-! ### Arithmetic of the register coordinate -/

lemma mul_sub_one_mod {W H : ℕ} (hW : 0 < W) (hH : 0 < H) :
    (W * H - 1) % H = H - 1 := by
  obtain ⟨W', rfl⟩ : ∃ W', W = W' + 1 := ⟨W - 1, by omega⟩
  rw [Nat.succ_mul]
  have hsplit : W' * H + H - 1 = (H - 1) + H * W' := by
    rw [Nat.mul_comm W' H]
    omega
  rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma sub_one_lt {j : Fin (W * H)} : j.val - 1 < W * H := by
  have := j.isLt
  omega

/-- **The cell one register step above a cell of the first strip is again in the
register** (for `H ≥ 3`). -/
lemma succ_val_lt (hH : 2 < H) (i : ↥(firstStrip W H)) : i.1.val + 1 < W * H := by
  rcases lt_or_ge (i.1.val + 1) (W * H) with h | h
  · exact h
  · exfalso
    have hWH : 0 < W * H := Nat.lt_of_le_of_lt (Nat.zero_le _) i.1.isLt
    have hW : 0 < W := by
      rcases Nat.eq_zero_or_pos W with h0 | h
      · rw [h0, Nat.zero_mul] at hWH; omega
      · exact h
    have hval : i.1.val = W * H - 1 := by omega
    have hrow : i.1.val % H = H - 1 := by
      rw [hval, mul_sub_one_mod hW (by omega)]
    have := row_lt_two_of_mem_firstStrip i.2
    omega

/-- The row of the partner of a lower rung is `2`. -/
lemma succ_val_mod (hH : 2 < H) (i : ↥(firstStrip W H)) (hr : IsRungLower W H i.1) :
    (i.1.val + 1) % H = 2 := by
  have hmod : i.1.val % H = 1 := hr.1
  have h1 : i.1.val = 1 + H * (i.1.val / H) := by
    have := Nat.mod_add_div i.1.val H
    omega
  have hstep : i.1.val + 1 = 2 + H * (i.1.val / H) := by omega
  rw [hstep, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- The column of the partner of a lower rung is the same column. -/
lemma succ_val_div (hH : 2 < H) (i : ↥(firstStrip W H)) (hr : IsRungLower W H i.1) :
    (i.1.val + 1) / H = i.1.val / H := by
  have hmod : i.1.val % H = 1 := hr.1
  have h1 : i.1.val = 1 + H * (i.1.val / H) := by
    have := Nat.mod_add_div i.1.val H
    omega
  have hstep : i.1.val + 1 = 2 + H * (i.1.val / H) := by omega
  rw [hstep, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- **The partner of a lower rung**: the cell one register step above it, which lies
outside the first strip. -/
def rungPartner (hH : 2 < H) (i : ↥(firstStrip W H)) (hr : IsRungLower W H i.1) :
    ComplIndex (firstStrip W H) :=
  ⟨⟨i.1.val + 1, succ_val_lt hH i⟩, mem_complFilter.mpr (by
    rw [mem_firstStrip_iff, succ_val_mod hH i hr]
    omega)⟩

@[simp] lemma rungPartner_val (hH : 2 < H) (i : ↥(firstStrip W H))
    (hr : IsRungLower W H i.1) : (rungPartner hH i hr).1.val = i.1.val + 1 := rfl

/-- The partner of a lower rung is an upper rung. -/
lemma rungPartner_isRungUpper (hH : 2 < H) (i : ↥(firstStrip W H))
    (hr : IsRungLower W H i.1) : IsRungUpper W H (rungPartner hH i hr).1 := by
  rw [IsRungUpper]
  refine ⟨?_, ?_⟩
  · show (rungPartner hH i hr).1.val % H = 2
    rw [rungPartner_val]
    exact succ_val_mod hH i hr
  · show (rungPartner hH i hr).1.val / H % 2 = 1
    rw [rungPartner_val, succ_val_div hH i hr]
    exact hr.2

/-! ### The crossing map reads off the partner -/

/-- **The crossing bipartite adjacency of the first-strip cut.** -/
lemma bipAdj_firstStrip_apply (hH : 2 < H) (i : ↥(firstStrip W H))
    (j : ComplIndex (firstStrip W H)) :
    bipAdj (gAltEdgeFinset W H) (firstStrip W H) i j =
      if j.1.val = i.1.val + 1 ∧ IsRungLower W H i.1 then 1 else 0 := by
  rw [show bipAdj (gAltEdgeFinset W H) (firstStrip W H) i j =
      if (gAltGraphFin W H).Adj i.1 j.1 then 1 else 0 from
    bipAdj_graphEdgeFinset (gAltGraphFin W H) (firstStrip W H) i j]
  exact if_congr (gAltGraphFin_adj_cross_iff hH i.2 (mem_complFilter.mp j.2)) rfl rfl

/-- **The crossing map at a lower rung** is the value on the partner cell. -/
lemma crossLin_firstStrip_apply_of_rung (hH : 2 < H)
    (c : ComplIndex (firstStrip W H) → ZMod 2) (i : ↥(firstStrip W H))
    (hr : IsRungLower W H i.1) :
    crossLin (gAltEdgeFinset W H) (firstStrip W H) c i = c (rungPartner hH i hr) := by
  rw [crossLin_apply]
  have hzero : ∀ j ∈ (Finset.univ : Finset (ComplIndex (firstStrip W H))),
      j ≠ rungPartner hH i hr →
        bipAdj (gAltEdgeFinset W H) (firstStrip W H) i j * c j = 0 := by
    intro j _ hj
    rw [bipAdj_firstStrip_apply hH]
    have hcond : ¬ (j.1.val = i.1.val + 1 ∧ IsRungLower W H i.1) := by
      rintro ⟨h1, -⟩
      exact hj (Subtype.ext (Fin.ext (by rw [rungPartner_val]; exact h1)))
    rw [ite_eq_right hcond, zero_mul]
  rw [Finset.sum_eq_single (rungPartner hH i hr) hzero
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [bipAdj_firstStrip_apply hH]
  rw [ite_eq_left ⟨by rw [rungPartner_val], hr⟩, one_mul]

/-- **The crossing map vanishes away from the lower rungs.** -/
lemma crossLin_firstStrip_apply_of_not_rung (hH : 2 < H)
    (c : ComplIndex (firstStrip W H) → ZMod 2) (i : ↥(firstStrip W H))
    (hr : ¬ IsRungLower W H i.1) :
    crossLin (gAltEdgeFinset W H) (firstStrip W H) c i = 0 := by
  rw [crossLin_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [bipAdj_firstStrip_apply hH,
    ite_eq_right (by rintro ⟨-, h⟩; exact hr h), zero_mul]

/-! ### The range of the crossing map -/

/-- The embedding of the functions supported on the lower rungs into all functions on
the first strip. -/
def rungEmbed (W H : ℕ) :
    (↥(rungLowers W H) → ZMod 2) →ₗ[ZMod 2] (↥(firstStrip W H) → ZMod 2) where
  toFun x i := if h : i ∈ rungLowers W H then x ⟨i, h⟩ else 0
  map_add' x y := by
    funext i
    show (if h : i ∈ rungLowers W H then (x + y) ⟨i, h⟩ else 0) =
      (if h : i ∈ rungLowers W H then x ⟨i, h⟩ else 0) +
        (if h : i ∈ rungLowers W H then y ⟨i, h⟩ else 0)
    by_cases h : i ∈ rungLowers W H
    · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]
      rfl
    · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h]
      simp
  map_smul' a x := by
    funext i
    show (if h : i ∈ rungLowers W H then (a • x) ⟨i, h⟩ else 0) =
      a • (if h : i ∈ rungLowers W H then x ⟨i, h⟩ else 0)
    by_cases h : i ∈ rungLowers W H
    · rw [dite_eq_left h, dite_eq_left h]
      rfl
    · rw [dite_eq_right h, dite_eq_right h]
      simp

@[simp] lemma rungEmbed_apply (x : ↥(rungLowers W H) → ZMod 2)
    (i : ↥(firstStrip W H)) :
    rungEmbed W H x i = if h : i ∈ rungLowers W H then x ⟨i, h⟩ else 0 := rfl

lemma rungEmbed_injective : Function.Injective (rungEmbed W H) := by
  intro x y hxy
  funext i
  have h := congrFun hxy i.1
  simpa [rungEmbed_apply, dite_eq_left i.2] using h

/-- An upper rung lies outside the first strip. -/
lemma not_mem_firstStrip_of_isRungUpper {q : Fin (W * H)} (h : IsRungUpper W H q) :
    q ∉ firstStrip W H := by
  rw [mem_firstStrip_iff]
  have := h.1
  omega

lemma pos_val_of_isRungUpper {q : Fin (W * H)} (h : IsRungUpper W H q) : 0 < q.val := by
  have hmod : q.val % H = 2 := h.1
  have := Nat.mod_add_div q.val H
  omega

lemma val_of_isRungUpper {q : Fin (W * H)} (h : IsRungUpper W H q) :
    q.val = 2 + H * (q.val / H) := by
  have hmod : q.val % H = 2 := h.1
  have := Nat.mod_add_div q.val H
  omega

/-- **The cell one step below an upper rung is a lower rung of the first strip.** -/
lemma pred_isRungLower (hH : 2 < H) {j : Fin (W * H)} (h : IsRungUpper W H j) :
    ∀ hlt : j.val - 1 < W * H, IsRungLower W H ⟨j.val - 1, hlt⟩ := by
  intro hlt
  have hval := val_of_isRungUpper h
  have hpred : j.val - 1 = 1 + H * (j.val / H) := by omega
  rw [IsRungLower]
  refine ⟨?_, ?_⟩
  · change (j.val - 1) % H = 1
    rw [hpred, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · change (j.val - 1) / H % 2 = 1
    rw [hpred, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega),
      Nat.zero_add]
    exact h.2

/-- The cell one step below an upper rung lies in the first strip. -/
lemma pred_mem_firstStrip (hH : 2 < H) {j : Fin (W * H)} (h : IsRungUpper W H j) :
    ∀ hlt : j.val - 1 < W * H, (⟨j.val - 1, hlt⟩ : Fin (W * H)) ∈ firstStrip W H := by
  intro hlt
  rw [mem_firstStrip_iff]
  have := (pred_isRungLower hH h hlt).1
  omega

/-- **The range of the crossing map** is the space of functions on the first strip
supported on the lower rungs. -/
theorem range_crossLin_firstStrip (hH : 2 < H) :
    LinearMap.range (crossLin (gAltEdgeFinset W H) (firstStrip W H)) =
      LinearMap.range (rungEmbed W H) := by
  ext y
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun i => crossLin (gAltEdgeFinset W H) (firstStrip W H) c i.1, ?_⟩
    funext i
    by_cases hi : i ∈ rungLowers W H
    · rw [rungEmbed_apply, dite_eq_left hi]
    · rw [rungEmbed_apply, dite_eq_right hi]
      exact (crossLin_firstStrip_apply_of_not_rung hH c i
        (fun h => hi (mem_rungLowers.mpr h))).symm
  · rintro ⟨x, rfl⟩
    refine ⟨fun j => if hj : IsRungUpper W H j.1 then
        x ⟨⟨⟨j.1.val - 1, sub_one_lt⟩, pred_mem_firstStrip hH hj sub_one_lt⟩,
          mem_rungLowers.mpr (pred_isRungLower hH hj sub_one_lt)⟩
      else 0, ?_⟩
    funext i
    by_cases hi : i ∈ rungLowers W H
    · have hr : IsRungLower W H i.1 := mem_rungLowers.mp hi
      rw [rungEmbed_apply, dite_eq_left hi,
        crossLin_firstStrip_apply_of_rung hH _ i hr,
        dite_eq_left (rungPartner_isRungUpper hH i hr)]
      congr 1
    · rw [rungEmbed_apply, dite_eq_right hi]
      exact crossLin_firstStrip_apply_of_not_rung hH _ i
        (fun h => hi (mem_rungLowers.mpr h))

/-! ### Counting the lower rungs -/

/-- The column of a cell of the first strip. -/
def colOfRung (i : ↥(firstStrip W H)) : Fin W :=
  ⟨i.1.val / H, Nat.div_lt_of_lt_mul (by
    have h := i.1.isLt
    calc i.1.val < W * H := h
      _ = H * W := Nat.mul_comm W H)⟩

lemma colOfRung_mem_oddColumns {i : ↥(firstStrip W H)} (hi : i ∈ rungLowers W H) :
    colOfRung i ∈ oddColumns W := by
  rw [mem_oddColumns]
  exact (mem_rungLowers.mp hi).2

lemma colOfRung_injOn :
    ∀ i ∈ rungLowers W H, ∀ i' ∈ rungLowers W H,
      colOfRung i = colOfRung i' → i = i' := by
  intro i hi i' hi' heq
  have hr : IsRungLower W H i.1 := mem_rungLowers.mp hi
  have hr' : IsRungLower W H i'.1 := mem_rungLowers.mp hi'
  have hcol : i.1.val / H = i'.1.val / H := by
    simpa [colOfRung] using congrArg Fin.val heq
  have h1 : i.1.val = 1 + H * (i.1.val / H) := by
    have := Nat.mod_add_div i.1.val H
    have := hr.1
    omega
  have h1' : i'.1.val = 1 + H * (i.1.val / H) := by
    have h := Nat.mod_add_div i'.1.val H
    have := hr'.1
    rw [← hcol] at h
    omega
  exact Subtype.ext (Fin.ext (by omega))

lemma exists_rung_of_mem_oddColumns (hH : 2 < H) {w : Fin W} (hw : w ∈ oddColumns W) :
    ∃ i ∈ rungLowers W H, colOfRung (W := W) (H := H) i = w := by
  rw [mem_oddColumns] at hw
  have hidx_lt : 1 + H * w.val < W * H := by
    have h1 : 1 + H * w.val < H * (w.val + 1) := by
      have he : H * (w.val + 1) = H * w.val + H := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
    have h2 : H * (w.val + 1) ≤ H * W := Nat.mul_le_mul_left H (by omega)
    have hm : W * H = H * W := Nat.mul_comm W H
    omega
  let q : Fin (W * H) := ⟨1 + H * w.val, hidx_lt⟩
  have hqmem : q ∈ firstStrip W H := by
    rw [mem_firstStrip_iff]
    show (1 + H * w.val) % H < 2
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
  have hqrung : IsRungLower W H q := by
    rw [IsRungLower]
    refine ⟨?_, ?_⟩
    · show (1 + H * w.val) % H = 1
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · show (1 + H * w.val) / H % 2 = 1
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega),
        Nat.zero_add, hw]
  refine ⟨⟨q, hqmem⟩, mem_rungLowers.mpr hqrung, ?_⟩
  apply Fin.ext
  show (1 + H * w.val) / H = w.val
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- **There are `W / 2` lower rungs.** -/
theorem card_rungLowers (hH : 2 < H) : (rungLowers W H).card = W / 2 := by
  refine (Finset.card_bij (s := rungLowers W H) (t := oddColumns W)
    (fun (i : ↥(firstStrip W H)) (_ : i ∈ rungLowers W H) => colOfRung i)
    (fun i hi => colOfRung_mem_oddColumns hi)
    (fun i hi i' hi' heq => colOfRung_injOn i hi i' hi' heq)
    (fun w hw => by
      obtain ⟨i, hi, hcol⟩ := exists_rung_of_mem_oddColumns hH hw
      exact ⟨i, hi, hcol⟩)).trans (oddColumns_card W)

/-! ## 4. The true-rank half of the counterexample -/

/-- **The `F₂` rank of the first-strip cut of `G_alt` is `W / 2`.** -/
theorem f2Rank_firstStrip (hH : 2 < H) :
    f2Rank (gAltEdgeFinset W H) (firstStrip W H) = W / 2 := by
  rw [f2Rank_eq_finrank_range, range_crossLin_firstStrip hH,
    LinearMap.finrank_range_of_inj (rungEmbed_injective (W := W) (H := H)),
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_rungLowers hH]

/-- **T9.30, the true-rank half**: the cut rank of the `V_alt` graph state across
the first strip is `2 ^ (W / 2)` (no hypothesis on `W`, and `3 ≤ H` so that row
`2` exists). -/
theorem cutRank_gAltGraph_firstStrip (hH : 3 ≤ H) :
    cutRank (graphState (gAltEdgeFinset W H)) (firstStrip W H) = 2 ^ (W / 2) := by
  rw [cutRank_gAltGraph_eq_two_pow_f2Rank, f2Rank_firstStrip (by omega)]

/-! ## 5. The strip-product half of the counterexample

The strip formula is evaluated on the **induced sub-circuit** of every row pair: the
graph state of the edges of `G_alt` with both endpoints in `R_j`, at the cut
`firstStrip ∩ R_j`.  Each factor is `1`. -/

/-- **The qubits of the row-pair strip `R_j`**, in the register numbering. -/
def stripQubits (W H j : ℕ) : Finset (Fin (W * H)) :=
  (stripCells W H j).image (gridEquiv W H)

/-- Membership in the strip `R_j`, in the row coordinate `q.val % H`. -/
lemma mem_stripQubits {j : ℕ} {q : Fin (W * H)} :
    q ∈ stripQubits W H j ↔ q.val % H / 2 = j := by
  rw [stripQubits, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [gridEquiv_apply_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.2.isLt]
    rw [mem_stripCells] at hv
    exact hv
  · intro h
    refine ⟨(gridEquiv W H).symm q, ?_, (gridEquiv W H).apply_symm_apply q⟩
    rw [mem_stripCells]
    exact h

/-- **The edges of `G_alt` with both endpoints in the strip `R_j`**: the graph of
the induced sub-circuit of the row pair. -/
def stripEdgeFinset (W H j : ℕ) : Finset (Fin (W * H) × Fin (W * H)) :=
  (gAltEdgeFinset W H).filter fun e =>
    e.1 ∈ stripQubits W H j ∧ e.2 ∈ stripQubits W H j

/-- The induced strip edge set stores one orientation per edge. -/
lemma stripEdgeFinset_oriented (W H j : ℕ) :
    ∀ i j', (i, j') ∈ stripEdgeFinset W H j → (j', i) ∉ stripEdgeFinset W H j := by
  intro i j' h1 h2
  exact graphEdgeFinset_oriented (gAltGraphFin W H) i j'
    (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1

/-- The part of the first strip inside row pair `j` is empty for `j ≠ 0`. -/
lemma inter_firstStrip_stripQubits_of_ne {j : ℕ} (hj : j ≠ 0) :
    firstStrip W H ∩ stripQubits W H j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro q hq
  rw [Finset.mem_inter, mem_firstStrip, mem_stripQubits] at hq
  exact hj (hq.2.symm.trans hq.1)

/-- **The local strip cut has `F₂` rank zero**: the induced strip edge set never
leaves the strip, and the local cut is trivial (full at `j = 0`, empty at
`j ≠ 0`). -/
lemma f2Rank_stripEdgeFinset_eq_zero (j : ℕ) :
    f2Rank (stripEdgeFinset W H j) (firstStrip W H ∩ stripQubits W H j) = 0 := by
  by_cases hj : j = 0
  · subst hj
    have hstrip : firstStrip W H ∩ stripQubits W H 0 = firstStrip W H := by
      rw [show stripQubits W H 0 = firstStrip W H from rfl, Finset.inter_self]
    rw [hstrip, f2Rank_eq_zero_iff_crossLin_eq_zero,
      crossLin_eq_zero_iff_crossMap_eq_zero, crossMap_eq_zero_iff]
    intro i jj
    unfold bipAdj
    rw [ite_eq_right]
    rintro (h | h)
    · exact mem_complFilter.mp jj.2 (Finset.mem_filter.mp h).2.2
    · exact mem_complFilter.mp jj.2 (Finset.mem_filter.mp h).2.1
  · rw [inter_firstStrip_stripQubits_of_ne hj, f2Rank_eq_zero_iff_crossLin_eq_zero,
      crossLin_eq_zero_iff_crossMap_eq_zero, crossMap_eq_zero_iff]
    intro i
    exact absurd i.2 (Finset.notMem_empty _)

/-- **T9.30, the strip-product half**: the product over the row pairs of the cut
ranks of the induced strip states at the cuts `firstStrip ∩ R_j` is `1`. -/
theorem stripProduct_firstStrip_eq_one :
    ∏ j ∈ Finset.range ((H + 1) / 2),
      cutRank (graphState (stripEdgeFinset W H j))
        (firstStrip W H ∩ stripQubits W H j) = 1 := by
  refine Finset.prod_eq_one fun j _ => ?_
  rw [cutRank_graphState_eq_two_pow_f2Rank _ _ (stripEdgeFinset_oriented W H j),
    f2Rank_stripEdgeFinset_eq_zero j, pow_zero]

/-! ## 6. The counterexample -/

/-- **T9.30**: for `W ≥ 2` and `H ≥ 3`, the `V_alt` graph state at the first strip
has true cut rank `2 ^ (W / 2)`, while the strip product computed from the induced
sub-circuits is `1`; in particular the two differ. -/
theorem stripExtrapolationCounterexample (hW : 2 ≤ W) (hH : 3 ≤ H) :
    cutRank (graphState (gAltEdgeFinset W H)) (firstStrip W H) = 2 ^ (W / 2) ∧
      (∏ j ∈ Finset.range ((H + 1) / 2),
        cutRank (graphState (stripEdgeFinset W H j))
          (firstStrip W H ∩ stripQubits W H j)) = 1 ∧
      2 ^ (W / 2) ≠ 1 := by
  refine ⟨cutRank_gAltGraph_firstStrip hH, stripProduct_firstStrip_eq_one, ?_⟩
  have hlt : 1 < 2 ^ (W / 2) := one_lt_pow' (by norm_num) (by omega)
  exact ne_of_gt hlt

/-! ### Sanity checks on the smallest grids -/

example : (firstStrip 3 3).card = 6 := by decide

example : cutRank (graphState (gAltEdgeFinset 3 3)) (firstStrip 3 3) = 2 := by
  rw [cutRank_gAltGraph_firstStrip (by norm_num)]
  norm_num

example : cutRank (graphState (gAltEdgeFinset 4 4)) (firstStrip 4 4) = 4 := by
  rw [cutRank_gAltGraph_firstStrip (by norm_num)]
  norm_num

example :
    (∏ j ∈ Finset.range ((4 + 1) / 2),
      cutRank (graphState (stripEdgeFinset 4 4 j))
        (firstStrip 4 4 ∩ stripQubits 4 4 j)) = 1 :=
  stripProduct_firstStrip_eq_one (W := 4)

end

end QuantumComplexityTheory.Shallow2DBoundary
