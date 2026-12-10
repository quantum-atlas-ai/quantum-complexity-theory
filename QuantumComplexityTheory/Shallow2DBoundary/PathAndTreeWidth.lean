/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.Connectivity
import QuantumComplexityTheory.Shallow2DBoundary.ConeStrip
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Card

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!

# P9.32, pathwidth of `G_alt`: the column-major upper bound `pw(G_alt) ≤ H` (partial)

Source: `DELTA-VALT-P17.md` proposition P15-2.5 (inventory: P9.32). The graph `G_alt` of the
staggered layout has pathwidth at most `min(H, W)`; the two coordinate orders give `≤ H`
(column-major) and `≤ W` (row-major).

**Minimal model.** A linear order is encoded by an injective rank function `rank : GridV W H → ℕ`
with values `< W * H`. For a relation `R` (the adjacency) and a cut index `k`,
`boundary R rank k` is the set of vertices of the prefix `{v | rank v < k}` that have an `R`-neighbour
outside the prefix. `PathwidthLe R K` says some rank function makes every prefix boundary have at
most `K` vertices.

**What is proved.** `gAltGraph_adj_structure`: every `G_alt`-edge either stays in one row and joins
adjacent columns, or stays in one column and joins adjacent rows. `pathwidth_column_bound`: the
column-major order has every prefix boundary of size at most `H`; `pathwidth_row_bound`: the row-major
order gives `≤ W` (the column bound on the swapped grid); and `pathwidth_gAlt_le_min`:
`pw(G_alt) ≤ min(H, W)`.

**Not formalised.** The treewidth lower bound `tw(G_alt) ≥ min(⌊H/2⌋, ⌊W/2⌋)`. Hence the item is
recorded as **partial**.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.PathAndTreeWidth

open scoped Matrix BigOperators
open QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-- The column-major rank of a grid vertex. -/
def colRank {W H : ℕ} (v : GridV W H) : ℕ := H * v.1.val + v.2.val

/-- The grid prefix of rank `< k`. -/
def pref {W H : ℕ} (rank : GridV W H → ℕ) (k : ℕ) : Finset (GridV W H) :=
  Finset.univ.filter fun v => rank v < k

/-- The vertex boundary of the prefix `{v | rank v < k}` with respect to a relation `R`. -/
def boundary {W H : ℕ} (R : GridV W H → GridV W H → Prop) (rank : GridV W H → ℕ)
    (k : ℕ) : Finset (GridV W H) := by
  classical
  exact (pref rank k).filter fun v => ∃ w, k ≤ rank w ∧ R v w

/-- **Pathwidth at most `K`** in the minimal model. -/
def PathwidthLe {W H : ℕ} (R : GridV W H → GridV W H → Prop) (K : ℕ) : Prop :=
  ∃ rank : GridV W H → ℕ, Function.Injective rank ∧ (∀ v, rank v < W * H) ∧
    ∀ k, (boundary R rank k).card ≤ K

/-! ### Adjacency structure of `G_alt` -/

/-- **Geometric structure of `G_alt` edges**: an edge either stays in a row and joins adjacent
columns, or stays in a column and joins adjacent rows. -/
lemma gAltGraph_adj_structure {W H : ℕ} {u v : GridV W H} (h : (gAltGraph W H).Adj u v) :
    (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) ∨
      (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) := by
  rw [gAltGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, hrel | hrel⟩ := h
  · rcases hrel with h1 | h2 | h3
    · -- hAdjM1: u.1 = v.1 + 1 or v.1 = u.1 + 1
      rcases hAdjM1_col_step h1 with hstep | hstep
      · exact Or.inl ⟨h1.1, Or.inr hstep.symm⟩
      · exact Or.inl ⟨h1.1, Or.inl hstep.symm⟩
    · -- vAltAdj: same column, v.2 = u.2 + 1
      exact Or.inr ⟨h2.1, Or.inl h2.2.1.symm⟩
    · -- hAdjM3: same row, columns differ by one
      have hne : u.1.val + 1 ≠ v.1.val + 1 := by
        intro h
        exact h3.2.2 (Fin.ext (by omega))
      have hstep : u.1.val + 1 = v.1.val + 1 + 1 ∨ v.1.val + 1 = u.1.val + 1 + 1 :=
        div_two_eq_imp h3.2.1 hne
      rcases hstep with hstep | hstep
      · exact Or.inl ⟨h3.1, Or.inr (by omega)⟩
      · exact Or.inl ⟨h3.1, Or.inl (by omega)⟩
  · rcases hrel with h1 | h2 | h3
    · rcases hAdjM1_col_step h1 with hstep | hstep
      · exact Or.inl ⟨h1.1.symm, Or.inl hstep.symm⟩
      · exact Or.inl ⟨h1.1.symm, Or.inr hstep.symm⟩
    · exact Or.inr ⟨h2.1.symm, Or.inr h2.2.1.symm⟩
    · have hne : v.1.val + 1 ≠ u.1.val + 1 := by
        intro h
        exact h3.2.2 (Fin.ext (by omega))
      have hstep : v.1.val + 1 = u.1.val + 1 + 1 ∨ u.1.val + 1 = v.1.val + 1 + 1 :=
        div_two_eq_imp h3.2.1 hne
      rcases hstep with hstep | hstep
      · exact Or.inl ⟨h3.1.symm, Or.inl (by omega)⟩
      · exact Or.inl ⟨h3.1.symm, Or.inr (by omega)⟩

/-! ### Prefix arithmetic for the column-major order -/

/-- Membership in the column-major prefix, in terms of `q = k / H` and `r = k % H`. -/
lemma colRank_lt_iff {W H : ℕ} (hH : 0 < H) (v : GridV W H) {q r : ℕ} (hr : r < H) :
    colRank v < H * q + r ↔ v.1.val < q ∨ (v.1.val = q ∧ v.2.val < r) := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨hqle, hcase⟩ := hcon
    by_cases hcol : v.1.val = q
    · have hrow : r ≤ v.2.val := hcase hcol
      have hc : colRank v = H * q + v.2.val := by rw [colRank, hcol]
      omega
    · have hcol' : q + 1 ≤ v.1.val := by omega
      have hm : H * (q + 1) ≤ H * v.1.val := Nat.mul_le_mul_left H hcol'
      have hrow : v.2.val < H := v.2.2
      have hc : colRank v = H * v.1.val + v.2.val := rfl
      nlinarith [hm, hc]
  · rintro (h | ⟨hcol, hrow⟩)
    · have hm : H * (v.1.val + 1) ≤ H * q := Nat.mul_le_mul_left H (by omega)
      have hrow' : v.2.val < H := v.2.2
      have hc : colRank v = H * v.1.val + v.2.val := rfl
      nlinarith [hm, hc]
    · have hc : colRank v = H * q + v.2.val := by rw [colRank, hcol]
      omega

/-! ### The two front slices -/

/-- The two front slices of the column cut: the column `q-1` from row `r` up, and the column `q`
below row `r`. -/
def frontSlice {W H : ℕ} (q r : ℕ) : Finset (GridV W H) :=
  (Finset.univ.filter fun v : GridV W H => v.1.val + 1 = q ∧ r ≤ v.2.val) ∪
    (Finset.univ.filter fun v : GridV W H => v.1.val = q ∧ v.2.val < r)

lemma mem_frontSlice {W H : ℕ} (q r : ℕ) (v : GridV W H) :
    v ∈ frontSlice q r ↔
      (v.1.val + 1 = q ∧ r ≤ v.2.val) ∨ (v.1.val = q ∧ v.2.val < r) := by
  classical
  simp [frontSlice]

/-- **Every boundary vertex of the column-major prefix lies in one of the two front slices.** -/
lemma col_boundary_subset {W H : ℕ} (hH : 0 < H) {R : GridV W H → GridV W H → Prop}
    (hR : ∀ u v, R u v →
      (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) ∨
        (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)))
    (k : ℕ) :
    boundary R colRank k ⊆ frontSlice (k / H) (k % H) := by
  classical
  intro v hv
  rw [boundary, Finset.mem_filter] at hv
  obtain ⟨hvpre, w, hwk, hRvw⟩ := hv
  rw [pref, Finset.mem_filter] at hvpre
  obtain ⟨-, hvk⟩ := hvpre
  set q := k / H with hq
  set r := k % H with hr
  have hrlt : r < H := Nat.mod_lt _ hH
  have hk : H * q + r = k := by
    rw [hq, hr]
    exact Nat.div_add_mod k H
  have hvk' : colRank v < H * q + r := by rw [hk]; exact hvk
  have hwk' : H * q + r ≤ colRank w := by rw [hk]; exact hwk
  have hvcase : v.1.val < q ∨ (v.1.val = q ∧ v.2.val < r) :=
    (colRank_lt_iff hH v hrlt).mp hvk'
  have hcrankW : colRank w = H * w.1.val + w.2.val := rfl
  have hcrankV : colRank v = H * v.1.val + v.2.val := rfl
  -- the disjunction to prove
  suffices hgoal : (v.1.val + 1 = q ∧ r ≤ v.2.val) ∨ (v.1.val = q ∧ v.2.val < r) by
    rw [mem_frontSlice]
    exact hgoal
  rcases hR v w hRvw with ⟨hsame, hcol⟩ | ⟨hsame, hrow⟩
  · -- same row, adjacent columns
    have hwrowval : w.2.val = v.2.val := by rw [← hsame]
    rcases hcol with hstep | hstep
    · -- `w` is one column to the right of `v`
      have hwcol : w.1.val = v.1.val + 1 := by omega
      have hrank : colRank w = colRank v + H := by
        rw [hcrankW, hcrankV, hwcol, hwrowval]
        ring
      rcases hvcase with hvlt | ⟨hvq, hvr⟩
      · -- `v` is left of the front; then it must be exactly the column `q-1`
        have hvq : v.1.val + 1 = q := by
          by_contra hne
          have hle : v.1.val + 2 ≤ q := by omega
          have hm : H * (v.1.val + 2) ≤ H * q := Nat.mul_le_mul_left H hle
          have hid : colRank w + H = H * (v.1.val + 2) + w.2.val := by
            rw [hcrankW, hwcol]
            ring
          have hlt : colRank w < H * q := by
            have hwrow : w.2.val < H := w.2.2
            nlinarith [hm, hid, hwrow]
          omega
        have hrle : r ≤ v.2.val := by
          have hge : H * q + r ≤ colRank v + H := by rw [← hrank]; exact hwk'
          have hid : colRank v + H = H * q + v.2.val := by
            rw [hcrankV]
            have hmul : H * (v.1.val + 1) = H * q := by rw [hvq]
            have hs : H * (v.1.val + 1) = H * v.1.val + H := by ring
            omega
          omega
        exact Or.inl ⟨hvq, hrle⟩
      · exact Or.inr ⟨hvq, hvr⟩
    · -- `w` one column to the left: it would be inside the prefix
      have hwcol : w.1.val + 1 = v.1.val := hstep
      have hrank : colRank w + H = colRank v := by
        rw [hcrankW, hcrankV, hwrowval]
        have hmul : H * (w.1.val + 1) = H * v.1.val := by rw [hwcol]
        have hs : H * (w.1.val + 1) = H * w.1.val + H := by ring
        omega
      omega
  · -- same column, adjacent rows
    have hwcolval : w.1.val = v.1.val := by rw [hsame.symm]
    rcases hrow with hstep | hstep
    · -- `w` one row below
      have hwrowval : w.2.val = v.2.val + 1 := hstep.symm
      have hrank : colRank w = colRank v + 1 := by
        rw [hcrankW, hcrankV, hwcolval, hwrowval]
        omega
      have hge : H * q + r ≤ colRank v + 1 := by rw [← hrank]; exact hwk'
      -- the rank of `v` is exactly `Hq + r - 1`
      have hveq : colRank v = H * q + r - 1 := by omega
      rcases r with _ | r'
      · -- `r = 0`: then `v` is in the column `q-1` (first front slice)
        have hqpos : 0 < q := by
          rcases hvcase with h | ⟨h, hneg⟩
          · omega
          · omega
        have hv1 : H * v.1.val + v.2.val + 1 = H * q := by
          have h := hveq
          rw [hcrankV] at h
          omega
        have hvq : v.1.val + 1 = q := by
          have hle : q ≤ v.1.val + 1 := by
            have hrow : v.2.val + 1 ≤ H := by omega
            have hs : H * (v.1.val + 1) = H * v.1.val + H := by ring
            have hle' : H * q ≤ H * (v.1.val + 1) := by omega
            exact Nat.le_of_mul_le_mul_left hle' hH
          have hlt : v.1.val < q := by
            by_contra hcon
            have hge : H * q ≤ H * v.1.val := Nat.mul_le_mul_left H (by omega)
            omega
          omega
        exact Or.inl ⟨hvq, by omega⟩
      · -- `r ≥ 1`: then `v` is in the column `q` and row `r-1`
        have hvq : v.1.val = q := by
          have hv1 : H * v.1.val + v.2.val = H * q + r' := by
            have h := hveq
            rw [hcrankV] at h
            omega
          have hrowlt : v.2.val < H := v.2.2
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hm : H * (v.1.val + 1) ≤ H * q := Nat.mul_le_mul_left H (by omega)
            have hs : H * (v.1.val + 1) = H * v.1.val + H := by ring
            nlinarith [hm, hv1, hrowlt, hs]
          · have hm : H * (q + 1) ≤ H * v.1.val := Nat.mul_le_mul_left H (by omega)
            have hs : H * (q + 1) = H * q + H := by ring
            nlinarith [hm, hv1, hrowlt, hs]
        exact Or.inr ⟨hvq, by omega⟩
    · -- `w` one row above: it would be inside the prefix
      have hwrowval : w.2.val + 1 = v.2.val := hstep
      have hrank : colRank w + 1 = colRank v := by
        rw [hcrankW, hcrankV, hwcolval]
        omega
      omega

/-! ### Cardinality of the front slices -/

/-- **The two front slices together have at most `H` vertices.** -/
lemma frontSlice_card_le {W H : ℕ} (hH : 0 < H) (q r : ℕ) (hr : r < H) :
    (frontSlice (W := W) (H := H) q r).card ≤ H := by
  classical
  have hcard : (frontSlice (W := W) (H := H) q r).card ≤ (Finset.univ : Finset (Fin H)).card := by
    apply Finset.card_le_card_of_injOn (fun v : GridV W H => v.2)
    · intro v _
      exact Finset.mem_univ _
    · intro v hv w hw heq
      have hv' : v ∈ frontSlice (W := W) (H := H) q r := Finset.mem_coe.mp hv
      have hw' : w ∈ frontSlice (W := W) (H := H) q r := Finset.mem_coe.mp hw
      rw [mem_frontSlice] at hv' hw'
      have hvrow : v.2 = w.2 := heq
      have hrowval : v.2.val = w.2.val := by rw [hvrow]
      rcases hv' with hv1 | hv1 <;> rcases hw' with hw1 | hw1
      · exact Prod.ext (Fin.ext (by omega)) hvrow
      · have hr1 : r ≤ v.2.val := hv1.2
        have hr2 : w.2.val < r := hw1.2
        omega
      · have hr1 : v.2.val < r := hv1.2
        have hr2 : r ≤ w.2.val := hw1.2
        omega
      · exact Prod.ext (Fin.ext (by omega)) hvrow
  simpa using hcard

/-! ### The column bound -/

/-- **Column-major order: every prefix boundary has at most `H` vertices.** -/
theorem pathwidth_column_bound {W H : ℕ} (hH : 0 < H) {R : GridV W H → GridV W H → Prop}
    (hR : ∀ u v, R u v →
      (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) ∨
        (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val))) :
    PathwidthLe R H := by
  classical
  refine ⟨colRank, ?_, ?_, ?_⟩
  · intro u v h
    have h' : H * u.1.val + u.2.val = H * v.1.val + v.2.val := h
    have hrow : u.2.val = v.2.val := by
      have h1 : (H * u.1.val + u.2.val) % H = u.2.val := by
        rw [show H * u.1.val + u.2.val = u.2.val + H * u.1.val by ring]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.2.2]
      have h2 : (H * v.1.val + v.2.val) % H = v.2.val := by
        rw [show H * v.1.val + v.2.val = v.2.val + H * v.1.val by ring]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.2.2]
      rw [← h1, ← h2, h']
    have hcol : u.1.val = v.1.val := by
      have hm : H * u.1.val = H * v.1.val := by omega
      exact Nat.eq_of_mul_eq_mul_left hH hm
    exact Prod.ext (Fin.ext hcol) (Fin.ext hrow)
  · intro v
    have hm : H * (v.1.val + 1) ≤ H * W := Nat.mul_le_mul_left H (by omega)
    have hs : H * (v.1.val + 1) = H * v.1.val + H := by ring
    have hrow : H * v.1.val + v.2.val < H * (v.1.val + 1) := by
      have := v.2.2
      omega
    have hc : colRank v = H * v.1.val + v.2.val := rfl
    have : colRank v < H * W := by
      rw [hc]
      exact lt_of_lt_of_le hrow hm
    simpa [Nat.mul_comm] using this
  · intro k
    have hrlt : k % H < H := Nat.mod_lt _ hH
    exact le_trans (Finset.card_le_card (col_boundary_subset hH hR k))
      (frontSlice_card_le hH (k / H) (k % H) hrlt)

/-- **P9.32 (partial)**: the column-major order gives `pw(G_alt) ≤ H`. -/
theorem pathwidth_gAlt_le_H {W H : ℕ} (hH : 0 < H) :
    PathwidthLe (fun u v : GridV W H => (gAltGraph W H).Adj u v) H := by
  have hstruct : ∀ u v : GridV W H, (gAltGraph W H).Adj u v →
      (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) ∨
        (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) :=
    fun u v h => gAltGraph_adj_structure h
  exact pathwidth_column_bound hH hstruct

/-! ### The row-major bound, by swapping the two coordinates -/

/-- Swapping the two grid coordinates. -/
def swapV {W H : ℕ} (v : GridV W H) : GridV H W := (v.2, v.1)

/-- The coordinate swap is an involution. -/
lemma swapV_swapV {W H : ℕ} (v : GridV W H) : swapV (swapV v) = v := rfl

/-- The coordinate swap is injective. -/
lemma swapV_injective {W H : ℕ} : Function.Injective (swapV : GridV W H → GridV H W) := by
  intro u v h
  have := congrArg swapV h
  simpa [swapV] using this

/-- **Row-major order: every prefix boundary has at most `W` vertices** (the column bound applied
to the swapped grid). -/
theorem pathwidth_row_bound {W H : ℕ} (hW : 0 < W) {R : GridV W H → GridV W H → Prop}
    (hR : ∀ u v, R u v →
      (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) ∨
        (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val))) :
    PathwidthLe R W := by
  classical
  -- the swapped relation on the transposed grid
  set R' : GridV H W → GridV H W → Prop := fun a b => R (swapV a) (swapV b) with hR'def
  have hR' : ∀ a b : GridV H W, R' a b →
      (a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val)) ∨
        (a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) := by
    intro a b hab
    have h := hR (swapV a) (swapV b) hab
    rcases h with ⟨hsame, hcol⟩ | ⟨hsame, hrow⟩
    · exact Or.inr ⟨by simpa [swapV] using hsame, by simpa [swapV] using hcol⟩
    · exact Or.inl ⟨by simpa [swapV] using hsame, by simpa [swapV] using hrow⟩
  obtain ⟨rank', hinj', hlt', hbound'⟩ := pathwidth_column_bound (W := H) (H := W) hW hR'
  refine ⟨fun v => rank' (swapV v), ?_, ?_, ?_⟩
  · intro u v h
    exact swapV_injective (hinj' h)
  · intro v
    have := hlt' (swapV v)
    simpa [Nat.mul_comm] using this
  · intro k
    -- the original boundary is the image of the swapped boundary under `swapV`
    have hset : boundary R (fun v => rank' (swapV v)) k =
        (boundary R' rank' k).image swapV := by
      ext v
      constructor
      · intro hv
        rw [boundary, Finset.mem_filter] at hv
        obtain ⟨hvpre, w, hwk, hRvw⟩ := hv
        rw [pref, Finset.mem_filter] at hvpre
        obtain ⟨-, hvk⟩ := hvpre
        rw [Finset.mem_image]
        refine ⟨swapV v, ?_, swapV_swapV v⟩
        rw [boundary, Finset.mem_filter, pref, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, hvk⟩, swapV w, hwk, ?_⟩
        simpa [hR'def, swapV_swapV] using hRvw
      · intro hv
        rw [Finset.mem_image] at hv
        obtain ⟨a, ha, rfl⟩ := hv
        rw [boundary, Finset.mem_filter, pref, Finset.mem_filter] at ha
        obtain ⟨⟨-, ha_pre⟩, b, hbk, hR'ab⟩ := ha
        rw [boundary, Finset.mem_filter, pref, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_⟩, swapV b, hbk, ?_⟩
        · simpa [swapV_swapV] using ha_pre
        · simpa [hR'def, swapV_swapV] using hR'ab
    rw [hset, Finset.card_image_of_injective _ swapV_injective]
    exact hbound' k

/-- **P9.32, the pathwidth half**: `pw(G_alt) ≤ min(H, W)` — the column order gives `≤ H`, the row
order gives `≤ W`. -/
theorem pathwidth_gAlt_le_min {W H : ℕ} (hW : 0 < W) (hH : 0 < H) :
    PathwidthLe (fun u v : GridV W H => (gAltGraph W H).Adj u v) (min H W) := by
  have hstruct : ∀ u v : GridV W H, (gAltGraph W H).Adj u v →
      (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) ∨
        (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) :=
    fun u v h => gAltGraph_adj_structure h
  rcases le_total H W with hle | hle
  · obtain ⟨rank, hinj, hlt, hbound⟩ := pathwidth_column_bound hH hstruct
    exact ⟨rank, hinj, hlt, fun k => le_trans (hbound k) (by rw [min_eq_left hle])⟩
  · obtain ⟨rank, hinj, hlt, hbound⟩ := pathwidth_row_bound hW hstruct
    exact ⟨rank, hinj, hlt, fun k => le_trans (hbound k) (by rw [min_eq_right hle])⟩

end

end QuantumComplexityTheory.Shallow2DBoundary.PathAndTreeWidth
