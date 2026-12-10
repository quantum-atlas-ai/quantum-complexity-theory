import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!

# shallow-2d formalization phase 2b: the anti-diagonal frontier bound

This file formalizes Theorem 2 of the research notes on the affine-square frontier:
on the open-boundary `s × s` grid, for **every** boundary
set `S`, the anti-diagonal frontier `d_f(S)` is at most `2s - 2`, and the
chessboard set attains the bound.

Objects (following the precise definitions of P12, §1.2):

* `GridVertex s = Fin s × Fin s` are the grid vertices `(w, h)`.
* `vertexDiag v = v.1.val + v.2.val` is the anti-diagonal index `w + h`, and
  `antiDiagonal s d = {v | vertexDiag v = d}` is `D_d`.
* `GridAdj u v` is grid adjacency (horizontal or vertical neighbours).
* `crossingEdges S` are the grid edges with exactly one endpoint in `S`,
  oriented from the `S` side. Since exactly one endpoint of a crossing edge lies
  in `S`, this is a bijective parametrization of the crossing edges as
  unordered pairs, so counting it counts every crossing edge once.
* `bucketEdges S d` are the crossing edges with `min (d u) (d v) = d`, where
  `d u` is the anti-diagonal index of `u`; this is verbatim the bucket
  `{crossing (u,v) | min(d(u),d(v)) = d}` of P12 (§1.2).
* `diagonalFrontier S` is `d_f(S) = max_d #(bucket d)`, realized as the
  `Finset.sup` over `d ∈ {0, …, 2s-2}` (`0` on an empty range).

Main results:

* `diagonalFrontier_le` : `d_f(S) ≤ 2 * s - 2` for every `S`.
* `chessboard_diagonalFrontier` : the chessboard boundary set attains
  `d_f(S⋆) = 2 * s - 2`.

The proof of the upper bound follows P12: every crossing edge in bucket `d`
steps from an anti-diagonal vertex `(w, h)` with `w + h = d` to one of its at
most two forward neighbours, so bucket `d` injects into
`{0, …, s-2} × {horizontal, vertical}`, a set of size `2(s-1) = 2s-2`.

The final section records only the set-level (combinatorial) ingredient of P9
Theorem 1: the horizontal strips partition the vertex set, so the cut index set
of `S` splits as a product over strips. The operator-level tensor factorisation
and the rank product are not formalized here.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

/-! ### Grid, anti-diagonals and adjacency -/

/-- Vertices of the open-boundary `s × s` grid: `(w, h)` with `w, h < s`. -/
abbrev GridVertex (s : ℕ) := Fin s × Fin s

/-- Anti-diagonal index `w + h` of a grid vertex. -/
def vertexDiag {s : ℕ} (v : GridVertex s) : ℕ := v.1.val + v.2.val

/-- The `d`-th anti-diagonal `D_d = {(w, h) | w + h = d}` of the `s × s` grid. -/
def antiDiagonal (s : ℕ) (d : ℕ) : Finset (GridVertex s) :=
  Finset.univ.filter (fun v => vertexDiag v = d)

lemma mem_antiDiagonal {s d : ℕ} {v : GridVertex s} :
    v ∈ antiDiagonal s d ↔ vertexDiag v = d := by
  simp [antiDiagonal]

/-- Grid adjacency: horizontal or vertical neighbours in the open-boundary grid. -/
def GridAdj {s : ℕ} (u v : GridVertex s) : Prop :=
  (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
    (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))

instance instDecidableGridAdj {s : ℕ} : DecidableRel (@GridAdj s) :=
  fun u v => by
    unfold GridAdj
    infer_instance

/-- Grid adjacency is symmetric. -/
lemma GridAdj_symm {s : ℕ} {u v : GridVertex s} (h : GridAdj u v) : GridAdj v u := by
  unfold GridAdj at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h1.symm, h2.symm⟩

/-- Adjacent vertices differ by exactly one in anti-diagonal index. -/
lemma vertexDiag_adj {s : ℕ} {u v : GridVertex s} (h : GridAdj u v) :
    vertexDiag u + 1 = vertexDiag v ∨ vertexDiag v + 1 = vertexDiag u := by
  unfold GridAdj at h
  unfold vertexDiag
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hv : u.1.val = v.1.val := by rw [h1]
    rcases h2 with h2 | h2
    · left; omega
    · right; omega
  · have hv : u.2.val = v.2.val := by rw [h1]
    rcases h2 with h2 | h2
    · left; omega
    · right; omega

/-- Adjacency with equal row coordinate is a horizontal step. -/
lemma adj_step_of_same_row {s : ℕ} {u v : GridVertex s} (h : GridAdj u v)
    (hrow : u.2 = v.2) : u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val := by
  have hval : u.2.val = v.2.val := by rw [hrow]
  unfold GridAdj at h
  rcases h with ⟨-, h2⟩ | ⟨-, h2⟩
  · rcases h2 with h2 | h2 <;> omega
  · exact h2

/-- Adjacency with equal column coordinate is a vertical step. -/
lemma adj_step_of_same_col {s : ℕ} {u v : GridVertex s} (h : GridAdj u v)
    (hcol : u.1 = v.1) : u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val := by
  have hval : u.1.val = v.1.val := by rw [hcol]
  unfold GridAdj at h
  rcases h with ⟨-, h2⟩ | ⟨-, h2⟩
  · exact h2
  · rcases h2 with h2 | h2 <;> omega

/-- Adjacency with unequal row coordinate forces a common column. -/
lemma adj_same_col_of_not_same_row {s : ℕ} {u v : GridVertex s} (h : GridAdj u v)
    (hrow : u.2 ≠ v.2) : u.1 = v.1 := by
  unfold GridAdj at h
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact h1
  · exact absurd h1 hrow

/-- Adjacency with unequal column coordinate forces a common row. -/
lemma adj_same_row_of_not_same_col {s : ℕ} {u v : GridVertex s} (h : GridAdj u v)
    (hcol : u.1 ≠ v.1) : u.2 = v.2 := by
  unfold GridAdj at h
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact absurd h1 hcol
  · exact h1

/-- On a common row, the bucket `min (d u) (d v)` is the minimum column plus the row. -/
lemma min_diag_same_row {s : ℕ} {u v : GridVertex s} (hrow : u.2 = v.2) :
    min (vertexDiag u) (vertexDiag v) = min u.1.val v.1.val + u.2.val := by
  have hv : v.2.val = u.2.val := by rw [hrow]
  unfold vertexDiag
  rw [hv]
  rcases le_total u.1.val v.1.val with h | h
  · rw [min_eq_left h, min_eq_left (by omega)]
  · rw [min_eq_right h, min_eq_right (by omega)]

/-- On a common column, the bucket `min (d u) (d v)` is the minimum row plus the column. -/
lemma min_diag_same_col {s : ℕ} {u v : GridVertex s} (hcol : u.1 = v.1) :
    min (vertexDiag u) (vertexDiag v) = min u.2.val v.2.val + u.1.val := by
  have hv : v.1.val = u.1.val := by rw [hcol]
  unfold vertexDiag
  rw [hv]
  rcases le_total u.2.val v.2.val with h | h
  · rw [min_eq_left (by omega), min_eq_left h]; omega
  · rw [min_eq_right (by omega), min_eq_right h]; omega

/-- Unit steps with minimum `a` occupy the two slots `a` and `a + 1`. -/
lemma mem_pair_of_min {a x y : ℕ} (hmin : min x y = a)
    (hstep : x + 1 = y ∨ y + 1 = x) :
    (x = a ∨ x = a + 1) ∧ (y = a ∨ y = a + 1) ∧ x ≠ y := by
  have hne : x ≠ y := by rcases hstep with h | h <;> omega
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hxmin : min x y = x := min_eq_left (le_of_lt hlt)
    rw [hxmin] at hmin
    have hy : y = a + 1 := by rcases hstep with h | h <;> omega
    exact ⟨Or.inl hmin, Or.inr hy, hne⟩
  · have hymin : min x y = y := min_eq_right (le_of_lt hlt)
    rw [hymin] at hmin
    have hx : x = a + 1 := by rcases hstep with h | h <;> omega
    exact ⟨Or.inr hx, Or.inl hmin, hne⟩

/-! ### Crossing edges, buckets and the frontier -/

/-- Grid edges with exactly one endpoint in `S`, oriented from the `S` side. -/
def crossingEdges {s : ℕ} (S : Finset (GridVertex s)) :
    Finset (GridVertex s × GridVertex s) :=
  (S ×ˢ Sᶜ).filter (fun p => GridAdj p.1 p.2)

/-- The crossing edges in the anti-diagonal bucket `d`. -/
def bucketEdges {s : ℕ} (S : Finset (GridVertex s)) (d : ℕ) :
    Finset (GridVertex s × GridVertex s) :=
  (crossingEdges S).filter (fun p => min (vertexDiag p.1) (vertexDiag p.2) = d)

/-- The number of crossing edges in the anti-diagonal bucket `d`. -/
def bucketCount {s : ℕ} (S : Finset (GridVertex s)) (d : ℕ) : ℕ :=
  (bucketEdges S d).card

/-- The anti-diagonal frontier `d_f(S)` of P12: the largest bucket of crossing edges. -/
def diagonalFrontier {s : ℕ} (S : Finset (GridVertex s)) : ℕ :=
  (Finset.range (2 * s - 1)).sup (fun d => bucketCount S d)

lemma mem_crossingEdges {s : ℕ} {S : Finset (GridVertex s)}
    {p : GridVertex s × GridVertex s} :
    p ∈ crossingEdges S ↔ p.1 ∈ S ∧ p.2 ∉ S ∧ GridAdj p.1 p.2 := by
  simp [crossingEdges, Finset.mem_product, and_assoc]

lemma mem_bucketEdges {s : ℕ} {S : Finset (GridVertex s)} {d : ℕ}
    {p : GridVertex s × GridVertex s} :
    p ∈ bucketEdges S d ↔
      p.1 ∈ S ∧ p.2 ∉ S ∧ GridAdj p.1 p.2 ∧ min (vertexDiag p.1) (vertexDiag p.2) = d := by
  simp [bucketEdges, mem_crossingEdges, and_assoc]

/-! ### The slot map and the counting bound -/

/-- Slot of a vertex pair: the lower coordinate of the step together with the
direction of the step (`false` = horizontal step, `true` = vertical step). -/
def edgeSlot {s : ℕ} (p : GridVertex s × GridVertex s) : ℕ × Bool :=
  (if p.1.2 = p.2.2 then min p.1.1.val p.2.1.val else min p.1.2.val p.2.2.val,
    p.1.2 ≠ p.2.2)

lemma edgeSlot_snd_false {s : ℕ} {p : GridVertex s × GridVertex s}
    (h : p.1.2 = p.2.2) : (edgeSlot p).2 = false := by
  simp [edgeSlot, h]

lemma edgeSlot_snd_true {s : ℕ} {p : GridVertex s × GridVertex s}
    (h : p.1.2 ≠ p.2.2) : (edgeSlot p).2 = true := by
  simp [edgeSlot, h]

lemma edgeSlot_fst_of_row {s : ℕ} {p : GridVertex s × GridVertex s}
    (h : p.1.2 = p.2.2) : (edgeSlot p).1 = min p.1.1.val p.2.1.val := by
  simp [edgeSlot, h]

lemma edgeSlot_fst_of_not_row {s : ℕ} {p : GridVertex s × GridVertex s}
    (h : p.1.2 ≠ p.2.2) : (edgeSlot p).1 = min p.1.2.val p.2.2.val := by
  simp [edgeSlot, h]

/-- Two crossing edges in the same bucket with the same slot coincide. -/
lemma edgeSlot_inj {s : ℕ} (S : Finset (GridVertex s)) (d : ℕ)
    {p q : GridVertex s × GridVertex s} (hp : p ∈ bucketEdges S d)
    (hq : q ∈ bucketEdges S d) (hpq : edgeSlot p = edgeSlot q) : p = q := by
  rw [mem_bucketEdges] at hp hq
  obtain ⟨hp1S, hp2S, hadjp, hpmin⟩ := hp
  obtain ⟨hq1S, hq2S, hadjq, hqmin⟩ := hq
  by_cases hrowp : p.1.2 = p.2.2
  · by_cases hrowq : q.1.2 = q.2.2
    · -- both edges are horizontal steps
      have hpe : p.2.2.val = p.1.2.val := by rw [hrowp]
      have hqe : q.2.2.val = q.1.2.val := by rw [hrowq]
      have hslot : (min p.1.1.val p.2.1.val, false) = (min q.1.1.val q.2.1.val, false) := by
        rw [← edgeSlot_fst_of_row hrowp, ← edgeSlot_fst_of_row hrowq, hpq]
      have hmin : min p.1.1.val p.2.1.val = min q.1.1.val q.2.1.val := by
        simpa using congrArg Prod.fst hslot
      obtain ⟨hp1, hp2, hpdiff⟩ :=
        mem_pair_of_min (a := min p.1.1.val p.2.1.val) rfl
          (adj_step_of_same_row hadjp hrowp)
      obtain ⟨hq1, hq2, hqdiff⟩ :=
        mem_pair_of_min (a := min p.1.1.val p.2.1.val) hmin.symm
          (adj_step_of_same_row hadjq hrowq)
      have hph : min p.1.1.val p.2.1.val + p.1.2.val = d := by
        have h := hpmin
        rw [min_diag_same_row hrowp] at h
        exact h
      have hqh : min p.1.1.val p.2.1.val + q.1.2.val = d := by
        have h := hqmin
        rw [min_diag_same_row hrowq, ← hmin] at h
        exact h
      have hheq : p.1.2.val = q.1.2.val := by omega
      have hq1ne : q.1.1.val ≠ p.2.1.val := by
        intro hval
        have hq1eq : q.1 = p.2 := Prod.ext (Fin.ext hval) (Fin.ext (by omega))
        exact hp2S (by simpa [hq1eq] using hq1S)
      have hq2ne : q.2.1.val ≠ p.1.1.val := by
        intro hval
        have hq2eq : q.2 = p.1 := Prod.ext (Fin.ext hval) (Fin.ext (by omega))
        exact hq2S (by simpa [hq2eq] using hp1S)
      have hw1 : p.1.1.val = q.1.1.val := by omega
      have hw2 : p.2.1.val = q.2.1.val := by omega
      have hh2 : p.2.2.val = q.2.2.val := by omega
      exact Prod.ext (Prod.ext (Fin.ext hw1) (Fin.ext hheq))
        (Prod.ext (Fin.ext hw2) (Fin.ext hh2))
    · -- a horizontal step cannot share the slot of a vertical step
      have hs : (edgeSlot p).2 = (edgeSlot q).2 := congrArg Prod.snd hpq
      rw [edgeSlot_snd_false hrowp, edgeSlot_snd_true hrowq] at hs
      exact absurd hs (by simp)
  · by_cases hrowq : q.1.2 = q.2.2
    · have hs : (edgeSlot p).2 = (edgeSlot q).2 := congrArg Prod.snd hpq
      rw [edgeSlot_snd_true hrowp, edgeSlot_snd_false hrowq] at hs
      exact absurd hs (by simp)
    · -- both edges are vertical steps
      have hcolp : p.1.1 = p.2.1 := adj_same_col_of_not_same_row hadjp hrowp
      have hcolq : q.1.1 = q.2.1 := adj_same_col_of_not_same_row hadjq hrowq
      have hpe : p.2.1.val = p.1.1.val := by rw [hcolp]
      have hqe : q.2.1.val = q.1.1.val := by rw [hcolq]
      have hslot : (min p.1.2.val p.2.2.val, true) = (min q.1.2.val q.2.2.val, true) := by
        rw [← edgeSlot_fst_of_not_row hrowp, ← edgeSlot_fst_of_not_row hrowq, hpq]
      have hmin : min p.1.2.val p.2.2.val = min q.1.2.val q.2.2.val := by
        simpa using congrArg Prod.fst hslot
      obtain ⟨hp1, hp2, hpdiff⟩ :=
        mem_pair_of_min (a := min p.1.2.val p.2.2.val) rfl
          (adj_step_of_same_col hadjp hcolp)
      obtain ⟨hq1, hq2, hqdiff⟩ :=
        mem_pair_of_min (a := min p.1.2.val p.2.2.val) hmin.symm
          (adj_step_of_same_col hadjq hcolq)
      have hph : min p.1.2.val p.2.2.val + p.1.1.val = d := by
        have h := hpmin
        rw [min_diag_same_col hcolp] at h
        exact h
      have hqh : min p.1.2.val p.2.2.val + q.1.1.val = d := by
        have h := hqmin
        rw [min_diag_same_col hcolq, ← hmin] at h
        exact h
      have hweq : p.1.1.val = q.1.1.val := by omega
      have hq1ne : q.1.2.val ≠ p.2.2.val := by
        intro hval
        have hq1eq : q.1 = p.2 := Prod.ext (Fin.ext (by omega)) (Fin.ext hval)
        exact hp2S (by simpa [hq1eq] using hq1S)
      have hq2ne : q.2.2.val ≠ p.1.2.val := by
        intro hval
        have hq2eq : q.2 = p.1 := Prod.ext (Fin.ext (by omega)) (Fin.ext hval)
        exact hq2S (by simpa [hq2eq] using hp1S)
      have hh1 : p.1.2.val = q.1.2.val := by omega
      have hh2 : p.2.2.val = q.2.2.val := by omega
      have hw2 : p.2.1.val = q.2.1.val := by omega
      exact Prod.ext (Prod.ext (Fin.ext hweq) (Fin.ext hh1))
        (Prod.ext (Fin.ext hw2) (Fin.ext hh2))

/-- The slot map is injective on each bucket. -/
lemma edgeSlot_injOn {s : ℕ} (S : Finset (GridVertex s)) (d : ℕ) :
    Set.InjOn (@edgeSlot s) ↑(bucketEdges S d) :=
  fun p hp q hq h => edgeSlot_inj S d (by simpa using hp) (by simpa using hq) h

/-- The slot of a bucket-`d` edge lies in `{0, …, s-2} × Bool`. -/
lemma edgeSlot_lt {s : ℕ} {S : Finset (GridVertex s)} {d : ℕ}
    {p : GridVertex s × GridVertex s} (hp : p ∈ bucketEdges S d) :
    (edgeSlot p).1 < s - 1 := by
  rw [mem_bucketEdges] at hp
  obtain ⟨-, -, hadj, -⟩ := hp
  by_cases hrow : p.1.2 = p.2.2
  · rw [edgeSlot_fst_of_row hrow]
    have hstep := adj_step_of_same_row hadj hrow
    omega
  · rw [edgeSlot_fst_of_not_row hrow]
    have hcol := adj_same_col_of_not_same_row hadj hrow
    have hstep := adj_step_of_same_col hadj hcol
    omega

/-- Every anti-diagonal bucket of crossing edges has at most `2s - 2` elements. -/
theorem bucketCount_le {s : ℕ} (S : Finset (GridVertex s)) (d : ℕ) :
    bucketCount S d ≤ 2 * s - 2 := by
  have hinj := edgeSlot_injOn S d
  have hsub : (bucketEdges S d).image (@edgeSlot s) ⊆
      (Finset.range (s - 1)) ×ˢ (Finset.univ : Finset Bool) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ]
    exact ⟨edgeSlot_lt hp, trivial⟩
  have hcard : ((bucketEdges S d).image (@edgeSlot s)).card = (bucketEdges S d).card :=
    Finset.card_image_of_injOn hinj
  have hbound : ((Finset.range (s - 1)) ×ˢ (Finset.univ : Finset Bool)).card
      = 2 * s - 2 := by
    rw [Finset.card_product, Finset.card_range]
    simp
    omega
  unfold bucketCount
  calc (bucketEdges S d).card
      = ((bucketEdges S d).image (@edgeSlot s)).card := hcard.symm
    _ ≤ ((Finset.range (s - 1)) ×ˢ (Finset.univ : Finset Bool)).card :=
        Finset.card_le_card hsub
    _ = 2 * s - 2 := hbound

/-- **P12 Theorem 2, upper bound**: `d_f(S) ≤ 2s - 2` for every boundary set `S`. -/
theorem diagonalFrontier_le {s : ℕ} (S : Finset (GridVertex s)) :
    diagonalFrontier S ≤ 2 * s - 2 := by
  unfold diagonalFrontier
  exact Finset.sup_le_iff.mpr (fun d _ => bucketCount_le S d)

/-! ### Sharpness: the chessboard boundary set -/

/-- The chessboard boundary set `S⋆ = {(w, h) | w + h` is even`}` of P12, §2.2. -/
def chessboard (s : ℕ) : Finset (GridVertex s) :=
  Finset.univ.filter (fun v => vertexDiag v % 2 = 0)

lemma mem_chessboard {s : ℕ} {v : GridVertex s} :
    v ∈ chessboard s ↔ vertexDiag v % 2 = 0 := by
  simp [chessboard]

/-- Every slot `(i, dir)` with `i < s - 1` is realized by a crossing edge of the
chessboard in the bucket between `D_{s-1}` and `D_s`. -/
lemma chessboard_slot_surj (s : ℕ) :
    ∀ x ∈ (Finset.range (s - 1)) ×ˢ (Finset.univ : Finset Bool),
      ∃ p ∈ bucketEdges (chessboard s) (s - 1), edgeSlot p = x := by
  intro x hx
  obtain ⟨i, b⟩ := x
  rw [Finset.mem_product, Finset.mem_range] at hx
  obtain ⟨hi, -⟩ := hx
  have hw0 : i < s := by omega
  have hw1 : i + 1 < s := by omega
  have hh : s - 1 - i < s := by omega
  cases b
  · -- horizontal slot `(i, false)`: the edge `(i, s-1-i) - (i+1, s-1-i)`
    let w0 : Fin s := ⟨i, hw0⟩
    let w1 : Fin s := ⟨i + 1, hw1⟩
    let h0 : Fin s := ⟨s - 1 - i, hh⟩
    let A : GridVertex s := (w0, h0)
    let B : GridVertex s := (w1, h0)
    have hdiagA : vertexDiag A = s - 1 := by
      simp only [vertexDiag, A, w0, h0]; omega
    have hdiagB : vertexDiag B = s := by
      simp only [vertexDiag, B, w1, h0]; omega
    have hAdj : GridAdj A B := by
      unfold GridAdj
      exact Or.inr ⟨rfl, Or.inl rfl⟩
    have hslotA : edgeSlot (A, B) = (i, false) := by
      refine Prod.ext ?_ ?_
      · rw [edgeSlot_fst_of_row rfl]
        show min i (i + 1) = i
        exact min_eq_left (by omega)
      · rw [edgeSlot_snd_false rfl]
    have hslotB : edgeSlot (B, A) = (i, false) := by
      refine Prod.ext ?_ ?_
      · rw [edgeSlot_fst_of_row rfl]
        show min (i + 1) i = i
        exact min_eq_right (by omega)
      · rw [edgeSlot_snd_false rfl]
    by_cases hpar : (s - 1) % 2 = 0
    · refine ⟨(A, B), ?_, hslotA⟩
      rw [mem_bucketEdges]
      refine ⟨?_, ?_, hAdj, ?_⟩
      · rw [mem_chessboard, hdiagA]; exact hpar
      · rw [mem_chessboard, hdiagB]; omega
      · rw [hdiagA, hdiagB]; exact min_eq_left (by omega)
    · refine ⟨(B, A), ?_, hslotB⟩
      rw [mem_bucketEdges]
      refine ⟨?_, ?_, GridAdj_symm hAdj, ?_⟩
      · rw [mem_chessboard, hdiagB]; omega
      · rw [mem_chessboard, hdiagA]; omega
      · rw [hdiagA, hdiagB]; exact min_eq_right (by omega)
  · -- vertical slot `(i, true)`: the edge `(s-1-i, i) - (s-1-i, i+1)`
    let h0 : Fin s := ⟨s - 1 - i, hh⟩
    let w0 : Fin s := ⟨i, hw0⟩
    let w1 : Fin s := ⟨i + 1, hw1⟩
    let A : GridVertex s := (h0, w0)
    let B : GridVertex s := (h0, w1)
    have hdiagA : vertexDiag A = s - 1 := by
      simp only [vertexDiag, A, h0, w0]; omega
    have hdiagB : vertexDiag B = s := by
      simp only [vertexDiag, B, h0, w1]; omega
    have hAdj : GridAdj A B := by
      unfold GridAdj
      exact Or.inl ⟨rfl, Or.inl rfl⟩
    have hne : A.2 ≠ B.2 := by
      intro h
      have h' : i = i + 1 := congrArg Fin.val h
      omega
    have hslotA : edgeSlot (A, B) = (i, true) := by
      refine Prod.ext ?_ ?_
      · rw [edgeSlot_fst_of_not_row hne]
        show min i (i + 1) = i
        exact min_eq_left (by omega)
      · rw [edgeSlot_snd_true hne]
    have hslotB : edgeSlot (B, A) = (i, true) := by
      refine Prod.ext ?_ ?_
      · rw [edgeSlot_fst_of_not_row hne.symm]
        show min (i + 1) i = i
        exact min_eq_right (by omega)
      · rw [edgeSlot_snd_true hne.symm]
    by_cases hpar : (s - 1) % 2 = 0
    · refine ⟨(A, B), ?_, hslotA⟩
      rw [mem_bucketEdges]
      refine ⟨?_, ?_, hAdj, ?_⟩
      · rw [mem_chessboard, hdiagA]; exact hpar
      · rw [mem_chessboard, hdiagB]; omega
      · rw [hdiagA, hdiagB]; exact min_eq_left (by omega)
    · refine ⟨(B, A), ?_, hslotB⟩
      rw [mem_bucketEdges]
      refine ⟨?_, ?_, GridAdj_symm hAdj, ?_⟩
      · rw [mem_chessboard, hdiagB]; omega
      · rw [mem_chessboard, hdiagA]; omega
      · rw [hdiagA, hdiagB]; exact min_eq_right (by omega)

/-- The `(s-1)`-bucket of the chessboard has exactly `2s - 2` crossing edges. -/
theorem bucketCount_chessboard {s : ℕ} :
    bucketCount (chessboard s) (s - 1) = 2 * s - 2 := by
  have himg : (bucketEdges (chessboard s) (s - 1)).image (@edgeSlot s)
      = (Finset.range (s - 1)) ×ˢ (Finset.univ : Finset Bool) := by
    apply Finset.Subset.antisymm
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ]
      exact ⟨edgeSlot_lt hp, trivial⟩
    · intro x hx
      obtain ⟨p, hp, hslot⟩ := chessboard_slot_surj s x hx
      exact Finset.mem_image.mpr ⟨p, hp, hslot⟩
  have hcard : ((bucketEdges (chessboard s) (s - 1)).image (@edgeSlot s)).card
      = (bucketEdges (chessboard s) (s - 1)).card :=
    Finset.card_image_of_injOn (edgeSlot_injOn _ _)
  unfold bucketCount
  rw [← hcard, himg, Finset.card_product, Finset.card_range]
  simp
  omega

/-- **P12 Theorem 2, sharpness**: the chessboard attains `d_f(S⋆) = 2s - 2`. -/
theorem chessboard_diagonalFrontier (s : ℕ) :
    diagonalFrontier (chessboard s) = 2 * s - 2 := by
  refine le_antisymm (diagonalFrontier_le _) ?_
  rcases s with _ | n
  · simp [diagonalFrontier]
  · have hle : bucketCount (chessboard (n + 1)) ((n + 1) - 1)
        ≤ diagonalFrontier (chessboard (n + 1)) := by
      unfold diagonalFrontier
      exact Finset.le_sup (f := fun d => bucketCount (chessboard (n + 1)) d)
        (by rw [Finset.mem_range]; omega)
    rw [bucketCount_chessboard] at hle
    simpa using hle

/-! ### Set-level strip decomposition (P9 Theorem 1, combinatorial part)

P9 Theorem 1 decomposes the vertex set of the grid into horizontal strips
`R_j = {(w, h) | h / 2 = j}` (the row pairs `{2j, 2j+1}` of the depth-3 `H,V,H`
gate graph) and concludes `rank(B_S) = ∏_j rank(B_{S ∩ R_j})`. Only the
combinatorial (set-level) ingredient is recorded here: cutting the vertex set by
strips splits the cut index set, so the cut matrices multiply sizes. The
operator-level tensor-factorisation of the state and the rank product are **not**
formalized.
-/

/-- Horizontal strip `R_j = {(w, h) | h / 2 = j}` (row pair `{2j, 2j+1}`). -/
def strip (s : ℕ) (j : ℕ) : Finset (GridVertex s) :=
  Finset.univ.filter (fun v => v.2.val / 2 = j)

lemma mem_strip {s j : ℕ} {v : GridVertex s} : v ∈ strip s j ↔ v.2.val / 2 = j := by
  simp [strip]

/-- **P9 Theorem 1, set level**: cutting `S` by the horizontal strips is a
partition of `S`, so `|S|` is the sum of the strip sizes. -/
theorem card_eq_sum_strip {s : ℕ} (S : Finset (GridVertex s)) :
    S.card = ∑ j ∈ S.image (fun v : GridVertex s => v.2.val / 2), (S ∩ strip s j).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v : GridVertex s => v.2.val / 2)]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    ext v
    simp [strip]
  · intro x hx
    exact Finset.mem_image_of_mem _ hx

/-- **P9 Theorem 1, set level**: the cut index set `S → Bool` splits as a product
over the horizontal strips, so its cardinality (the cut-matrix dimension) is the
product of the strip cut dimensions. -/
theorem card_cutIndex_prod_strip {s : ℕ} (S : Finset (GridVertex s)) :
    Fintype.card (↥S → Bool) =
      ∏ j ∈ S.image (fun v : GridVertex s => v.2.val / 2),
        Fintype.card (↥(S ∩ strip s j) → Bool) := by
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]
  rw [Finset.prod_pow_eq_pow_sum, ← card_eq_sum_strip S]

end QuantumComplexityTheory.Shallow2DBoundary
