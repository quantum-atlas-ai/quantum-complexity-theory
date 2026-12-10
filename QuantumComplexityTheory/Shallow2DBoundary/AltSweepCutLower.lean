/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.InducedMatchingExtraction
import QuantumComplexityTheory.Shallow2DBoundary.ColumnStripLemma
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.ColumnStripLemma

/-!

# P9.103, the sweep cut lower bound for `V_alt`

Source: `DELTA2D2-P29.md` §5.1, lemma P29-3a (inventory: P9.103). The source states: for `H ≤ W` and
**every** linear order of the grid there is a prefix cut crossing at least `K / 2` two-qubit gates,
where `K = min(H, ⌈W/2⌉)`. So no sweep order can lower the bond below `2^K` by more than a factor
two in the exponent's argument.

**What is proved.** In the repository's own graph model (`gAltEdges W H`, the two-qubit-gate graph
of the staggered layout, and `cutCrossingEdges`, the edges with exactly one endpoint in the set):

* `two_mul_cross_ge_min`: for every vertex set `S` of exactly `W * H / 2` vertices,
  `2 * #crossing edges ≥ min(H, (W + 1) / 2)`, i.e. `#crossing edges ≥ K / 2` with
  `K = min(H, ⌈W/2⌉)`. The hypothesis `H ≤ W` of the source is not needed;
* `exists_prefix_cut`: for every injective rank function `r` with values below `W * H` (a linear
  order of the vertices) there is a prefix cut of half size, hence a prefix whose cut crosses at
  least `K / 2` edges;
* `alt_sweep_cut_lower_summary`: the same in the order form: the prefix is an initial segment of
  the order;
* `cross_ge_H_of_in_and_out`: if some column lies entirely inside `S` and another entirely
  outside, the cut already crosses at least `H` edges;
* `stripCost_le_cross`: the strip cost of `ColumnStripLemma.lean` is at most the crossing count.

**How it is proved (it differs from the source's sketch).** The source's sketch argues by rows and
claims that whenever two adjacent rows fall in different classes "at least half of the vertical
edges between them cross"; that only holds for a full-inside row next to a full-outside row, so the
sketch is incomplete. The proof here works by columns instead:

1. All horizontal edges exist, so two adjacent columns that differ cross at least one edge, and the
  symmetric difference shrinks along any block of columns (triangle inequality). A full-inside
  column and a full-outside column therefore force `≥ H` horizontal crossings.
2. A *mixed* column (some row inside, some row outside) changes colour between two consecutive
  rows, and a change at interface `h` is an edge of column `w` exactly when `w + h` is even; so two
  adjacent equal mixed columns always cross at least one vertical edge. Reading the columns from
  the right, two at a time, gives the strip lemma: `2 * #mixed ≤ 4 * #crossing + 2`, with the `+2`
  confined to the degenerate case of an odd number of pairwise identical mixed columns.
3. A half-size set has at most `(W + 1) / 2` full-inside and at most `(W + 1) / 2` full-outside
  columns (and at most `(W - 1) / 2` each when the width is odd and the height is at least two).
  If one kind is missing, at least `W / 2` columns are mixed and the strip lemma gives
  `4 * #crossing ≥ W - 1`. Together with 1 this yields `2 * #crossing ≥ K`.

The combinatorics behind steps 2 and 3 is in `ColumnStripLemma.lean`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.AltSweepCutLower

noncomputable section

variable {W H : ℕ}

/-! ### Columns of a vertex set -/

/-- The number of `G_alt` edges with exactly one endpoint in `S`. -/
def crossEdges (S : Finset (GridV W H)) : ℕ := (cutCrossingEdges (gAltEdges W H) S).card

/-- Column `w` of `S`, as the set of its rows (empty outside the grid). -/
def colSeq (S : Finset (GridV W H)) (w : ℕ) : Finset (Fin H) :=
  if hw : w < W then Finset.univ.filter (fun h => ((⟨w, hw⟩ : Fin W), h) ∈ S) else ∅

lemma mem_colSeq {S : Finset (GridV W H)} {w : ℕ} (hw : w < W) (h : Fin H) :
    h ∈ colSeq S w ↔ ((⟨w, hw⟩ : Fin W), h) ∈ S := by
  simp [colSeq, hw]

/-- A full column is never mixed. -/
lemma not_isMix_univ : ¬ IsMix (Finset.univ : Finset (Fin H)) := by
  rintro ⟨h, hh⟩
  rcases mem_changes.mp hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (Finset.mem_univ _)
  · exact h1 (Finset.mem_univ _)

/-- An empty column is never mixed. -/
lemma not_isMix_empty : ¬ IsMix (∅ : Finset (Fin H)) := by
  rintro ⟨h, hh⟩
  rcases mem_changes.mp hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd h1 (by simp)
  · exact absurd h2 (by simp)

/-- Every column of a nonempty grid is exactly one of: full, empty, mixed. -/
lemma indicator_full_empty_mix (hH : 0 < H) (T : Finset (Fin H)) :
    (if T = Finset.univ then 1 else 0) + (if T = ∅ then 1 else 0) +
      (if IsMix T then 1 else 0) = 1 := by
  have hne : ¬ (T = Finset.univ ∧ T = ∅) := by
    rintro ⟨h1, h2⟩
    have h0 : H = 0 := by
      have := congrArg Finset.card (h1.symm.trans h2)
      simpa using this
    exact absurd h0 (by omega)
  by_cases h1 : T = Finset.univ
  · have hnm : ¬ IsMix T := by rw [h1]; exact not_isMix_univ
    rw [ite_eq_left h1, ite_eq_right (fun h => hne ⟨h1, h⟩), ite_eq_right hnm]
  · by_cases h2 : T = ∅
    · have hnm : ¬ IsMix T := by rw [h2]; exact not_isMix_empty
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right hnm]
    · have hmix : IsMix T := by
        by_contra hnc
        rcases eq_empty_or_eq_univ_of_not_isMix hnc with h | h
        · exact h2 h
        · exact h1 h
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hmix]

/-- The number of full columns of `S`. -/
def inCount (S : Finset (GridV W H)) : ℕ :=
  ∑ w ∈ Finset.range W, (if colSeq S w = Finset.univ then 1 else 0)

/-- The number of empty columns of `S`. -/
def outCount (S : Finset (GridV W H)) : ℕ :=
  ∑ w ∈ Finset.range W, (if colSeq S w = ∅ then 1 else 0)

lemma card_col_filter (S : Finset (GridV W H)) (b : ℕ) (hb : b < W) :
    (S.filter (fun a => a.1.val = b)).card = (colSeq S b).card := by
  classical
  refine (Finset.card_bij (fun (h : Fin H) _ => (((⟨b, hb⟩ : Fin W), h) : GridV W H))
    (fun h hh => ?_) (fun _ _ _ _ h => ?_) ?_).symm
  · exact Finset.mem_filter.mpr ⟨(mem_colSeq hb h).mp hh, rfl⟩
  · have := congrArg (fun a : GridV W H => a.2) h
    simpa using this
  · intro a ha
    obtain ⟨hS, hval⟩ := Finset.mem_filter.mp ha
    have ha' : a = (((⟨b, hb⟩ : Fin W), a.2) : GridV W H) := Prod.ext (Fin.ext hval) rfl
    refine ⟨a.2, (mem_colSeq hb a.2).mpr ?_, ha'.symm⟩
    rw [← ha']
    exact hS

lemma card_eq_sum_colSeq (S : Finset (GridV W H)) :
    S.card = ∑ w ∈ Finset.range W, (colSeq S w).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a : GridV W H => a.1.val) (s := S)
    (t := Finset.range W) (fun a _ => Finset.mem_range.mpr a.1.isLt)]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  exact card_col_filter S b (Finset.mem_range.mp hb)

lemma inCount_mul_le_card (S : Finset (GridV W H)) : inCount S * H ≤ S.card := by
  classical
  have h1 : inCount S * H = ∑ w ∈ Finset.range W, (if colSeq S w = Finset.univ then H else 0) := by
    unfold inCount
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    split_ifs <;> ring
  rw [h1, card_eq_sum_colSeq]
  refine Finset.sum_le_sum (fun w _ => ?_)
  split_ifs with h
  · rw [h, Finset.card_univ, Fintype.card_fin]
  · exact Nat.zero_le _

lemma card_compl (S : Finset (GridV W H)) : (Finset.univ \ S).card = W * H - S.card := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod]
  simp

lemma colSeq_compl {S : Finset (GridV W H)} {w : ℕ} (hw : w < W) (h : Fin H) :
    h ∈ colSeq (Finset.univ \ S) w ↔ ¬ (h ∈ colSeq S w) := by
  rw [mem_colSeq hw h, mem_colSeq hw h, Finset.mem_sdiff]
  simp

lemma outCount_le_inCount_compl (S : Finset (GridV W H)) :
    outCount S ≤ inCount (Finset.univ \ S) := by
  classical
  unfold outCount inCount
  refine Finset.sum_le_sum (fun w hw => ?_)
  by_cases hc : colSeq S w = ∅
  · have hu : colSeq (Finset.univ \ S) w = Finset.univ := by
      refine Finset.ext (fun h => ?_)
      simp only [Finset.mem_univ, iff_true]
      refine (colSeq_compl (Finset.mem_range.mp hw) h).mpr ?_
      rw [hc]
      simp
    rw [ite_eq_left hc, ite_eq_left hu]
  · rw [ite_eq_right hc]
    exact Nat.zero_le _

/-- Doubling the column counts keeps them within the size of the grid. -/
lemma count_bounds (S : Finset (GridV W H)) (hcard : S.card = W * H / 2) :
    2 * (inCount S * H) ≤ W * H ∧ 2 * (outCount S * H) ≤ W * H + (W * H) % 2 := by
  have hle : S.card ≤ W * H := by rw [hcard]; exact Nat.div_le_self _ _
  have hw : 2 * S.card ≤ W * H := by
    rw [hcard]
    calc
      2 * (W * H / 2) = W * H / 2 * 2 := by ring
      _ ≤ W * H := Nat.div_mul_le_self _ _
  have k4 : W * H ≤ 2 * S.card + (W * H) % 2 := by
    have h3 := Nat.div_add_mod (W * H) 2
    have h4 : (W * H) % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [hcard]
    omega
  have k1 : 2 * (inCount S * H) ≤ W * H :=
    (Nat.mul_le_mul_left 2 (inCount_mul_le_card S)).trans hw
  have k5 : 2 * (W * H - S.card) ≤ W * H + (W * H) % 2 := by omega
  have k3 : 2 * (outCount S * H) ≤ 2 * (W * H - S.card) :=
    Nat.mul_le_mul_left 2 ((Nat.mul_le_mul_right H (outCount_le_inCount_compl S)).trans
      ((inCount_mul_le_card (Finset.univ \ S)).trans (le_of_eq (card_compl S))))
  exact ⟨k1, le_trans k3 k5⟩

/-- A half-size set has at most `(W + 1) / 2` full columns and at most `(W + 1) / 2` empty ones.
(For even `W` the empty-column bound needs the parity of `W * H`: this is where the sharp form
of `count_bounds` is used.) -/
lemma inCount_le (S : Finset (GridV W H)) (hH : 1 ≤ H) (hcard : S.card = W * H / 2) :
    inCount S ≤ (W + 1) / 2 ∧ outCount S ≤ (W + 1) / 2 := by
  obtain ⟨hb1, hb2⟩ := count_bounds S hcard
  have hkey : ∀ c : ℕ, 2 * (c * H) ≤ 2 * (((W + 1) / 2) * H) → c ≤ (W + 1) / 2 := by
    intro c h
    have e1 : 2 * (c * H) = H * (2 * c) := by ring
    have e2 : 2 * (((W + 1) / 2) * H) = H * (2 * ((W + 1) / 2)) := by ring
    rw [e1, e2] at h
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h hH) (by omega)
  rcases Nat.mod_two_eq_zero_or_one W with hpar | hpar
  · have hm : (W * H) % 2 = 0 := by rw [Nat.mul_mod, hpar]; simp
    have hA : 2 * (((W + 1) / 2) * H) = W * H := by
      calc
        2 * (((W + 1) / 2) * H) = (2 * ((W + 1) / 2)) * H := by ring
        _ = W * H := by congr 1; omega
    rw [hm, Nat.add_zero] at hb2
    exact ⟨hkey _ (hb1.trans hA.symm.le), hkey _ (hb2.trans hA.symm.le)⟩
  · have hm : (W * H) % 2 = H % 2 := by rw [Nat.mul_mod, hpar]; simp
    have hA : 2 * (((W + 1) / 2) * H) = W * H + H := by
      calc
        2 * (((W + 1) / 2) * H) = (2 * ((W + 1) / 2)) * H := by ring
        _ = (W + 1) * H := by congr 1; omega
        _ = W * H + H := by ring
    rw [hm] at hb2
    refine ⟨hkey _ (hb1.trans (by rw [hA]; exact Nat.le_add_right _ _)), ?_⟩
    exact hkey _ (hb2.trans (by rw [hA]; exact Nat.add_le_add_left (Nat.mod_le H 2) _))

/-- For an odd width and height at least two the bound improves to `(W - 1) / 2`. -/
lemma inCount_le_half_of_odd {S : Finset (GridV W H)} (hcard : S.card = W * H / 2)
    (hH : 2 ≤ H) : inCount S ≤ (W + 1) / 2 - W % 2 ∧ outCount S ≤ (W + 1) / 2 - W % 2 := by
  obtain ⟨h1, h2⟩ := inCount_le S (by omega) hcard
  by_cases hoddp : W % 2 = 1
  · obtain ⟨hb1, hb2⟩ := count_bounds S hcard
    have hm : (W * H) % 2 = H % 2 := by rw [Nat.mul_mod, hoddp]; simp
    rw [hm] at hb2
    have heq : 2 * (((W + 1) / 2) * H) = W * H + H := by
      calc
        2 * (((W + 1) / 2) * H) = (2 * ((W + 1) / 2)) * H := by ring
        _ = (W + 1) * H := by congr 1; omega
        _ = W * H + H := by ring
    constructor
    · by_contra hc
      have hge : (W + 1) / 2 ≤ inCount S := by omega
      have hm2 : ((W + 1) / 2) * H ≤ inCount S * H := Nat.mul_le_mul_right H hge
      have hbad : W * H + H ≤ W * H := by
        rw [← heq]
        exact (Nat.mul_le_mul_left 2 hm2).trans hb1
      exact absurd hbad (by omega)
    · by_contra hc
      have hge : (W + 1) / 2 ≤ outCount S := by omega
      have hm2 : ((W + 1) / 2) * H ≤ outCount S * H := Nat.mul_le_mul_right H hge
      have hbad : W * H + H ≤ W * H + H % 2 := by
        rw [← heq]
        exact (Nat.mul_le_mul_left 2 hm2).trans hb2
      have hmod : H % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      exact absurd hbad (by omega)
  · omega

/-- Every column is full, empty or mixed, so the three counts add up to the width. -/
lemma card_eq_in_out_mix (S : Finset (GridV W H)) (hH : 0 < H) :
    inCount S + outCount S + mixCount (colSeq S) W = W := by
  classical
  unfold inCount outCount
  simp only [mixCount]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl (fun w hw => indicator_full_empty_mix hH (colSeq S w)),
    Finset.sum_const, Nat.nsmul_eq_mul, mul_one, Finset.card_range]

lemma exists_fullColumn {S : Finset (GridV W H)} (h : 0 < inCount S) :
    ∃ p, p < W ∧ colSeq S p = Finset.univ := by
  by_contra hcon
  have hne : ∀ w ∈ Finset.range W, colSeq S w ≠ Finset.univ :=
    fun w hw hp => hcon ⟨w, Finset.mem_range.mp hw, hp⟩
  have h0 : inCount S = 0 := by
    unfold inCount
    refine (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => Nat.zero_le _)).mpr (fun w hw => ?_)
    split_ifs with hc
    · exact absurd hc (hne w hw)
    · rfl
  omega

lemma exists_emptyColumn {S : Finset (GridV W H)} (h : 0 < outCount S) :
    ∃ q, q < W ∧ colSeq S q = ∅ := by
  by_contra hcon
  have hne : ∀ w ∈ Finset.range W, colSeq S w ≠ ∅ :=
    fun w hw hp => hcon ⟨w, Finset.mem_range.mp hw, hp⟩
  have h0 : outCount S = 0 := by
    unfold outCount
    refine (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => Nat.zero_le _)).mpr (fun w hw => ?_)
    split_ifs with hc
    · exact absurd hc (hne w hw)
    · rfl
  omega

/-! ### Counting crossing edges -/

/-- The cardinality of a disjoint union of single-row products. -/
lemma card_biUnion_singleton_product {H : ℕ} (D : ℕ → Finset (Fin H)) (r : Finset ℕ) :
    (r.biUnion (fun w => ({w} : Finset ℕ) ×ˢ D w)).card = ∑ w ∈ r, (D w).card := by
  classical
  have hd : (↑r : Set ℕ).PairwiseDisjoint (fun w => ({w} : Finset ℕ) ×ˢ D w) := by
    intro w hw w' hw' hne
    exact Finset.disjoint_product.mpr (Or.inl (Finset.disjoint_singleton.mpr hne))
  rw [Finset.card_biUnion hd]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Finset.card_product, Finset.card_singleton, one_mul]

/-- The horizontal witnesses: row `h` changes sides between the columns `w` and `w + 1`. -/
def hIdx (S : Finset (GridV W H)) : Finset (ℕ × Fin H) :=
  (Finset.range (W - 1)).biUnion (fun w =>
    ({w} : Finset ℕ) ×ˢ symmDiff (colSeq S w) (colSeq S (w + 1)))

/-- The vertical witnesses: column `w` changes colour at an enabled interface `h`. -/
def vIdx (S : Finset (GridV W H)) : Finset (ℕ × Fin H) :=
  (Finset.range W).biUnion (fun w =>
    ({w} : Finset ℕ) ×ˢ ((changes (colSeq S w)).filter (fun h => (w + h.val) % 2 = 0)))

lemma mem_hIdx' (S : Finset (GridV W H)) (x : ℕ × Fin H) :
    x ∈ (Finset.range (W - 1)).biUnion (fun w =>
        ({w} : Finset ℕ) ×ˢ symmDiff (colSeq S w) (colSeq S (w + 1))) ↔
      x.1 + 1 < W ∧ x.2 ∈ symmDiff (colSeq S x.1) (colSeq S (x.1 + 1)) := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨w, hw, hxw⟩
    rw [Finset.mem_product, Finset.mem_singleton] at hxw
    obtain ⟨hxe, hx2⟩ := hxw
    have hwlt : w < W - 1 := Finset.mem_range.mp hw
    subst hxe
    exact ⟨by omega, hx2⟩
  · rintro ⟨hw, hx⟩
    exact ⟨x.1, Finset.mem_range.mpr (by omega),
      Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr rfl, hx⟩⟩

lemma mem_vIdx' (S : Finset (GridV W H)) (x : ℕ × Fin H) :
    x ∈ (Finset.range W).biUnion (fun w =>
        ({w} : Finset ℕ) ×ˢ ((changes (colSeq S w)).filter
          (fun h => (w + h.val) % 2 = 0))) ↔
      x.1 < W ∧ x.2 ∈ (changes (colSeq S x.1)).filter (fun h => (x.1 + h.val) % 2 = 0) := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨w, hw, hxw⟩
    rw [Finset.mem_product, Finset.mem_singleton] at hxw
    obtain ⟨hxe, hx2⟩ := hxw
    have hwlt : w < W := Finset.mem_range.mp hw
    subst hxe
    exact ⟨hwlt, hx2⟩
  · rintro ⟨hw, hx⟩
    exact ⟨x.1, Finset.mem_range.mpr hw,
      Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr rfl, hx⟩⟩

lemma mem_hIdx_iff {S : Finset (GridV W H)} {x : ℕ × Fin H} :
    x ∈ hIdx S ↔ x.1 + 1 < W ∧ x.2 ∈ symmDiff (colSeq S x.1) (colSeq S (x.1 + 1)) :=
  mem_hIdx' S x

lemma mem_vIdx_iff {S : Finset (GridV W H)} {x : ℕ × Fin H} :
    x ∈ vIdx S ↔ x.1 < W ∧
      x.2 ∈ (changes (colSeq S x.1)).filter (fun h => (x.1 + h.val) % 2 = 0) :=
  mem_vIdx' S x

lemma card_hIdx (S : Finset (GridV W H)) :
    (hIdx S).card = ∑ w ∈ Finset.range (W - 1), hcost (colSeq S) w := by
  classical
  simp only [hIdx, card_biUnion_singleton_product, hcost]

lemma card_vIdx (S : Finset (GridV W H)) :
    (vIdx S).card = ∑ w ∈ Finset.range W, vcost (colSeq S) w := by
  classical
  simp only [vIdx, card_biUnion_singleton_product, vcost]

/-- The horizontal edge of a witness (meaningful when `w + 1 < W`). -/
def hMap (hW : 0 < W) (x : ℕ × Fin H) : GridEdge W H :=
  (((⟨x.1 % W, Nat.mod_lt _ hW⟩ : Fin W), x.2),
    ((⟨(x.1 + 1) % W, Nat.mod_lt _ hW⟩ : Fin W), x.2))

/-- The vertical edge of a witness. -/
def vMap (hW : 0 < W) (x : ℕ × Fin H) : GridEdge W H :=
  (((⟨x.1 % W, Nat.mod_lt _ hW⟩ : Fin W), x.2),
    ((⟨x.1 % W, Nat.mod_lt _ hW⟩ : Fin W), nxt x.2))

lemma hMap_mem {S : Finset (GridV W H)} (hW : 0 < W) {x : ℕ × Fin H} (hx : x ∈ hIdx S) :
    hMap hW x ∈ cutCrossingEdges (gAltEdges W H) S := by
  obtain ⟨hw, hx2⟩ := mem_hIdx_iff.mp hx
  have hwlt : x.1 < W := by omega
  have e1 : (⟨x.1 % W, Nat.mod_lt _ hW⟩ : Fin W) = ⟨x.1, hwlt⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hwlt)
  have e2 : (⟨(x.1 + 1) % W, Nat.mod_lt _ hW⟩ : Fin W) = ⟨x.1 + 1, hw⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hw)
  simp only [hMap]
  rw [cutCrossingEdges, Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rw [gAltEdges, Finset.mem_union, mem_gAltHorizEdges, e1, e2]
    exact Or.inl ⟨rfl, rfl⟩
  · simp only [IsCrossing]
    rcases Finset.mem_symmDiff.mp hx2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨?_, ?_⟩
      · rw [e1]
        exact (mem_colSeq hwlt x.2).mp h1
      · rw [e2]
        exact fun hc => h2 ((mem_colSeq hw x.2).mpr hc)
    · refine Or.inr ⟨?_, ?_⟩
      · rw [e1]
        exact fun hc => h2 ((mem_colSeq hwlt x.2).mpr hc)
      · rw [e2]
        exact (mem_colSeq hw x.2).mp h1

lemma vMap_mem {S : Finset (GridV W H)} (hW : 0 < W) {x : ℕ × Fin H} (hx : x ∈ vIdx S) :
    vMap hW x ∈ cutCrossingEdges (gAltEdges W H) S := by
  obtain ⟨hw, hx2⟩ := mem_vIdx_iff.mp hx
  have e1 : (⟨x.1 % W, Nat.mod_lt _ hW⟩ : Fin W) = ⟨x.1, hw⟩ := Fin.ext (Nat.mod_eq_of_lt hw)
  have hmem : x.2 ∈ changes (colSeq S x.1) := (Finset.mem_filter.mp hx2).1
  have hpar : (x.1 + x.2.val) % 2 = 0 := (Finset.mem_filter.mp hx2).2
  have hnxt : (nxt x.2).val = x.2.val + 1 := val_nxt_of_mem_changes hmem
  simp only [vMap]
  rw [cutCrossingEdges, Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rw [gAltEdges, Finset.mem_union, mem_gAltVertEdges, e1]
    exact Or.inr ⟨rfl, hnxt, hpar⟩
  · simp only [IsCrossing]
    rw [e1]
    rcases mem_changes.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(mem_colSeq hw x.2).mp h1,
        fun hc => h2 ((mem_colSeq hw (nxt x.2)).mpr hc)⟩
    · exact Or.inr ⟨fun hc => h1 ((mem_colSeq hw x.2).mpr hc),
        (mem_colSeq hw (nxt x.2)).mp h2⟩

lemma hMap_injOn (S : Finset (GridV W H)) (hW : 0 < W) :
    Set.InjOn (hMap hW) (↑(hIdx S) : Set (ℕ × Fin H)) := by
  intro x hx y hy h
  obtain ⟨hwx, -⟩ := mem_hIdx_iff.mp hx
  obtain ⟨hwy, -⟩ := mem_hIdx_iff.mp hy
  simp only [hMap] at h
  have h1 : x.1 % W = y.1 % W := by
    have := congrArg (fun e : GridEdge W H => e.1.1.val) h
    simpa using this
  have h2 : x.2 = y.2 := by
    have := congrArg (fun e : GridEdge W H => e.1.2) h
    simpa using this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  exact Prod.ext h1 h2

lemma vMap_injOn (S : Finset (GridV W H)) (hW : 0 < W) :
    Set.InjOn (vMap hW) (↑(vIdx S) : Set (ℕ × Fin H)) := by
  intro x hx y hy h
  simp only [vMap] at h
  have h1 : ((⟨x.1 % W, Nat.mod_lt _ hW⟩ : Fin W), x.2) =
      ((⟨y.1 % W, Nat.mod_lt _ hW⟩ : Fin W), y.2) := congrArg Prod.fst h
  have h2 : x.2 = y.2 := by
    have := congrArg Prod.snd h1
    simpa using this
  have hv : x.1 % W = y.1 % W := by
    have := congrArg (fun v : GridV W H => v.1.val) h1
    simpa using this
  obtain ⟨hwx, -⟩ := mem_vIdx_iff.mp hx
  obtain ⟨hwy, -⟩ := mem_vIdx_iff.mp hy
  rw [Nat.mod_eq_of_lt hwx, Nat.mod_eq_of_lt hwy] at hv
  exact Prod.ext hv h2

lemma hImg_subset (S : Finset (GridV W H)) (hW : 0 < W) :
    (hIdx S).image (hMap hW) ⊆ cutCrossingEdges (gAltEdges W H) S := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
  exact hMap_mem hW hx

lemma vImg_subset (S : Finset (GridV W H)) (hW : 0 < W) :
    (vIdx S).image (vMap hW) ⊆ cutCrossingEdges (gAltEdges W H) S := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
  exact vMap_mem hW hx

/-- A horizontal witness edge is never a vertical witness edge. -/
lemma disjoint_images (S : Finset (GridV W H)) (hW : 0 < W) :
    Disjoint ((hIdx S).image (hMap hW)) ((vIdx S).image (vMap hW)) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he1
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp he2
  obtain ⟨hwx, -⟩ := mem_hIdx_iff.mp hx
  simp only [hMap, vMap] at hyx
  have h1 := congrArg (fun e : GridEdge W H => e.2.1.val) hyx
  have h2 := congrArg (fun e : GridEdge W H => e.1.1.val) hyx
  simp only at h1 h2
  have hxmod : x.1 % W = x.1 := Nat.mod_eq_of_lt (by omega)
  rw [hxmod] at h2
  rw [Nat.mod_eq_of_lt hwx] at h1
  omega

lemma vcost_sum_le_cross (S : Finset (GridV W H)) (hW : 0 < W) :
    (∑ w ∈ Finset.range W, vcost (colSeq S) w) ≤ crossEdges S := by
  have h1 := Finset.card_le_card_of_injOn (vMap hW) (fun x hx => vMap_mem hW hx)
    (vMap_injOn S hW)
  unfold crossEdges
  rw [card_vIdx S] at h1
  exact h1

/-- **The strip cost is at most the crossing count.** -/
theorem stripCost_le_cross (S : Finset (GridV W H)) (hW : 0 < W) :
    stripCost (colSeq S) W ≤ crossEdges S := by
  classical
  have hsub : (hIdx S).image (hMap hW) ∪ (vIdx S).image (vMap hW) ⊆
      cutCrossingEdges (gAltEdges W H) S :=
    Finset.union_subset (hImg_subset S hW) (vImg_subset S hW)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (disjoint_images S hW),
    Finset.card_image_iff.mpr (hMap_injOn S hW), Finset.card_image_iff.mpr (vMap_injOn S hW),
    card_hIdx S, card_vIdx S] at hcard
  unfold crossEdges stripCost
  exact hcard

/-! ### The lower bounds -/

/-- **A full column and an empty column force `H` crossing edges.** -/
theorem cross_ge_H_of_in_and_out {S : Finset (GridV W H)} {p q : ℕ} (hp : p < W) (hq : q < W)
    (hpin : colSeq S p = Finset.univ) (hqout : colSeq S q = ∅) : H ≤ crossEdges S := by
  classical
  by_cases hpq : p = q
  · -- a column cannot be both full and empty unless the grid has no rows
    subst hpq
    have h0 : H = 0 := by
      have h1 : (Finset.univ : Finset (Fin H)) = ∅ := hpin.symm.trans hqout
      have := congrArg Finset.card h1
      simpa using this
    subst h0
    exact Nat.zero_le _
  · have hne' : q ≠ p := fun h => hpq h.symm
    have hminlt : min p q < max p q := by
      by_cases h : p ≤ q
      · rw [min_eq_left h, max_eq_right h]
        exact lt_of_le_of_ne h hpq
      · rw [min_eq_right (le_of_lt (lt_of_not_ge h)), max_eq_left (le_of_lt (lt_of_not_ge h))]
        exact lt_of_le_of_ne (le_of_lt (lt_of_not_ge h)) hne'
    -- with two distinct columns the gap identity holds (natural subtraction does not truncate)
    have hid : min p q + (max p q - min p q - 1) + 1 = max p q := by omega
    have hmax : max p q ≤ W - 1 := by
      by_cases h : p ≤ q
      · rw [max_eq_right h]
        omega
      · rw [max_eq_left (le_of_lt (lt_of_not_ge h))]
        omega
    have hu : symmDiff (Finset.univ : Finset (Fin H)) (∅ : Finset (Fin H)) = Finset.univ := by
      ext a
      simp [Finset.mem_symmDiff]
    have he : symmDiff (∅ : Finset (Fin H)) (Finset.univ : Finset (Fin H)) = Finset.univ := by
      ext a
      simp [Finset.mem_symmDiff]
    have hcard : (symmDiff (colSeq S (min p q))
        (colSeq S (min p q + (max p q - min p q - 1) + 1))).card = H := by
      rw [hid]
      rcases le_total p q with h | h
      · rw [min_eq_left h, max_eq_right h, hpin, hqout, hu, Finset.card_univ, Fintype.card_fin]
      · rw [min_eq_right h, max_eq_left h, hpin, hqout, he, Finset.card_univ, Fintype.card_fin]
    have htri := symmDiff_card_le_sum (colSeq S) (max p q - min p q - 1) (min p q)
    have hsub : (Finset.Ico (min p q) (min p q + (max p q - min p q - 1) + 1) : Finset ℕ) ⊆
        Finset.range (W - 1) := by
      intro x hx
      obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hx
      rw [hid] at hm2
      exact Finset.mem_range.mpr (lt_of_lt_of_le hm2 hmax)
    have hle : (∑ w ∈ Finset.Ico (min p q) (min p q + (max p q - min p q - 1) + 1),
        hcost (colSeq S) w) ≤ ∑ w ∈ Finset.range (W - 1), hcost (colSeq S) w :=
      Finset.sum_le_sum_of_subset hsub
    have hsc := stripCost_le_cross S (by omega)
    unfold stripCost at hsc
    exact ((hcard.symm.le.trans htri).trans hle).trans ((Nat.le_add_right _ _).trans hsc)

/-- **If one kind of full column is missing, at least half the columns are mixed.** -/
lemma mixCount_lower_even {S : Finset (GridV W H)} (hcard : S.card = W * H / 2) (hH : 1 ≤ H)
    (hone : inCount S = 0 ∨ outCount S = 0) :
    W % 2 = 0 → W ≤ 2 * mixCount (colSeq S) W := by
  obtain ⟨h1, h2⟩ := inCount_le S hH hcard
  have hsplit := card_eq_in_out_mix S (by omega)
  intro he
  rcases hone with h0 | h0 <;> omega

/-- **If one kind of full column is missing and the grid is at least two rows high, more than
half the columns are mixed when the width is odd.** -/
lemma mixCount_lower_odd {S : Finset (GridV W H)} (hcard : S.card = W * H / 2) (hH : 2 ≤ H)
    (hone : inCount S = 0 ∨ outCount S = 0) :
    W % 2 = 1 → W + 1 ≤ 2 * mixCount (colSeq S) W := by
  obtain ⟨hr1, hr2⟩ := inCount_le_half_of_odd hcard hH
  have hsplit := card_eq_in_out_mix S (by omega)
  intro he
  rw [he] at hr1 hr2
  rcases hone with h0 | h0 <;> omega

/-- **P29-3a (rigorous form).** Every set of half the grid vertices crosses at least
`min(H, ⌈W / 2⌉) / 2` edges of `G_alt`. -/
theorem two_mul_cross_ge_min {S : Finset (GridV W H)} (hW : 2 ≤ W) (hH : 1 ≤ H)
    (hcard : S.card = W * H / 2) : 2 * crossEdges S ≥ min H ((W + 1) / 2) := by
  have hW0 : 0 < W := by omega
  have hsplit := card_eq_in_out_mix S (by omega)
  have hsc := stripCost_le_cross S hW0
  have hstrip := strip_lemma (colSeq S) W
  by_cases hex : (∃ p, p < W ∧ colSeq S p = Finset.univ) ∧ (∃ q, q < W ∧ colSeq S q = ∅)
  · obtain ⟨⟨p, hp, hpin⟩, ⟨q, hq, hqout⟩⟩ := hex
    have hh := cross_ge_H_of_in_and_out hp hq hpin hqout
    exact le_trans (min_le_left _ _) (by omega)
  · have hone : inCount S = 0 ∨ outCount S = 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨p, hp, hpin⟩ := exists_fullColumn (S := S) (by omega)
      obtain ⟨q, hq, hqout⟩ := exists_emptyColumn (S := S) (by omega)
      exact hex ⟨⟨p, hp, hpin⟩, ⟨q, hq, hqout⟩⟩
    have hle := inCount_le S hH hcard
    by_cases hf : flagv (colSeq S) W = 1
    · -- an odd number of pairwise identical mixed columns
      obtain ⟨hodd, hmix0, hall⟩ := (flagv_eq_one_iff _ _).mp hf
      have hA := ident_mix_bound (T := colSeq S) hmix0 W hall
      have hv := vcost_sum_le_cross S hW0
      omega
    · have hf0 : flagv (colSeq S) W = 0 := by
        by_contra hcon
        have hle1 := flagv_le_one (colSeq S) W
        have : flagv (colSeq S) W = 1 := by omega
        exact hf this
      rw [hf0] at hstrip
      have hc4 : 2 * mixCount (colSeq S) W ≤ 4 * crossEdges S := by omega
      rcases Nat.mod_two_eq_zero_or_one W with he | ho
      · have hbig := mixCount_lower_even hcard hH hone he
        omega
      · by_cases hH1 : H = 1
        · have h3 : W - 1 ≤ 2 * mixCount (colSeq S) W := by
            rcases hone with h0 | h0 <;> omega
          omega
        · have hbig := mixCount_lower_odd hcard (by omega) hone ho
          omega

/-- **P29-3a, order form.** For every linear order of the grid vertices (an injective rank function
with values below `W * H`) the prefix of half the vertices is a cut crossing at least
`min(H, ⌈W / 2⌉) / 2` edges of `G_alt`. -/
theorem exists_prefix_cut {W H : ℕ} (hW : 2 ≤ W) (hH : 1 ≤ H)
    (r : GridV W H → ℕ) (hinj : Function.Injective r) (hlt : ∀ v, r v < W * H) :
    ∃ k P, (∀ v, v ∈ P ↔ r v < k) ∧ P.card = W * H / 2 ∧
      2 * crossEdges P ≥ min H ((W + 1) / 2) := by
  classical
  have hcard_grid : (Finset.univ : Finset (GridV W H)).card = W * H := by simp
  have hsurj : (Finset.univ.image r : Finset ℕ) = Finset.range (W * H) := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) ?_
    · obtain ⟨v, -, hrv⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (hrv ▸ hlt v)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_range, hcard_grid]
  have hc : (Finset.univ.filter (fun v => r v < W * H / 2)).card =
      (Finset.range (W * H / 2)).card := by
    refine Finset.card_bij (fun v _ => r v)
      (fun v hv => Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
      (fun v₁ _ v₂ _ h => hinj h) ?_
    intro i hi
    have hi' : i ∈ Finset.univ.image r := by
      rw [hsurj]
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
    obtain ⟨v, hv, hrv⟩ := Finset.mem_image.mp hi'
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hrv]; exact Finset.mem_range.mp hi⟩, hrv⟩
  rw [Finset.card_range] at hc
  refine ⟨W * H / 2, Finset.univ.filter (fun v => r v < W * H / 2), ?_, hc,
    two_mul_cross_ge_min hW hH hc⟩
  intro v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **P9.103, summary.** For every linear order of the grid there is a prefix cut (an initial
segment of the order) crossing at least `min(H, ⌈W / 2⌉) / 2` two-qubit gates of `V_alt`. -/
theorem alt_sweep_cut_lower_summary (hW : 2 ≤ W) (hH : 1 ≤ H)
    (r : GridV W H → ℕ) (hinj : Function.Injective r) (hlt : ∀ v, r v < W * H) :
    ∃ P : Finset (GridV W H), (∀ v ∈ P, ∀ u ∉ P, r v < r u) ∧
      2 * crossEdges P ≥ min H ((W + 1) / 2) := by
  obtain ⟨k, P, hk, -, hb⟩ := exists_prefix_cut hW hH r hinj hlt
  refine ⟨P, fun v hv u hu => ?_, hb⟩
  exact lt_of_lt_of_le ((hk v).mp hv) (le_of_not_gt fun h => hu ((hk u).mpr h))

end

end QuantumComplexityTheory.Shallow2DBoundary.AltSweepCutLower
