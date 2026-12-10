/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.SymmDiff
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

open scoped BigOperators

/-!

# The column-strip lemma behind the sweep cut lower bound

This is the abstract combinatorial half of `AltSweepCutLower.lean`; no grid and no circuit appears
here. A *strip* is a sequence of columns `T : ℕ → Finset (Fin H)`, each column being the set of rows
that lie in the given vertex set. A column is **mixed** (`IsMix`) when its colour pattern changes
between two consecutive rows. In the staggered layout a vertical edge between rows `h` and `h + 1`
exists only in columns `w` with `w + h` even, so a change at row `h` of a column is counted by
`vcost` in exactly one of the two parities of the column index.

**Main result (`strip_lemma`).** Twice the number of mixed columns among the first `n` is at most
four times the crossing count of the strip, plus `2` in one degenerate case (`flagv`: an odd number
of pairwise identical mixed columns).

The supporting facts are:

* `card_changes_eq` / `vcost_add_vcost_const`: the changes of one pattern split exactly between the
  two parities of the column index;
* `half_le_sum_of_pair`: a sequence with `f w + f (w + 1) ≥ 1` has sum at least `n / 2`;
* `ident_mix_bound`: a block of `k` identical mixed columns satisfies
  `2 * k ≤ 4 * (vertical crossings) + 2 * (k % 2)`;
* `pair_bound`: two consecutive columns cost at most half of their shared crossing budget;
* `symmDiff_card_le_sum`: the triangle inequality for symmetric differences along a block of
  columns.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ColumnStripLemma

/-! ### Colour changes of a column pattern -/

/-- The next row; the last row is its own successor, so it never registers a change. -/
def nxt {H : ℕ} (h : Fin H) : Fin H := if hl : h.val + 1 < H then ⟨h.val + 1, hl⟩ else h

lemma nxt_of_lt {H : ℕ} {h : Fin H} (hl : h.val + 1 < H) : nxt h = ⟨h.val + 1, hl⟩ :=
  dite_eq_left hl

/-- The rows `h` at which the colour pattern of `T` changes (`h` and `nxt h` differ). -/
def changes {H : ℕ} (T : Finset (Fin H)) : Finset (Fin H) :=
  Finset.univ.filter (fun h => if h ∈ T then nxt h ∉ T else nxt h ∈ T)

lemma mem_changes {H : ℕ} {T : Finset (Fin H)} {h : Fin H} :
    h ∈ changes T ↔ ((h ∈ T ∧ nxt h ∉ T) ∨ (h ∉ T ∧ nxt h ∈ T)) := by
  constructor
  · intro hh
    rw [changes, Finset.mem_filter] at hh
    obtain ⟨-, hc⟩ := hh
    by_cases h1 : h ∈ T
    · rw [ite_eq_left h1] at hc
      exact Or.inl ⟨h1, hc⟩
    · rw [ite_eq_right h1] at hc
      exact Or.inr ⟨h1, hc⟩
  · intro hh
    rw [changes, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases h1 : h ∈ T
    · rw [ite_eq_left h1]
      rcases hh with ⟨-, h2⟩ | ⟨h2, -⟩
      · exact h2
      · exact absurd h1 h2
    · rw [ite_eq_right h1]
      rcases hh with ⟨h2, -⟩ | ⟨-, h2⟩
      · exact absurd h2 h1
      · exact h2

/-- A column pattern is **mixed** when it changes somewhere. -/
abbrev IsMix {H : ℕ} (T : Finset (Fin H)) : Prop := (changes T).Nonempty

/-- Membership in `changes` forces `h` not to be the last row. -/
lemma val_nxt_of_mem_changes {H : ℕ} {T : Finset (Fin H)} {h : Fin H} (hh : h ∈ changes T) :
    (nxt h).val = h.val + 1 := by
  by_cases hl : h.val + 1 < H
  · rw [nxt_of_lt hl]
  · have hn : nxt h = h := by
      unfold nxt
      rw [dite_eq_right hl]
    rcases mem_changes.mp hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hn] at h2
      exact absurd h1 h2
    · rw [hn] at h2
      exact absurd h2 h1

/-- Without any change the pattern is constant, so a nonempty pattern is everything. -/
lemma eq_univ_of_nonempty_of_not_isMix {H : ℕ} {T : Finset (Fin H)} (hne : T.Nonempty)
    (hnc : ¬ IsMix T) : T = Finset.univ := by
  obtain ⟨h0, h0T⟩ := hne
  have hpos : 0 < H := h0.pos
  have hconst : ∀ h : Fin H, (h ∈ T) = (nxt h ∈ T) := by
    intro h
    apply propext
    by_cases h1 : h ∈ T
    · constructor
      · intro _
        by_contra hc
        exact hnc ⟨h, mem_changes.mpr (Or.inl ⟨h1, hc⟩)⟩
      · intro _
        exact h1
    · constructor
      · intro hm
        exact absurd hm h1
      · intro hc
        by_contra h1'
        exact hnc ⟨h, mem_changes.mpr (Or.inr ⟨h1', hc⟩)⟩
  have hwalk : ∀ k (hk : k < H), ((⟨k, hk⟩ : Fin H) ∈ T) = ((⟨0, hpos⟩ : Fin H) ∈ T) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have hk' : k < H := by omega
        have hn : (nxt (⟨k, hk'⟩ : Fin H)) = ⟨k + 1, hk⟩ := nxt_of_lt hk
        have hc := hconst (⟨k, hk'⟩ : Fin H)
        rw [← hn, ← hc]
        exact ih hk'
  have h0val : ((⟨0, hpos⟩ : Fin H) ∈ T) := (hwalk h0.val h0.isLt).mp h0T
  ext h
  simp only [Finset.mem_univ, iff_true]
  exact (hwalk h.val h.isLt).mpr h0val

/-- A pattern that is not mixed is empty or everything. -/
lemma eq_empty_or_eq_univ_of_not_isMix {H : ℕ} {T : Finset (Fin H)} (hnc : ¬ IsMix T) :
    T = ∅ ∨ T = Finset.univ := by
  by_cases hne : T.Nonempty
  · exact Or.inr (eq_univ_of_nonempty_of_not_isMix hne hnc)
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)

/-! ### The costs of a strip -/

/-- Vertical crossing count of column `w`: the changes lying on the enabled interfaces `w + h` even. -/
def vcost {H : ℕ} (T : ℕ → Finset (Fin H)) (w : ℕ) : ℕ :=
  ((changes (T w)).filter (fun h => (w + h.val) % 2 = 0)).card

/-- Horizontal crossing count between the columns `w` and `w + 1`. -/
def hcost {H : ℕ} (T : ℕ → Finset (Fin H)) (w : ℕ) : ℕ :=
  (symmDiff (T w) (T (w + 1))).card

/-- The number of mixed columns among `0, …, n-1`. -/
def mixCount {H : ℕ} (T : ℕ → Finset (Fin H)) (n : ℕ) : ℕ :=
  ∑ w ∈ Finset.range n, (if IsMix (T w) then 1 else 0)

/-- The total crossing count of the strip of the first `n` columns. -/
def stripCost {H : ℕ} (T : ℕ → Finset (Fin H)) (n : ℕ) : ℕ :=
  (∑ w ∈ Finset.range (n - 1), hcost T w) + ∑ w ∈ Finset.range n, vcost T w

/-- The degenerate case of the strip lemma: an odd number of pairwise identical mixed columns. -/
def flagv {H : ℕ} (T : ℕ → Finset (Fin H)) (n : ℕ) : ℕ :=
  if n % 2 = 1 ∧ IsMix (T 0) ∧ ∀ w : ℕ, w < n → T w = T 0 then 1 else 0

lemma flagv_le_one {H : ℕ} (T : ℕ → Finset (Fin H)) (n : ℕ) : flagv T n ≤ 1 := by
  unfold flagv
  split_ifs <;> simp

lemma flagv_eq_one_iff {H : ℕ} (T : ℕ → Finset (Fin H)) (n : ℕ) :
    flagv T n = 1 ↔ (n % 2 = 1 ∧ IsMix (T 0) ∧ ∀ w : ℕ, w < n → T w = T 0) := by
  unfold flagv
  split_ifs
  · exact ⟨fun _ => by assumption, fun _ => rfl⟩
  · constructor
    · intro h
      exact absurd h (by decide)
    · intro h
      exact absurd h (by assumption)

lemma hcost_eq_zero_of_eq {H : ℕ} {T : ℕ → Finset (Fin H)} {w : ℕ} (h : T (w + 1) = T w) :
    hcost T w = 0 := by
  simp [hcost, h, symmDiff_self]

lemma hcost_pos_of_ne {H : ℕ} {T : ℕ → Finset (Fin H)} {w : ℕ} (h : T w ≠ T (w + 1)) :
    0 < hcost T w := by
  rw [hcost, Finset.card_pos, Finset.Nonempty]
  by_contra hcon
  apply h
  ext a
  constructor
  · intro h1
    by_contra h2
    exact hcon ⟨a, Finset.mem_symmDiff.mpr (Or.inl ⟨h1, h2⟩)⟩
  · intro h2
    by_contra h1
    exact hcon ⟨a, Finset.mem_symmDiff.mpr (Or.inr ⟨h2, h1⟩)⟩

/-! ### Changes split between the two parities -/

/-- The changes of one pattern split exactly between the two parities of the column index. -/
lemma card_changes_eq {H : ℕ} (U : Finset (Fin H)) (w : ℕ) :
    (changes U).card =
        (∑ h ∈ changes U, if (w + h.val) % 2 = 0 then 1 else 0) +
          (∑ h ∈ changes U, if (w + 1 + h.val) % 2 = 0 then 1 else 0) := by
  symm
  rw [← Finset.sum_add_distrib]
  calc
    (∑ h ∈ changes U, ((if (w + h.val) % 2 = 0 then 1 else 0) +
        (if (w + 1 + h.val) % 2 = 0 then 1 else 0))) = ∑ _h ∈ changes U, 1 := by
          refine Finset.sum_congr rfl (fun h _ => ?_)
          by_cases hp : (w + h.val) % 2 = 0
          · have hp1 : ¬ ((w + 1 + h.val) % 2 = 0) := by omega
            simp only [ite_eq_left hp, ite_eq_right hp1, add_zero]
          · have hp0 : (w + 1 + h.val) % 2 = 0 := by omega
            simp only [ite_eq_right hp, ite_eq_left hp0, zero_add]
    _ = (changes U).card := by simp

/-- A constant strip: the two parities of a column see all the changes of the pattern. -/
lemma vcost_add_vcost_const {H : ℕ} (U : Finset (Fin H)) (w : ℕ) :
    vcost (fun _ => U) w + vcost (fun _ => U) (w + 1) = (changes U).card := by
  rw [card_changes_eq U w]
  simp only [vcost, Finset.card_filter]

/-- Two consecutive columns with the same pattern: their vertical costs add up to all changes. -/
lemma vcost_add_vcost_of_eq {H : ℕ} {T : ℕ → Finset (Fin H)} {w : ℕ} (h : T (w + 1) = T w) :
    vcost T w + vcost T (w + 1) = (changes (T w)).card := by
  simp only [vcost]
  rw [h]
  exact vcost_add_vcost_const (T w) w

/-! ### The pairing bound and the identical-block bound -/

/-- A sequence with `f w + f (w + 1) ≥ 1` has sum at least `n / 2`. -/
lemma half_le_sum_of_pair {f : ℕ → ℕ} (hf : ∀ w, 1 ≤ f w + f (w + 1)) (n : ℕ) :
    n / 2 ≤ ∑ w ∈ Finset.range n, f w := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h2 : 2 ≤ n
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h2
        have hm' : n = m + 1 + 1 := by omega
        subst hm'
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have h1 := ih m (by omega)
        have hp := hf m
        omega
      · have hn : n = 0 ∨ n = 1 := by omega
        rcases hn with rfl | rfl <;> simp

/-- A block of `k` identical mixed columns costs at least a quarter of its length. -/
lemma ident_mix_bound {H : ℕ} {T : ℕ → Finset (Fin H)} {U : Finset (Fin H)} (hU : IsMix U) (k : ℕ)
    (hT : ∀ w : ℕ, w < k → T w = U) :
    2 * k ≤ 4 * (∑ w ∈ Finset.range k, vcost T w) + 2 * (k % 2) := by
  have hsum : ∑ w ∈ Finset.range k, vcost T w = ∑ w ∈ Finset.range k, vcost (fun _ => U) w := by
    refine Finset.sum_congr rfl (fun w hw => ?_)
    simp only [vcost]
    rw [hT w (Finset.mem_range.mp hw)]
  rw [hsum]
  have hpair : ∀ w, 1 ≤ vcost (fun _ => U) w + vcost (fun _ => U) (w + 1) := by
    intro w
    rw [vcost_add_vcost_const]
    have : 0 < (changes U).card := Finset.card_pos.mpr hU
    omega
  have hhalf := half_le_sum_of_pair hpair k
  have hdm := Nat.div_add_mod k 2
  have hmod : k % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

/-- Two consecutive columns cost at most half of their shared crossing budget. -/
lemma pair_bound {H : ℕ} (T : ℕ → Finset (Fin H)) (w : ℕ) :
    2 * ((if IsMix (T w) then 1 else 0) + (if IsMix (T (w + 1)) then 1 else 0)) ≤
      4 * (hcost T w + vcost T w + vcost T (w + 1)) := by
  by_cases heq : T (w + 1) = T w
  · have hz := hcost_eq_zero_of_eq heq
    have hk := vcost_add_vcost_of_eq heq
    by_cases hm : IsMix (T w)
    · have hm1 : IsMix (T (w + 1)) := by rw [heq]; exact hm
      have hpos : 0 < (changes (T w)).card := Finset.card_pos.mpr hm
      rw [ite_eq_left hm, ite_eq_left hm1]
      omega
    · have hm1 : ¬ IsMix (T (w + 1)) := by
        intro hc
        rw [heq] at hc
        exact hm hc
      rw [ite_eq_right hm, ite_eq_right hm1]
      omega
  · have hpos := hcost_pos_of_ne (fun h => heq h.symm)
    have hle : (if IsMix (T w) then 1 else 0) + (if IsMix (T (w + 1)) then 1 else 0) ≤ 2 := by
      split_ifs <;> simp
    omega

/-! ### The strip lemma -/

/-- The strip cost of `m + 2` columns, expanded. -/
lemma stripCost_succ_two {H : ℕ} (T : ℕ → Finset (Fin H)) (m : ℕ) :
    stripCost T (m + 2) =
      ((∑ w ∈ Finset.range m, hcost T w) + hcost T m) +
        ((∑ w ∈ Finset.range m, vcost T w) + vcost T m + vcost T (m + 1)) := by
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 = m + 1 + 1 := by omega
  show (∑ w ∈ Finset.range (m + 2 - 1), hcost T w) + ∑ w ∈ Finset.range (m + 2), vcost T w = _
  simp only [e1, e2, Finset.sum_range_succ]

/-- The mixed columns among `m + 2` columns, expanded. -/
lemma mixCount_succ_two {H : ℕ} (T : ℕ → Finset (Fin H)) (m : ℕ) :
    mixCount T (m + 2) =
      mixCount T m + (if IsMix (T m) then 1 else 0) + (if IsMix (T (m + 1)) then 1 else 0) := by
  have e2 : m + 2 = m + 1 + 1 := by omega
  show (∑ w ∈ Finset.range (m + 2), (if IsMix (T w) then 1 else 0)) = _
  simp only [e2, Finset.sum_range_succ, mixCount]

/-- The interfaces of the strip of `m` columns are among the first `m` ones. -/
lemma stripCost_le {H : ℕ} (T : ℕ → Finset (Fin H)) (m : ℕ) :
    stripCost T m ≤ (∑ w ∈ Finset.range m, hcost T w) + ∑ w ∈ Finset.range m, vcost T w := by
  have hsub : (Finset.range (m - 1) : Finset ℕ) ⊆ Finset.range m := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hx) (Nat.sub_le m 1))
  simp only [stripCost]
  exact Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsub) _

/-- **The strip lemma.** Twice the number of mixed columns among the first `n` is at most four
times the crossing count of the strip, plus `2` in the degenerate case `flagv`. -/
theorem strip_lemma {H : ℕ} (T : ℕ → Finset (Fin H)) (n : ℕ) :
    2 * mixCount T n ≤ 4 * stripCost T n + 2 * flagv T n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h2 : 2 ≤ n
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h2
        have hm' : n = m + 2 := by omega
        subst hm'
        have heq := stripCost_succ_two T m
        have hle := stripCost_le T m
        have hp := pair_bound T m
        have hih := ih m (by omega)
        rw [mixCount_succ_two]
        by_cases hf : flagv T m = 1
        · obtain ⟨hodd, hmix0, hallm⟩ := (flagv_eq_one_iff T m).mp hf
          rw [hf] at hih
          by_cases ha : T m = T 0
          · by_cases hb : T (m + 1) = T 0
            · -- all columns so far are the same mixed pattern: the degenerate case persists
              have hall : ∀ w : ℕ, w < m + 2 → T w = T 0 := by
                intro w hw
                rcases Nat.lt_or_ge w m with hl | hg
                · exact hallm w hl
                · rcases (by omega : w = m ∨ w = m + 1) with rfl | rfl
                  · exact ha
                  · exact hb
              have hf2 : flagv T (m + 2) = 1 := (flagv_eq_one_iff T (m + 2)).mpr
                ⟨by omega, hmix0, hall⟩
              have hmm : IsMix (T m) := by rw [ha]; exact hmix0
              have hm1 : IsMix (T (m + 1)) := by rw [hb]; exact hmix0
              have heqs : T (m + 1) = T m := by rw [ha, hb]
              have hk := vcost_add_vcost_of_eq heqs
              have hpos : 0 < (changes (T m)).card := Finset.card_pos.mpr hmm
              have hz := hcost_eq_zero_of_eq heqs
              rw [ite_eq_left hmm, ite_eq_left hm1, hf2]
              omega
            · -- the block of identical mixed columns is followed by a different column
              have hall' : ∀ w : ℕ, w < m + 1 → T w = T 0 := by
                intro w hw
                rcases Nat.lt_or_ge w m with hl | hg
                · exact hallm w hl
                · rw [show w = m by omega]
                  exact ha
              have hA := ident_mix_bound hmix0 (m + 1) hall'
              have hsum : (∑ w ∈ Finset.range (m + 1), (if IsMix (T w) then 1 else 0)) = m + 1 := by
                have hc : ∀ w ∈ Finset.range (m + 1), (if IsMix (T w) then 1 else 0) = 1 := by
                  intro w hw
                  rw [hall' w (Finset.mem_range.mp hw), ite_eq_left hmix0]
                rw [Finset.sum_congr rfl hc]
                simp
              have hmc1 : mixCount T (m + 2) =
                  (m + 1) + (if IsMix (T (m + 1)) then 1 else 0) := by
                have hs := Finset.sum_range_succ (fun w => (if IsMix (T w) then 1 else 0)) (m + 1)
                rw [show m + 1 + 1 = m + 2 by omega] at hs
                rw [mixCount, hs, hsum]
              have hc1 : 0 < hcost T m := hcost_pos_of_ne (by
                intro hc
                apply hb
                rw [← hc, ha])
              have hf2 : flagv T (m + 2) = 0 := by
                by_contra hcon
                have hle1 := flagv_le_one T (m + 2)
                have h1 : flagv T (m + 2) = 1 := by omega
                obtain ⟨-, -, hall⟩ := (flagv_eq_one_iff T (m + 2)).mp h1
                exact hb (hall (m + 1) (by omega))
              have hv : (∑ w ∈ Finset.range (m + 1), vcost T w) + hcost T m ≤
                  stripCost T (m + 2) := by
                have hs := Finset.sum_range_succ (fun x => vcost T x) m
                omega
              have hb2 : (if IsMix (T (m + 1)) then 1 else 0) ≤ 1 := by
                split_ifs <;> simp
              have hmod : (m + 1) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
              rw [← mixCount_succ_two, hmc1, hf2]
              omega
          · -- the new column differs from the identical block
            have hprev : T (m - 1) = T 0 := hallm (m - 1) (by omega)
            have hc1 : 0 < hcost T (m - 1) := by
              apply hcost_pos_of_ne
              rw [show m - 1 + 1 = m by omega, hprev]
              exact Ne.symm ha
            have hs2 : (∑ w ∈ Finset.range m, hcost T w) =
                (∑ w ∈ Finset.range (m - 1), hcost T w) + hcost T (m - 1) := by
              have hs := Finset.sum_range_succ (fun w => hcost T w) (m - 1)
              rw [show m - 1 + 1 = m by omega] at hs
              exact hs
            -- the strip of `m` columns ends at interface `m - 2`; the interface `m - 1` is new
            have hprec : stripCost T m =
                (∑ w ∈ Finset.range (m - 1), hcost T w) + ∑ w ∈ Finset.range m, vcost T w := rfl
            have hf2 : flagv T (m + 2) = 0 := by
              by_contra hcon
              have hle1 := flagv_le_one T (m + 2)
              have h1 : flagv T (m + 2) = 1 := by omega
              obtain ⟨-, -, hall⟩ := (flagv_eq_one_iff T (m + 2)).mp h1
              exact ha (hall m (by omega))
            rw [hf2]
            omega
        · have hf0 : flagv T m = 0 := by
            by_contra hc
            have hle1 := flagv_le_one T m
            have : flagv T m = 1 := by omega
            exact hf this
          rw [hf0] at hih
          omega
      · have hn : n = 0 ∨ n = 1 := by omega
        rcases hn with rfl | rfl
        · have h0 : stripCost T 0 = 0 := by
            simp only [stripCost, Nat.reduceSub, Finset.range_zero, Finset.sum_empty, add_zero]
          have hf0 : flagv T 0 = 0 := by
            simp [flagv]
          have hm0 : mixCount T 0 = 0 := by
            simp only [mixCount, Finset.range_zero, Finset.sum_empty]
          rw [hm0, h0, hf0]
        · have h1 : mixCount T 1 = if IsMix (T 0) then 1 else 0 := by
            rw [mixCount, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
          have hs : stripCost T 1 = vcost T 0 := by
            rw [stripCost]
            simp only [Nat.reduceSub, Finset.range_zero, Finset.sum_empty, zero_add,
              Finset.sum_range_succ]
          have hf1 : flagv T 1 = if IsMix (T 0) then 1 else 0 := by
            by_cases hm : IsMix (T 0)
            · have hc : 1 % 2 = 1 ∧ IsMix (T 0) ∧ ∀ w : ℕ, w < 1 → T w = T 0 :=
                ⟨by decide, hm, fun w _ => by rw [show w = 0 by omega]⟩
              rw [flagv, ite_eq_left hc, ite_eq_left hm]
            · have hc : ¬ (1 % 2 = 1 ∧ IsMix (T 0) ∧ ∀ w : ℕ, w < 1 → T w = T 0) :=
                fun h => hm h.2.1
              rw [flagv, ite_eq_right hc, ite_eq_right hm]
          rw [h1, hs, hf1]
          split_ifs <;> omega

/-! ### The triangle inequality along a block of columns -/

/-- The symmetric difference between the first and the last column of a block is at most the sum
of the horizontal costs inside the block. -/
theorem symmDiff_card_le_sum {H : ℕ} (T : ℕ → Finset (Fin H)) (d p : ℕ) :
    (symmDiff (T p) (T (p + d + 1))).card ≤ ∑ w ∈ Finset.Ico p (p + d + 1), hcost T w := by
  induction d generalizing p with
  | zero =>
      show (symmDiff (T p) (T (p + 1))).card ≤ ∑ w ∈ Finset.Ico p (p + 1), hcost T w
      rw [Finset.sum_Ico_succ_top (le_refl p), Finset.Ico_eq_empty (by omega)]
      simp [hcost]
  | succ d ih =>
      have hsub : symmDiff (T p) (T (p + (d + 1) + 1)) ⊆
          (symmDiff (T p) (T (p + d + 1))) ∪ (symmDiff (T (p + d + 1)) (T (p + (d + 1) + 1))) := by
        intro a ha
        rcases Finset.mem_symmDiff.mp ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · by_cases hb : a ∈ T (p + d + 1)
          · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨hb, h2⟩))
          · exact Finset.mem_union_left _ (Finset.mem_symmDiff.mpr (Or.inl ⟨h1, hb⟩))
        · by_cases hb : a ∈ T (p + d + 1)
          · exact Finset.mem_union_left _ (Finset.mem_symmDiff.mpr (Or.inr ⟨hb, h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inr ⟨h1, hb⟩))
      rw [Finset.sum_Ico_succ_top (by omega)]
      calc
        (symmDiff (T p) (T (p + (d + 1) + 1))).card ≤
            ((symmDiff (T p) (T (p + d + 1))) ∪ (symmDiff (T (p + d + 1)) (T (p + (d + 1) + 1)))).card :=
              Finset.card_le_card hsub
        _ ≤ (symmDiff (T p) (T (p + d + 1))).card + (symmDiff (T (p + d + 1)) (T (p + (d + 1) + 1))).card :=
              Finset.card_union_le _ _
        _ = (symmDiff (T p) (T (p + d + 1))).card + hcost T (p + d + 1) := rfl
        _ ≤ _ := Nat.add_le_add (ih p) le_rfl

end QuantumComplexityTheory.Shallow2DBoundary.ColumnStripLemma
