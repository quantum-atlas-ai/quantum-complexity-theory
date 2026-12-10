/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.98, the width accounting

Source: `DELTA2D-P25.md` §9.35.2 (lemma P9.98, source label P29-1b). For a `2 × W` strip with `l ≥ 2`
and `dist_∞(A, C) ≥ l` (so the column distance is at least `l`), with the column order cut into the
gaps and segments of `C`:

  `(2 l - 1) g_int + l g_end + k_C ≤ W`,     (9.67)

and consequently

  `2 g_int + g_end ≤ (W - 1) / l`.

The geometry: an interior gap containing an `A` column has width at least `2 l - 1` (the `A` column is
at distance `≥ l` from the segment on either side); an end gap containing an `A` column has width at
least `l`; the gaps and segments partition the line, and every segment has width at least `1`.

**What is formalised.** The partition of the line by the gaps and segments is the arithmetic identity
`g_0 + Σ internal gap widths + g_k + Σ segment lengths = W`; the geometric width bounds are hypotheses
(`2 l - 1 ≤ width` for internal gaps with an `A` column, `l ≤ g_0`, `l ≤ g_k` for the end gaps with
one), together with `gmid.length = k_C - 1` and `segLen.length = k_C`. From these we prove (9.67)
(`width_accounting`) and the final bound (`width_bound_div`).

The indicators are natural numbers: `hasA : ℕ` is `1` when the gap contains an `A` column and `0`
otherwise (`hasA ≤ 1` is a hypothesis), so that the counting is pure arithmetic.

**Not formalised.** The derivation of the width bounds from `dist_∞(A, C) ≥ l` and the 2-row geometry:
the checker, a probe script, verifies them exhaustively for small lines.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.WidthAccounting

open scoped BigOperators

/-- An internal gap: an indicator for "contains an `A` column" and the width. -/
structure GapInfo where
  /-- `1` if the gap contains a column of `A`, `0` otherwise. -/
  hasA : ℕ
  /-- The width of the gap in columns. -/
  width : ℕ

/-- The number of internal gaps that contain an `A` column. -/
def intCount (gmid : List GapInfo) : ℕ := (gmid.map GapInfo.hasA).sum

/-- The sum of the widths of the internal gaps. -/
def gapWidthSum (gmid : List GapInfo) : ℕ := (gmid.map GapInfo.width).sum

/-- The cost of the internal gaps: `2 l - 1` for a gap containing `A`, `0` otherwise. -/
def intCost (l : ℕ) (gmid : List GapInfo) : ℕ :=
  (gmid.map (fun g => g.hasA * (2 * l - 1))).sum

/-- **The internal cost is the count times `2 l - 1`.** -/
theorem intCost_eq (l : ℕ) (gmid : List GapInfo) :
    intCost l gmid = intCount gmid * (2 * l - 1) := by
  induction gmid with
  | nil => simp [intCost, intCount]
  | cons g t ih =>
      have hstep : intCost l (g :: t) = g.hasA * (2 * l - 1) + intCost l t := rfl
      have hcount : intCount (g :: t) = g.hasA + intCount t := rfl
      rw [hstep, hcount, ih]
      ring

/-- **The internal cost is at most the total width of the internal gaps**, provided every gap that
contains an `A` column has width at least `2 l - 1`. -/
theorem intCost_le_gapWidthSum (l : ℕ) (gmid : List GapInfo)
    (hbin : ∀ g ∈ gmid, g.hasA ≤ 1)
    (h : ∀ g ∈ gmid, 1 ≤ g.hasA → 2 * l - 1 ≤ g.width) :
    intCost l gmid ≤ gapWidthSum gmid := by
  induction gmid with
  | nil => simp [intCost, gapWidthSum]
  | cons g t ih =>
      have hstep : intCost l (g :: t) = g.hasA * (2 * l - 1) + intCost l t := rfl
      have hsum : gapWidthSum (g :: t) = g.width + gapWidthSum t := rfl
      rw [hstep, hsum]
      have hg : g.hasA * (2 * l - 1) ≤ g.width := by
        by_cases hz : g.hasA = 0
        · rw [hz]; simp
        · have hge : 1 ≤ g.hasA := Nat.pos_of_ne_zero hz
          have hle := hbin g List.mem_cons_self
          have hone : g.hasA = 1 := by omega
          rw [hone, one_mul]
          exact h g List.mem_cons_self hge
      have ht : intCost l t ≤ gapWidthSum t :=
        ih (fun g' hg' => hbin g' (List.mem_cons_of_mem g hg'))
          (fun g' hg' h1 => h g' (List.mem_cons_of_mem g hg') h1)
      exact Nat.add_le_add hg ht

/-- The segment lengths are at least `k_C`. -/
theorem length_le_sum_segLen (segLen : List ℕ) (h : ∀ x ∈ segLen, 1 ≤ x) :
    segLen.length ≤ segLen.sum := by
  induction segLen with
  | nil => simp
  | cons x t ih =>
      simp only [List.length_cons, List.sum_cons]
      have hx : 1 ≤ x := h x List.mem_cons_self
      have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      omega

/-- The number of internal gaps with an `A` column is at most the number of internal gaps. -/
theorem intCount_le_length (gmid : List GapInfo) (hbin : ∀ g ∈ gmid, g.hasA ≤ 1) :
    intCount gmid ≤ gmid.length := by
  induction gmid with
  | nil => simp [intCount]
  | cons g t ih =>
      have hstep : intCount (g :: t) = g.hasA + intCount t := rfl
      rw [hstep, List.length_cons]
      have hb := hbin g List.mem_cons_self
      have ht := ih (fun g' hg' => hbin g' (List.mem_cons_of_mem g hg'))
      omega

/-- **P9.98, (9.67)**: `(2 l - 1) g_int + l g_end + k_C ≤ W`, with the end indicators `e0`, `ek ∈ {0,1}`. -/
theorem width_accounting (W l k g0 gk e0 ek : ℕ) (gmid : List GapInfo) (segLen : List ℕ)
    (hlenk : segLen.length = k)
    (hpart : g0 + gapWidthSum gmid + gk + segLen.sum = W)
    (hbin : ∀ g ∈ gmid, g.hasA ≤ 1)
    (hwid : ∀ g ∈ gmid, 1 ≤ g.hasA → 2 * l - 1 ≤ g.width)
    (h0bin : e0 ≤ 1) (hkbin : ek ≤ 1) (h0 : e0 = 1 → l ≤ g0) (hk : ek = 1 → l ≤ gk)
    (hseg : ∀ x ∈ segLen, 1 ≤ x) :
    (2 * l - 1) * intCount gmid + l * (e0 + ek) + k ≤ W := by
  have hcost : (2 * l - 1) * intCount gmid ≤ gapWidthSum gmid := by
    rw [Nat.mul_comm (2 * l - 1) (intCount gmid), ← intCost_eq l gmid]
    exact intCost_le_gapWidthSum l gmid hbin hwid
  have h0' : l * e0 ≤ g0 := by
    by_cases hz : e0 = 0
    · rw [hz]; simp
    · have hone : e0 = 1 := by omega
      rw [hone, Nat.mul_one]; exact h0 hone
  have hk' : l * ek ≤ gk := by
    by_cases hz : ek = 0
    · rw [hz]; simp
    · have hone : ek = 1 := by omega
      rw [hone, Nat.mul_one]; exact hk hone
  have hkseg : k ≤ segLen.sum := by
    rw [← hlenk]
    exact length_le_sum_segLen segLen hseg
  rw [Nat.mul_add]
  have h1 := Nat.add_le_add hcost (Nat.add_le_add h0' hk')
  have h2 := Nat.add_le_add h1 hkseg
  have h3 : gapWidthSum gmid + (g0 + gk) + segLen.sum = W := by
    rw [← hpart]
    ac_rfl
  rw [h3] at h2
  exact h2

/-- **P9.98, the width bound**: `2 g_int + g_end ≤ (W - 1) / l`. -/
theorem width_bound_div (W l k g0 gk e0 ek : ℕ) (gmid : List GapInfo) (segLen : List ℕ)
    (hl : 0 < l) (hkpos : 0 < k) (hlen : gmid.length = k - 1) (hlenk : segLen.length = k)
    (hpart : g0 + gapWidthSum gmid + gk + segLen.sum = W)
    (hbin : ∀ g ∈ gmid, g.hasA ≤ 1)
    (hwid : ∀ g ∈ gmid, 1 ≤ g.hasA → 2 * l - 1 ≤ g.width)
    (h0bin : e0 ≤ 1) (hkbin : ek ≤ 1) (h0 : e0 = 1 → l ≤ g0) (hk : ek = 1 → l ≤ gk)
    (hseg : ∀ x ∈ segLen, 1 ≤ x) :
    2 * intCount gmid + e0 + ek ≤ (W - 1) / l := by
  have h67 := width_accounting W l k g0 gk e0 ek gmid segLen hlenk hpart hbin hwid
    h0bin hkbin h0 hk hseg
  have hk1 : intCount gmid + 1 ≤ k := by
    have hle := intCount_le_length gmid hbin
    omega
  have hkey_step : (2 * l - 1) * intCount gmid + l * (e0 + ek) + (intCount gmid + 1) ≤ W :=
    le_trans (Nat.add_le_add_left hk1 _) h67
  have hd : (2 * l - 1) * intCount gmid + intCount gmid = 2 * l * intCount gmid := by
    have hsub1 : 1 ≤ 2 * l := by omega
    calc (2 * l - 1) * intCount gmid + intCount gmid
        = (2 * l - 1) * intCount gmid + 1 * intCount gmid := by ring
      _ = ((2 * l - 1) + 1) * intCount gmid := by rw [← Nat.add_mul]
      _ = (2 * l) * intCount gmid := by rw [Nat.sub_add_cancel hsub1]
  have heq : (2 * l - 1) * intCount gmid + l * (e0 + ek) + (intCount gmid + 1)
      = l * (2 * intCount gmid + (e0 + ek)) + 1 := by
    calc (2 * l - 1) * intCount gmid + l * (e0 + ek) + (intCount gmid + 1)
        = ((2 * l - 1) * intCount gmid + intCount gmid) + (l * (e0 + ek) + 1) := by omega
      _ = 2 * l * intCount gmid + (l * (e0 + ek) + 1) := by rw [hd]
      _ = l * (2 * intCount gmid) + l * (e0 + ek) + 1 := by ring
      _ = l * (2 * intCount gmid + (e0 + ek)) + 1 := by
          rw [← Nat.mul_add]
  rw [heq] at hkey_step
  have hsub' : (2 * intCount gmid + (e0 + ek)) * l ≤ W - 1 := by
    have hlt : l * (2 * intCount gmid + (e0 + ek)) < W := by omega
    have hle := Nat.le_sub_one_of_lt hlt
    rwa [Nat.mul_comm (2 * intCount gmid + (e0 + ek)) l]
  rw [Nat.le_div_iff_mul_le hl]
  have hshape : (2 * intCount gmid + e0 + ek) * l
      = (2 * intCount gmid + (e0 + ek)) * l := by
    congr 1
    omega
  rw [hshape]
  exact hsub'

end QuantumComplexityTheory.Shallow2DBoundary.WidthAccounting
