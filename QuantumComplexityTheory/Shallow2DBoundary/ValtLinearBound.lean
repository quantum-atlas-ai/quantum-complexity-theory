/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.DeltaStarGrid

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.79, the `O(nK)` bound for `V_alt`

Source: `DELTA2D-P25.md` §2.5 (theorem P25-3″). For the same depth-3 `H,V,H` circuit family with the
`V_alt` layout (the `V` layer connects `(h, h+1)` when `w + h` is even), product input and a `W × H`
grid, take the smaller of the two linear sweeps: the column sweep has cuts crossing `K = H` two-qubit
gates, the row sweep `K = ⌈W/2⌉`. For a chosen sweep the state has bond `χ ≤ 2^K`, hence the classical
MPD has bond `D = χ² ≤ 4^K` and `log D ≤ 2 K log 2`; along a linear sweep `C` has at most `|C| ≤ n`
maximal contiguous segments, so the interface counting gives

  `I(A:C|B) ≤ 2 (k_C + 1) log D ≤ 2 (n + 1) · 2 K log 2 = O(n K)`.

For a square grid with `K = ⌈s/2⌉` this is `O(n^{3/2})`.

**What is formalised.**
* `valt_interface_bound`: the arithmetic — `I ≤ 2 (k+1) logD` with `k ≤ n` and `logD ≤ 2K log2` gives
  `I ≤ 2 (n+1) (2K log2)`;
* `deltaStar_valt_le`: the assembly — if every candidate triple of a distribution on the `W × H` grid
  has CMI at most `2 (n+1) (2K log2)`, then `δ_*(l) ≤ 2 (n+1) (2K log2)` for every `l`;
* `valt_square_cubic`: for a square `s × s` grid with `s ≥ 2` the bound is at most `6 s³`, i.e.
  `O(n^{3/2})`.

**Not formalised.** The bond facts (`χ ≤ 2^K` for the circuit state, `D ≤ 4^K` for the classical MPD)
and the derivation of the per-triple interface bound `I ≤ 2 (k_C + 1) log D` are hypotheses / the
checker's job; the checker verifies the cut counts `K = H` (column sweep) and `K = ⌈W/2⌉` (row sweep)
directly from the `V_alt` edge rule, and the arithmetic of the bound.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ValtLinearBound

open QuantumComplexityTheory.Shallow2DBoundary
open scoped BigOperators
noncomputable section

/-! ## 1. The interface arithmetic -/

/-- **The `O(nK)` interface arithmetic.** If `I ≤ 2 (k + 1) log D` with `k ≤ n` and
`log D ≤ 2 K log 2`, then `I ≤ 2 (n + 1) (2 K log 2)`. -/
theorem valt_interface_bound {n K k : ℕ} {I logD : ℝ}
    (hk : k ≤ n) (hlogD : 0 ≤ logD)
    (hI : I ≤ 2 * ((k : ℝ) + 1) * logD)
    (hD : logD ≤ 2 * (K : ℝ) * Real.log 2) :
    I ≤ 2 * ((n : ℝ) + 1) * (2 * (K : ℝ) * Real.log 2) := by
  have hk1 : ((k : ℝ) + 1) ≤ ((n : ℝ) + 1) := by
    have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    linarith
  have h0k : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1) := by positivity
  have h0n : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by positivity
  have hstep1 : 2 * ((k : ℝ) + 1) * logD ≤ 2 * ((n : ℝ) + 1) * logD := by nlinarith
  have hstep2 : 2 * ((n : ℝ) + 1) * logD ≤ 2 * ((n : ℝ) + 1) * (2 * (K : ℝ) * Real.log 2) := by
    nlinarith
  linarith

/-! ## 2. The assembly for `δ_*` -/

variable {W H : ℕ}

/-- **P9.79**: if every candidate triple of a distribution on the `W × H` grid has CMI at most
`2 (n + 1) (2 K log 2)` (`n = W H`), then `δ_*(l)` is at most that number, for every `l`. -/
theorem deltaStar_valt_le (l K : ℕ) (p : Prob (W * H))
    (h : ∀ A B C : Finset (Fin (W * H)), IsDeltaCandidate (gridDist W H) l A B C →
      classicalCMI p A B C ≤ 2 * (((W * H : ℕ) : ℝ) + 1) * (2 * (K : ℝ) * Real.log 2)) :
    deltaStar p (gridDist W H) l ≤ 2 * (((W * H : ℕ) : ℝ) + 1) * (2 * (K : ℝ) * Real.log 2) := by
  refine deltaStar_le_of_forall_le p (gridDist W H) l ?_ h
  positivity

/-- **The `V_alt` bound specialized to a square grid**: for an `s × s` grid with `s ≥ 2` and
`K = ⌈s/2⌉ ≤ s`, the `O(nK)` bound is at most `6 s³` (i.e. `O(n^{3/2})`). -/
theorem valt_square_cubic (s : ℕ) (hs : 2 ≤ s) :
    2 * (((s * s : ℕ) : ℝ) + 1) * (2 * (((s + 1) / 2 : ℕ) : ℝ) * Real.log 2) ≤ 6 * (s : ℝ) ^ 3 := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hK : (((s + 1) / 2 : ℕ) : ℝ) ≤ (s : ℝ) := by
    have : ((s + 1) / 2 : ℕ) ≤ s := by omega
    exact_mod_cast this
  have hcast : ((s * s : ℕ) : ℝ) = (s : ℝ) ^ 2 := by push_cast; ring
  have hstep1 : 2 * (((s * s : ℕ) : ℝ) + 1) ≤ 2 * (((s : ℝ) ^ 2) + 1) := by
    rw [hcast]
  have hstep2 : 2 * ((((s + 1) / 2 : ℕ) : ℝ) * Real.log 2) ≤ 2 * ((s : ℝ) * 1) := by
    nlinarith
  have hbound : 2 * (((s * s : ℕ) : ℝ) + 1) * (2 * (((s + 1) / 2 : ℕ) : ℝ) * Real.log 2)
      ≤ 4 * (s : ℝ) ^ 3 + 4 * (s : ℝ) := by
    have h := mul_le_mul hstep1 hstep2 (by positivity) (by positivity)
    calc 2 * (((s * s : ℕ) : ℝ) + 1) * (2 * (((s + 1) / 2 : ℕ) : ℝ) * Real.log 2)
        = 2 * (((s * s : ℕ) : ℝ) + 1) * (2 * ((((s + 1) / 2 : ℕ) : ℝ) * Real.log 2)) := by ring
      _ ≤ 2 * (((s : ℝ) ^ 2) + 1) * (2 * ((s : ℝ) * 1)) := h
      _ = 4 * (s : ℝ) ^ 3 + 4 * (s : ℝ) := by ring
  nlinarith

end

end QuantumComplexityTheory.Shallow2DBoundary.ValtLinearBound
