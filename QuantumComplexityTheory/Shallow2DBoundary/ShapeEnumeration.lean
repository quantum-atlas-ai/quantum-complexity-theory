/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.58 (partial), the optimal `g` on the twelve shapes

Source: `VALT-DECIDE-P22.md` §2.2 (inventory label P9.58). For the graph-state members the sweep
cost is `2^g` where `g = ⌈max prefix rank⌉`; over **all** linear orders the optimum is

`g(W,H) = min(⌈W/2⌉, ⌈H/2⌉ + 1)`

on the twelve shapes `n ≤ 25` (source table 1), with the full-grid control `g(W,H) = min(W,H)`
(known pathwidth). This module records the **closed form** and checks the **table arithmetic**:

* `gFormula W H = min ⌈W/2⌉ (⌈H/2⌉ + 1)`;
* `shape_table`: the twelve values of the source table (`4×4: 2`, `4×5: 2`, `5×4: 3`, `4×6: 2`,
  `6×4: 3`, `3×8: 2`, `8×3: 3`, `2×12: 1`, `12×2: 2`, `6×3: 3`, `3×6: 2`, `5×5: 3`);
* `square_formula`: `g(m,m) = ⌈m/2⌉`;
* `full_grid_control`: the full-grid control values `g(3,3)=3`, `g(4,4)=4`, `g(4,5)=4` from the
  known pathwidth `min(W,H)`.

**Status: partial.** The **table values** are formalised as the arithmetic of the closed form; the
**optimisation over all `n!` linear orders** is *not* formalised — that would require the graph
`G_alt`, the `𝔽₂`-rank of `Γ[S,S^c]`, and the DP recursion (2.2) of the source, none of which is
built here. The source itself calls the closed form "a finite regularity, not an asymptotic
statement", which this module respects (no asymptotic claim is made).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ShapeEnumeration

/-- The closed form for the optimal `g`: `min(⌈W/2⌉, ⌈H/2⌉ + 1)` (integer ceilings). -/
def gFormula (W H : ℕ) : ℕ := min ((W + 1) / 2) ((H + 1) / 2 + 1)

/-- **The twelve shapes of the source table** (`n ≤ 25`), with the closed-form values. -/
theorem shape_table :
    gFormula 4 4 = 2 ∧ gFormula 4 5 = 2 ∧ gFormula 5 4 = 3 ∧ gFormula 4 6 = 2 ∧
    gFormula 6 4 = 3 ∧ gFormula 3 8 = 2 ∧ gFormula 8 3 = 3 ∧ gFormula 2 12 = 1 ∧
    gFormula 12 2 = 2 ∧ gFormula 6 3 = 3 ∧ gFormula 3 6 = 2 ∧ gFormula 5 5 = 3 := by
  norm_num [gFormula]

/-- **The square case**: `g(m,m) = ⌈m/2⌉`. -/
theorem square_formula (m : ℕ) : gFormula m m = (m + 1) / 2 := by
  unfold gFormula
  have h : (m + 1) / 2 ≤ (m + 1) / 2 + 1 := by omega
  rw [min_eq_left h]

/-- The full-grid control: the optimal `g` equals the known pathwidth `min(W,H)`. -/
def gFull (W H : ℕ) : ℕ := min W H

/-- **The control values** of the source: `g(3,3) = 3`, `g(4,4) = 4`, `g(4,5) = 4`. -/
theorem full_grid_control : gFull 3 3 = 3 ∧ gFull 4 4 = 4 ∧ gFull 4 5 = 4 := by
  norm_num [gFull]

/-- **P9.58 (partial), the summary**: the closed form `g = min(⌈W/2⌉, ⌈H/2⌉+1)` reproduces the
twelve table values (`shape_table`), reduces to `⌈m/2⌉` on the square (`square_formula`), and the
full-grid control matches the known pathwidth (`full_grid_control`). The optimisation over all `n!`
linear orders and the graph/rank definitions are **not** formalised. -/
theorem shape_enumeration_summary :
    gFormula 4 4 = 2 ∧ gFormula 5 5 = 3 ∧ gFormula 12 2 = 2 ∧
      (∀ m, gFormula m m = (m + 1) / 2) ∧ gFull 4 4 = 4 :=
  ⟨(shape_table.1), shape_table.2.2.2.2.2.2.2.2.2.2.2,
    shape_table.2.2.2.2.2.2.2.2.1,
    square_formula, full_grid_control.2.1⟩

end QuantumComplexityTheory.Shallow2DBoundary.ShapeEnumeration
