/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ConditionalExponentialBound
import QuantumComplexityTheory.Shallow2DBoundary.BirkhoffH3
import QuantumComplexityTheory.Shallow2DBoundary.DeltaStarGrid

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P11.5, the conditional transfer-matrix bound for a `1 × W` strip

Source: `DELTA-DECAY-P13.md` §4.2 (proposition P11.5, weakened by R398). The original route was
"standard MPS correlation decay ⇒ CMI bound"; **R398 retracted the step from MPS correlation decay
(the `(H2)` spectral-gap / Birkhoff contraction estimate) to the CMI bound.** What remains is the
conditional statement: for a `1 × W` strip, **if** the `(H3)`-type average contraction of the CMI
deviations holds, **then** `δ_*(l) ≤ A₀ ρ^l` (this is `P9.48`).

This module records only what survives:
* `cheb_one`: on a `1 × W` strip the Chebyshev distance is the **column** distance (the row
  coordinate has a single value), so `gridDist W 1 i j = |i % W - j % W|`;
* `strip_conditional_decay`: `P9.48` specialised to the strip geometry — a conditional statement
  with `(H3)` as the explicit analytic input; the hypotheses `(H1)` (column MPD) and `(H2)`
  (spectral gap of the transfer matrix) do **not** enter the proof, exactly as in `P9.48`;
* `strip_belief_contraction`: the `(H2)` half — for a strictly positive transfer matrix the
  conditional beliefs contract at rate `tanh (projDiam A / 4)` per step (Birkhoff).

**Not formalised (deliberately).** The bridge from the belief deviation of the transfer matrix to
the CMI deviation term `deviation p A B C a b` of `(H3)` — that is the step R398 retracted. No
theorem here claims an unconditional decay for the strip; the strip's `δ_*` is bounded only under
the explicit `(H3)` input.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ConditionalTransferBound

open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.Birkhoff
open scoped BigOperators
noncomputable section

/-! ## 1. The geometry of a `1 × W` strip -/

/-- **On a one-column strip (`H = 1`) the Chebyshev distance is the row distance** (the column
coordinate has a single value). -/
theorem cheb_one {W : ℕ} (u v : GridV W 1) : cheb u v = Nat.dist u.1.val v.1.val := by
  have hu : u.2.val = 0 := by
    have h : u.2 = (0 : Fin 1) := Subsingleton.elim _ _
    rw [h]
    rfl
  have hv : v.2.val = 0 := by
    have h : v.2 = (0 : Fin 1) := Subsingleton.elim _ _
    rw [h]
    rfl
  unfold cheb
  rw [hu, hv]
  simp

/-- **The `W × 1` strip's grid distance is the position distance** `|i - j|` (the strip is a line
of `W` sites). -/
theorem gridDist_one {W : ℕ} (i j : Fin (W * 1)) :
    gridDist W 1 i j = Nat.dist i.val j.val := by
  rw [gridDist_apply, cheb_one, gridOf_fst_val, gridOf_fst_val]
  simp

/-! ## 2. The conditional bound (`P9.48` at the strip geometry) -/

/-- **P11.5, the conditional form.** For a distribution on a `1 × W` strip: if the `(H3)` average
contraction holds on every candidate triple with constants `A₀`, `ρ`, then `δ_*(l) ≤ A₀ ρ^l`.
`(H1)` and `(H2)` do not appear in the proof (as in `P9.48`); the statement is exactly the
conditional reading that R398 left standing. -/
theorem strip_conditional_decay {W : ℕ} (l : ℕ) (p : Prob (W * 1)) {A₀ ρ : ℝ}
    (hp : ∀ z, 0 ≤ p z) (hA0 : 0 ≤ A₀) (hρ : 0 ≤ ρ ^ l)
    (hH3 : ∀ A B C : Finset (Fin (W * 1)), IsDeltaCandidate (gridDist W 1) l A B C →
      ∑ b : ↥B → Bool, ∑ a : ↥A → Bool,
          marginal p (A ∪ B) (combine A B a b) * deviation p A B C a b
        ≤ A₀ * ρ ^ l) :
    deltaStar p (gridDist W 1) l ≤ A₀ * ρ ^ l :=
  deltaStar_le_of_H3 p (gridDist W 1) l hp hA0 hρ hH3

/-! ## 3. The `(H2)` half: Birkhoff contraction of the conditional beliefs -/

/-- **The transfer-matrix half of the route (`(H2)`)**: for a strictly positive transfer matrix `A`
and positive initial beliefs, the conditional beliefs contract at rate `tanh (projDiam A / 4)` per
step, i.e. the `l`-step Hilbert distance is at most `tanh (projDiam A / 4)^l` times the initial one.
This is the rigorous part of the "spectral gap" step; turning it into the CMI bound is precisely the
step R398 retracted, so no such implication is claimed here. -/
theorem strip_belief_contraction {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 < A i j) (u v : ι → ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (l : ℕ) :
    hilbertDist ((mulVec A)^[l] u) ((mulVec A)^[l] v) ≤
      (Real.tanh (projDiam A / 4))^l * hilbertDist u v :=
  birkhoff_contraction_iterate A hA u v hu hv l

end

end QuantumComplexityTheory.Shallow2DBoundary.ConditionalTransferBound
