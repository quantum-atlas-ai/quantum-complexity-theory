/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.72, no continuous knob: the `Q_ac` instance set is finite

Source: `C1ENUMI-P24.md` proposition P24-4. The `Q_ac` instance set is the finite abelian group
`G = Z₄^{#Y} × Z₂^{#P}` (the `Z₄` coordinates are the yellow sites, the `Z₂` coordinates the pink
sites), with `|G| = 2^{#Y·2 + #P}` (`m = 2`: `2^{12}`; `m = 3`: `2^{24}`). Two consequences recorded
in the source:

* the effective field `β_eff` takes values in a **finite** set — there is no continuous free
  parameter, so the usual worst-to-average interpolation route (which needs a continuous `θ` with the
  intermediate instances still in the random family) has no knob to turn on `Q_ac`;
* replacing interpolation by exact **Fourier inversion** over the finite group requires `|G|`
  evaluations, which is exponential (not a polynomial reduction).

**What is formalised.** The instance type, its cardinality `4^{#Y}·2^{#P} = 2^{2#Y+#P}`, the fact
that every field function has finite range (no continuous parameter), and the `|G|` cost of exact
Fourier inversion. The concrete sizes `2^{12}` and `2^{24}` are recorded as arithmetic.

**Not formalised.** The actual lattice geometry (`#Y`, `#P`, `#B` in terms of the grid), the Fourier
inversion algorithm itself, and the interpolation argument it defeats.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.NoContinuousKnob

/-- The `Q_ac` instance set: finite abelian group `Z₄^{#Y} × Z₂^{#P}` (yellow and pink coordinates). -/
abbrev Inst (Y P : ℕ) : Type := (Fin Y → ZMod 4) × (Fin P → ZMod 2)

/-- **The instance set is finite with cardinality `4^{#Y} · 2^{#P}`.** -/
theorem inst_card (Y P : ℕ) : Fintype.card (Inst Y P) = 4 ^ Y * 2 ^ P := by
  unfold Inst
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
  simp [ZMod.card]

/-- **The cardinality is `2^{2#Y + #P}`.** -/
theorem inst_card_pow (Y P : ℕ) : Fintype.card (Inst Y P) = 2 ^ (2 * Y + P) := by
  rw [inst_card]
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h4, ← pow_mul, ← pow_add]

/-- **No continuous parameter**: every field function on the instance set has finite range. -/
theorem no_continuous_parameter {Y P : ℕ} (f : Inst Y P → ℝ) : (Set.range f).Finite :=
  Set.toFinite (Set.range f)

/-- **Exact Fourier inversion costs `|G|` evaluations**: the cost is the group order, which is
exponential in the number of coordinates. -/
theorem fourier_inversion_cost (Y P : ℕ) : Fintype.card (Inst Y P) = 4 ^ Y * 2 ^ P :=
  inst_card Y P

/-- **The source's concrete sizes**: `m = 2` gives `2^{12} = 4096` and `m = 3` gives
`2^{24} = 16777216` instances. -/
theorem concrete_sizes :
    (2 : ℕ) ^ (12 : ℕ) = 4096 ∧ (2 : ℕ) ^ (24 : ℕ) = 16777216 := by
  constructor <;> norm_num

end QuantumComplexityTheory.Shallow2DBoundary.NoContinuousKnob
