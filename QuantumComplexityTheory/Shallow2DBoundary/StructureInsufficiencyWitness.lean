/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.73, structure insufficiency: the empty-interaction factorisation

Source: `C1ENUMI-P24.md` §3.1 (proposition P24-5; inventory label P9.73). Replace the interaction
sublattice by the empty set, `E_I = ∅`. The listed structural features of `Q_ac` survive — the field
is deterministic (`h = (π/4) deg = 0`), the random initial state is the same `Z₄ × Z₂` product, CZ
becomes the identity, the readout is still `X`, the field map is still `m = 4x − k` — but the
satisfiability weight **factorises pointwise**:

`Z_∅(p, m) = ∏_{i ∉ P} (1 + ζ^{m_i})`,  `ζ = e^{iπ/4}`,

so `|Z_∅|² = ∏_{i ∉ P} |1 + ζ^{m_i}|²` is a product distribution computable in `O(n)`. Hence these
structural facts **cannot imply `C1enumi`** (the source's structure-insufficiency witness).

**What is formalised.**
* the sum-product identity `sum_bool_prod`: `Σ_{z ∈ {0,1}^n} ∏_i (if z_i then a_i else 1) = ∏_i
  (1 + a_i)` (the combinatorial heart of "the empty-graph partition function factorises");
* the factorisation of the empty-graph weight `Z_∅` (`emptyZ`, `emptyZ_eq_prod`);
* the factorisation of the modulus `|Z_∅|²` (`normSq_emptyZ_eq_prod`), i.e. the product-distribution
  structure of `q_ac` for `E = ∅`.

**Not formalised.** The circuit-level statements (that all structural features listed by the source
survive `E = ∅`) are qualitative and are cited, not re-proved: no circuit model is built here. The
"therefore no complexity hardness" conclusion is a conceptual reading, not a theorem of this module.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.StructureInsufficiencyWitness

open scoped BigOperators

/-- `ζ = e^{iπ/4}`. -/
noncomputable def zeta : ℂ := Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))

/-- Splitting a bit-vector at the first coordinate: `(Fin (n+1) → Bool) ≃ Bool × (Fin n → Bool)`. -/
def splitBit (n : ℕ) : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun z := (z 0, fun i => z i.succ)
  invFun p := fun i => Fin.cases p.1 (fun j => p.2 j) i
  left_inv z := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp
  right_inv p := by
    obtain ⟨b, f⟩ := p
    simp

/-- **The sum-product identity**: summing the product weight over all bit-vectors factorises. -/
theorem sum_bool_prod {n : ℕ} (a : Fin n → ℂ) :
    (∑ z : Fin n → Bool, ∏ i, (if z i then a i else 1)) = ∏ i, (1 + a i) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    set a0 : ℂ := a 0
    set atail : Fin n → ℂ := fun i => a i.succ
    have ha : a = fun i => Fin.cases a0 (fun j => atail j) i := by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [a0]
      · intro j
        simp [atail]
    have hsum : (∑ z : Fin (n + 1) → Bool, ∏ i, (if z i then a i else 1))
        = (∑ b : Bool, (if b then a0 else 1))
          * (∑ t : Fin n → Bool, ∏ j, (if t j then atail j else 1)) := by
      have hsplit : (∑ z : Fin (n + 1) → Bool, ∏ i, (if z i then a i else 1))
          = (∑ p : Bool × (Fin n → Bool),
              (if p.1 then a0 else 1) * ∏ j, (if p.2 j then atail j else 1)) := by
        refine Fintype.sum_equiv (splitBit n)
          (fun z => ∏ i, (if z i then a i else 1))
          (fun p => (if p.1 then a0 else 1) * ∏ j, (if p.2 j then atail j else 1)) ?_
        intro z
        rw [Fin.prod_univ_succ]
        rfl
      rw [hsplit, Fintype.sum_prod_type, Finset.sum_mul_sum]
    rw [hsum, ih atail, Fin.prod_univ_succ]
    congr 1
    · simp [a0]
      ring

/-- **The empty-graph weight**: `Z_∅(m) = Σ_z ∏_i (if z_i then ζ^{m_i} else 1)`. -/
noncomputable def emptyZ {n : ℕ} (m : Fin n → ℕ) : ℂ :=
  ∑ z : Fin n → Bool, ∏ i, (if z i then zeta ^ (m i) else 1)

/-- **The pointwise factorisation of the empty-graph weight**:
`Z_∅(m) = ∏_{i} (1 + ζ^{m_i})`. -/
theorem emptyZ_eq_prod {n : ℕ} (m : Fin n → ℕ) : emptyZ m = ∏ i, (1 + zeta ^ (m i)) := by
  unfold emptyZ
  exact sum_bool_prod (fun i => zeta ^ (m i))

/-- **The modulus factorises**: `|Z_∅|² = ∏_i |1 + ζ^{m_i}|²`, i.e. the empty-graph weight is a
product distribution. -/
theorem normSq_emptyZ_eq_prod {n : ℕ} (m : Fin n → ℕ) :
    Complex.normSq (emptyZ m) = ∏ i, Complex.normSq (1 + zeta ^ (m i)) := by
  rw [emptyZ_eq_prod]
  have h : ∀ s : Finset (Fin n),
      Complex.normSq (∏ i ∈ s, (1 + zeta ^ (m i))) = ∏ i ∈ s, Complex.normSq (1 + zeta ^ (m i)) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Complex.normSq_mul, ih]
  exact h Finset.univ

/-- **P9.73, the summary**: with the interaction sublattice empty the weight factorises pointwise
(`emptyZ_eq_prod`) and its modulus is a product distribution (`normSq_emptyZ_eq_prod`), so the
structural facts listed by the source cannot imply `C1enumi`. The circuit-level statement that all
listed structural features survive `E = ∅` is cited, not formalised. -/
theorem structure_insufficiency_summary {n : ℕ} (m : Fin n → ℕ) :
    emptyZ m = ∏ i, (1 + zeta ^ (m i)) ∧
      Complex.normSq (emptyZ m) = ∏ i, Complex.normSq (1 + zeta ^ (m i)) :=
  ⟨emptyZ_eq_prod m, normSq_emptyZ_eq_prod m⟩

end QuantumComplexityTheory.Shallow2DBoundary.StructureInsufficiencyWitness
