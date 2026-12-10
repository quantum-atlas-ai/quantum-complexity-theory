import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.EvenBond
import QuantumComplexityTheory.Shallow2DBoundary.Rank
import QuantumComplexityTheory.Shallow2DBoundary.BondByCrossing
import QuantumComplexityTheory.Shallow2DBoundary.CutRankBasic

/-!

# Rank upper bound with `CZ`/general two-qubit counting, and the `w = 0` certificate (P9.63)

Source: the research draft
§9.29.5 (proposition P9.63, originally P23-4), inventory row `P9.63`:

> `rank(B_S) ≤ 2^{w_CZ(S)} · 4^{w_gen(S)}`; if `w = 0` a given rank upper bound
> already decides `rank 1`.

The counting is the one of `BondByCrossing.lean`: `crossingCZ C S` counts the
crossing `CZ` gate occurrences of the whole circuit and `crossingCPhase C S`
counts the crossing `CPhase` gate occurrences, with the identity
`crossing2q C S = crossingCZ C S + crossingCPhase C S`
(`crossing2q_eq_crossingCZ_add_crossingCPhase`).

**Reading of `w_gen`.** In this development the two-qubit gate families are
`CZ` and the arbitrary-angle `CPhase`, so the "general two-qubit" count
`w_gen` of the source is read as the `CPhase` count `crossingCPhase`. Since a
crossing two-qubit gate at most doubles the cut rank, the exponent splits as
`2^{w_CZ + w_gen} = 2^{w_CZ} · 4^{w_gen}` with `w_gen = w_CPhase`. If one instead
reads `w_gen` as *all* two-qubit gates (including the `CZ` ones), the displayed
inequality is weaker and follows from the same bound.

Main results:

* `cutRank_applyCircuit_le_two_pow_cz_mul_four_pow_gen` — the general statement
  `cutRank (applyCircuit C ψ) S ≤ 2^{w_CZ} · 4^{w_CPhase} · cutRank ψ S`;
* `cutRank_le_two_pow_cz_mul_four_pow_gen` and
  `cutRank_le_two_pow_cz_mul_four_pow_gen_of_rank_le_one` — the product-input
  forms `≤ 2^{w_CZ} · 4^{w_CPhase}` (the all-zero input is the special case with
  `cutRank ≤ 1`), plus the `bondAt` restatement;
* `cutRank_eq_one_of_no_crossing` — **the `w = 0` certificate**: if no `CZ` and
  no `CPhase` gate crosses the cut, the output of *any* circuit on the all-zero
  state has cut rank exactly `1` (rank one, i.e. a product state across the cut);
* `cutRank_eq_one_of_no_crossing_of_rank_one` — the same statement for an
  arbitrary nonzero product input with `cutRank ψ S = 1`;
* `cutRank_eq_one_of_no_crossing2q` — the total-count form `w = 0`.

Lower-bound side: `one_le_cutRank_of_ne_zero` says a nonzero state has cut rank
at least one, and `cutMatrix_ne_zero_of_ne_zero` is the underlying matrix fact.
To use them the file proves that the unitary gates of `Basic.lean` map nonzero
states to nonzero states: `applyGate_ne_zero` / `applyLayer_ne_zero` /
`applyCircuit_ne_zero`, from the amplitude formulas for `H`, `RY`, `RZ` and the
diagonal (hence injective) `CZ` / `CPhase`.

Scope. This is the cut-rank half of P9.63 only. The source's proof plan also
mentions the BFS reading of `w = 0` ("`S` is a union of connected components of
the gate graph") and its incompleteness statistics on the E1 table; neither is
formalized here. The `w = 0` statement proved below is the implication
`w = 0 ⇒ cutRank = 1` for the all-zero / product input, not its converse.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open Matrix

noncomputable section

/-! ### The `2 ^ w_CZ · 4 ^ w_CPhase` bound -/

/-- Arithmetic form of the exponent split: `2 ^ (a + b) ≤ 2 ^ a * 4 ^ b` and
`2 ^ a * 4 ^ b = 2 ^ (a + 2 * b)`. -/
lemma two_pow_mul_four_pow_eq (a b : ℕ) : 2 ^ a * 4 ^ b = 2 ^ (a + 2 * b) := by
  rw [pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, pow_mul]

/-- **P9.63, general statement.** For every circuit (arbitrary one-qubit gates,
`CZ` and arbitrary-angle `CPhase`), every input state and every cut,

`cutRank (applyCircuit C ψ) S ≤ 2 ^ w_CZ · 4 ^ w_CPhase · cutRank ψ S`,

where `w_CZ = crossingCZ C S` and `w_CPhase = crossingCPhase C S` count the
crossing `CZ` resp. `CPhase` gate occurrences of the **whole** circuit. -/
theorem cutRank_applyCircuit_le_two_pow_cz_mul_four_pow_gen {n : ℕ} (C : Circuit n)
    (ψ : State n) (S : Finset (Fin n)) :
    cutRank (applyCircuit C ψ) S ≤
      2 ^ crossingCZ C S * 4 ^ crossingCPhase C S * cutRank ψ S := by
  have hbase : cutRank (applyCircuit C ψ) S ≤ 2 ^ crossing2q C S * cutRank ψ S :=
    cutRank_applyCircuit_le_two_pow_crossing2q_viaGateSteps C ψ S
  have hexp : 2 ^ crossing2q C S * cutRank ψ S ≤
      2 ^ crossingCZ C S * 4 ^ crossingCPhase C S * cutRank ψ S := by
    rw [crossing2q_eq_crossingCZ_add_crossingCPhase]
    conv_rhs => rw [two_pow_mul_four_pow_eq]
    apply Nat.mul_le_mul_right
    apply pow_le_pow_right' (by norm_num : (1 : ℕ) ≤ 2)
    omega
  exact hbase.trans hexp

/-- **P9.63 for a product input given by `cutRank ψ S ≤ 1`.** -/
theorem cutRank_applyCircuit_le_two_pow_cz_mul_four_pow_gen_of_rank_le_one {n : ℕ}
    (C : Circuit n) (ψ : State n) (S : Finset (Fin n)) (hr : cutRank ψ S ≤ 1) :
    cutRank (applyCircuit C ψ) S ≤ 2 ^ crossingCZ C S * 4 ^ crossingCPhase C S := by
  calc cutRank (applyCircuit C ψ) S
      ≤ 2 ^ crossingCZ C S * 4 ^ crossingCPhase C S * cutRank ψ S :=
        cutRank_applyCircuit_le_two_pow_cz_mul_four_pow_gen C ψ S
    _ ≤ 2 ^ crossingCZ C S * 4 ^ crossingCPhase C S * 1 :=
        Nat.mul_le_mul_left _ hr
    _ = 2 ^ crossingCZ C S * 4 ^ crossingCPhase C S := Nat.mul_one _

/-- **P9.63 from the all-zero product state**: `cutRank ≤ 2 ^ w_CZ · 4 ^ w_CPhase`. -/
theorem cutRank_le_two_pow_cz_mul_four_pow_gen {n : ℕ} (C : Circuit n)
    (S : Finset (Fin n)) :
    cutRank (applyCircuit C (allZeroState n)) S ≤
      2 ^ crossingCZ C S * 4 ^ crossingCPhase C S :=
  cutRank_applyCircuit_le_two_pow_cz_mul_four_pow_gen_of_rank_le_one C _ S
    (cutRank_allZero_le_one S)

/-- **P9.63 in the bond vocabulary**: the bond across the cut is at most
`2 ^ w_CZ · 4 ^ w_CPhase` from the all-zero product input. -/
theorem bondAt_applyCircuit_allZero_le_two_pow_cz_mul_four_pow_gen {n : ℕ}
    (C : Circuit n) (S : Finset (Fin n)) :
    bondAt (applyCircuit C (allZeroState n)) S ≤
      2 ^ crossingCZ C S * 4 ^ crossingCPhase C S :=
  cutRank_le_two_pow_cz_mul_four_pow_gen C S

/-! ### Nonzero states have cut rank at least one -/

/-- Every bit string is the gluing of its two sides, so the cut matrix of a
nonzero state has a nonzero entry. -/
lemma cutMatrix_ne_zero_of_state_ne_zero {n : ℕ} {ψ : State n} (h : ψ ≠ 0)
    (S : Finset (Fin n)) : cutMatrix ψ S ≠ 0 := by
  intro hM
  apply h
  funext x
  have hentry := congrFun (congrFun hM (fun q : ↥S => x q.1))
    (fun q : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) => x q.1)
  rw [cutMatrix_apply_eq, Matrix.zero_apply] at hentry
  have hglue : glueBits S (fun q : ↥S => x q.1)
      (fun q : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) => x q.1) = x := by
    funext q
    by_cases hq : q ∈ S
    · simp [glueBits, hq]
    · simp [glueBits, hq]
  rw [hglue] at hentry
  exact hentry

/-- **A nonzero state has cut rank at least one.** -/
lemma one_le_cutRank_of_ne_zero {n : ℕ} {ψ : State n} (h : ψ ≠ 0)
    (S : Finset (Fin n)) : 1 ≤ cutRank ψ S := by
  rcases Nat.eq_zero_or_pos (cutRank ψ S) with h0 | hpos
  · exact absurd (matrix_eq_zero_of_rank_eq_zero h0) (cutMatrix_ne_zero_of_state_ne_zero h S)
  · exact hpos

/-! ### The gates preserve nonzero states

`H`, `RY` and `RZ` are the one-qubit gates of `Basic.lean`; `CZ` and `CPhase`
are diagonal with phases of modulus one. Each gate is injective, so applying a
circuit to a nonzero state gives a nonzero state. This is what turns the upper
bound of P9.63 into an equality in the `w = 0` case. -/

/-- Amplitude formula for `RY` at a bit string with `x i = false`. -/
lemma apply1q_ryMatrix_of_false {n : ℕ} (i : Fin n) (θ : ℝ) (ψ : State n)
    {x : BitString n} (hx : x i = false) :
    apply1q (ryMatrix θ) i ψ x =
      (Real.cos (θ / 2) : ℂ) * ψ x -
        (Real.sin (θ / 2) : ℂ) * ψ (Function.update x i true) := by
  have hupd : Function.update x i false = x := Function.update_eq_self_iff.mpr hx.symm
  unfold apply1q
  rw [Fintype.sum_bool]
  simp [ryMatrix, bitIdx, hx, hupd]
  ring

/-- Amplitude formula for `RY` at a bit string with `x i = true`. -/
lemma apply1q_ryMatrix_of_true {n : ℕ} (i : Fin n) (θ : ℝ) (ψ : State n)
    {x : BitString n} (hx : x i = true) :
    apply1q (ryMatrix θ) i ψ x =
      (Real.sin (θ / 2) : ℂ) * ψ (Function.update x i false) +
        (Real.cos (θ / 2) : ℂ) * ψ x := by
  have hupd : Function.update x i true = x := Function.update_eq_self_iff.mpr hx.symm
  unfold apply1q
  rw [Fintype.sum_bool]
  simp [ryMatrix, bitIdx, hx, hupd]
  ring

/-- Amplitude formula for the diagonal gate `RZ`: it rescales each amplitude by a
phase of modulus one. -/
lemma apply1q_rzMatrix_apply {n : ℕ} (i : Fin n) (φ : ℝ) (ψ : State n)
    (x : BitString n) :
    apply1q (rzMatrix φ) i ψ x =
      (if x i = false then
          ((Real.cos (φ / 2) : ℂ) + (Real.sin (φ / 2) : ℂ) * Complex.I)
        else ((Real.cos (φ / 2) : ℂ) - (Real.sin (φ / 2) : ℂ) * Complex.I)) * ψ x := by
  unfold apply1q
  rw [Fintype.sum_bool]
  cases hx : x i
  · have hupd : Function.update x i false = x := Function.update_eq_self_iff.mpr hx.symm
    simp [rzMatrix, bitIdx, hupd]
  · have hupd : Function.update x i true = x := Function.update_eq_self_iff.mpr hx.symm
    simp [rzMatrix, bitIdx, hupd]

/-- The phase `e^{iφ/2}` of `RZ`, in cosine–sine form, is nonzero. -/
lemma rzPhase_ne_zero (φ : ℝ) :
    ((Real.cos (φ / 2) : ℂ) + (Real.sin (φ / 2) : ℂ) * Complex.I) ≠ 0 := by
  have h : ((Real.cos (φ / 2) : ℂ) + (Real.sin (φ / 2) : ℂ) * Complex.I)
      = Complex.exp ((φ / 2 : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  rw [h]
  exact Complex.exp_ne_zero _

/-- The conjugate phase `e^{-iφ/2}` of `RZ` is nonzero. -/
lemma rzPhaseNeg_ne_zero (φ : ℝ) :
    ((Real.cos (φ / 2) : ℂ) - (Real.sin (φ / 2) : ℂ) * Complex.I) ≠ 0 := by
  have h : ((Real.cos (φ / 2) : ℂ) - (Real.sin (φ / 2) : ℂ) * Complex.I)
      = Complex.exp ((-(φ / 2) : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h]
  exact Complex.exp_ne_zero _

/-- A state with a nonzero amplitude exists as soon as the state is nonzero. -/
lemma exists_amplitude_ne_zero {n : ℕ} {ψ : State n} (h : ψ ≠ 0) :
    ∃ x : BitString n, ψ x ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (funext hc)

/-- **`RY` preserves nonzero states.** The amplitude pair at `x` and at the
flipped partner solves a `2 × 2` rotation; the squared cosine–sine identity makes
it invertible. -/
lemma apply1q_ryMatrix_ne_zero {n : ℕ} (i : Fin n) (θ : ℝ) {ψ : State n}
    (hψ : ψ ≠ 0) : apply1q (ryMatrix θ) i ψ ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := exists_amplitude_ne_zero hψ
  have hcos_sin : (Real.cos (θ / 2)) ^ 2 + (Real.sin (θ / 2)) ^ 2 = (1 : ℝ) :=
    Real.cos_sq_add_sin_sq (θ / 2)
  -- the two shapes of the `2 x 2` system; both have determinant `cos ^ 2 + sin ^ 2 = 1`
  have hkeyA : ∀ a b : ℂ,
      (Real.cos (θ / 2) : ℂ) * a - (Real.sin (θ / 2) : ℂ) * b = 0 →
      (Real.sin (θ / 2) : ℂ) * a + (Real.cos (θ / 2) : ℂ) * b = 0 → a = 0 := by
    intro a b h1 h2
    have hcomb : (Real.cos (θ / 2) : ℂ) *
          ((Real.cos (θ / 2) : ℂ) * a - (Real.sin (θ / 2) : ℂ) * b) +
        (Real.sin (θ / 2) : ℂ) *
          ((Real.sin (θ / 2) : ℂ) * a + (Real.cos (θ / 2) : ℂ) * b) = 0 := by
      rw [h1, h2]
      ring
    have hsq : (Real.cos (θ / 2) : ℂ) *
          ((Real.cos (θ / 2) : ℂ) * a - (Real.sin (θ / 2) : ℂ) * b) +
        (Real.sin (θ / 2) : ℂ) *
          ((Real.sin (θ / 2) : ℂ) * a + (Real.cos (θ / 2) : ℂ) * b) = a := by
      calc (Real.cos (θ / 2) : ℂ) *
            ((Real.cos (θ / 2) : ℂ) * a - (Real.sin (θ / 2) : ℂ) * b) +
          (Real.sin (θ / 2) : ℂ) *
            ((Real.sin (θ / 2) : ℂ) * a + (Real.cos (θ / 2) : ℂ) * b)
          = (((Real.cos (θ / 2)) ^ 2 + (Real.sin (θ / 2)) ^ 2 : ℝ) : ℂ) * a := by
            push_cast
            ring
        _ = a := by rw [hcos_sin]; norm_num
    rw [hsq] at hcomb
    exact hcomb
  have hkeyB : ∀ a b : ℂ,
      (Real.cos (θ / 2) : ℂ) * a + (Real.sin (θ / 2) : ℂ) * b = 0 →
      (Real.cos (θ / 2) : ℂ) * b - (Real.sin (θ / 2) : ℂ) * a = 0 → a = 0 := by
    intro a b h1 h2
    have hcomb : (Real.cos (θ / 2) : ℂ) *
          ((Real.cos (θ / 2) : ℂ) * a + (Real.sin (θ / 2) : ℂ) * b) -
        (Real.sin (θ / 2) : ℂ) *
          ((Real.cos (θ / 2) : ℂ) * b - (Real.sin (θ / 2) : ℂ) * a) = 0 := by
      rw [h1, h2]
      ring
    have hsq : (Real.cos (θ / 2) : ℂ) *
          ((Real.cos (θ / 2) : ℂ) * a + (Real.sin (θ / 2) : ℂ) * b) -
        (Real.sin (θ / 2) : ℂ) *
          ((Real.cos (θ / 2) : ℂ) * b - (Real.sin (θ / 2) : ℂ) * a) = a := by
      calc (Real.cos (θ / 2) : ℂ) *
            ((Real.cos (θ / 2) : ℂ) * a + (Real.sin (θ / 2) : ℂ) * b) -
          (Real.sin (θ / 2) : ℂ) *
            ((Real.cos (θ / 2) : ℂ) * b - (Real.sin (θ / 2) : ℂ) * a)
          = (((Real.cos (θ / 2)) ^ 2 + (Real.sin (θ / 2)) ^ 2 : ℝ) : ℂ) * a := by
            push_cast
            ring
        _ = a := by rw [hcos_sin]; norm_num
    rw [hsq] at hcomb
    exact hcomb
  cases hxi : x i
  · have hyi : (Function.update x i true) i = true := by simp
    have hbwd : Function.update (Function.update x i true) i false = x := by
      rw [Function.update_idem, Function.update_eq_self_iff]
      exact hxi.symm
    have e1 : (Real.cos (θ / 2) : ℂ) * ψ x -
        (Real.sin (θ / 2) : ℂ) * ψ (Function.update x i true) = 0 := by
      rw [← apply1q_ryMatrix_of_false i θ ψ hxi]
      exact congrFun h x
    have e2 : (Real.sin (θ / 2) : ℂ) * ψ x +
        (Real.cos (θ / 2) : ℂ) * ψ (Function.update x i true) = 0 := by
      have hraw : (Real.sin (θ / 2) : ℂ) *
          ψ (Function.update (Function.update x i true) i false) +
          (Real.cos (θ / 2) : ℂ) * ψ (Function.update x i true) = 0 := by
        rw [← apply1q_ryMatrix_of_true i θ ψ hyi]
        exact congrFun h (Function.update x i true)
      rwa [hbwd] at hraw
    exact hx (hkeyA (ψ x) (ψ (Function.update x i true)) e1 e2)
  · have hyi : (Function.update x i false) i = false := by simp
    have hbwd : Function.update (Function.update x i false) i true = x := by
      rw [Function.update_idem, Function.update_eq_self_iff]
      exact hxi.symm
    have e1 : (Real.cos (θ / 2) : ℂ) * ψ x +
        (Real.sin (θ / 2) : ℂ) * ψ (Function.update x i false) = 0 := by
      have hraw : (Real.sin (θ / 2) : ℂ) * ψ (Function.update x i false) +
          (Real.cos (θ / 2) : ℂ) * ψ x = 0 := by
        rw [← apply1q_ryMatrix_of_true i θ ψ hxi]
        exact congrFun h x
      rw [add_comm]
      exact hraw
    have e2 : (Real.cos (θ / 2) : ℂ) * ψ (Function.update x i false) -
        (Real.sin (θ / 2) : ℂ) * ψ x = 0 := by
      have hraw : (Real.cos (θ / 2) : ℂ) * ψ (Function.update x i false) -
          (Real.sin (θ / 2) : ℂ) *
            ψ (Function.update (Function.update x i false) i true) = 0 := by
        rw [← apply1q_ryMatrix_of_false i θ ψ hyi]
        exact congrFun h (Function.update x i false)
      rwa [hbwd] at hraw
    exact hx (hkeyB (ψ x) (ψ (Function.update x i false)) e1 e2)

/-- **`RZ` preserves nonzero states** (diagonal with phases of modulus one). -/
lemma apply1q_rzMatrix_ne_zero {n : ℕ} (i : Fin n) (φ : ℝ) {ψ : State n}
    (hψ : ψ ≠ 0) : apply1q (rzMatrix φ) i ψ ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := exists_amplitude_ne_zero hψ
  have hx' := congrFun h x
  rw [apply1q_rzMatrix_apply] at hx'
  rcases mul_eq_zero.mp hx' with h1 | h1
  · cases hxi : x i
    · rw [ite_eq_left hxi] at h1
      exact absurd h1 (rzPhase_ne_zero φ)
    · rw [ite_eq_right (by simp [hxi])] at h1
      exact absurd h1 (rzPhaseNeg_ne_zero φ)
  · exact hx h1

/-- **`H` preserves nonzero states.** -/
lemma apply1q_hadamard_ne_zero {n : ℕ} (i : Fin n) {ψ : State n}
    (hψ : ψ ≠ 0) : apply1q hadamard i ψ ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := exists_amplitude_ne_zero hψ
  have hscale : hadamardScale ≠ 0 := by
    have h2 : hadamardScale * hadamardScale = (1 / 2 : ℂ) := by
      unfold hadamardScale
      rw [← Complex.ofReal_mul, sq_inv_sqrt_two]
      norm_num
    intro h0
    rw [h0, mul_zero] at h2
    norm_num at h2
  cases hxi : x i
  · have hyi : (Function.update x i true) i = true := by simp
    have hbwd : Function.update (Function.update x i true) i false = x := by
      rw [Function.update_idem, Function.update_eq_self_iff]
      exact hxi.symm
    have e1 : hadamardScale * (ψ x + ψ (Function.update x i true)) = 0 := by
      rw [← apply1q_hadamard_of_false i ψ hxi]
      exact congrFun h x
    have e2 : hadamardScale * (ψ x - ψ (Function.update x i true)) = 0 := by
      have hraw : hadamardScale *
          (ψ (Function.update (Function.update x i true) i false) -
            ψ (Function.update x i true)) = 0 := by
        rw [← apply1q_hadamard_of_true i ψ hyi]
        exact congrFun h (Function.update x i true)
      rwa [hbwd] at hraw
    have h3 : hadamardScale * (2 * ψ x) = 0 := by
      calc hadamardScale * (2 * ψ x)
          = hadamardScale * (ψ x + ψ (Function.update x i true)) +
              hadamardScale * (ψ x - ψ (Function.update x i true)) := by ring
        _ = 0 := by rw [e1, e2, add_zero]
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 hscale
    · rcases mul_eq_zero.mp h4 with h5 | h5
      · norm_num at h5
      · exact hx h5
  · have hyi : (Function.update x i false) i = false := by simp
    have hbwd : Function.update (Function.update x i false) i true = x := by
      rw [Function.update_idem, Function.update_eq_self_iff]
      exact hxi.symm
    have e1 : hadamardScale *
        (ψ (Function.update x i false) + ψ x) = 0 := by
      have hraw : hadamardScale *
          (ψ (Function.update x i false) +
            ψ (Function.update (Function.update x i false) i true)) = 0 := by
        rw [← apply1q_hadamard_of_false i ψ hyi]
        exact congrFun h (Function.update x i false)
      rwa [hbwd] at hraw
    have e2 : hadamardScale *
        (ψ (Function.update x i false) - ψ x) = 0 := by
      rw [← apply1q_hadamard_of_true i ψ hxi]
      exact congrFun h x
    have h3 : hadamardScale * (2 * ψ x) = 0 := by
      calc hadamardScale * (2 * ψ x)
          = hadamardScale * (ψ (Function.update x i false) + ψ x) -
              hadamardScale * (ψ (Function.update x i false) - ψ x) := by ring
        _ = 0 := by rw [e1, e2, sub_zero]
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 hscale
    · rcases mul_eq_zero.mp h4 with h5 | h5
      · norm_num at h5
      · exact hx h5

/-- `CZ` scales one amplitude by `-1`, hence preserves nonzero states. -/
lemma applyCZ_ne_zero {n : ℕ} (i j : Fin n) {ψ : State n} (hψ : ψ ≠ 0) :
    applyCZ i j ψ ≠ 0 := by
  intro h
  apply hψ
  funext x
  have hx := congrFun h x
  unfold applyCZ at hx
  by_cases hc : x i = true ∧ x j = true
  · rw [ite_eq_left hc] at hx
    exact neg_eq_zero.mp hx
  · rw [ite_eq_right hc] at hx
    exact hx

/-- `CPhase` scales one amplitude by a phase of modulus one, hence preserves
nonzero states. -/
lemma applyCPhase_ne_zero {n : ℕ} (i j : Fin n) (θ : ℝ) {ψ : State n}
    (hψ : ψ ≠ 0) : applyCPhase i j θ ψ ≠ 0 := by
  intro h
  apply hψ
  funext x
  have hx := congrFun h x
  unfold applyCPhase at hx
  by_cases hc : x i = true ∧ x j = true
  · rw [ite_eq_left hc] at hx
    rcases mul_eq_zero.mp hx with h1 | h1
    · exact absurd h1 (Complex.exp_ne_zero ((θ : ℂ) * Complex.I))
    · exact h1
  · rw [ite_eq_right hc] at hx
    exact hx

/-- **Every gate of `Basic.lean` preserves nonzero states.** -/
lemma applyGate_ne_zero {n : ℕ} (g : Gate n) {ψ : State n} (hψ : ψ ≠ 0) :
    applyGate g ψ ≠ 0 := by
  cases g with
  | H i => exact apply1q_hadamard_ne_zero i hψ
  | RY i θ => exact apply1q_ryMatrix_ne_zero i θ hψ
  | RZ i φ => exact apply1q_rzMatrix_ne_zero i φ hψ
  | CZ i j => exact applyCZ_ne_zero i j hψ
  | CPhase i j θ => exact applyCPhase_ne_zero i j θ hψ

/-- **Every layer preserves nonzero states.** -/
lemma applyLayer_ne_zero {n : ℕ} (L : Layer n) :
    ∀ {ψ : State n}, ψ ≠ 0 → applyLayer L ψ ≠ 0 := by
  induction L with
  | nil => exact fun hψ => hψ
  | cons g t ih => exact fun hψ => applyGate_ne_zero g (ih hψ)

/-- **Every circuit preserves nonzero states.** -/
lemma applyCircuit_ne_zero {n : ℕ} (C : Circuit n) :
    ∀ {ψ : State n}, ψ ≠ 0 → applyCircuit C ψ ≠ 0 := by
  induction C with
  | nil => exact fun hψ => hψ
  | cons L t ih => exact fun hψ => applyLayer_ne_zero L (ih hψ)

/-- The all-zero state is nonzero. -/
lemma allZeroState_ne_zero (n : ℕ) : allZeroState n ≠ 0 := by
  intro h
  have hx := congrFun h (fun _ : Fin n => false)
  simp [allZeroState] at hx

/-! ### The `w = 0` certificate -/

/-- **P9.63, `w = 0` case for a nonzero product input.** If no crossing `CZ` and
no crossing `CPhase` gate occurs in the whole circuit, then a nonzero input with
cut rank one stays rank one across the cut. -/
theorem cutRank_eq_one_of_no_crossing_of_rank_one {n : ℕ} (C : Circuit n)
    (ψ : State n) (S : Finset (Fin n)) (h0 : crossingCZ C S = 0)
    (h1 : crossingCPhase C S = 0) (hψ : ψ ≠ 0) (hr : cutRank ψ S = 1) :
    cutRank (applyCircuit C ψ) S = 1 := by
  have hle : cutRank (applyCircuit C ψ) S ≤ 1 := by
    have hbound := cutRank_applyCircuit_le_two_pow_cz_mul_four_pow_gen C ψ S
    rw [h0, h1, hr] at hbound
    simpa using hbound
  exact le_antisymm hle (one_le_cutRank_of_ne_zero (applyCircuit_ne_zero C hψ) S)

/-- **P9.63, `w = 0` certificate on the all-zero input.** No crossing `CZ` and no
crossing `CPhase` in the whole circuit implies that the circuit's output on
`|0…0⟩` has cut rank exactly one, i.e. is a product state across the cut. -/
theorem cutRank_eq_one_of_no_crossing {n : ℕ} (C : Circuit n)
    (S : Finset (Fin n)) (h0 : crossingCZ C S = 0) (h1 : crossingCPhase C S = 0) :
    cutRank (applyCircuit C (allZeroState n)) S = 1 :=
  cutRank_eq_one_of_no_crossing_of_rank_one C _ S h0 h1 (allZeroState_ne_zero n)
    (cutRank_allZero_eq_one S)

/-- **The `w = 0` certificate in the total two-qubit form.** If no two-qubit gate
of the whole circuit crosses the cut, then the output on the all-zero state has
cut rank one. -/
theorem cutRank_eq_one_of_no_crossing2q {n : ℕ} (C : Circuit n)
    (S : Finset (Fin n)) (h : crossing2q C S = 0) :
    cutRank (applyCircuit C (allZeroState n)) S = 1 := by
  have hsplit := crossing2q_eq_crossingCZ_add_crossingCPhase C S
  rw [h] at hsplit
  have h0 : crossingCZ C S = 0 := by omega
  have h1 : crossingCPhase C S = 0 := by omega
  exact cutRank_eq_one_of_no_crossing C S h0 h1

/-! ### Sanity checks -/

/-- Sanity check: a two-layer circuit on four qubits whose two-qubit gates stay
inside the two sides of the cut `{0, 1} | {2, 3}` has `w_CZ = w_CPhase = 0`, and
its output on `|0000⟩` has cut rank one. -/
example :
    cutRank (applyCircuit
      ([([Gate.H 0, Gate.CZ 0 1, Gate.RY 2 (1 / 2)] : Layer 4),
        ([Gate.CPhase 2 3 (1 / 2), Gate.H 3] : Layer 4)] : Circuit 4)
      (allZeroState 4)) ({0, 1} : Finset (Fin 4)) = 1 := by
  refine cutRank_eq_one_of_no_crossing _ _ ?_ ?_ <;> decide

/-- Sanity check: the `CPhase π` circuit of `BondByCrossing.lean` has
`w_CZ = 0` and `w_CPhase = 1`, so the P9.63 bound reads `2 ^ 0 * 4 ^ 1 = 4`
there; its actual cut rank is `2`, so the bound is not violated and the `4`
(the `CPhase` constant) is what the counting has to pay. -/
example : cutRank (applyCircuit cphasePiCircuit constOneState) cutZero ≤
    2 ^ crossingCZ cphasePiCircuit cutZero * 4 ^ crossingCPhase cphasePiCircuit cutZero := by
  have h := cutRank_applyCircuit_le_two_pow_cz_mul_four_pow_gen cphasePiCircuit
    constOneState cutZero
  calc cutRank (applyCircuit cphasePiCircuit constOneState) cutZero
      ≤ 2 ^ crossingCZ cphasePiCircuit cutZero * 4 ^ crossingCPhase cphasePiCircuit cutZero *
          cutRank constOneState cutZero := h
    _ ≤ 2 ^ crossingCZ cphasePiCircuit cutZero * 4 ^ crossingCPhase cphasePiCircuit cutZero * 1 :=
        Nat.mul_le_mul_left _ cutRank_constOneState_le_one
    _ = 2 ^ crossingCZ cphasePiCircuit cutZero * 4 ^ crossingCPhase cphasePiCircuit cutZero :=
        Nat.mul_one _

end

end QuantumComplexityTheory.Shallow2DBoundary
