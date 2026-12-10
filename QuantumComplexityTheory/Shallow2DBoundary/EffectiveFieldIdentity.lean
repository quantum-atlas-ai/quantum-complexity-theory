/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!

# P9.69, the effective random-field identity (Proposition P24-1)

Source: `C1ENUMI-P24.md` §2.1, proposition P24-1. For the affine square circuit (`Q_ac`) the output
probability is exactly a modulus squared of an Ising partition function:

`q_ac(x | β) = 2^{n_P} / 4^n * |Z_I(p, m)|²`,  `m_i = 4 x_i - k_i`,

where `Z_I(p,m) = Σ_{z : z_P = p} exp((iπ/4) Σ_{i∉P} m_i z_i - iπ Σ_{(u,v)∈E} z_u z_v)`.

**What is formalised.** A self-contained model of the derivation: the product initial state (pink
sites fixed, yellow sites with the `k_i` phases), the `CZ` diagonal phases on `E`, the `X`-basis
readout, the amplitude `amp` and probability `prob`, and the effective-field partition function
`partition`. The proof has three steps:

* `summand_eq`: **the pointwise identity** — each amplitude summand equals the normalisation times
  the pink readout phase times the exponential of the effective-field exponent;
* `ampSum_eq`: **the sum reduction** — the whole amplitude sum equals the normalisation times the
  pink readout phase times `partition`;
* `prob_eq` (**P9.69**): **the modulus-squared identity** — the output probability equals
  `2^{n_P}/4^n` times the squared modulus of `partition`. The normalisation arithmetic is
  `normSq_exp_I` (`|e^{iθ}|² = 1`), `normSq_inv_sqrt` and `norm_ratio`.

Boundary: the model is the minimal-model formalisation of the source derivation; the concrete
`Q_ac` circuit definitions of the source are not rebuilt, only the algebraic content of the identity.
A numerical probe script verifies the identity on random small instances.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.EffectiveFieldIdentity

open scoped BigOperators

/-- A bit as a complex number. -/
def bt (b : Bool) : ℂ := if b then 1 else 0

/-- A bit as a real number. -/
def br (b : Bool) : ℝ := if b then 1 else 0

@[simp] lemma bt_false : bt false = 0 := rfl
@[simp] lemma bt_true : bt true = 1 := rfl
@[simp] lemma br_false : br false = 0 := rfl
@[simp] lemma br_true : br true = 1 := rfl

lemma bt_eq_br (b : Bool) : bt b = (br b : ℂ) := by cases b <;> simp [bt, br]

/-- The yellow (non-pink) sites. -/
def yellow {n : ℕ} (P : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => i ∉ P

/-- The yellow bias, as a complex number. -/
noncomputable def yellowBias {n : ℕ} (P : Finset (Fin n)) (k : Fin n → ℝ)
    (z : Fin n → Bool) : ℂ :=
  ∑ i ∈ yellow P, (k i : ℂ) * bt (z i)

/-- The effective-field exponent `Σ_{i∉P} (4x_i - k_i) z_i`, as a complex number. -/
noncomputable def effField {n : ℕ} (P : Finset (Fin n)) (k : Fin n → ℝ) (x z : Fin n → Bool) : ℂ :=
  ∑ i ∈ yellow P, ((4 * br (x i) - k i : ℝ) : ℂ) * bt (z i)

/-- The interaction energy `Σ_{(u,v)∈E} z_u z_v` of a configuration. -/
def interaction {n : ℕ} (E : Finset (Fin n × Fin n)) (z : Fin n → Bool) : ℝ :=
  ∑ e ∈ E, br (z e.1) * br (z e.2)

/-- The bias `Σ_{i∈Y} k_i z_i` of a configuration. -/
def bias {n : ℕ} (Y : Finset (Fin n)) (k : Fin n → ℝ) (z : Fin n → Bool) : ℝ :=
  ∑ i ∈ Y, k i * br (z i)

/-- The `X`-basis readout phase `Σ_i x_i z_i`. -/
def dot {n : ℕ} (x z : Fin n → Bool) : ℝ := ∑ i, br (x i) * br (z i)

/-- The product-state amplitude: pink sites are fixed to `p`, yellow sites carry the phases
`e^{-i k_i π z_i / 4}`. -/
noncomputable def initial {n : ℕ} (P : Finset (Fin n)) (p : Fin n → Bool) (k : Fin n → ℝ)
    (z : Fin n → Bool) : ℂ :=
  (((Real.sqrt (2 ^ (n - P.card)) : ℝ) : ℂ))⁻¹ *
    (if ∀ i ∈ P, z i = p i then 1 else 0) *
      Complex.exp (-(Complex.I * (Real.pi / 4 : ℂ) * yellowBias P k z))

/-- The diagonal `CZ` phase `∏_{e∈E} CZ_e` in the `Z` basis. -/
noncomputable def diagPhase {n : ℕ} (E : Finset (Fin n × Fin n)) (z : Fin n → Bool) : ℂ :=
  Complex.exp (Complex.I * Real.pi * (interaction E z : ℂ))

/-- The `X`-basis readout phase `(-1)^{x·z}`. -/
noncomputable def readoutPhase {n : ℕ} (x z : Fin n → Bool) : ℂ :=
  Complex.exp (Complex.I * Real.pi * (dot x z : ℂ))

/-- The amplitude for the outcome `x` before normalisation by `2^{-n/2}`. -/
noncomputable def ampSum {n : ℕ} (P : Finset (Fin n)) (p : Fin n → Bool) (k : Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) (x : Fin n → Bool) : ℂ :=
  ∑ z, readoutPhase x z * initial P p k z * diagPhase E z

/-- The measurement amplitude `2^{-n/2} Σ_z ...`. -/
noncomputable def amp {n : ℕ} (P : Finset (Fin n)) (p : Fin n → Bool) (k : Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) (x : Fin n → Bool) : ℂ :=
  (((Real.sqrt (2 ^ n) : ℝ) : ℂ))⁻¹ * ampSum P p k E x

/-- The output probability. -/
noncomputable def prob {n : ℕ} (P : Finset (Fin n)) (p : Fin n → Bool) (k : Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) (x : Fin n → Bool) : ℝ :=
  Complex.normSq (amp P p k E x)

/-- The Ising partition function of the effective field `m_i = 4x_i - k_i` on the pink-constrained
configurations. -/
noncomputable def partition {n : ℕ} (P : Finset (Fin n)) (p : Fin n → Bool) (k : Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) (x : Fin n → Bool) : ℂ :=
  ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => ∀ i ∈ P, z i = p i),
    Complex.exp (Complex.I * (Real.pi / 4 : ℂ) * effField P k x z +
      Complex.I * Real.pi * (interaction E z : ℂ))

/-! ### Splitting the sums -/

lemma pink_union_yellow {n : ℕ} (P : Finset (Fin n)) : P ∪ yellow P = Finset.univ := by
  ext i
  by_cases h : i ∈ P <;> simp [yellow, h]

lemma disjoint_pink_yellow {n : ℕ} (P : Finset (Fin n)) : Disjoint P (yellow P) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  simp [yellow] at hj
  exact hj hi

/-- Split a sum into the pink and the yellow sites. -/
lemma sum_split_pink {n : ℕ} (P : Finset (Fin n)) (M : Type*) [AddCommMonoid M]
    (f : Fin n → M) : (∑ i, f i) = (∑ i ∈ P, f i) + (∑ i ∈ yellow P, f i) := by
  rw [← Finset.sum_union (disjoint_pink_yellow P), pink_union_yellow P]

/-- The readout phase splits into a pink part and a yellow part. -/
lemma readoutPhase_split {n : ℕ} (P : Finset (Fin n)) (x z : Fin n → Bool) :
    readoutPhase x z =
      Complex.exp (Complex.I * Real.pi * ((∑ i ∈ P, br (x i) * br (z i) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * Real.pi *
          ((∑ i ∈ yellow P, br (x i) * br (z i) : ℝ) : ℂ)) := by
  unfold readoutPhase dot
  have hdot : (∑ i, br (x i) * br (z i)) =
      (∑ i ∈ P, br (x i) * br (z i)) + (∑ i ∈ yellow P, br (x i) * br (z i)) :=
    sum_split_pink P ℝ (fun i => br (x i) * br (z i))
  rw [hdot, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- On the pink sites a pink-constrained configuration equals `p`. -/
lemma pink_eq {n : ℕ} (P : Finset (Fin n)) (p : Fin n → Bool) (z : Fin n → Bool)
    (hz : ∀ i ∈ P, z i = p i) : ∀ i ∈ P, br (z i) = br (p i) := by
  intro i hi
  rw [hz i hi]

/-- The yellow part of the effective field: `Σ_Y (4x_i - k_i) z_i = 4 Σ_Y x_i z_i - Σ_Y k_i z_i`. -/
lemma effField_eq {n : ℕ} (P : Finset (Fin n)) (k : Fin n → ℝ) (x z : Fin n → Bool) :
    effField P k x z =
      4 * (∑ i ∈ yellow P, (br (x i) : ℂ) * bt (z i)) - yellowBias P k z := by
  unfold effField yellowBias
  have h : (∑ i ∈ yellow P, ((4 * br (x i) - k i : ℝ) : ℂ) * bt (z i)) =
      ∑ i ∈ yellow P, (4 * ((br (x i) : ℂ) * bt (z i)) - (k i : ℂ) * bt (z i)) := by
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- The interaction phase as an exponential. -/
lemma diagPhase_eq {n : ℕ} (E : Finset (Fin n × Fin n)) (z : Fin n → Bool) :
    diagPhase E z = Complex.exp (Complex.I * Real.pi * (interaction E z : ℂ)) := rfl

/-- The yellow sum, cast from `ℝ` to `ℂ`. -/
lemma yellow_sum_cast {n : ℕ} (P : Finset (Fin n)) (x z : Fin n → Bool) :
    ((∑ i ∈ yellow P, br (x i) * br (z i) : ℝ) : ℂ) =
      ∑ i ∈ yellow P, (br (x i) : ℂ) * bt (z i) := by
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [bt_eq_br]
  push_cast
  ring

/-- The yellow bias, as a cast of a real sum. -/
lemma yellowBias_cast {n : ℕ} (P : Finset (Fin n)) (k : Fin n → ℝ) (z : Fin n → Bool) :
    yellowBias P k z = ((∑ i ∈ yellow P, k i * br (z i) : ℝ) : ℂ) := by
  unfold yellowBias
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [bt_eq_br]
  push_cast
  ring

/-- On pink-constrained configurations the pink readout sum only involves `p`. -/
lemma pink_sum_eq {n : ℕ} (P : Finset (Fin n)) (p x z : Fin n → Bool)
    (hz : ∀ i ∈ P, z i = p i) :
    (∑ i ∈ P, br (x i) * br (z i)) = ∑ i ∈ P, br (x i) * br (p i) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [hz i hi]

/-- **The pointwise identity**: the summand of the amplitudes equals the normalisation, the pink
readout phase and the exponent of the effective-field partition function. -/
lemma summand_eq {n : ℕ} (P : Finset (Fin n)) (p : Fin n → Bool) (k : Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) (x z : Fin n → Bool) :
    readoutPhase x z * initial P p k z * diagPhase E z =
      if ∀ i ∈ P, z i = p i then
        ((Real.sqrt (2 ^ (n - P.card)) : ℝ) : ℂ)⁻¹ *
          (Complex.exp (Complex.I * Real.pi *
              (((∑ i ∈ P, br (x i) * br (p i)) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (Real.pi / 4 : ℂ) * effField P k x z +
              Complex.I * Real.pi * (interaction E z : ℂ)))
      else 0 := by
  classical
  by_cases hz : ∀ i ∈ P, z i = p i
  · rw [ite_eq_left hz]
    have hR0 : initial P p k z =
        (((Real.sqrt (2 ^ (n - P.card)) : ℝ) : ℂ))⁻¹ *
          Complex.exp (-(Complex.I * (Real.pi / 4 : ℂ) * yellowBias P k z)) := by
      unfold initial
      rw [ite_eq_left hz]
      ring
    rw [readoutPhase_split, hR0, diagPhase]
    rw [pink_sum_eq P p x z hz]
    set N : ℂ := (((Real.sqrt (2 ^ (n - P.card)) : ℝ) : ℂ))⁻¹ with hN
    set SP : ℂ := Complex.I * Real.pi * (((∑ i ∈ P, br (x i) * br (p i)) : ℝ) : ℂ) with hSP
    set SPr : ℝ := ∑ i ∈ P, br (x i) * br (p i) with hSPr
    set SYr : ℝ := ∑ i ∈ yellow P, br (x i) * br (z i) with hSYr
    set BR : ℝ := ∑ i ∈ yellow P, k i * br (z i) with hBR
    have hSY : Complex.I * Real.pi * ((SYr : ℝ) : ℂ) = Complex.I * Real.pi * ((SYr : ℝ) : ℂ) := rfl
    have hLHS : Complex.exp SP * Complex.exp (Complex.I * Real.pi * ((SYr : ℝ) : ℂ)) *
        (N * Complex.exp (-(Complex.I * (Real.pi / 4 : ℂ) * yellowBias P k z))) *
          Complex.exp (Complex.I * Real.pi * (interaction E z : ℂ)) =
        N * Complex.exp (SP + Complex.I * Real.pi * ((SYr : ℝ) : ℂ) +
          (-(Complex.I * (Real.pi / 4 : ℂ) * yellowBias P k z)) +
            Complex.I * Real.pi * (interaction E z : ℂ)) := by
      calc Complex.exp SP * Complex.exp (Complex.I * Real.pi * ((SYr : ℝ) : ℂ)) *
            (N * Complex.exp (-(Complex.I * (Real.pi / 4 : ℂ) * yellowBias P k z))) *
              Complex.exp (Complex.I * Real.pi * (interaction E z : ℂ))
          = N * (Complex.exp SP * Complex.exp (Complex.I * Real.pi * ((SYr : ℝ) : ℂ)) *
              Complex.exp (-(Complex.I * (Real.pi / 4 : ℂ) * yellowBias P k z)) *
                Complex.exp (Complex.I * Real.pi * (interaction E z : ℂ))) := by ring
        _ = N * Complex.exp (SP + Complex.I * Real.pi * ((SYr : ℝ) : ℂ) +
              (-(Complex.I * (Real.pi / 4 : ℂ) * yellowBias P k z)) +
                Complex.I * Real.pi * (interaction E z : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    rw [hLHS]
    have hRHS : N * (Complex.exp SP * Complex.exp
        (Complex.I * (Real.pi / 4 : ℂ) * effField P k x z +
          Complex.I * Real.pi * (interaction E z : ℂ))) =
        N * Complex.exp (SP + (Complex.I * (Real.pi / 4 : ℂ) * effField P k x z +
          Complex.I * Real.pi * (interaction E z : ℂ))) := by
      rw [← Complex.exp_add]
    rw [hRHS]
    congr 1
    -- the effective field `I(π/4)·eff` equals `Iπ·SY - I(π/4)·bias`
    have hYb : yellowBias P k z = ((BR : ℝ) : ℂ) := yellowBias_cast P k z
    have hYsum : ((SYr : ℝ) : ℂ) = ∑ i ∈ yellow P, (br (x i) : ℂ) * bt (z i) :=
      yellow_sum_cast P x z
    have hF : Complex.I * (Real.pi / 4 : ℂ) * effField P k x z =
        Complex.I * Real.pi * ((SYr : ℝ) : ℂ) -
          Complex.I * (Real.pi / 4 : ℂ) * yellowBias P k z := by
      rw [effField_eq, ← hYsum, hYb]
      ring
    rw [hF]
    ring
  · rw [ite_eq_right hz]
    unfold initial
    rw [ite_eq_right hz]
    ring

/-- **The sum reduction**: the amplitude sum is the normalisation times the pink readout phase
times the effective-field partition function. -/
lemma ampSum_eq {n : ℕ} (P : Finset (Fin n)) (p : Fin n → Bool) (k : Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) (x : Fin n → Bool) :
    ampSum P p k E x =
      (((Real.sqrt (2 ^ (n - P.card)) : ℝ) : ℂ))⁻¹ *
        (Complex.exp (Complex.I * Real.pi *
            (((∑ i ∈ P, br (x i) * br (p i)) : ℝ) : ℂ)) *
          partition P p k E x) := by
  classical
  unfold ampSum partition
  have hterm : ∀ z : Fin n → Bool,
      readoutPhase x z * initial P p k z * diagPhase E z =
        if (∀ i ∈ P, z i = p i) then
          (((Real.sqrt (2 ^ (n - P.card)) : ℝ) : ℂ))⁻¹ *
            (Complex.exp (Complex.I * Real.pi *
                (((∑ i ∈ P, br (x i) * br (p i)) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (Real.pi / 4 : ℂ) * effField P k x z +
                Complex.I * Real.pi * (interaction E z : ℂ)))
        else 0 := by
    intro z
    rw [summand_eq]
  calc (∑ z, readoutPhase x z * initial P p k z * diagPhase E z)
      = ∑ z, (if (∀ i ∈ P, z i = p i) then
          (((Real.sqrt (2 ^ (n - P.card)) : ℝ) : ℂ))⁻¹ *
            (Complex.exp (Complex.I * Real.pi *
                (((∑ i ∈ P, br (x i) * br (p i)) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (Real.pi / 4 : ℂ) * effField P k x z +
                Complex.I * Real.pi * (interaction E z : ℂ)))
        else 0) := Finset.sum_congr rfl fun z _ => hterm z
    _ = ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => ∀ i ∈ P, z i = p i),
          ((((Real.sqrt (2 ^ (n - P.card)) : ℝ) : ℂ))⁻¹ *
            (Complex.exp (Complex.I * Real.pi *
                (((∑ i ∈ P, br (x i) * br (p i)) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (Real.pi / 4 : ℂ) * effField P k x z +
                Complex.I * Real.pi * (interaction E z : ℂ)))) := by
        rw [Finset.sum_filter]
    _ = (((Real.sqrt (2 ^ (n - P.card)) : ℝ) : ℂ))⁻¹ *
          (Complex.exp (Complex.I * Real.pi *
              (((∑ i ∈ P, br (x i) * br (p i)) : ℝ) : ℂ)) *
            ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => ∀ i ∈ P, z i = p i),
              Complex.exp (Complex.I * (Real.pi / 4 : ℂ) * effField P k x z +
                Complex.I * Real.pi * (interaction E z : ℂ))) := by
        rw [← Finset.mul_sum]
        rw [← Finset.mul_sum]

/-! ### The final modulus-squared normalisation -/

/-- The amplitude as `(√2^n)⁻¹` times the reduced amplitude sum. -/
lemma amp_eq {n : ℕ} (P : Finset (Fin n)) (p : Fin n → Bool) (k : Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) (x : Fin n → Bool) :
    amp P p k E x =
      (((Real.sqrt (2 ^ n) : ℝ) : ℂ))⁻¹ *
        ((((Real.sqrt (2 ^ (n - P.card)) : ℝ) : ℂ))⁻¹ *
          (Complex.exp (Complex.I * Real.pi *
              (((∑ i ∈ P, br (x i) * br (p i)) : ℝ) : ℂ)) *
            partition P p k E x)) := by
  unfold amp
  rw [ampSum_eq]

/-- The squared modulus of a purely imaginary exponential is one. -/
lemma normSq_exp_I (θ : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  have h : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
  rw [h, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- The squared modulus of `(√(2^m))⁻¹` is `(2^m)⁻¹`. -/
lemma normSq_inv_sqrt (m : ℕ) :
    Complex.normSq ((((Real.sqrt (2 ^ m) : ℝ) : ℂ))⁻¹) = ((2 ^ m : ℝ))⁻¹ := by
  rw [Complex.normSq_inv, Complex.normSq_ofReal]
  rw [show Real.sqrt ((2 : ℝ) ^ m) * Real.sqrt ((2 : ℝ) ^ m) = (2 : ℝ) ^ m by
    rw [← sq]
    exact Real.sq_sqrt (by positivity)]

/-- The real arithmetic of the two normalisation factors. -/
lemma norm_ratio (n m : ℕ) (hm : m ≤ n) :
    (((2 : ℝ) ^ n)⁻¹) * ((((2 : ℝ) ^ (n - m)))⁻¹) = (2 : ℝ) ^ m / (4 : ℝ) ^ n := by
  rw [pow_sub₀ (2 : ℝ) (by norm_num) hm]
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  rw [h4]
  have h1 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have h2 : ((2 : ℝ) ^ m) ≠ 0 := by positivity
  field_simp

/-- **P9.69, the effective-field identity**: the output probability is `2^{n_P}/4^n` times the
squared modulus of the effective-field partition function. -/
theorem prob_eq {n : ℕ} (P : Finset (Fin n)) (p : Fin n → Bool) (k : Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) (x : Fin n → Bool) :
    prob P p k E x =
      ((2 : ℝ) ^ P.card / (4 : ℝ) ^ n) * Complex.normSq (partition P p k E x) := by
  have hcard : P.card ≤ n := by
    simpa using Finset.card_le_univ P
  unfold prob
  rw [amp_eq, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul]
  rw [normSq_inv_sqrt, normSq_inv_sqrt]
  have hS : Complex.normSq (Complex.exp (Complex.I * Real.pi *
      (((∑ i ∈ P, br (x i) * br (p i)) : ℝ) : ℂ))) = 1 := by
    have h := normSq_exp_I (Real.pi * (∑ i ∈ P, br (x i) * br (p i)))
    have harg : Complex.I * ((Real.pi * (∑ i ∈ P, br (x i) * br (p i)) : ℝ) : ℂ) =
        Complex.I * (Real.pi : ℂ) * (((∑ i ∈ P, br (x i) * br (p i)) : ℝ) : ℂ) := by
      push_cast
      ring
    rwa [harg] at h
  rw [hS, one_mul]
  have hratio := norm_ratio n P.card hcard
  calc ((((2 : ℝ) ^ n)⁻¹) * (((((2 : ℝ) ^ (n - P.card))⁻¹)) *
        Complex.normSq (partition P p k E x)))
      = ((((2 : ℝ) ^ n)⁻¹) * (((2 : ℝ) ^ (n - P.card))⁻¹)) *
          Complex.normSq (partition P p k E x) := by ring
    _ = ((2 : ℝ) ^ P.card / (4 : ℝ) ^ n) * Complex.normSq (partition P p k E x) := by
        rw [hratio]

end QuantumComplexityTheory.Shallow2DBoundary.EffectiveFieldIdentity
