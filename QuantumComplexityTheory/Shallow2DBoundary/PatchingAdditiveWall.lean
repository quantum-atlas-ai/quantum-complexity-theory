/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ProductCollisionBound

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The additive wall of a patching certificate: constant-factor AC needs `ε = O(2 ^ (-n))`

Source: `DSTAR-P21.md`, §4.1 (corollary B3) and §4.2 (the quantitative "no free lunch"); inventory label
P21 B3.

**The claim of the source.** By lemma B1 (the item L9.55) the collision probability is transferred from `q` to `p`
only additively, `Z(p) ≤ Z(q) + 4 ε` for `TVD(p, q) ≤ ε`, and by lemma B2 (the item L9.56) a product marginal
has `Z(q) = ∏_j η_j 2 ^ (-n)` with `η_j ≥ 1`. So a certificate "product marginal + TVD `≤ ε`" gives at most
`Z(p) ≤ 2 ^ (-n) ∏_j η_j + 4 ε`. Constant-factor AC means `Z(p) ≤ C Z_H ≈ 2 C 2 ^ (-n)`, which requires
`∏_j η_j + 4 ε 2 ^ n ≤ 2 C`. Since `∏_j η_j ≥ 1` and patching gives `ε` of order `1 / poly` or a constant, the
term `4 ε 2 ^ n` is exponentially large unless `ε = O(2 ^ (-n))`: that is near-exact simulation, not a routine
patching conclusion. In §4.2, patches of area `ℓ²` with `η_j ≤ 1 + δ` give `∏_j η_j ≤ (1 + δ) ^ (n / ℓ²) ≤
exp(δ n / ℓ²)`, so one needs `δ ≲ ℓ² log(2C) / n`: the excess inside a block must tend to zero with `n`.

**What is formalised.** Sites are binary; blocks of several sites are represented by their sites (a block's `η`
is the product of the `η`'s of its sites).
* `collision_productDist_eta` : `Z(q) = 2 ^ (-n) ∏_i η_i` with `η_i = 2 Z(q_i) ≥ 1` (`eta_ge_one`).
* `certificate_bound` (B3) : `Z(p) ≤ 2 ^ (-n) ∏ η_i + 4 ε`.
* `needs_exponential_epsilon` : if the bound supplied by the certificate is at most the AC threshold
  `C · 2 · 2 ^ (-n)` (`acThreshold`, with `Z_H = 2 · 2 ^ (-n)` as in the source), then `ε ≤ C · 2 ^ (-n)`.
* `prod_le_exp` and `delta_le` (§4.2) : `∏_j η_j ≤ (1 + δ) ^ m ≤ exp(δ m)` when `η_j ≤ 1 + δ`, and
  `exp(δ m) ≤ K` forces `δ ≤ log K / m`.

**Not formalised.** The value `Z_H = 2 · 2 ^ (-n)` of the Haar family (taken as in the source), the statement
that patching gives `ε` of order `1 / poly` or a constant (it is about the chain of bounds of P7–P20), and the
reading that this rules out constant-factor AC "at every depth".
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.PatchingAdditiveWall

open scoped _root_.Matrix BigOperators
open QuantumComplexityTheory.Shallow2DBoundary (collision tvd productDist collision_le_add_four_tvd
  collision_productDist)

noncomputable section

variable {n : ℕ}

/-- The per-site excess of a product marginal: `η_i = 2 Z(q_i)`. -/
def eta (q : Fin n → Bool → ℝ) (i : Fin n) : ℝ := 2 * (q i false ^ 2 + q i true ^ 2)

/-- **`η_i ≥ 1`** for a normalised site: `2 (a² + b²) - (a + b)² = (a - b)² ≥ 0`. -/
lemma eta_ge_one (q : Fin n → Bool → ℝ) (hsum : ∀ i, q i false + q i true = 1) (i : Fin n) :
    1 ≤ eta q i := by
  have h1 := hsum i
  have h2 : 0 ≤ (q i false - q i true) ^ 2 := sq_nonneg _
  unfold eta
  nlinarith

/-- **(B2 in the form with `η`)** `Z(q) = 2 ^ (-n) ∏_i η_i`. -/
lemma collision_productDist_eta (q : Fin n → Bool → ℝ) :
    collision (productDist q) = (1 / 2 : ℝ) ^ n * ∏ i, eta q i := by
  rw [collision_productDist]
  have h : ∀ i, q i false ^ 2 + q i true ^ 2 = (1 / 2 : ℝ) * eta q i := by
    intro i
    unfold eta
    ring
  rw [Finset.prod_congr rfl (fun i _ => h i), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- The product distribution is nonnegative when the sites are. -/
lemma productDist_nonneg (q : Fin n → Bool → ℝ) (hq0 : ∀ i b, 0 ≤ q i b) (x : Fin n → Bool) :
    0 ≤ productDist q x :=
  Finset.prod_nonneg fun i _ => hq0 i (x i)

/-- The product distribution is at most one when the sites are normalised. -/
lemma productDist_le_one (q : Fin n → Bool → ℝ) (hq0 : ∀ i b, 0 ≤ q i b)
    (hqsum : ∀ i, q i false + q i true = 1) (x : Fin n → Bool) : productDist q x ≤ 1 := by
  have h2 : productDist q x ≤ ∏ _i : Fin n, (1 : ℝ) := by
    unfold productDist
    refine Finset.prod_le_prod₀ (fun i _ => hq0 i (x i)) fun i _ => ?_
    have h1 := hqsum i
    have ha := hq0 i false
    have hb := hq0 i true
    cases hx : x i
    · have : q i false ≤ 1 := by linarith
      simpa [hx] using this
    · have : q i true ≤ 1 := by linarith
      simpa [hx] using this
  simpa using h2

/-- **Corollary B3.** A certificate "`q` is a product marginal and `TVD(p, q) ≤ ε`" gives at most
`Z(p) ≤ 2 ^ (-n) ∏_i η_i + 4 ε`. -/
theorem certificate_bound (p : (Fin n → Bool) → ℝ) (q : Fin n → Bool → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (hq0 : ∀ i b, 0 ≤ q i b)
    (hqsum : ∀ i, q i false + q i true = 1) {ε : ℝ} (hε : tvd p (productDist q) ≤ ε) :
    collision p ≤ (1 / 2 : ℝ) ^ n * ∏ i, eta q i + 4 * ε := by
  have h := collision_le_add_four_tvd p (productDist q) hp0 hp1 (productDist_nonneg q hq0)
    (productDist_le_one q hq0 hqsum)
  rw [collision_productDist_eta] at h
  linarith

/-- **The threshold of constant-factor AC**: `Z_H = 2 · 2 ^ (-n)` in the source, so AC with factor `C` is
`Z ≤ C · 2 · 2 ^ (-n)`. -/
def acThreshold (n : ℕ) (C : ℝ) : ℝ := C * (2 * (1 / 2 : ℝ) ^ n)

/-- **Constant-factor AC needs `ε = O(2 ^ (-n))`.** If the bound supplied by the certificate is at most the AC
threshold, `2 ^ (-n) ∏ η_i + 4 ε ≤ C · 2 · 2 ^ (-n)`, then `ε ≤ C · 2 ^ (-n)`: the `4 ε` term has to be of
order `2 ^ (-n)`. -/
theorem needs_exponential_epsilon (q : Fin n → Bool → ℝ)
    (hqsum : ∀ i, q i false + q i true = 1) {ε C : ℝ} (hC : 1 ≤ C)
    (hcert : (1 / 2 : ℝ) ^ n * ∏ i, eta q i + 4 * ε ≤ acThreshold n C) : ε ≤ C * (1 / 2 : ℝ) ^ n := by
  have hprod : 1 ≤ ∏ i, eta q i := by
    calc 1 = ∏ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ ∏ i, eta q i := Finset.prod_le_prod₀ (fun i _ => by norm_num) fun i _ => eta_ge_one q hqsum i
  have hz : (0 : ℝ) < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hle : (1 / 2 : ℝ) ^ n * ∏ i, eta q i ≥ (1 / 2 : ℝ) ^ n := by nlinarith
  unfold acThreshold at hcert
  nlinarith [hC, hz, hle]

set_option linter.style.haveILetI false in
/-- **(§4.2)** With `m` blocks of excess at most `1 + δ`: `∏_j η_j ≤ (1 + δ) ^ m ≤ exp(δ m)`. -/
lemma prod_le_exp {ι : Type*} [Fintype ι] {η : ι → ℝ} {δ : ℝ} (h0 : ∀ j, 0 ≤ η j)
    (hη : ∀ j, η j ≤ 1 + δ) :
    ∏ j, η j ≤ Real.exp ((Fintype.card ι : ℝ) * δ) := by
  rcases isEmpty_or_nonempty ι with hne | hne
  · haveI := hne
    simp
  · have hnn : (0 : ℝ) ≤ 1 + δ := by
      exact le_trans (h0 (Classical.arbitrary ι)) (hη (Classical.arbitrary ι))
    have h2 : ∏ j, η j ≤ ∏ _j : ι, (1 + δ) :=
      Finset.prod_le_prod₀ (fun j _ => h0 j) fun j _ => hη j
    have h1 : ∏ _j : ι, (1 + δ) = (1 + δ) ^ Fintype.card ι := by
      rw [Finset.prod_const, Finset.card_univ]
    rw [h1] at h2
    have h3 : ((1 + δ) : ℝ) ^ Fintype.card ι ≤ (Real.exp δ) ^ Fintype.card ι :=
      pow_le_pow_left₀ hnn (by rw [add_comm]; exact Real.add_one_le_exp δ) (Fintype.card ι)
    have h4 : (Real.exp δ) ^ (Fintype.card ι) = Real.exp ((Fintype.card ι : ℝ) * δ) := by
      rw [← Real.exp_nat_mul]
    exact le_trans h2 (le_trans h3 h4.le)
/-- **(§4.2)** `exp(δ m) ≤ K` forces `δ ≤ log K / m` for `m > 0`. -/
lemma delta_le {m : ℕ} {δ K : ℝ} (hm : 0 < m) (hK : 0 < K) (h : Real.exp ((m : ℝ) * δ) ≤ K) :
    δ ≤ Real.log K / (m : ℝ) := by
  have h1 : Real.exp ((m : ℝ) * δ) ≤ Real.exp (Real.log K) := by
    rw [Real.exp_log hK]
    exact h
  have h2 := Real.exp_le_exp.mp h1
  have h3 : δ * (m : ℝ) ≤ Real.log K := by nlinarith [h2]
  exact (le_div_iff₀ (by exact_mod_cast hm)).mpr h3

end

end QuantumComplexityTheory.Shallow2DBoundary.PatchingAdditiveWall
