/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.MPD
import QuantumComplexityTheory.Shallow2DBoundary.ParityCosetNoGap

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.101, a constant-bond MPD with non-decaying `δ_*` (partial)

Source: `DELTA2D2-P29.md` §2.2(b) (inventory: P9.101). The source gives two explicit matrix
product distributions (MPDs) with constant bond whose `δ_*` does not decay: the long-range pair
`p(x) = 2^{-(n-2)} [x_0 = x_{n-1}]` (bond 2) and the uniform-plus-parity mixture (bond 3). Hence
"constant bond + distance" does not imply decay.

**What is formalised.** One explicit constant-bond MPD: the parity-coset distribution
`parityProb` (uniform on even-weight strings) has a bond-`2` MPD representation with `2 × 2` diagonal
site matrices and boundary vectors `((2^n)^{-1}, (2^n)^{-1})`, `(1,1)`; equivalently
`p(x) = 2^{-n} (1 + ∏_i sgn(x_i))`. Combined with the already complete P9.51 result
`deltaStar_parityProb` (`δ_*(l) = ln 2` for `1 ≤ l ≤ n - 1`), this gives a constant-bond MPD whose
`δ_*` is constant — no decay.

**Not formalised.** The source's two specific constructions (the long-range pair and the
uniform-plus-parity mixture) are not reproduced; their `δ_*` values are recorded numerically in the
source. The present example is a related explicit bond-2 MPD (the parity-coset distribution already
used in P9.51). Therefore the item is recorded as **partial**.

The module proves: `sgn`, `paritySite` (the `2 × 2` site matrices), `chain_paritySite` (the ordered
product of the site matrices is diagonal), `mpd_parityProb` (the MPD formula reproduces
`parityProb`), and `constant_bond_no_decay` / `constant_bond_no_decay_summary`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ConstantBondNoDecay

open scoped Matrix BigOperators
open QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-- The sign of a bit: `1` for `false`, `-1` for `true`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

lemma sgn_eq_pow (b : Bool) : sgn b = (-1 : ℝ) ^ b.toNat := by
  cases b <;> simp [sgn]

/-- The `2 × 2` MPD site matrix of the parity distribution at bit `b`: the diagonal matrix
`diag(1, sgn b)`. -/
def paritySite (b : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun k => if (k : ℕ) = 0 then 1 else sgn b

lemma paritySite_diag (b : Bool) (k : Fin 2) :
    paritySite b k k = if (k : ℕ) = 0 then 1 else sgn b := by
  simp [paritySite]

/-- The product over `Fin (n+1)` splits off the last site. -/
lemma prod_succ {n : ℕ} (f : Fin (n + 1) → ℝ) :
    (∏ i : Fin (n + 1), f i) = (∏ i : Fin n, f (Fin.castSucc i)) * f (Fin.last n) :=
  Fin.prod_univ_castSucc f

/-- **The ordered product of the parity site matrices is diagonal**: the `k`-th diagonal entry is
the product of the `k`-th entries of the site matrices. -/
lemma chain_paritySite {n : ℕ} (x : BitString n) :
    chain (fun i => paritySite (x i)) =
      Matrix.diagonal fun k => ∏ i, paritySite (x i) k k := by
  induction n with
  | zero =>
      ext i j
      simp [chain, Matrix.diagonal, Matrix.one_apply]
  | succ n ih =>
      rw [chain_succ_eq]
      rw [show (fun i : Fin n => paritySite (x (Fin.castSucc i))) = fun i => paritySite ((fun i : Fin n => x (Fin.castSucc i)) i) from rfl]
      rw [ih]
      have hsite : paritySite (x (Fin.last n)) =
          Matrix.diagonal (fun k => paritySite (x (Fin.last n)) k k) := by
        unfold paritySite
        ext i j
        simp [Matrix.diagonal]
      rw [hsite, Matrix.diagonal_mul_diagonal]
      congr 1
      funext k
      rw [prod_succ]

/-- The diagonal entries of the MPD chain: the first is `1`, the second is the sign product. -/
lemma chain_paritySite_apply_zero {n : ℕ} (x : BitString n) :
    (∏ i, paritySite (x i) (0 : Fin 2) (0 : Fin 2)) = 1 := by
  apply Finset.prod_eq_one
  intro i _
  simp [paritySite, Matrix.diagonal]

lemma chain_paritySite_apply_one {n : ℕ} (x : BitString n) :
    (∏ i, paritySite (x i) (1 : Fin 2) (1 : Fin 2)) = (-1 : ℝ) ^ weight x := by
  rw [weight]
  have h : ∀ i : Fin n, paritySite (x i) (1 : Fin 2) (1 : Fin 2) = (-1 : ℝ) ^ (x i).toNat := by
    intro i
    rw [paritySite_diag]
    rw [show ((1 : Fin 2) : ℕ) = 1 from rfl]
    simp only [one_ne_zero, ite_false]
    exact sgn_eq_pow (x i)
  calc (∏ i, paritySite (x i) (1 : Fin 2) (1 : Fin 2))
      = ∏ i, (-1 : ℝ) ^ (x i).toNat := Finset.prod_congr rfl fun i _ => h i
    _ = (-1 : ℝ) ^ (∑ i, (x i).toNat) := Finset.prod_pow_eq_pow_sum _ _ _

/-- **The MPD formula reproduces the parity-coset distribution**: with boundary vectors
`(2^n)^{-1}` and `1`, the bond-`2` MPD equals `parityProb`. -/
lemma mpd_parityProb {n : ℕ} [NeZero n] (x : BitString n) :
    mpd (fun _ => ((2 : ℝ) ^ n)⁻¹) (fun _ => (1 : ℝ))
      (fun _ b => paritySite b) x = parityProb (n := n) x := by
  rw [mpd, chain_paritySite]
  have hmv : (Matrix.diagonal (fun k => ∏ i, paritySite (x i) k k)) *ᵥ
      (fun _ => (1 : ℝ)) = fun k => ∏ i, paritySite (x i) k k := by
    funext a
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases a <;> simp [Matrix.diagonal]
  rw [hmv, dotProduct]
  rw [Fin.sum_univ_two]
  have h0 : (∏ i, paritySite (x i) (0 : Fin 2) (0 : Fin 2)) = 1 := chain_paritySite_apply_zero x
  have h1 : (∏ i, paritySite (x i) (1 : Fin 2) (1 : Fin 2)) = (-1 : ℝ) ^ weight x :=
    chain_paritySite_apply_one x
  simp only [h0, h1, mul_one]
  rw [parityProb_apply]
  have hn : 1 ≤ n := Nat.pos_of_neZero n
  rcases Nat.mod_two_eq_zero_or_one (weight x) with h | h
  · rw [ite_eq_left h]
    have hpow : (-1 : ℝ) ^ weight x = 1 := by
      rw [neg_one_pow_parity, ite_eq_left h]
    rw [hpow]
    have h2 : ((2 : ℝ) ^ n) = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [pow_succ]
      ring
    rw [h2]
    field_simp
    norm_num
  · rw [ite_eq_right (by omega : ¬ weight x % 2 = 0)]
    have hpow : (-1 : ℝ) ^ weight x = -1 := by
      rw [neg_one_pow_parity, ite_eq_right (by omega)]
    rw [hpow]
    ring

/-- **P9.101 (partial)**: there is an explicit MPD of bond `2` whose `δ_*` is constant (equal to
`ln 2` for every `1 ≤ l ≤ n - 1`) — constant bond does not imply decay. -/
theorem constant_bond_no_decay {n : ℕ} [NeZero n] :
    ∃ (l r : Fin 2 → ℝ) (M : Fin n → Bool → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ x, mpd l r M x = parityProb (n := n) x) ∧
        (∀ l', 1 ≤ l' → l' ≤ n - 1 →
          deltaStar (parityProb (n := n)) chainDist l' = Real.log 2) :=
  ⟨(fun _ => ((2 : ℝ) ^ n)⁻¹), (fun _ => (1 : ℝ)), (fun _ b => paritySite b),
    fun x => mpd_parityProb x,
    fun _ h1 h2 => deltaStar_parityProb h1 h2⟩

/-- **P9.101, the summary**: the bond-2 MPD representation of the parity-coset distribution plus the
non-decaying `δ_*`. -/
theorem constant_bond_no_decay_summary {n : ℕ} [NeZero n] :
    (∃ (r : Fin 2 → ℝ) (M : Fin n → Bool → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ x, mpd (fun _ => ((2 : ℝ) ^ n)⁻¹) r M x = parityProb (n := n) x)) ∧
      (∀ l', 1 ≤ l' → l' ≤ n - 1 → deltaStar (parityProb (n := n)) chainDist l' = Real.log 2) :=
  ⟨⟨(fun _ => (1 : ℝ)), (fun _ b => paritySite b), fun x => mpd_parityProb x⟩,
    fun _ h1 h2 => deltaStar_parityProb h1 h2⟩

end

end QuantumComplexityTheory.Shallow2DBoundary.ConstantBondNoDecay
