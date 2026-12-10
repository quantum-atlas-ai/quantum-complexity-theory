import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.CollisionAdditive

set_option autoImplicit false

/-!

# `L9.56`: collision lower bound `2^{-n}` for product marginals, with equality iff uniform

This file formalizes the single inventory row `L9.56` (source document P21 B2, quoted
in v20 §9.27.4).  For a family of **binary** one-site distributions
`q : Fin n → Bool → ℝ` with `q i false + q i true = 1`, the product distribution

  `productDist q x = ∏ i, q i (x i)`

satisfies

  `collision (productDist q) = ∏ i, (q i false ^ 2 + q i true ^ 2) ≥ (1 / 2) ^ n`,

and equality holds if and only if every block is uniform (`q i false = 1 / 2`
for all `i`; then also `q i true = 1 / 2` by normalization).

The proof is the source's:

1. expand the collision sum of the product into a product of per-block sums
   (`Fintype.prod_sum` + `Finset.prod_pow`);
2. use the one-block bound `q0 ^ 2 + q1 ^ 2 ≥ 1 / 2`, which follows from
   `(q0 - q1) ^ 2 ≥ 0` together with `q0 + q1 = 1`;
3. multiply the per-block bounds and read off `(1/2) ^ n`;
4. for equality, multiply the per-block lower bounds by `2 ^ n` and show that a
   product of factors each at least `1` equals `1` only if every factor is `1`
   (`prod_eq_one_of_one_le`).

Scope: only binary blocks and only the collision lower bound stated in `L9.56`.
It says nothing about non-binary alphabets, the relative-error bookkeeping
`η_j = 2^{ℓ_j} Z(q_j)`, the patching corollary `C9.57`, or any
concentration / anti-concentration inequality.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-- The product distribution of a family of binary one-site distributions
`q : Fin n → Bool → ℝ`. -/
def productDist {n : ℕ} (q : Fin n → Bool → ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i, q i (x i)

/-- The collision probability of a product distribution factors into the product
of the one-site collision probabilities. -/
theorem collision_productDist {n : ℕ} (q : Fin n → Bool → ℝ) :
    collision (productDist q) = ∏ i, (q i false ^ 2 + q i true ^ 2) := by
  unfold collision productDist
  calc
    ∑ x : Fin n → Bool, (∏ i, q i (x i)) ^ 2
        = ∑ x : Fin n → Bool, ∏ i, (q i (x i)) ^ 2 :=
          Finset.sum_congr rfl (fun x _ => (Finset.prod_pow (Finset.univ : Finset (Fin n)) 2
            (fun i => q i (x i))).symm)
    _ = ∏ i, ∑ b : Bool, (q i b) ^ 2 :=
          (Fintype.prod_sum (fun i b => (q i b) ^ 2)).symm
    _ = ∏ i, (q i false ^ 2 + q i true ^ 2) := by
          refine Finset.prod_congr rfl (fun i _ => ?_)
          rw [Fintype.sum_bool, add_comm]

/-- One-block lower bound: a binary distribution has collision probability at
least `1 / 2`. -/
theorem block_collision_ge_half {q0 q1 : ℝ} (h0 : 0 ≤ q0) (h1 : 0 ≤ q1)
    (hsum : q0 + q1 = 1) : 1 / 2 ≤ q0 ^ 2 + q1 ^ 2 := by
  nlinarith [sq_nonneg (q0 - q1)]

/-- One-block equality characterisation: the collision probability of a binary
distribution equals `1 / 2` exactly when the distribution is uniform. -/
theorem block_collision_eq_half_iff {q0 q1 : ℝ} (h0 : 0 ≤ q0) (h1 : 0 ≤ q1)
    (hsum : q0 + q1 = 1) : q0 ^ 2 + q1 ^ 2 = 1 / 2 ↔ q0 = 1 / 2 := by
  constructor
  · intro h
    have hsq : (q0 - q1) ^ 2 = 0 := by nlinarith [sq_nonneg (q0 - q1)]
    have hdiff : q0 - q1 = 0 := by
      simpa using (pow_eq_zero_iff (n := 2) (by norm_num)).mp hsq
    linarith
  · intro h
    nlinarith

/-- If every factor of a finite product of reals is at least `1`, the product is
`1` only when every factor is `1`. -/
theorem prod_eq_one_of_one_le {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ}
    (h1 : ∀ i ∈ s, 1 ≤ f i) (h : (∏ i ∈ s, f i) = 1) : ∀ i ∈ s, f i = 1 := by
  induction s using Finset.induction_on with
  | empty => intro i hi; exact absurd hi (Finset.notMem_empty i)
  | insert a s ha ih =>
      intro i hi
      rw [Finset.prod_insert ha] at h
      have hfa : 1 ≤ f a := h1 a (Finset.mem_insert_self a s)
      have hs1 : ∀ i ∈ s, 1 ≤ f i := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
      have hP : 1 ≤ ∏ i ∈ s, f i := by
        have := Finset.prod_le_prod₀ (s := s) (f := fun _ => (1 : ℝ)) (g := f)
          (fun i _ => by norm_num) hs1
        simpa using this
      have hfa1 : f a = 1 := by nlinarith
      have hP1 : (∏ i ∈ s, f i) = 1 := by nlinarith
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hfa1
      · exact ih hs1 hP1 i hi

/-- `L9.56` (source P21 B2): the collision probability of a product of binary
distributions is at least `(1 / 2) ^ n`. -/
theorem collision_product_ge_inv_pow_two {n : ℕ} (q : Fin n → Bool → ℝ)
    (h0 : ∀ i b, 0 ≤ q i b) (hsum : ∀ i, q i false + q i true = 1) :
    collision (productDist q) ≥ (1 / 2 : ℝ) ^ n := by
  rw [collision_productDist]
  have hb : ∀ i, (1 / 2 : ℝ) ≤ q i false ^ 2 + q i true ^ 2 :=
    fun i => block_collision_ge_half (h0 i false) (h0 i true) (hsum i)
  calc
    ∏ i, (q i false ^ 2 + q i true ^ 2) ≥ ∏ _i : Fin n, (1 / 2 : ℝ) :=
      Finset.prod_le_prod₀ (fun i _ => by norm_num) (fun i _ => hb i)
    _ = (1 / 2 : ℝ) ^ n := by simp

/-- `L9.56` equality case (source P21 B2): the collision probability of a
product of binary distributions equals `(1 / 2) ^ n` if and only if every block
is uniform.  (The companion statement `q i true = 1 / 2` follows from
normalization.) -/
theorem collision_product_eq_inv_pow_two_iff {n : ℕ} (q : Fin n → Bool → ℝ)
    (h0 : ∀ i b, 0 ≤ q i b) (hsum : ∀ i, q i false + q i true = 1) :
    collision (productDist q) = (1 / 2 : ℝ) ^ n ↔ ∀ i, q i false = 1 / 2 := by
  rw [collision_productDist]
  have hb : ∀ i, (1 / 2 : ℝ) ≤ q i false ^ 2 + q i true ^ 2 :=
    fun i => block_collision_ge_half (h0 i false) (h0 i true) (hsum i)
  constructor
  · intro h
    have hc : ∏ i, 2 * (q i false ^ 2 + q i true ^ 2) = 1 := by
      rw [Finset.prod_mul_distrib]
      have h2 : ∏ _i : Fin n, (2 : ℝ) = 2 ^ n := by simp
      rw [h2, h]
      rw [← mul_pow]
      norm_num
    have hone : ∀ i, 2 * (q i false ^ 2 + q i true ^ 2) = 1 := by
      simpa using prod_eq_one_of_one_le (s := Finset.univ)
        (f := fun i => 2 * (q i false ^ 2 + q i true ^ 2))
        (fun i _ => by linarith [hb i]) hc
    intro i
    have hblk : q i false ^ 2 + q i true ^ 2 = 1 / 2 := by linarith [hone i]
    exact (block_collision_eq_half_iff (h0 i false) (h0 i true) (hsum i)).mp hblk
  · intro hq
    calc
      ∏ i, (q i false ^ 2 + q i true ^ 2) = ∏ _i : Fin n, (1 / 2 : ℝ) :=
        Finset.prod_congr rfl (fun i _ =>
          (block_collision_eq_half_iff (h0 i false) (h0 i true) (hsum i)).mpr (hq i))
      _ = (1 / 2 : ℝ) ^ n := by simp

end

end QuantumComplexityTheory.Shallow2DBoundary
