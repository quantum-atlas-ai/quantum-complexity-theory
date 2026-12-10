/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.DeltaStar
import Mathlib.LinearAlgebra.Matrix.Kronecker

set_option autoImplicit false

/-!

# The parity-coset distribution: a counterexample with no gap (`P20-4`)

The source (`DELTA-PROOF-P20.md`, Proposition P20-4) takes the parity-coset (even-parity)
distribution `p(x) = 2^{-(n-1)} [⊕ x_i = 0]` and shows that it has no `δ_*` gap: for
`1 ≤ l ≤ n - 1`, `δ_*(l) = ln 2`. The reason is that `I_p(A : C | B)` is `ln 2` whenever
`A ∪ B ∪ C` is the whole chain and `0` otherwise, while every two-point correlation vanishes.

The engine is one identity: a signed sum over all bit functions factors site by site,
`(∑ c, (-1)^(w₀ + ∑ r, f r (c r))) = (-1)^w₀ * ∏ r, (1 + (-1)^(f r true))`
(`sum_sign_weight`), so it vanishes as soon as one site has odd `f r true`. Taking the
indicator of "even" as `(1 + (-1)^w) / 2` gives that exactly half of the strings are even.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators Matrix

noncomputable section

/-! ### Signed sums over all bit functions -/

/-- The sign `(-1) ^ w` depends only on the parity of `w`. -/
lemma neg_one_pow_parity (w : ℕ) : (-1 : ℝ) ^ w = if w % 2 = 0 then 1 else -1 := by
  have hdm := Nat.div_add_mod w 2
  rcases Nat.mod_two_eq_zero_or_one w with h | h
  · rw [ite_eq_left h]
    have hw : w = 2 * (w / 2) := by omega
    rw [hw, pow_mul]
    norm_num
  · rw [ite_eq_right (fun h0 => by omega)]
    have hw : w = 2 * (w / 2) + 1 := by omega
    rw [hw, pow_add, pow_mul]
    norm_num

/-- **A signed sum over all bit functions factors site by site.** -/
lemma sum_sign_weight {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Bool → ℕ)
    (hf : ∀ r, f r false = 0) (w₀ : ℕ) :
    (∑ c : ι → Bool, (-1 : ℝ) ^ (w₀ + ∑ r, f r (c r))) =
      (-1) ^ w₀ * ∏ r, (1 + (-1) ^ (f r true)) := by
  have h1 : ∀ c : ι → Bool, (-1 : ℝ) ^ (w₀ + ∑ r, f r (c r)) =
      (-1) ^ w₀ * ∏ r, (-1 : ℝ) ^ (f r (c r)) := by
    intro c
    rw [pow_add, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_congr rfl (fun c _ => h1 c), ← Finset.mul_sum,
    ← Fintype.prod_sum (ι := ι) (κ := fun _ => Bool) (R := ℝ) (fun r b => (-1 : ℝ) ^ f r b)]
  refine congrArg _ (Finset.prod_congr rfl fun r _ => ?_)
  simp [hf r]
  ring

/-- The signed sum vanishes as soon as one site has odd `f r true`. -/
lemma sum_sign_weight_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Bool → ℕ)
    (hf : ∀ r, f r false = 0) {q : ι} (hodd : f q true % 2 = 1) (w₀ : ℕ) :
    (∑ c : ι → Bool, (-1 : ℝ) ^ (w₀ + ∑ r, f r (c r))) = 0 := by
  rw [sum_sign_weight f hf w₀]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ q) ?_)
  rw [neg_one_pow_parity, ite_eq_right (fun h => by omega)]
  ring

/-- The indicator of "even" is half of `1 + sign`. -/
lemma indicator_even_eq (w : ℕ) :
    (if w % 2 = 0 then (1 : ℝ) else 0) = (1 + (-1 : ℝ) ^ w) / 2 := by
  rw [neg_one_pow_parity]
  split_ifs <;> ring

/-- **Exactly half of the bit functions give an even value** when some site has odd `f q true`. -/
lemma sum_indicator_even {ι : Type*} [Fintype ι] [DecidableEq ι] (hne : Nonempty ι)
    (f : ι → Bool → ℕ) (hf : ∀ r, f r false = 0) (w₀ : ℕ) (hodd : ∃ q, f q true % 2 = 1) :
    (∑ c : ι → Bool, (if (w₀ + ∑ r, f r (c r)) % 2 = 0 then (1 : ℝ) else 0))
      = ((2 ^ (Fintype.card ι - 1) : ℕ) : ℝ) := by
  obtain ⟨q, hodd⟩ := hodd
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr hne
  have hcardf : Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by
    rw [Fintype.card_fun]
    simp
  rw [Finset.sum_congr rfl (fun c _ => indicator_even_eq _), ← Finset.sum_div,
    Finset.sum_add_distrib, sum_sign_weight_eq_zero f hf hodd w₀, add_zero, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, hcardf, mul_one]
  have hc : Fintype.card ι = (Fintype.card ι - 1) + 1 := by omega
  rw [hc, pow_add]
  push_cast
  have h2 : (2 : ℝ) ^ (Fintype.card ι - 1) ≠ 0 := by positivity
  field_simp

/-- The same without the shift. -/
lemma sum_indicator_even_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (hne : Nonempty ι)
    (f : ι → Bool → ℕ) (hf : ∀ r, f r false = 0) (hodd : ∃ q, f q true % 2 = 1) :
    (∑ c : ι → Bool, (if (∑ r, f r (c r)) % 2 = 0 then (1 : ℝ) else 0))
      = ((2 ^ (Fintype.card ι - 1) : ℕ) : ℝ) := by
  have h := sum_indicator_even hne f hf 0 hodd
  simp only [Nat.zero_add] at h
  exact h

/-- A signed sum over all strings with site weights `m` vanishes when some site has odd weight. -/
lemma sum_sign_vanish {n : ℕ} (m : Fin n → ℕ) (w₀ : ℕ) {q : Fin n} (hq : m q % 2 = 1) :
    (∑ x : BitString n, (-1 : ℝ) ^ (w₀ + ∑ r, (x r).toNat * m r)) = 0 := by
  have hodd : (fun (b : Bool) => (b : Bool).toNat * m q) true % 2 = 1 := by simpa using hq
  exact sum_sign_weight_eq_zero (fun (_r : Fin n) (b : Bool) => (b : Bool).toNat * m _r)
    (fun _ => by simp) hodd w₀

/-! ### The parity-coset distribution -/

/-- The Hamming weight of a bit string. -/
def weight {n : ℕ} (x : BitString n) : ℕ := ∑ i, (x i).toNat

/-- **The parity-coset distribution**: uniform on the strings of even weight (for `n ≥ 1`). -/
noncomputable def parityProb {n : ℕ} [NeZero n] : Prob n :=
  fun x => if weight x % 2 = 0 then ((2 : ℝ) ^ (n - 1))⁻¹ else 0

lemma parityProb_apply {n : ℕ} [NeZero n] (x : BitString n) :
    parityProb (n := n) x = (if weight x % 2 = 0 then (1 : ℝ) else 0) * ((2 : ℝ) ^ (n - 1))⁻¹ := by
  unfold parityProb
  split_ifs <;> ring

/-- **Half of all strings have even weight.** -/
lemma sum_indicator_weight {n : ℕ} [NeZero n] :
    (∑ x : BitString n, (if weight x % 2 = 0 then (1 : ℝ) else 0))
      = ((2 ^ (n - 1) : ℕ) : ℝ) := by
  have h := sum_indicator_even_zero (ι := Fin n) inferInstance
    (fun (_ : Fin n) (b : Bool) => (b : Bool).toNat)
    (fun _ => rfl) (⟨0, by simp⟩)
  rw [Fintype.card_fin] at h
  exact h

lemma sum_parityProb {n : ℕ} [NeZero n] : ∑ x : BitString n, parityProb (n := n) x = 1 := by
  rw [Finset.sum_congr rfl (fun x _ => parityProb_apply x), ← Finset.sum_mul, sum_indicator_weight]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- The weight of a glued string splits into the two sides of the cut. -/
lemma weight_glueBits {n : ℕ} (S : Finset (Fin n)) (a : ↥S → Bool) (c : ComplAssign S) :
    weight (glueBits S a c) =
      (∑ q : ↥S, (a q).toNat) +
        ∑ q : ↥(Finset.univ.filter (fun i : Fin n => i ∉ S)), (c q).toNat := by
  unfold weight
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ) (fun i => i ∈ S)
    (fun i => (glueBits S a c i).toNat)]
  have hfilter : Finset.univ.filter (fun i => i ∈ S) = S := by
    ext i
    simp
  rw [hfilter, ← Finset.sum_attach S (fun x => (glueBits S a c x).toNat), Finset.attach_eq_univ,
    ← Finset.sum_attach (Finset.univ.filter (fun i : Fin n => i ∉ S))
      (fun x => (glueBits S a c x).toNat), Finset.attach_eq_univ]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ => ?_)
    (Finset.sum_congr rfl fun q _ => ?_)
  · rw [glueBits, dite_eq_left q.2]
  · rw [glueBits, dite_eq_right (Finset.mem_filter.mp q.2).2]

/-- **Marginals of the parity-coset distribution on proper subsets are uniform.** -/
lemma marginal_parityProb {n : ℕ} [NeZero n] (S : Finset (Fin n)) (hS : S ≠ Finset.univ)
    (a : ↥S → Bool) :
    marginal (parityProb (n := n)) S a = ((2 : ℝ) ^ S.card)⁻¹ := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin n, i ∉ S := by
    by_contra h
    refine hS (Finset.ext fun j => ⟨fun _ => Finset.mem_univ j, fun _ => ?_⟩)
    exact Classical.byContradiction fun hj => h ⟨j, by simpa using hj⟩
  have himem : i ∈ Finset.univ.filter (fun i : Fin n => i ∉ S) := by simpa using hi
  have hne0 : Nonempty ↥(Finset.univ.filter (fun i : Fin n => i ∉ S)) := ⟨⟨i, himem⟩⟩
  have hcard : (Finset.univ.filter (fun i : Fin n => i ∉ S)).card = n - S.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin n => i ∈ S)
    have hf1 : (Finset.univ.filter (fun i : Fin n => i ∈ S)) = S := by
      ext i
      simp
    rw [hf1, Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hle : S.card ≤ n - 1 := by
    have : 1 ≤ (Finset.univ.filter (fun i : Fin n => i ∉ S)).card :=
      Finset.card_pos.mpr ⟨i, himem⟩
    omega
  unfold marginal
  rw [Finset.sum_congr rfl (fun c _ => by rw [parityProb_apply _, weight_glueBits]), ← Finset.sum_mul]
  have hind := sum_indicator_even hne0
    (fun (_ : ↥(Finset.univ.filter (fun i : Fin n => i ∉ S))) (b : Bool) => (b : Bool).toNat)
    (fun _ => rfl) (∑ q : ↥S, (a q).toNat) ⟨⟨i, himem⟩, by simp⟩
  beta_reduce at hind
  rw [hind, Fintype.card_coe, hcard]
  push_cast
  have hpow : (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ (n - S.card - 1) * (2 : ℝ) ^ S.card := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  have h2 : (2 : ℝ) ^ (n - S.card - 1) ≠ 0 := by positivity
  have h3 : (2 : ℝ) ^ S.card ≠ 0 := by positivity
  field_simp

/-- `Fintype.card (↥S → Bool) = 2 ^ |S|`. -/
lemma card_bool_fun {n : ℕ} (S : Finset (Fin n)) : Fintype.card (↥S → Bool) = 2 ^ S.card := by
  rw [Fintype.card_fun]
  simp

/-- The entropy of the uniform distribution on `2 ^ k` points, in nats. -/
lemma shannonEntropy_uniform {α : Type*} [Fintype α] {k : ℕ} (h : Fintype.card α = 2 ^ k) :
    shannonEntropy (fun _ : α => ((2 : ℝ) ^ k)⁻¹) = k * Real.log 2 := by
  unfold shannonEntropy
  have hlog : Real.log (((2 : ℝ) ^ k)⁻¹) = -(k * Real.log 2) := by
    rw [Real.log_inv, Real.log_pow]
  have hcard : (Fintype.card α : ℝ) = (2 : ℝ) ^ k := by rw [h]; norm_num
  rw [Finset.sum_const, nsmul_eq_mul, hlog, Finset.card_univ, hcard, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]
  ring

/-- **The entropy of the parity-coset distribution on a proper subset** is `|S| ln 2`. -/
lemma regionEntropy_parityProb {n : ℕ} [NeZero n] (S : Finset (Fin n)) (hS : S ≠ Finset.univ) :
    regionEntropy (parityProb (n := n)) S = S.card * Real.log 2 := by
  unfold regionEntropy
  rw [funext (marginal_parityProb S hS), shannonEntropy_uniform (card_bool_fun S)]

/-- **The entropy of the parity-coset distribution on the whole chain** is `(n - 1) ln 2`. -/
lemma regionEntropy_parityProb_univ {n : ℕ} [NeZero n] :
    regionEntropy (parityProb (n := n)) Finset.univ = (n - 1) * Real.log 2 := by
  unfold regionEntropy shannonEntropy
  rw [Fintype.sum_equiv (univBitStringEquiv n)
    (fun a => marginal (parityProb (n := n)) Finset.univ a *
      Real.log (marginal (parityProb (n := n)) Finset.univ a))
    (fun x => parityProb (n := n) x * Real.log (parityProb (n := n) x))
    (fun _ => by rw [marginal_univ])]
  have hlog : Real.log (((2 : ℝ) ^ (n - 1))⁻¹) = -((n - 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [Real.log_inv, Real.log_pow]
    ring
  have hterm : ∀ x : BitString n, parityProb (n := n) x * Real.log (parityProb (n := n) x) =
      (if weight x % 2 = 0 then (1 : ℝ) else 0) *
        (((2 : ℝ) ^ (n - 1))⁻¹ * -((n - 1 : ℕ) : ℝ) * Real.log 2) := by
    intro x
    rw [parityProb_apply]
    by_cases h : weight x % 2 = 0
    · rw [ite_eq_left h, one_mul, hlog]
      ring
    · simp only [ite_eq_right h, zero_mul]
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.sum_mul, sum_indicator_weight]
  push_cast
  have hinv : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  have hn1 : 1 ≤ n := Nat.pos_of_neZero n
  field_simp
  rw [Nat.cast_sub hn1]
  ring

/-! ### The conditional mutual information and `δ_*` -/

/-- **The conditional mutual information of the parity-coset distribution.** For pairwise
disjoint nonempty `A`, `C`: `ln 2` when `A ∪ B ∪ C` is the whole chain, `0` otherwise. -/
theorem classicalCMI_parityProb {n : ℕ} [NeZero n] {A B C : Finset (Fin n)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA : A.Nonempty) (hC : C.Nonempty) :
    classicalCMI (parityProb (n := n)) A B C =
      if A ∪ B ∪ C = Finset.univ then Real.log 2 else 0 := by
  have hn1 : 1 ≤ n := Nat.pos_of_neZero n
  have hABne : A ∪ B ≠ Finset.univ := by
    intro h
    obtain ⟨c, hc⟩ := hC
    have hmem : c ∈ A ∪ B := by rw [h]; exact Finset.mem_univ c
    rcases Finset.mem_union.mp hmem with h' | h'
    · exact Finset.disjoint_left.mp hAC h' hc
    · exact Finset.disjoint_right.mp hBC hc h'
  have hBCne : B ∪ C ≠ Finset.univ := by
    intro h
    obtain ⟨a, ha⟩ := hA
    have hmem : a ∈ B ∪ C := by rw [h]; exact Finset.mem_univ a
    rcases Finset.mem_union.mp hmem with h' | h'
    · exact Finset.disjoint_left.mp hAB ha h'
    · exact Finset.disjoint_left.mp hAC ha h'
  have hBne : B ≠ Finset.univ := by
    intro h
    obtain ⟨a, ha⟩ := hA
    have hmem : a ∈ B := by rw [h]; exact Finset.mem_univ a
    exact Finset.disjoint_left.mp hAB ha hmem
  have hdisj : Disjoint A (B ∪ C) := Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩
  have hcard3 : (A ∪ B ∪ C).card = A.card + B.card + C.card := by
    rw [Finset.union_assoc, Finset.card_union_of_disjoint hdisj,
      Finset.card_union_of_disjoint hBC, Nat.add_assoc]
  unfold classicalCMI
  by_cases hD : A ∪ B ∪ C = Finset.univ
  · have hun : A.card + B.card + C.card = n := by
      rw [← hcard3, hD, Finset.card_univ, Fintype.card_fin]
    have hR : (n : ℝ) = (A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ) := by
      have h := congrArg (fun k : ℕ => (k : ℝ)) hun
      push_cast at h
      exact h.symm
    rw [ite_eq_left hD, hD, regionEntropy_parityProb _ hABne, regionEntropy_parityProb _ hBCne,
      regionEntropy_parityProb _ hBne, regionEntropy_parityProb_univ,
      Finset.card_union_of_disjoint hAB, Finset.card_union_of_disjoint hBC, hR]
    push_cast
    ring
  · rw [ite_eq_right hD, regionEntropy_parityProb _ hABne, regionEntropy_parityProb _ hBCne,
      regionEntropy_parityProb _ hBne, regionEntropy_parityProb _ hD,
      Finset.card_union_of_disjoint hAB, Finset.card_union_of_disjoint hBC, hcard3]
    push_cast
    ring

/-- The graph distance on the chain. -/
def chainDist {n : ℕ} (i j : Fin n) : ℕ :=
  if (i : ℕ) ≤ (j : ℕ) then (j : ℕ) - (i : ℕ) else (i : ℕ) - (j : ℕ)

/-- **`δ_*(l) = ln 2` for `1 ≤ l ≤ n - 1` on the parity-coset distribution**: there is no gap. -/
theorem deltaStar_parityProb {n : ℕ} [NeZero n] {l : ℕ} (hl1 : 1 ≤ l) (hl : l ≤ n - 1) :
    deltaStar (parityProb (n := n)) chainDist l = Real.log 2 := by
  have hn : l < n := by have := Nat.ne_of_gt (Nat.pos_of_neZero n); omega
  have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  apply le_antisymm
  · refine deltaStar_le_of_forall_le _ _ _ hlog ?_
    intro A B C hcand
    obtain ⟨hAB, hAC, hBC, hdist⟩ := hcand
    have hA : A.Nonempty := by
      rcases A.eq_empty_or_nonempty with h | h
      · rw [h, distInf_empty_left] at hdist
        omega
      · exact h
    have hC : C.Nonempty := by
      rcases C.eq_empty_or_nonempty with h | h
      · rw [h, distInf_empty_right] at hdist
        omega
      · exact h
    rw [classicalCMI_parityProb hAB hAC hBC hA hC]
    split_ifs
    · exact le_rfl
    · exact hlog
  · -- the two sites at distance `l`, everything else in `B`
    set c : Fin n := ⟨l, hn⟩ with hc
    have hc0 : c ≠ 0 := by
      intro h
      have h0 := congrArg (fun i : Fin n => (i : ℕ)) h
      simp only [hc, Fin.val_mk, Fin.val_zero] at h0
      omega
    set B : Finset (Fin n) := Finset.univ \ ({0} ∪ {c}) with hB
    have h1 : Disjoint ({0} : Finset (Fin n)) B := by
      rw [Finset.disjoint_singleton_left]
      simp only [hB, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_univ,
        not_or, true_and]
      tauto
    have h3 : Disjoint B ({c} : Finset (Fin n)) := by
      rw [Finset.disjoint_singleton_right]
      simp only [hB, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_univ,
        not_or, true_and]
      tauto
    have hunion : ({0} ∪ B ∪ {c}) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton, hB,
        Finset.mem_sdiff, Finset.mem_univ, true_and, not_or]
      tauto
    have key : (({0} : Finset (Fin n)), B, {c}) ∈ candidates n chainDist l := by
      rw [mem_candidates]
      refine ⟨h1, Finset.disjoint_singleton.mpr (Ne.symm hc0), h3, ?_⟩
      have hdist0 : distInf chainDist ({0} : Finset (Fin n)) {c} = l := by
        simp [distInf, chainDist, hc]
      rw [hdist0]
    have hval := le_deltaStar_of_mem (parityProb (n := n)) chainDist l _ key
    simp only [] at hval
    have hcmi : classicalCMI (parityProb (n := n)) ({0} : Finset (Fin n)) B {c} = Real.log 2 := by
      rw [classicalCMI_parityProb h1 (Finset.disjoint_singleton.mpr (Ne.symm hc0)) h3
        ⟨0, by simp⟩ ⟨c, by simp⟩, ite_eq_left hunion]
    rw [hcmi] at hval
    exact hval

/-! ### Two-point correlations -/

/-- The two-point correlation of a distribution in the `Z` basis:
`∑ x, p(x) (-1)^{x_i + x_j}`. -/
def zzCorr {n : ℕ} (p : Prob n) (i j : Fin n) : ℝ :=
  ∑ x, p x * (-1 : ℝ) ^ ((x i).toNat + (x j).toNat)

/-- The site weights that pick out `i` and `j`. -/
def siteWeight {n : ℕ} (i j : Fin n) : Fin n → ℕ :=
  fun r => (if r = i then 1 else 0) + (if r = j then 1 else 0)

/-- `(x i) + (x j)` as a weighted weight. -/
lemma sum_mul_siteWeight {n : ℕ} (x : BitString n) (i j : Fin n) :
    (∑ r, (x r).toNat * siteWeight i j r) = (x i).toNat + (x j).toNat := by
  simp only [siteWeight, mul_add, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i (fun r => (x r).toNat),
    Finset.sum_ite_eq' Finset.univ j (fun r => (x r).toNat), ite_eq_left (Finset.mem_univ i),
    ite_eq_left (Finset.mem_univ j)]

/-- A weighted weight with a constant part. -/
lemma sum_mul_weight_add {n : ℕ} (x : BitString n) (k : ℕ) (m : Fin n → ℕ) :
    (∑ r, (x r).toNat * (k + m r)) = k * weight x + ∑ r, (x r).toNat * m r := by
  rw [Finset.sum_congr rfl (fun r _ => by rw [mul_add, mul_comm]), Finset.sum_add_distrib, weight,
    ← Finset.mul_sum]

/-- **Every two-point correlation of the parity-coset distribution vanishes** once a third
site exists. -/
theorem zzCorr_parityProb {n : ℕ} [NeZero n] (i j : Fin n) (hij : i ≠ j)
    (hq : ∃ q : Fin n, q ≠ i ∧ q ≠ j) :
    zzCorr (parityProb (n := n)) i j = 0 := by
  obtain ⟨q, hqi, hqj⟩ := hq
  unfold zzCorr
  have step0 : (∑ x, parityProb (n := n) x * (-1 : ℝ) ^ ((x i).toNat + (x j).toNat)) =
      (∑ x, (if weight x % 2 = 0 then (1 : ℝ) else 0) * (-1 : ℝ) ^ ((x i).toNat + (x j).toNat)) *
        ((2 : ℝ) ^ (n - 1))⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [parityProb_apply]
    ring
  rw [step0]
  have e1 : ∀ x : BitString n, (if weight x % 2 = 0 then (1 : ℝ) else 0) *
      (-1 : ℝ) ^ ((x i).toNat + (x j).toNat) =
      ((-1 : ℝ) ^ ((x i).toNat + (x j).toNat) +
        (-1 : ℝ) ^ (weight x + (x i).toNat + (x j).toNat)) / 2 := by
    intro x
    rw [indicator_even_eq (weight x)]
    ring
  rw [Finset.sum_congr rfl (fun x _ => e1 x), ← Finset.sum_div, Finset.sum_add_distrib]
  have S1 : (∑ x : BitString n, (-1 : ℝ) ^ ((x i).toNat + (x j).toNat)) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_)
      (sum_sign_vanish (siteWeight i j) 0 (q := i) ?_)
    · rw [sum_mul_siteWeight]
      simp
    · simp [siteWeight, hij]
  have S2 : (∑ x : BitString n, (-1 : ℝ) ^ (weight x + (x i).toNat + (x j).toNat)) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_)
      (sum_sign_vanish (fun r => 1 + siteWeight i j r) 0 (q := q) ?_)
    · rw [sum_mul_weight_add, one_mul, sum_mul_siteWeight, Nat.add_assoc, Nat.zero_add]
    · simp [siteWeight, hqi, hqj]
  rw [S1, S2, add_zero, zero_div, zero_mul]

/-- **`P9.51`: two-point correlations vanish, yet the conditional mutual information does not.** -/
theorem exists_cmi_ne_zero_of_parityProb {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) :
    ∃ A B C : Finset (Fin n), classicalCMI (parityProb (n := n)) A B C ≠ 0 := by
  set c : Fin n := ⟨n - 1, by omega⟩ with hc
  have hc0 : c ≠ 0 := by
    intro h
    have h0 := congrArg (fun i : Fin n => (i : ℕ)) h
    simp only [hc, Fin.val_mk, Fin.val_zero] at h0
    omega
  refine ⟨{0}, Finset.univ \ ({0} ∪ {c}), {c}, ?_⟩
  have h1 : Disjoint ({0} : Finset (Fin n)) (Finset.univ \ ({0} ∪ {c})) := by
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_univ,
      not_or, true_and]
    tauto
  have h3 : Disjoint (Finset.univ \ ({0} ∪ {c})) ({c} : Finset (Fin n)) := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_univ,
      not_or, true_and]
    tauto
  have hunion : ({0} ∪ (Finset.univ \ ({0} ∪ {c})) ∪ {c}) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff,
      Finset.mem_univ, true_and, not_or]
    tauto
  have hcmi : classicalCMI (parityProb (n := n)) ({0} : Finset (Fin n))
      (Finset.univ \ ({0} ∪ {c})) ({c} : Finset (Fin n)) = Real.log 2 := by
    rw [classicalCMI_parityProb h1 (Finset.disjoint_singleton.mpr (Ne.symm hc0)) h3
      ⟨0, by simp⟩ ⟨c, by simp⟩, ite_eq_left hunion]
  rw [hcmi]
  exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

/-! ### The doubled transfer matrix of the bond-2 amplitude MPS -/

/-- Flipping a two-level index. -/
def flipb : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0

/-- Flipping both factors of a doubled two-level index. -/
def flip : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) := fun i => (flipb i.1, flipb i.2)

lemma flip_flip (i : Fin 2 × Fin 2) : flip (flip i) = i := by
  fin_cases i <;> rfl

lemma flip_ne (i : Fin 2 × Fin 2) : flip i ≠ i := by
  fin_cases i <;> simp [flip, flipb]

/-- The tensors of the bond-2 amplitude MPS: `A(0) = I / √2`, `A(1) = X / √2`. -/
def parityTensor : Bool → Matrix (Fin 2) (Fin 2) ℝ
  | false => (1 / Real.sqrt 2) • 1
  | true => (1 / Real.sqrt 2) • Matrix.of ![![0, 1], ![1, 0]]

/-- The doubled transfer matrix `N(0) + N(1)`, where `N(b) = A(b) ⊗ₖ A(b)`. -/
def parityTransfer : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  kron (parityTensor false) (parityTensor false) + kron (parityTensor true) (parityTensor true)

lemma inv_sqrt_two_sq : ((Real.sqrt 2 : ℝ))⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← pow_two, inv_pow, pow_two, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- **The doubled transfer matrix by entries**: half the identity plus half the flip. -/
lemma parityTransfer_apply (i j : Fin 2 × Fin 2) :
    parityTransfer i j = if j = i ∨ j = flip i then (1 : ℝ) / 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [parityTransfer, parityTensor, Matrix.add_apply, kron_apply, Matrix.smul_apply,
      Matrix.of_apply, flip, flipb, inv_sqrt_two_sq]

/-- **Action of the doubled transfer matrix**: the average of `v` and `v ∘ flip`. -/
lemma parityTransfer_mulVec (v : (Fin 2 × Fin 2) → ℝ) (i : Fin 2 × Fin 2) :
    (parityTransfer *ᵥ v) i = (v i + v (flip i)) / 2 := by
  simp only [Matrix.mulVec, dotProduct, parityTransfer_apply]
  fin_cases i <;> simp [flip, flipb, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

/-- The doubled transfer matrix is a projection. -/
lemma parityTransfer_mul_self : parityTransfer * parityTransfer = parityTransfer := by
  refine Matrix.mulVec_injective (funext fun v => ?_)
  funext i
  rw [← Matrix.mulVec_mulVec, parityTransfer_mulVec, parityTransfer_mulVec, parityTransfer_mulVec,
    flip_flip]
  ring

/-- The doubled transfer matrix has trace `2`. -/
lemma parityTransfer_trace : parityTransfer.trace = 2 := by
  simp [Matrix.trace, parityTransfer_apply]
  norm_num

/-- Four eigenvectors of the doubled transfer matrix, linearly independent. -/
def parityEigen : Fin 4 → ((Fin 2 × Fin 2) → ℝ)
  | 0 => fun i => if i.1 = i.2 then 1 else 0
  | 1 => fun i => if i.1 = i.2 then 0 else 1
  | 2 => fun i => if i.1 = i.2 then (if i.1 = 0 then 1 else -1) else 0
  | 3 => fun i => if i.1 = i.2 then 0 else if i.1 = 0 then 1 else -1

lemma parityEigen_flip (k : Fin 4) (i : Fin 2 × Fin 2) :
    parityEigen k (flip i) = (if k < 2 then 1 else -1) * parityEigen k i := by
  fin_cases k <;> fin_cases i <;> simp [parityEigen, flip, flipb]

/-- **The spectrum of the doubled transfer matrix is `{1, 1, 0, 0}`**: `parityEigen` is a
family of four linearly independent eigenvectors of the four-dimensional space, with
eigenvalues `1, 1, 0, 0`. In particular the second eigenvalue has modulus `1`. -/
theorem parityTransfer_eigen : LinearIndependent ℝ parityEigen ∧
    ∀ k : Fin 4, parityTransfer *ᵥ parityEigen k = (if k < 2 then 1 else 0) • parityEigen k := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h00 := congrFun hg ((0 : Fin 2), (0 : Fin 2))
    have h11 := congrFun hg ((1 : Fin 2), (1 : Fin 2))
    have h01 := congrFun hg ((0 : Fin 2), (1 : Fin 2))
    have h10 := congrFun hg ((1 : Fin 2), (0 : Fin 2))
    simp [parityEigen, Fin.sum_univ_four, Fin.isValue] at h00 h11 h01 h10
    intro k
    fin_cases k
    · show g 0 = 0
      linarith [h00, h11]
    · show g 1 = 0
      linarith [h01, h10]
    · show g 2 = 0
      linarith [h00, h11]
    · show g 3 = 0
      linarith [h01, h10]
  · intro k
    funext i
    rw [parityTransfer_mulVec, parityEigen_flip]
    fin_cases k <;> norm_num [parityEigen, Pi.smul_apply, smul_eq_mul] <;>
      try (split_ifs <;> ring)
end

end QuantumComplexityTheory.Shallow2DBoundary
