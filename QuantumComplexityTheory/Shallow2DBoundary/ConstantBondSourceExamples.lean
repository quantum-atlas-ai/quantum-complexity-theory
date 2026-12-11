/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ConstantBondNoDecay

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.101: the two constant-bond examples of the source

Source: `DELTA2D2-P29.md` §2.4 (b), "bond 甚至不给衰减".  The source lists two explicit matrix product
distributions on a chain of `n = 10` sites together with their `δ_*(l)`:

* the long-range pair `p(x) = 2^{-(n-2)} [x₀ = x_{n-1}]`, bond `2`, `δ_*(l) = 2 log 2` for every `l`;
* the mixture of half the uniform distribution and half the parity-coset distribution, bond `3`,
  `δ_*(l) = 0.131` for every `l`.

`ConstantBondNoDecay.lean` gives a third example (the parity-coset distribution itself).  This module
formalises the two examples the source names, on a chain of `n ≥ 2` sites with the graph distance
`chainDist`, for every `l ≤ n - 1` (so in particular for `1 ≤ l ≤ n - 1`).

* `pairProb` is the long-range pair distribution, normalised: uniform on the `2^{n-1}` strings with
  `x₀ = x_{n-1}`.  It is a bond-`2` matrix product distribution (`pairSite`, `mpd_pairProb`), and
  `deltaStar_pairProb` gives `δ_*(l) = log 2`.  The conditional mutual information is `log 2` exactly when
  the two sites of the pair are split between `A` and `C`, and `0` otherwise (`classicalCMI_pairProb`).
* `sourcePair` is the vector as the source writes it.  Its total mass is `2`, not `1` (`sum_sourcePair`).
  Its `δ_*(l)` is `2 log 2` (`deltaStar_sourcePair`): the entry of the source's table is the value for
  this un-normalised vector.  The reason is `classicalCMI_const_mul`: for `c > 0`, the mutual information of
  `c` times a probability distribution is `c` times the mutual information of the distribution.  Normalised,
  the value is `log 2`; the qualitative statement (no decay in `l`) is unchanged.
* `mixProb` is the uniform + parity mixture.  It is a bond-`3` matrix product distribution (`mixSite`,
  `mpd_mixProb`), and `deltaStar_mixProb` gives `δ_*(l) = 3/4 · log 3 - log 2`, which is `0.1308…`, the
  `0.131` of the source.  The conditional mutual information is that constant exactly when `A`, `C` are
  nonempty and `A ∪ B ∪ C` is the whole chain, and `0` otherwise (`classicalCMI_mixProb`).

So for both examples of the source: a constant bond and a growing distance do not force `δ_*` to decay.
The summary is `source_examples_no_decay`.

How the values are obtained: the marginal of each distribution on a set `S` of sites is computed from two
counting facts (`sum_indicator_fiber`, `sum_indicator_pair`: half of the bit functions take a prescribed value
at a coordinate, or equal values at two distinct coordinates); the region entropies follow; and the mutual
information `I(A : C | B) = H(A ∪ B) + H(B ∪ C) - H(B) - H(A ∪ B ∪ C)` is read off.  `δ_*` is the maximum over
the candidate triples; the upper bound is the formula just described, the lower bound is attained by the two
end sites in `A` and `C` with everything else in `B` (`endpoints_candidate`).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ConstantBondSourceExamples

open scoped BigOperators Matrix
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.ConstantBondNoDecay

noncomputable section

variable {n : ℕ}

/-! ### Counting bit functions -/

/-- **Half of the bit functions take a given value at a given coordinate.** -/
lemma sum_indicator_fiber {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι) (b : Bool) :
    (∑ a : ι → Bool, (if a q = b then (1 : ℝ) else 0)) = ((2 ^ (Fintype.card ι - 1) : ℕ) : ℝ) := by
  classical
  have hne : Nonempty ι := ⟨q⟩
  set w : ι → Bool → ℕ := fun r b' => (b' : Bool).toNat * (if q = r then 1 else 0) with hw
  have hterm : ∀ a : ι → Bool, (if a q = b then (1 : ℝ) else 0) =
      (if ((if b then 1 else 0) + ∑ r, w r (a r)) % 2 = 0 then (1 : ℝ) else 0) := by
    intro a
    rw [Finset.sum_eq_single q]
    · cases ha : a q <;> cases b <;> simp [w]
    · intro r _ hr
      simp [w, Ne.symm hr]
    · intro hmem
      exact absurd (Finset.mem_univ q) hmem
  rw [Finset.sum_congr rfl (fun a _ => hterm a),
    sum_indicator_even hne w (fun r => by simp [w]) (if b then 1 else 0) ⟨q, by simp [w]⟩]

/-- **Half of the bit functions take equal values at two distinct coordinates.** -/
lemma sum_indicator_pair {ι : Type*} [Fintype ι] [DecidableEq ι] {q₁ q₂ : ι} (hq : q₁ ≠ q₂) :
    (∑ a : ι → Bool, (if a q₁ = a q₂ then (1 : ℝ) else 0)) = ((2 ^ (Fintype.card ι - 1) : ℕ) : ℝ) := by
  classical
  have hne : Nonempty ι := ⟨q₁⟩
  set w : ι → Bool → ℕ :=
    fun r b' => (b' : Bool).toNat * ((if q₁ = r then 1 else 0) + (if q₂ = r then 1 else 0)) with hw
  have hsingle : ∀ (g : ι → ℕ) (q : ι), ∑ r, g r * (if q = r then 1 else 0) = g q := by
    intro g q
    rw [Finset.sum_eq_single q]
    · rw [ite_eq_left rfl]
      exact mul_one _
    · intro r _ hr
      exact mul_eq_zero_of_right _ (ite_eq_right (Ne.symm hr))
    · intro hmem
      exact absurd (Finset.mem_univ q) hmem
  have hsum : ∀ a : ι → Bool, ∑ r, w r (a r) = (a q₁).toNat + (a q₂).toNat := by
    intro a
    have hterm : ∀ r : ι,
        w r (a r) = (a r).toNat * (if q₁ = r then 1 else 0) + (a r).toNat * (if q₂ = r then 1 else 0) := by
      intro r
      rw [hw]
      ring
    rw [Finset.sum_congr rfl (fun r _ => hterm r), Finset.sum_add_distrib, hsingle, hsingle]
  have hterm : ∀ a : ι → Bool, (if a q₁ = a q₂ then (1 : ℝ) else 0) =
      (if (∑ r, w r (a r)) % 2 = 0 then (1 : ℝ) else 0) := by
    intro a
    rw [hsum a]
    cases h1 : a q₁ <;> cases h2 : a q₂ <;> simp
  rw [Finset.sum_congr rfl (fun a _ => hterm a),
    sum_indicator_even_zero hne w (fun r => by simp [w]) ⟨q₁, by simp [w, Ne.symm hq]⟩]

/-- **The entropy of the distribution that is uniform on the assignments satisfying `P`** is `log N`,
where `N` is their number. -/
lemma shannonEntropy_uniformOn {α : Type*} [Fintype α] {P : α → Prop} [DecidablePred P] {N : ℕ}
    (hN : (∑ a, (if P a then (1 : ℝ) else 0)) = (N : ℝ)) (hN0 : 0 < N) :
    shannonEntropy (fun a => if P a then ((N : ℝ))⁻¹ else 0) = Real.log (N : ℝ) := by
  have hterm : ∀ a : α,
      (if P a then ((N : ℝ))⁻¹ else 0) * Real.log (if P a then ((N : ℝ))⁻¹ else 0) =
        (if P a then (1 : ℝ) else 0) * (((N : ℝ))⁻¹ * Real.log ((N : ℝ))⁻¹) := by
    intro a
    by_cases h : P a <;> simp [h]
  unfold shannonEntropy
  rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.sum_mul, hN, Real.log_inv, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast Nat.ne_of_gt hN0), one_mul, neg_neg]

/-- The entropy of the distribution that is uniform on `2 ^ k` assignments satisfying `P`: `k log 2`. -/
lemma shannonEntropy_uniformOn_two_pow {α : Type*} [Fintype α] {P : α → Prop} [DecidablePred P] {k : ℕ}
    (hN : (∑ a, (if P a then (1 : ℝ) else 0)) = ((2 ^ k : ℕ) : ℝ)) :
    shannonEntropy (fun a => if P a then ((2 : ℝ) ^ k)⁻¹ else 0) = k * Real.log 2 := by
  have h := shannonEntropy_uniformOn (P := P) (N := 2 ^ k) hN (pow_pos (by norm_num) k)
  rw [Nat.cast_pow, Real.log_pow] at h
  exact h

/-- **The entropy of `c` times a distribution**: `c H - (total mass) · c log c`. -/
lemma shannonEntropy_const_mul {α : Type*} [Fintype α] (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) {c : ℝ}
    (hc : 0 < c) :
    shannonEntropy (fun a => c * q a) = c * shannonEntropy q - (∑ a, q a) * (c * Real.log c) := by
  unfold shannonEntropy
  have hterm : ∀ a : α,
      (c * q a) * Real.log (c * q a) = c * (q a * Real.log (q a)) + q a * (c * Real.log c) := by
    intro a
    rcases eq_or_lt_of_le (hq a) with h0 | hpos
    · rw [← h0]
      simp
    · rw [Real.log_mul (by linarith) (by linarith)]
      ring
  rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-! ### Assignments on the complement of a set of sites -/

lemma card_complFilter (S : Finset (Fin n)) :
    (Finset.univ.filter (fun q : Fin n => q ∉ S)).card = n - S.card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i : Fin n => i ∈ S)
  have hf1 : (Finset.univ.filter (fun i : Fin n => i ∈ S)) = S := by
    ext i
    simp
  rw [hf1, Finset.card_univ, Fintype.card_fin] at h1
  omega

lemma card_compl_assign (S : Finset (Fin n)) : Sᶜ.card = n - S.card := by
  rw [Finset.card_compl]
  simp

lemma complFilter_eq (S : Finset (Fin n)) : (Finset.univ.filter (fun q : Fin n => q ∉ S)) = Sᶜ := by
  ext q
  simp

/-- The number of assignments on the complement of `S` is `2 ^ |Sᶜ|`. -/
lemma sum_complAssign_const (S : Finset (Fin n)) (t : ℝ) :
    (∑ _c : ComplAssign S, t) = ((2 ^ Sᶜ.card : ℕ) : ℝ) * t := by
  classical
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, card_complFilter,
    Finset.card_compl]
  simp

/-- **A prescribed value on one site of the complement**: half of the assignments. -/
lemma sum_complAssign_fiber (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S) (b : Bool) (t : ℝ) :
    (∑ c : ComplAssign S, (if c ⟨i, mem_complFilter.mpr hi⟩ = b then t else 0)) =
      ((2 ^ (Sᶜ.card - 1) : ℕ) : ℝ) * t := by
  classical
  have hterm : ∀ c : ComplAssign S,
      (if c ⟨i, mem_complFilter.mpr hi⟩ = b then t else 0) =
        t * (if c ⟨i, mem_complFilter.mpr hi⟩ = b then (1 : ℝ) else 0) := by
    intro c
    by_cases h : c ⟨i, mem_complFilter.mpr hi⟩ = b <;> simp [h]
  rw [Finset.sum_congr rfl (fun c _ => hterm c), ← Finset.mul_sum,
    sum_indicator_fiber (ι := ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)))
      ⟨i, mem_complFilter.mpr hi⟩ b,
    Fintype.card_coe, complFilter_eq]
  ring

/-- **Equal values on two distinct sites of the complement**: half of the assignments. -/
lemma sum_complAssign_pair (S : Finset (Fin n)) {i j : Fin n} (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j)
    (t : ℝ) :
    (∑ c : ComplAssign S,
        (if c ⟨i, mem_complFilter.mpr hi⟩ = c ⟨j, mem_complFilter.mpr hj⟩ then t else 0)) =
      ((2 ^ (Sᶜ.card - 1) : ℕ) : ℝ) * t := by
  classical
  have hterm : ∀ c : ComplAssign S,
      (if c ⟨i, mem_complFilter.mpr hi⟩ = c ⟨j, mem_complFilter.mpr hj⟩ then t else 0) =
        t * (if c ⟨i, mem_complFilter.mpr hi⟩ = c ⟨j, mem_complFilter.mpr hj⟩ then (1 : ℝ) else 0) := by
    intro c
    by_cases h : c ⟨i, mem_complFilter.mpr hi⟩ = c ⟨j, mem_complFilter.mpr hj⟩ <;> simp [h]
  have hne : (⟨i, mem_complFilter.mpr hi⟩ : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S))) ≠
      ⟨j, mem_complFilter.mpr hj⟩ := fun h => hij (congrArg Subtype.val h)
  rw [Finset.sum_congr rfl (fun c _ => hterm c), ← Finset.mul_sum,
    sum_indicator_pair (ι := ↥(Finset.univ.filter (fun q : Fin n => q ∉ S))) hne,
    Fintype.card_coe, complFilter_eq]
  ring

/-- The sites of `S` keep the assignment `a`, the others take the assignment `c`. -/
lemma glueBits_of_mem (S : Finset (Fin n)) (a : ↥S → Bool) (c : ComplAssign S) {i : Fin n}
    (hi : i ∈ S) : glueBits S a c i = a ⟨i, hi⟩ := by
  show (if h : i ∈ S then a ⟨i, h⟩ else c ⟨i, mem_complFilter.mpr h⟩) = a ⟨i, hi⟩
  exact dite_eq_left hi

lemma glueBits_of_not_mem (S : Finset (Fin n)) (a : ↥S → Bool) (c : ComplAssign S) {i : Fin n}
    (hi : i ∉ S) : glueBits S a c i = c ⟨i, mem_complFilter.mpr hi⟩ := by
  show (if h : i ∈ S then a ⟨i, h⟩ else c ⟨i, mem_complFilter.mpr h⟩) = c ⟨i, mem_complFilter.mpr hi⟩
  exact dite_eq_right hi

/-- The marginal of `c` times a distribution is `c` times the marginal. -/
lemma marginal_const_mul (p : Prob n) (c : ℝ) (S : Finset (Fin n)) (a : ↥S → Bool) :
    marginal (fun x => c * p x) S a = c * marginal p S a := by
  unfold marginal
  simp only [Finset.mul_sum]

/-- **The mutual information of `c` times a probability distribution is `c` times the mutual information**
(for `c > 0`): the `c log c` terms cancel between the four entropies. -/
lemma classicalCMI_const_mul (p : Prob n) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) {c : ℝ} (hc : 0 < c)
    (A B C : Finset (Fin n)) :
    classicalCMI (fun x => c * p x) A B C = c * classicalCMI p A B C := by
  have hmass : ∀ X : Finset (Fin n), ∑ a : ↥X → Bool, marginal p X a = 1 := by
    intro X
    rw [sum_marginal]
    exact hsum
  have hent : ∀ X : Finset (Fin n),
      shannonEntropy (marginal (fun x => c * p x) X) =
        c * shannonEntropy (marginal p X) - c * Real.log c := by
    intro X
    rw [funext (marginal_const_mul p c X), shannonEntropy_const_mul _ (marginal_nonneg p hp X) hc,
      hmass X, one_mul]
  unfold classicalCMI regionEntropy
  rw [hent, hent, hent, hent]
  ring

/-! ### The long-range pair distribution -/

/-- The last site of a nonempty chain. -/
def lastIdx (n : ℕ) [NeZero n] : Fin n := ⟨n - 1, by have := Nat.pos_of_neZero n; omega⟩

lemma lastIdx_val (n : ℕ) [NeZero n] : (lastIdx n : ℕ) = n - 1 := rfl

lemma lastIdx_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) : lastIdx n ≠ 0 := by
  intro h
  have h0 : (lastIdx n : ℕ) = ((0 : Fin n) : ℕ) := congrArg _ h
  rw [show (lastIdx n : ℕ) = n - 1 from rfl, show ((0 : Fin n) : ℕ) = 0 from rfl] at h0
  omega

/-- `2 ^ a` times the inverse of `2 ^ (c + a)` is the inverse of `2 ^ c`. -/
lemma two_pow_mul_inv (A C : ℕ) : (2 : ℝ) ^ A * ((2 : ℝ) ^ (C + A))⁻¹ = ((2 : ℝ) ^ C)⁻¹ := by
  rw [pow_add, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- **The long-range pair distribution**: uniform on the strings whose first and last bits agree. -/
noncomputable def pairProb (n : ℕ) [NeZero n] : Prob n :=
  fun x => if x 0 = x (lastIdx n) then ((2 : ℝ) ^ (n - 1))⁻¹ else 0

lemma pairProb_apply {n : ℕ} [NeZero n] (x : BitString n) :
    pairProb (n := n) x =
      (if x 0 = x (lastIdx n) then (1 : ℝ) else 0) * ((2 : ℝ) ^ (n - 1))⁻¹ := by
  unfold pairProb
  split_ifs <;> ring

lemma pairProb_nonneg {n : ℕ} [NeZero n] (x : BitString n) : 0 ≤ pairProb (n := n) x := by
  unfold pairProb
  split_ifs <;> positivity

lemma sum_pairProb {n : ℕ} [NeZero n] (hn : 2 ≤ n) : ∑ x : BitString n, pairProb (n := n) x = 1 := by
  rw [Finset.sum_congr rfl (fun x _ => pairProb_apply x), ← Finset.sum_mul,
    sum_indicator_pair (ι := Fin n) (q₁ := 0) (q₂ := lastIdx n) (Ne.symm (lastIdx_ne_zero hn)),
    Fintype.card_fin]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

lemma two_le_card_of_mem {n : ℕ} [NeZero n] (hn : 2 ≤ n) {S : Finset (Fin n)} (h0 : (0 : Fin n) ∈ S)
    (hL : lastIdx n ∈ S) : 2 ≤ S.card := by
  have hsub : ({0, lastIdx n} : Finset (Fin n)) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr hL⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (Finset.mem_singleton.not.mpr (Ne.symm (lastIdx_ne_zero hn))),
    Finset.card_singleton] at h
  omega

/-- **The marginal of the pair distribution on a set containing both sites of the pair**: uniform on the
assignments with equal bits at the two sites. -/
lemma marginal_pairProb_of_mem {n : ℕ} [NeZero n] (hn : 2 ≤ n) (S : Finset (Fin n))
    (h0 : (0 : Fin n) ∈ S) (hL : lastIdx n ∈ S) (a : ↥S → Bool) :
    marginal (pairProb (n := n)) S a =
      (if a ⟨0, h0⟩ = a ⟨lastIdx n, hL⟩ then ((2 : ℝ) ^ (S.card - 1))⁻¹ else 0) := by
  have hcard2 : 2 ≤ S.card := two_le_card_of_mem hn h0 hL
  have hle : S.card ≤ n := by
    have h := S.card_le_univ
    rwa [Fintype.card_fin] at h
  unfold marginal
  have hterm : ∀ c : ComplAssign S, pairProb (n := n) (glueBits S a c) =
      (if a ⟨0, h0⟩ = a ⟨lastIdx n, hL⟩ then ((2 : ℝ) ^ (n - 1))⁻¹ else 0) := by
    intro c
    unfold pairProb
    rw [glueBits_of_mem S a c h0, glueBits_of_mem S a c hL]
  rw [Finset.sum_congr rfl (fun c _ => hterm c)]
  by_cases hP : a ⟨0, h0⟩ = a ⟨lastIdx n, hL⟩
  · rw [ite_eq_left hP, sum_complAssign_const, card_compl_assign, ite_eq_left hP]
    push_cast
    rw [show n - 1 = (S.card - 1) + (n - S.card) from by omega]
    exact two_pow_mul_inv _ _
  · rw [ite_eq_right hP, Finset.sum_const_zero, ite_eq_right hP]

/-- **The marginal of the pair distribution on a set missing at least one site of the pair**: uniform. -/
lemma marginal_pairProb_of_not_mem {n : ℕ} [NeZero n] (hn : 2 ≤ n) (S : Finset (Fin n))
    (h : (0 : Fin n) ∉ S ∨ lastIdx n ∉ S) (a : ↥S → Bool) :
    marginal (pairProb (n := n)) S a = ((2 : ℝ) ^ S.card)⁻¹ := by
  have hlt : S.card ≤ n - 1 := by
    obtain ⟨i, hi⟩ : ∃ i : Fin n, i ∉ S := h.elim (fun t => ⟨0, t⟩) fun t => ⟨lastIdx n, t⟩
    have hsub : S ⊂ Finset.univ :=
      ⟨Finset.subset_univ S, fun hle => hi (hle (Finset.mem_univ i))⟩
    have hlt' := Finset.card_lt_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hlt'
    omega
  have hcalc : ((2 ^ (Sᶜ.card - 1) : ℕ) : ℝ) * ((2 : ℝ) ^ (n - 1))⁻¹ = ((2 : ℝ) ^ S.card)⁻¹ := by
    rw [card_compl_assign]
    push_cast
    rw [show n - 1 = S.card + (n - S.card - 1) from by omega]
    exact two_pow_mul_inv _ _
  unfold marginal
  by_cases h0 : (0 : Fin n) ∈ S
  · have hL : lastIdx n ∉ S := h.resolve_left (fun hn' => hn' h0)
    have hterm : ∀ c : ComplAssign S, pairProb (n := n) (glueBits S a c) =
        (if c ⟨lastIdx n, mem_complFilter.mpr hL⟩ = a ⟨0, h0⟩ then ((2 : ℝ) ^ (n - 1))⁻¹ else 0) := by
      intro c
      unfold pairProb
      rw [glueBits_of_mem S a c h0, glueBits_of_not_mem S a c hL]
      by_cases hP : c ⟨lastIdx n, mem_complFilter.mpr hL⟩ = a ⟨0, h0⟩
      · rw [ite_eq_left hP.symm, ite_eq_left hP]
      · rw [ite_eq_right (fun h => hP h.symm), ite_eq_right hP]
    rw [Finset.sum_congr rfl (fun c _ => hterm c), sum_complAssign_fiber S hL]
    exact hcalc
  · by_cases hL : lastIdx n ∈ S
    · have hterm : ∀ c : ComplAssign S, pairProb (n := n) (glueBits S a c) =
          (if c ⟨0, mem_complFilter.mpr h0⟩ = a ⟨lastIdx n, hL⟩ then ((2 : ℝ) ^ (n - 1))⁻¹ else 0) := by
        intro c
        unfold pairProb
        rw [glueBits_of_not_mem S a c h0, glueBits_of_mem S a c hL]
      rw [Finset.sum_congr rfl (fun c _ => hterm c), sum_complAssign_fiber S h0]
      exact hcalc
    · have hne : (0 : Fin n) ≠ lastIdx n := Ne.symm (lastIdx_ne_zero hn)
      have hterm : ∀ c : ComplAssign S, pairProb (n := n) (glueBits S a c) =
          (if c ⟨0, mem_complFilter.mpr h0⟩ = c ⟨lastIdx n, mem_complFilter.mpr hL⟩
          then ((2 : ℝ) ^ (n - 1))⁻¹ else 0) := by
        intro c
        unfold pairProb
        rw [glueBits_of_not_mem S a c h0, glueBits_of_not_mem S a c hL]
      rw [Finset.sum_congr rfl (fun c _ => hterm c), sum_complAssign_pair S h0 hL hne]
      exact hcalc

/-- **The region entropy of the pair distribution**: `(card - 1) log 2` on a set containing both sites of
the pair, `card · log 2` otherwise. -/
lemma regionEntropy_pairProb {n : ℕ} [NeZero n] (hn : 2 ≤ n) (S : Finset (Fin n)) :
    regionEntropy (pairProb (n := n)) S =
      ((S.card : ℝ) - if (0 : Fin n) ∈ S ∧ lastIdx n ∈ S then 1 else 0) * Real.log 2 := by
  by_cases hP : (0 : Fin n) ∈ S ∧ lastIdx n ∈ S
  · obtain ⟨h0, hL⟩ := id hP
    have hcard2 : 2 ≤ S.card := two_le_card_of_mem hn h0 hL
    rw [ite_eq_left hP]
    unfold regionEntropy
    rw [funext (fun a => marginal_pairProb_of_mem hn S h0 hL a)]
    have hcount : (∑ a : ↥S → Bool, (if a ⟨0, h0⟩ = a ⟨lastIdx n, hL⟩ then (1 : ℝ) else 0)) =
        ((2 ^ (S.card - 1) : ℕ) : ℝ) := by
      have hne : (⟨0, h0⟩ : ↥S) ≠ ⟨lastIdx n, hL⟩ := by
        intro h
        have h' : (0 : Fin n) = lastIdx n := congrArg (fun q : ↥S => (q : Fin n)) h
        exact lastIdx_ne_zero hn h'.symm
      rw [sum_indicator_pair (ι := ↥S) (q₁ := ⟨0, h0⟩) (q₂ := ⟨lastIdx n, hL⟩) hne, Fintype.card_coe]
    rw [shannonEntropy_uniformOn_two_pow (P := fun a : ↥S → Bool => a ⟨0, h0⟩ = a ⟨lastIdx n, hL⟩)
      (k := S.card - 1) hcount, Nat.cast_sub (le_of_lt hcard2)]
    push_cast
    rfl
  · rw [ite_eq_right hP]
    unfold regionEntropy
    rw [funext (fun a => marginal_pairProb_of_not_mem hn S (not_and_or.mp hP) a), sub_zero]
    exact shannonEntropy_uniform (card_bool_fun S)

/-- **The conditional mutual information of the pair distribution**: `log 2` exactly when the two sites of
the pair are split between `A` and `C`. -/
theorem classicalCMI_pairProb {n : ℕ} [NeZero n] (hn : 2 ≤ n) {A B C : Finset (Fin n)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    classicalCMI (pairProb (n := n)) A B C =
      (if ((0 : Fin n) ∈ A ∧ lastIdx n ∈ C) ∨ ((0 : Fin n) ∈ C ∧ lastIdx n ∈ A) then
        Real.log 2 else 0) := by
  have hsite : ∀ i : Fin n, (i ∈ A ∧ i ∉ B ∧ i ∉ C) ∨ (i ∉ A ∧ i ∈ B ∧ i ∉ C) ∨
      (i ∉ A ∧ i ∉ B ∧ i ∈ C) ∨ (i ∉ A ∧ i ∉ B ∧ i ∉ C) := by
    intro i
    by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> by_cases h3 : i ∈ C <;>
      first
      | exact (Finset.disjoint_left.mp hAB h1 h2).elim
      | exact (Finset.disjoint_left.mp hAC h1 h3).elim
      | exact (Finset.disjoint_left.mp hBC h2 h3).elim
      | simp [h1, h2, h3]
  have hdisj : Disjoint A (B ∪ C) := Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩
  have hcard3 : (A ∪ B ∪ C).card = A.card + B.card + C.card := by
    rw [Finset.union_assoc, Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hBC,
      Nat.add_assoc]
  unfold classicalCMI
  rw [regionEntropy_pairProb hn, regionEntropy_pairProb hn, regionEntropy_pairProb hn,
    regionEntropy_pairProb hn, Finset.card_union_of_disjoint hAB, Finset.card_union_of_disjoint hBC, hcard3]
  rcases hsite (0 : Fin n) with ⟨h0A, h0B, h0C⟩ | ⟨h0A, h0B, h0C⟩ | ⟨h0A, h0B, h0C⟩ | ⟨h0A, h0B, h0C⟩ <;>
    rcases hsite (lastIdx n) with ⟨h1A, h1B, h1C⟩ | ⟨h1A, h1B, h1C⟩ | ⟨h1A, h1B, h1C⟩ | ⟨h1A, h1B, h1C⟩
  all_goals simp only [Finset.mem_union]
  all_goals simp [h0A, h0B, h0C, h1A, h1B, h1C, Nat.cast_add]
  all_goals ring

/-! ### `δ_*` of the long-range pair distribution -/

/-- **The two end sites in `A` and `C`, everything else in `B`**: a candidate triple at distance `n - 1`
whose regions cover the chain. -/
lemma endpoints_candidate {n : ℕ} [NeZero n] (hn : 2 ≤ n) {l : ℕ} (hl : l ≤ n - 1) :
    IsDeltaCandidate chainDist l ({0} : Finset (Fin n))
        (Finset.univ \ ({0} ∪ {lastIdx n})) {lastIdx n} ∧
      ({0} : Finset (Fin n)) ∪ (Finset.univ \ ({0} ∪ {lastIdx n})) ∪ {lastIdx n} = Finset.univ := by
  have hne0 : lastIdx n ≠ 0 := lastIdx_ne_zero hn
  have h1 : Disjoint ({0} : Finset (Fin n)) (Finset.univ \ ({0} ∪ {lastIdx n})) := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  have h3 : Disjoint (Finset.univ \ ({0} ∪ {lastIdx n})) ({lastIdx n} : Finset (Fin n)) := by
    rw [Finset.disjoint_singleton_right]
    intro hmem
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hunion : ({0} : Finset (Fin n)) ∪ (Finset.univ \ ({0} ∪ {lastIdx n})) ∪ {lastIdx n} = Finset.univ := by
    ext x
    by_cases hx0 : x = (0 : Fin n)
    · simp [hx0]
    · by_cases hxL : x = lastIdx n
      · simp [hxL]
      · simp [hx0, hxL]
  have hdist0 : distInf chainDist ({0} : Finset (Fin n)) {lastIdx n} = n - 1 := by
    simp [distInf, chainDist, lastIdx]
  exact ⟨⟨h1, Finset.disjoint_singleton.mpr (Ne.symm hne0), h3, by rw [hdist0]; exact hl⟩, hunion⟩

/-- **`δ_*(l) = log 2` for every `l ≤ n - 1` on the long-range pair distribution** (in particular for
`1 ≤ l ≤ n - 1`): no decay. -/
theorem deltaStar_pairProb {n : ℕ} [NeZero n] (hn : 2 ≤ n) {l : ℕ} (hl : l ≤ n - 1) :
    deltaStar (pairProb (n := n)) chainDist l = Real.log 2 := by
  have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  obtain ⟨hcand, hunion⟩ := endpoints_candidate hn hl
  have key : (({0} : Finset (Fin n)), Finset.univ \ ({0} ∪ {lastIdx n}), {lastIdx n}) ∈
      candidates n chainDist l := (mem_candidates _ _ _).mpr hcand
  apply le_antisymm
  · refine deltaStar_le_of_forall_le _ _ _ hlog ?_
    intro A B C hcand'
    obtain ⟨hAB, hAC, hBC, hdist⟩ := hcand'
    rw [classicalCMI_pairProb hn hAB hAC hBC]
    split_ifs
    · exact le_rfl
    · exact hlog
  · have hval := le_deltaStar_of_mem (pairProb (n := n)) chainDist l _ key
    simp only [] at hval
    have hcmi : classicalCMI (pairProb (n := n)) ({0} : Finset (Fin n))
        (Finset.univ \ ({0} ∪ {lastIdx n})) {lastIdx n} = Real.log 2 := by
      obtain ⟨hAB, hAC, hBC, hdist⟩ := hcand
      rw [classicalCMI_pairProb hn hAB hAC hBC, ite_eq_left (Or.inl ⟨by simp, by simp⟩)]
    rw [hcmi] at hval
    exact hval

/-! ### The vector as the source writes it -/

/-- **The vector as the source writes it**: `2^{-(n-2)}` on the strings with `x₀ = x_{n-1}`.  It is twice
the long-range pair distribution, so its total mass is `2`. -/
noncomputable def sourcePair (n : ℕ) [NeZero n] : Prob n :=
  fun x => if x 0 = x (lastIdx n) then ((2 : ℝ) ^ (n - 2))⁻¹ else 0

lemma sourcePair_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : BitString n) :
    sourcePair (n := n) x = 2 * pairProb (n := n) x := by
  unfold sourcePair pairProb
  have hpow : (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ (n - 2) * 2 := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega]
    rw [pow_succ]
  by_cases h : x 0 = x (lastIdx n)
  · rw [ite_eq_left h, ite_eq_left h, hpow, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- **The vector of the source is not a probability distribution: its total mass is `2`.** -/
theorem sum_sourcePair {n : ℕ} [NeZero n] (hn : 2 ≤ n) : ∑ x : BitString n, sourcePair (n := n) x = 2 := by
  rw [Finset.sum_congr rfl (fun x _ => sourcePair_eq hn x), ← Finset.mul_sum, sum_pairProb hn, mul_one]

/-- **The conditional mutual information of the vector of the source**: `2 log 2` exactly when the two
sites of the pair are split between `A` and `C`. -/
theorem classicalCMI_sourcePair {n : ℕ} [NeZero n] (hn : 2 ≤ n) {A B C : Finset (Fin n)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    classicalCMI (sourcePair (n := n)) A B C =
      (if ((0 : Fin n) ∈ A ∧ lastIdx n ∈ C) ∨ ((0 : Fin n) ∈ C ∧ lastIdx n ∈ A) then
        2 * Real.log 2 else 0) := by
  have hfun : sourcePair (n := n) = fun x => 2 * pairProb (n := n) x := funext (sourcePair_eq hn)
  rw [hfun, classicalCMI_const_mul (pairProb (n := n)) pairProb_nonneg (sum_pairProb hn) (by norm_num),
    classicalCMI_pairProb hn hAB hAC hBC]
  split_ifs <;> ring

/-- **`δ_*(l) = 2 log 2` for every `l ≤ n - 1` on the vector of the source** (in particular for
`1 ≤ l ≤ n - 1`).  This is the entry of the source's table; it is twice the value `log 2` of the normalised
distribution. -/
theorem deltaStar_sourcePair {n : ℕ} [NeZero n] (hn : 2 ≤ n) {l : ℕ} (hl : l ≤ n - 1) :
    deltaStar (sourcePair (n := n)) chainDist l = 2 * Real.log 2 := by
  have hlog : (0 : ℝ) ≤ 2 * Real.log 2 := by positivity
  obtain ⟨hcand, hunion⟩ := endpoints_candidate hn hl
  have key : (({0} : Finset (Fin n)), Finset.univ \ ({0} ∪ {lastIdx n}), {lastIdx n}) ∈
      candidates n chainDist l := (mem_candidates _ _ _).mpr hcand
  apply le_antisymm
  · refine deltaStar_le_of_forall_le _ _ _ hlog ?_
    intro A B C hcand'
    obtain ⟨hAB, hAC, hBC, hdist⟩ := hcand'
    rw [classicalCMI_sourcePair hn hAB hAC hBC]
    split_ifs
    · exact le_rfl
    · exact hlog
  · have hval := le_deltaStar_of_mem (sourcePair (n := n)) chainDist l _ key
    simp only [] at hval
    have hcmi : classicalCMI (sourcePair (n := n)) ({0} : Finset (Fin n))
        (Finset.univ \ ({0} ∪ {lastIdx n})) {lastIdx n} = 2 * Real.log 2 := by
      obtain ⟨hAB, hAC, hBC, hdist⟩ := hcand
      rw [classicalCMI_sourcePair hn hAB hAC hBC, ite_eq_left (Or.inl ⟨by simp, by simp⟩)]
    rw [hcmi] at hval
    exact hval

/-! ### The uniform + parity mixture -/

/-- `2 ^ a` times the inverse of `2 ^ b` is the inverse of `2 ^ c` whenever `b = c + a`. -/
lemma two_pow_mul_inv' (A B C : ℕ) (h : B = C + A) : (2 : ℝ) ^ A * ((2 : ℝ) ^ B)⁻¹ = ((2 : ℝ) ^ C)⁻¹ := by
  rw [h]
  exact two_pow_mul_inv A C

/-- **The uniform distribution** on all the `2 ^ n` strings. -/
noncomputable def unifProb (n : ℕ) : Prob n := fun _ => ((2 : ℝ) ^ n)⁻¹

/-- The marginals of the uniform distribution are uniform. -/
lemma marginal_unifProb (n : ℕ) (S : Finset (Fin n)) (a : ↥S → Bool) :
    marginal (unifProb n) S a = ((2 : ℝ) ^ S.card)⁻¹ := by
  have hle : S.card ≤ n := by
    have h := S.card_le_univ
    rwa [Fintype.card_fin] at h
  unfold marginal unifProb
  rw [sum_complAssign_const, card_compl_assign]
  push_cast
  exact two_pow_mul_inv' _ _ _ (by omega)

/-- The marginal of a linear combination of distributions is the same linear combination of the marginals. -/
lemma marginal_linear (p q : Prob n) (c d : ℝ) (S : Finset (Fin n)) (a : ↥S → Bool) :
    marginal (fun x => c * p x + d * q x) S a = c * marginal p S a + d * marginal q S a := by
  unfold marginal
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **The uniform + parity mixture of the source**: half the uniform distribution, half the parity-coset
distribution. -/
noncomputable def mixProb (n : ℕ) [NeZero n] : Prob n :=
  fun x => (1 / 2) * unifProb n x + (1 / 2) * parityProb (n := n) x

lemma mixProb_eq {n : ℕ} [NeZero n] :
    mixProb (n := n) = fun x => (1 / 2) * unifProb n x + (1 / 2) * parityProb (n := n) x := rfl

/-- **The marginals of the mixture on proper subsets are uniform.** -/
lemma marginal_mixProb_of_ne {n : ℕ} [NeZero n] (S : Finset (Fin n)) (hS : S ≠ Finset.univ)
    (a : ↥S → Bool) : marginal (mixProb (n := n)) S a = ((2 : ℝ) ^ S.card)⁻¹ := by
  rw [mixProb_eq, marginal_linear, marginal_unifProb, marginal_parityProb S hS]
  ring

/-- **The region entropy of the mixture on a proper subset**: `card · log 2`. -/
lemma regionEntropy_mixProb_of_ne {n : ℕ} [NeZero n] (S : Finset (Fin n)) (hS : S ≠ Finset.univ) :
    regionEntropy (mixProb (n := n)) S = (S.card : ℝ) * Real.log 2 := by
  unfold regionEntropy
  rw [funext (marginal_mixProb_of_ne S hS)]
  exact shannonEntropy_uniform (card_bool_fun S)

/-- The mixture gives the strings of even weight three times the weight of the others. -/
lemma mixProb_apply {n : ℕ} [NeZero n] (x : BitString n) :
    mixProb (n := n) x = (1 + 2 * (if weight x % 2 = 0 then (1 : ℝ) else 0)) * ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hn1 : 1 ≤ n := Nat.pos_of_neZero n
  unfold mixProb unifProb
  rw [parityProb_apply]
  have hp2 : (2 : ℝ) ^ (n + 1) = 4 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n + 1 = (n - 1) + 2 by omega]
    rw [pow_add]
    norm_num
    ring
  have hp3 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]
    ring
  rw [hp2, hp3]
  by_cases h : weight x % 2 = 0
  · rw [ite_eq_left h]
    field_simp [show (2 : ℝ) ^ (n - 1) ≠ 0 by positivity]
    norm_num
  · rw [ite_eq_right h]
    field_simp [show (2 : ℝ) ^ (n - 1) ≠ 0 by positivity]
    norm_num

/-- **The region entropy of the mixture on the whole chain**: `(n + 1) log 2 - 3/4 · log 3`. -/
lemma regionEntropy_mixProb_univ {n : ℕ} [NeZero n] :
    regionEntropy (mixProb (n := n)) Finset.univ =
      ((n + 1 : ℕ) : ℝ) * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
  have hn1 : 1 ≤ n := Nat.pos_of_neZero n
  rw [regionEntropy_univ]
  unfold shannonEntropy
  have hterm : ∀ x : BitString n, mixProb (n := n) x * Real.log (mixProb (n := n) x) =
      (if weight x % 2 = 0 then (1 : ℝ) else 0) *
          (3 * ((2 : ℝ) ^ (n + 1))⁻¹ * Real.log (3 * ((2 : ℝ) ^ (n + 1))⁻¹)) +
        (if weight x % 2 = 0 then (0 : ℝ) else 1) *
          (((2 : ℝ) ^ (n + 1))⁻¹ * Real.log (((2 : ℝ) ^ (n + 1))⁻¹)) := by
    intro x
    rw [mixProb_apply x]
    by_cases h : weight x % 2 = 0
    · simp only [ite_eq_left h]
      ring
    · simp only [ite_eq_right h]
      ring
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have h1 : (∑ x : BitString n, if weight x % 2 = 0 then (1 : ℝ) else 0) = ((2 ^ (n - 1) : ℕ) : ℝ) :=
    sum_indicator_weight
  have hcard : (∑ _x : BitString n, (1 : ℝ)) = ((2 ^ n : ℕ) : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    simp
  have h2 : (∑ x : BitString n, if weight x % 2 = 0 then (0 : ℝ) else 1) = ((2 ^ (n - 1) : ℕ) : ℝ) := by
    have hterm' : ∀ x : BitString n,
        (if weight x % 2 = 0 then (0 : ℝ) else 1) = (1 : ℝ) - (if weight x % 2 = 0 then (1 : ℝ) else 0) := by
      intro x
      by_cases h : weight x % 2 = 0 <;> simp [h]
    rw [Finset.sum_congr rfl (fun x _ => hterm' x), Finset.sum_sub_distrib, hcard, h1]
    have hpow : ((2 ^ n : ℕ) : ℝ) = 2 * ((2 ^ (n - 1) : ℕ) : ℝ) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [pow_add, pow_one]
      push_cast
      ring
    rw [hpow]
    ring
  rw [h1, h2]
  have hp2 : (2 : ℝ) ^ (n + 1) = 4 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n + 1 = (n - 1) + 2 by omega]
    rw [pow_add]
    norm_num
    ring
  rw [hp2]
  set N : ℝ := ((4 * (2 : ℝ) ^ (n - 1))⁻¹) with hNdef
  push_cast
  have hN : (2 : ℝ) ^ (n - 1) * N = 1 / 4 := by
    rw [hNdef, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, one_div]
  have hc : ((n + 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) + 2 := by rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hn1]; ring
  have hlogN : Real.log N = -(((n + 1 : ℕ) : ℝ) * Real.log 2) := by
    rw [hNdef, Real.log_inv, Real.log_mul (by norm_num) (by positivity)]
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [h4, Real.log_pow, hc]
    ring
  have hlog3N : Real.log (3 * N) = Real.log 3 - ((n + 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), hlogN]
    ring
  have hsplit : (2 : ℝ) ^ (n - 1) * (3 * N * Real.log (3 * N)) + (2 : ℝ) ^ (n - 1) * (N * Real.log N) =
      (3 * ((2 : ℝ) ^ (n - 1) * N)) * Real.log (3 * N) + ((2 : ℝ) ^ (n - 1) * N) * Real.log N := by
    ring
  rw [hsplit, hN, hlog3N, hlogN]
  push_cast
  ring

/-- **The conditional mutual information of the mixture.** For pairwise disjoint nonempty `A`, `C`: the
constant `3/4 · log 3 - log 2` when `A ∪ B ∪ C` is the whole chain, `0` otherwise. -/
theorem classicalCMI_mixProb {n : ℕ} [NeZero n] {A B C : Finset (Fin n)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA : A.Nonempty) (hC : C.Nonempty) :
    classicalCMI (mixProb (n := n)) A B C =
      (if A ∪ B ∪ C = Finset.univ then (3 / 4 : ℝ) * Real.log 3 - Real.log 2 else 0) := by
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
    rw [Finset.union_assoc, Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hBC,
      Nat.add_assoc]
  unfold classicalCMI
  by_cases hD : A ∪ B ∪ C = Finset.univ
  · have hun : A.card + B.card + C.card = n := by
      rw [← hcard3, hD, Finset.card_univ, Fintype.card_fin]
    have hR : ((n : ℕ) : ℝ) = ((A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ)) := by
      have h := congrArg (fun k : ℕ => (k : ℝ)) hun
      push_cast at h
      exact h.symm
    rw [ite_eq_left hD, hD, regionEntropy_mixProb_of_ne _ hABne, regionEntropy_mixProb_of_ne _ hBCne,
      regionEntropy_mixProb_of_ne _ hBne, regionEntropy_mixProb_univ,
      Finset.card_union_of_disjoint hAB, Finset.card_union_of_disjoint hBC]
    push_cast
    rw [hR]
    ring
  · rw [ite_eq_right hD, regionEntropy_mixProb_of_ne _ hABne, regionEntropy_mixProb_of_ne _ hBCne,
      regionEntropy_mixProb_of_ne _ hBne, regionEntropy_mixProb_of_ne _ hD,
      Finset.card_union_of_disjoint hAB, Finset.card_union_of_disjoint hBC, hcard3]
    push_cast
    ring

/-- The constant of the mixture is nonnegative: `log 16 ≤ log 27` gives `log 2 ≤ 3/4 · log 3`. -/
lemma mixConst_nonneg : 0 ≤ (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
  have h := Real.log_le_log (x := (16 : ℝ)) (y := (27 : ℝ)) (by norm_num) (by norm_num)
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow, show (27 : ℝ) = (3 : ℝ) ^ 3 by norm_num,
    Real.log_pow] at h
  push_cast at h
  have h4 : (4 : ℝ) * ((3 / 4 : ℝ) * Real.log 3 - Real.log 2) = 3 * Real.log 3 - 4 * Real.log 2 := by
    ring
  calc 0 ≤ (1 / 4 : ℝ) * (3 * Real.log 3 - 4 * Real.log 2) := mul_nonneg (by norm_num) (by linarith)
    _ = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by ring

/-- **`δ_*(l) = 3/4 · log 3 - log 2` for every `l ≤ n - 1` on the uniform + parity mixture** (in
particular for `1 ≤ l ≤ n - 1`): no decay, at the value `0.1308…` of the source. -/
theorem deltaStar_mixProb {n : ℕ} [NeZero n] (hn : 2 ≤ n) {l : ℕ} (hl : l ≤ n - 1) :
    deltaStar (mixProb (n := n)) chainDist l = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
  have hc0 := mixConst_nonneg
  obtain ⟨hcand, hunion⟩ := endpoints_candidate hn hl
  have key : (({0} : Finset (Fin n)), Finset.univ \ ({0} ∪ {lastIdx n}), {lastIdx n}) ∈
      candidates n chainDist l := (mem_candidates _ _ _).mpr hcand
  apply le_antisymm
  · refine deltaStar_le_of_forall_le _ _ _ hc0 ?_
    intro A B C hcand'
    obtain ⟨hAB, hAC, hBC, hdist⟩ := hcand'
    rcases A.eq_empty_or_nonempty with hAe | hA
    · rw [hAe]
      unfold classicalCMI
      simp only [Finset.empty_union]
      ring_nf
      ring_nf at hc0
      exact hc0
    · rcases C.eq_empty_or_nonempty with hCe | hC
      · rw [hCe]
        unfold classicalCMI
        simp only [Finset.union_empty]
        ring_nf
        ring_nf at hc0
        exact hc0
      · rw [classicalCMI_mixProb hAB hAC hBC hA hC]
        split_ifs
        · exact le_rfl
        · exact hc0
  · have hval := le_deltaStar_of_mem (mixProb (n := n)) chainDist l _ key
    simp only [] at hval
    have hcmi : classicalCMI (mixProb (n := n)) ({0} : Finset (Fin n))
        (Finset.univ \ ({0} ∪ {lastIdx n})) {lastIdx n} = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
      obtain ⟨hAB, hAC, hBC, hdist⟩ := hcand
      rw [classicalCMI_mixProb hAB hAC hBC ⟨0, by simp⟩ ⟨lastIdx n, by simp⟩, ite_eq_left hunion]
    rw [hcmi] at hval
    exact hval

/-! ### The matrix product representations -/

/-- **The ordered product of diagonal matrices is diagonal**: the `k`-th diagonal entry is the product of
the `k`-th entries. -/
lemma chain_diagonal {D : ℕ} {n : ℕ} (f : Fin n → Fin D → ℝ) :
    chain (fun i => Matrix.diagonal (f i)) = Matrix.diagonal (fun k => ∏ i, f i k) := by
  induction n with
  | zero =>
    ext i j
    simp [chain, Matrix.diagonal, Matrix.one_apply]
  | succ n ih =>
    rw [chain_succ_eq]
    have ih' := ih (fun i => f (Fin.castSucc i))
    beta_reduce at ih'
    rw [ih', Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    exact (prod_succ (fun i => f i k)).symm

/-- **The site matrices of the long-range pair**: the first site carries the projector onto the bit, the last
site half of that projector, every other site half of the identity.  Bond `2`. -/
def pairSite (n : ℕ) [NeZero n] (i : Fin n) (b : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun k => if i = 0 then (if k = bitIdx b then 1 else 0)
    else if i = lastIdx n then (if k = bitIdx b then (1 / 2 : ℝ) else 0) else (1 / 2 : ℝ)

lemma pairSite_apply (n : ℕ) [NeZero n] (i : Fin n) (b : Bool) (k : Fin 2) :
    pairSite n i b k k = if i = 0 then (if k = bitIdx b then 1 else 0)
    else if i = lastIdx n then (if k = bitIdx b then (1 / 2 : ℝ) else 0) else (1 / 2 : ℝ) := by
  simp [pairSite]

lemma pairSite_diagonal (n : ℕ) [NeZero n] (i : Fin n) (b : Bool) :
    pairSite n i b = Matrix.diagonal fun k => pairSite n i b k k := by
  ext a b'
  simp [pairSite, Matrix.diagonal]

/-- **The diagonal entries of the product of the pair site matrices**: the product is the projector onto
the common bit of the two end sites, times `2^{-(n-1)}`. -/
lemma prod_pairSite {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : BitString n) (k : Fin 2) :
    (∏ i, pairSite n i (x i) k k) =
      (if k = bitIdx (x 0) then 1 else 0) * (if k = bitIdx (x (lastIdx n)) then 1 else 0) *
        ((1 / 2 : ℝ) ^ (n - 1)) := by
  have hne0 : lastIdx n ≠ 0 := lastIdx_ne_zero hn
  have hsub : ({0, lastIdx n} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hmid : ∀ i ∈ Finset.univ \ ({0, lastIdx n} : Finset (Fin n)), pairSite n i (x i) k k = 1 / 2 := by
    intro i hi
    have hnot0 : i ≠ 0 := fun h =>
      (Finset.mem_sdiff.mp hi).2 (by rw [h]; exact Finset.mem_insert_self _ _)
    have hnotL : i ≠ lastIdx n := fun h =>
      (Finset.mem_sdiff.mp hi).2 (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [pairSite_apply, ite_eq_right hnot0, ite_eq_right hnotL]
  have hcard : (Finset.univ \ ({0, lastIdx n} : Finset (Fin n))).card = n - 2 := by
    rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin, Finset.inter_univ,
      Finset.card_insert_of_notMem (Finset.mem_singleton.not.mpr (Ne.symm hne0)), Finset.card_singleton]
  rw [← Finset.prod_sdiff hsub, Finset.prod_congr rfl hmid, Finset.prod_const, hcard,
    Finset.prod_pair (Ne.symm hne0), pairSite_apply n 0, pairSite_apply n (lastIdx n), ite_eq_left rfl,
    ite_eq_right hne0, ite_eq_left rfl]
  have hpow : (1 / 2 : ℝ) ^ (n - 1) = (1 / 2 : ℝ) ^ (n - 2) * (1 / 2 : ℝ) := by
    rw [show n - 1 = (n - 2) + 1 from by omega, pow_succ]
  rw [hpow]
  by_cases hk : k = bitIdx (x (lastIdx n))
  · rw [ite_eq_left hk, ite_eq_left hk]
    ring
  · rw [ite_eq_right hk, ite_eq_right hk]
    ring

/-- **The long-range pair distribution is a bond-`2` matrix product distribution**: the boundary vectors
are all ones. -/
lemma mpd_pairProb {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : BitString n) :
    mpd (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (pairSite n) x = pairProb (n := n) x := by
  have hdiag : (fun i => pairSite n i (x i)) = fun i => Matrix.diagonal fun k => pairSite n i (x i) k k := by
    funext i
    exact pairSite_diagonal n i (x i)
  rw [mpd, hdiag, chain_diagonal (fun i (k : Fin 2) => pairSite n i (x i) k k)]
  have hmv : (Matrix.diagonal fun k => ∏ i, pairSite n i (x i) k k) *ᵥ (fun _ => (1 : ℝ)) =
      fun k => ∏ i, pairSite n i (x i) k k := by
    funext a
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases a <;> simp [Matrix.diagonal]
  rw [hmv, dotProduct, Fin.sum_univ_two, prod_pairSite hn x, prod_pairSite hn x, pairProb_apply]
  have hinv : (1 / 2 : ℝ) ^ (n - 1) = ((2 : ℝ) ^ (n - 1))⁻¹ := by
    rw [one_div, inv_pow]
  rw [hinv]
  cases hx0 : x 0 <;> cases hxL : x (lastIdx n) <;> simp [bitIdx_false, bitIdx_true]

/-- **The site matrix of the uniform + parity mixture**: the diagonal matrix `diag(1/2, 1, sgn b)`, a block
of size `1` for the uniform part and a block of size `2` for the parity part.  Bond `3`. -/
def mixSite (b : Bool) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun k => if k = 0 then (1 / 2 : ℝ) else if k = 1 then 1 else sgn b

/-- The left boundary vector of the mixture: `(1/2, 2^{-(n+1)}, 2^{-(n+1)})`. -/
def mixLeft (n : ℕ) : Fin 3 → ℝ := fun k => if k = 0 then (1 / 2 : ℝ) else ((2 : ℝ) ^ (n + 1))⁻¹

lemma mixSite_diagonal (b : Bool) : mixSite b = Matrix.diagonal fun k => mixSite b k k := by
  ext i j
  simp [mixSite, Matrix.diagonal]

/-- **The diagonal entries of the product of the mixture site matrices**: `2^{-n}`, `1`, and the sign
product `(-1)^w`. -/
lemma prod_mixSite {n : ℕ} (x : BitString n) (k : Fin 3) :
    (∏ i, mixSite (x i) k k) =
      if k = 0 then ((2 : ℝ) ^ n)⁻¹ else if k = 1 then 1 else (-1 : ℝ) ^ weight x := by
  have hterm : ∀ i : Fin n, mixSite (x i) k k =
      if k = 0 then (1 / 2 : ℝ) else if k = 1 then (1 : ℝ) else sgn (x i) := by
    intro i
    simp [mixSite]
  rw [Finset.prod_congr rfl (fun i _ => hterm i)]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Fin.isValue, reduceIte]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, inv_pow]
  · by_cases hk1 : k = 1
    · subst hk1
      simp
    · have hk2 : k = 2 := by
        have hlt : (k : ℕ) < 3 := k.isLt
        have h0 : (k : ℕ) ≠ 0 := fun h => hk0 (Fin.ext h)
        have h1 : (k : ℕ) ≠ 1 := fun h => hk1 (Fin.ext h)
        exact Fin.ext (by omega)
      subst hk2
      have h20 : ¬ ((2 : Fin 3) = 0) := by decide
      have h21 : ¬ ((2 : Fin 3) = 1) := by decide
      simp only [ite_eq_right h20, ite_eq_right h21]
      have hsgn : ∀ i : Fin n, sgn (x i) = paritySite (x i) (1 : Fin 2) (1 : Fin 2) := by
        intro i
        rw [paritySite_diag]
        simp
      rw [Finset.prod_congr rfl (fun i _ => hsgn i)]
      exact chain_paritySite_apply_one x

/-- The three diagonal entries of the product of the mixture site matrices, without conditionals. -/
lemma prod_mixSite_zero (x : BitString n) : (∏ i, mixSite (x i) 0 0) = ((2 : ℝ) ^ n)⁻¹ := by
  rw [prod_mixSite x]
  simp

lemma prod_mixSite_one (x : BitString n) : (∏ i, mixSite (x i) 1 1) = 1 := by
  rw [prod_mixSite x]
  simp

lemma prod_mixSite_two (x : BitString n) : (∏ i, mixSite (x i) 2 2) = (-1 : ℝ) ^ weight x := by
  rw [prod_mixSite x]
  simp

/-- **The uniform + parity mixture is a bond-`3` matrix product distribution**: the left boundary vector
is `mixLeft n`, the right one is all ones. -/
lemma mpd_mixProb {n : ℕ} [NeZero n] (x : BitString n) :
    mpd (mixLeft n) (fun _ => (1 : ℝ)) (fun _ b => mixSite b) x = mixProb (n := n) x := by
  have hdiag : (fun i => mixSite (x i)) = fun i => Matrix.diagonal fun k => mixSite (x i) k k := by
    funext i
    exact mixSite_diagonal _
  rw [mpd, hdiag, chain_diagonal (fun i (k : Fin 3) => mixSite (x i) k k)]
  have hmv : (Matrix.diagonal fun k => ∏ i, mixSite (x i) k k) *ᵥ (fun _ => (1 : ℝ)) =
      fun k => ∏ i, mixSite (x i) k k := by
    funext a
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases a <;> simp [Matrix.diagonal]
  rw [hmv, dotProduct, Fin.sum_univ_three, prod_mixSite_zero, prod_mixSite_one, prod_mixSite_two]
  rw [show mixLeft n 0 = 1 / 2 from rfl,
    show mixLeft n 1 = ((2 : ℝ) ^ (n + 1))⁻¹ from by simp [mixLeft],
    show mixLeft n 2 = ((2 : ℝ) ^ (n + 1))⁻¹ from by simp [mixLeft]]
  have hN : (1 / 2 : ℝ) * ((2 : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ (n + 1))⁻¹ := by
    rw [one_div, pow_succ, mul_inv_rev, mul_comm]
  rw [hN, mixProb_apply x, neg_one_pow_parity]
  split_ifs <;> ring

/-! ### Summary -/

/-- **The two constant-bond examples of the source** (`DELTA2D2-P29.md` §2.4 (b)), on a chain of `n ≥ 2`
sites: a bond-`2` and a bond-`3` matrix product distribution whose `δ_*(l)` does not depend on `l` for
`l ≤ n - 1`.  Constant bond and growing distance do not force `δ_*` to decay. -/
theorem source_examples_no_decay {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (∃ (l r : Fin 2 → ℝ) (M : Fin n → Bool → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ x, mpd l r M x = pairProb (n := n) x) ∧
          (∀ l', l' ≤ n - 1 → deltaStar (pairProb (n := n)) chainDist l' = Real.log 2)) ∧
    (∃ (l r : Fin 3 → ℝ) (M : Fin n → Bool → Matrix (Fin 3) (Fin 3) ℝ),
        (∀ x, mpd l r M x = mixProb (n := n) x) ∧
          (∀ l', l' ≤ n - 1 →
            deltaStar (mixProb (n := n)) chainDist l' = (3 / 4 : ℝ) * Real.log 3 - Real.log 2)) :=
  ⟨⟨(fun _ => 1), (fun _ => 1), pairSite n, fun x => mpd_pairProb hn x,
    fun _ hl' => deltaStar_pairProb hn hl'⟩,
    ⟨mixLeft n, (fun _ => 1), fun _ b => mixSite b, fun x => mpd_mixProb x,
      fun _ hl' => deltaStar_mixProb hn hl'⟩⟩

/-- **The entries of the source's table, accounted for.**  The long-range pair as the source writes it has
total mass `2` and `δ_*(l) = 2 log 2`; the mixture has `δ_*(l) = 3/4 · log 3 - log 2`. -/
theorem source_examples_no_decay_summary {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (∑ x, sourcePair (n := n) x = 2) ∧
      (∀ l', l' ≤ n - 1 → deltaStar (sourcePair (n := n)) chainDist l' = 2 * Real.log 2) ∧
      (∀ l', l' ≤ n - 1 →
        deltaStar (mixProb (n := n)) chainDist l' = (3 / 4 : ℝ) * Real.log 3 - Real.log 2) :=
  ⟨sum_sourcePair hn, fun _ hl' => deltaStar_sourcePair hn hl', fun _ hl' => deltaStar_mixProb hn hl'⟩

end

end QuantumComplexityTheory.Shallow2DBoundary.ConstantBondSourceExamples
