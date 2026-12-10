/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.GraphStateThreshold
import QuantumComplexityTheory.Shallow2DBoundary.ValtGraphStateRank

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P39-4, the crossing marginals of the complete bipartite graph state

Source: `RANK1-COVER-P39.md`, proposition P39-4 (the row "B：模型内 k = Ω(n)" of §2 and the
statement below it). Take the graph state of `K_{r,r}` (`n = 2r` qubits, `r` on the left shore `L`,
`r` on the right shore `R`, all `r²` `CZ` edges, input `|+⟩^{⊗n}`) and the cut `S = L`.

**What is proved (`p39_4`, for `r ≥ 1`).**

* (i) Every crossing pair `(A, B)` with `A ⊆ L`, `B ⊆ R` and `|A| + |B| ≤ r` is uncorrelated:
  `not_corrPair_kState_of_card_le`. In the repository's terms, the crossing marginal `ρ_{A ∪ B}`
  is a single Kronecker product across `A | B`. `rhoUnionSplit_kState_eq_kron` proves this whenever
  both shores keep a site outside `A` and `B`.
* (ii) Every nonempty `A ⊆ L` is correlated with the whole right shore: `corrPair_kState_kR`.
* (iii) The tensor witness of the cut is `t_× = r + 1 = n / 2 + 1`: `tx_kState`.
* The cut matrix of the cut `L` has rank `2`: `cutRank_kState` (this is in the inventory row; it is
  read from the rank formula `cutRank = 2 ^ f2Rank` of the repository and `f2Rank = 1`).

Sharper than the source: `corrPair_kState_iff` says that `(A, B)` is correlated **exactly** when
both sets are nonempty and one of them is the whole shore. The source proves (i) for `B ≠ R` and
(ii) for `B = R`; the case of a proper `A ⊊ L` with `B = R` is not addressed there.

**Method.** The source writes `|G⟩ = (|E⟩|+⟩ + |O⟩|−⟩)/√2` with `|E⟩`, `|O⟩` the even and the odd
superposition on `L`, and traces out `R ∖ B`. Here the marginal is computed entry by entry.
`rhoUnionSplit_kState` gives the `(a b, a' b')` entry of `ρ_{A ∪ B}` as `2 ^ (-(|A| + |B|))` times
the sign of `|a| |b| + |a'| |b'|`, times two indicators: the weights of `b` and `b'` have the same
parity (dropped when `A = L`), and the weights of `a` and `a'` have the same parity (dropped when
`B = R`). The sum over the traced-out assignments is evaluated with the product formula
`sum_assign_prod_prod`; the two terms `|c₁| |c₂|` of the two amplitudes cancel, which is what
removes the coherence between the branches. The correlated cases follow from four entries that a
Kronecker product cannot have (`kron_diag_contradiction`, `kron_diag_contradiction'`).

**Scope and boundary.** As the source notes, the state is outside the target class (unbounded
degree); this file says nothing about membership, complexity or verifiers. The numeric check
A probe script recomputes the marginals for `r ≤ 4`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace QuantumComplexityTheory.Shallow2DBoundary.BipartiteMarginals

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### Counting bits -/

/-- The number of sites of `T` on which `x` reads `true`. -/
def wOn {n : ℕ} (T : Finset (Fin n)) (x : BitString n) : ℕ := ∑ q ∈ T, (x q).toNat

/-- The number of sites of `A` on which the assignment `a` reads `true`. -/
def wA {n : ℕ} (A : Finset (Fin n)) (a : ↥A → Bool) : ℕ := ∑ q : ↥A, (a q).toNat

/-- A product of the factors `z` or `1` is a power of `z`. -/
lemma prod_ite_pow {n : ℕ} (T : Finset (Fin n)) (x : BitString n) (z : ℂ) :
    (∏ q ∈ T, (if x q = true then z else 1)) = z ^ wOn T x := by
  classical
  classical
  induction T using Finset.induction with
  | empty => simp [wOn]
  | insert a T ha ih =>
    by_cases hxa : x a = true
    · rw [Finset.prod_insert ha, wOn, Finset.sum_insert ha, hxa]
      simp only [ite_true, ih, Bool.toNat_true]
      rw [Nat.add_comm, pow_succ]
      show z * z ^ wOn T x = z ^ wOn T x * z
      ring
    · have hxa' : x a = false := by
        cases hxb : x a with
        | false => rfl
        | true => exact absurd hxb hxa
      rw [Finset.prod_insert ha, wOn, Finset.sum_insert ha, hxa']
      simp only [Bool.false_eq_true, ite_false, ih, Bool.toNat_false]
      rw [Nat.zero_add]
      show (1 : ℂ) * z ^ wOn T x = z ^ wOn T x
      rw [one_mul]

/-- The weight of an assignment equals the weight of every bit string that extends it. -/
lemma wA_eq_wOn {n : ℕ} (A : Finset (Fin n)) (a : ↥A → Bool) (x : BitString n)
    (hx : ∀ q : ↥A, x q.val = a q) : wA A a = wOn A x := by
  rw [wA, wOn, ← Finset.sum_coe_sort A (fun q => (x q).toNat)]
  exact Finset.sum_congr rfl fun q _ => by rw [hx q]

/-! ### The two shores of `K_{r,r}` -/

variable (r : ℕ)

/-- The left shore: the first `r` sites. -/
def kL (r : ℕ) : Finset (Fin (r + r)) := Finset.univ.filter (fun i => i.val < r)

/-- The right shore: the last `r` sites. -/
def kR (r : ℕ) : Finset (Fin (r + r)) := Finset.univ.filter (fun i => r ≤ i.val)

@[simp] lemma mem_kL {r : ℕ} {i : Fin (r + r)} : i ∈ kL r ↔ i.val < r := by simp [kL]

@[simp] lemma mem_kR {r : ℕ} {i : Fin (r + r)} : i ∈ kR r ↔ r ≤ i.val := by simp [kR]

lemma kL_eq_image (r : ℕ) :
    kL r = Finset.univ.image (Fin.castLE (Nat.le_add_right r r)) := by
  ext i
  constructor
  · intro hi
    refine Finset.mem_image.mpr ⟨⟨i.val, mem_kL.mp hi⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp
  · intro hi
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hi
    rw [← hj]
    simp

lemma kR_eq_image (r : ℕ) : kR r = Finset.univ.image (Fin.natAdd r) := by
  ext i
  constructor
  · intro hi
    have h := mem_kR.mp hi
    refine Finset.mem_image.mpr ⟨⟨i.val - r, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp [Fin.natAdd]
    omega
  · intro hi
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hi
    rw [← hj]
    simp

lemma card_kL (r : ℕ) : (kL r).card = r := by
  rw [kL_eq_image, Finset.card_image_of_injective _ (Fin.castLE_injective (Nat.le_add_right r r)), Finset.card_univ,
    Fintype.card_fin]

lemma card_kR (r : ℕ) : (kR r).card = r := by
  rw [kR_eq_image, Finset.card_image_of_injective _ (Fin.natAdd_injective _ r), Finset.card_univ,
    Fintype.card_fin]

lemma disjoint_kL_kR (r : ℕ) : Disjoint (kL r) (kR r) := by
  rw [Finset.disjoint_left]
  intro i hiL hiR
  have h1 := mem_kL.mp hiL
  have h2 := mem_kR.mp hiR
  omega

lemma union_kL_kR (r : ℕ) : kL r ∪ kR r = Finset.univ := by
  ext i
  have h1 : i.val < r ∨ r ≤ i.val := lt_or_ge i.val r
  simp [h1]

lemma complFinset_kL (r : ℕ) : complFinset (kL r) = kR r := by
  ext i
  simp [complFinset]

/-- The edge set of `K_{r,r}`: every pair with one end on each shore. -/
def kEdges (r : ℕ) : Finset (Fin (r + r) × Fin (r + r)) := kL r ×ˢ kR r

/-- **The graph state of `K_{r,r}`.** -/
def kState (r : ℕ) : State (r + r) := graphState (kEdges r)

/-- The phase of the `CZ` layer of `K_{r,r}`. -/
lemma czPhase_kEdges (r : ℕ) (x : BitString (r + r)) :
    czPhase (kEdges r) x = (-1 : ℂ) ^ (wOn (kL r) x * wOn (kR r) x) := by
  classical
  unfold czPhase kEdges
  rw [Finset.prod_product]
  have inner : ∀ l ∈ kL r,
      (∏ y ∈ kR r, (if x l = true ∧ x y = true then (-1 : ℂ) else 1))
        = (if x l = true then (-1 : ℂ) ^ wOn (kR r) x else 1) := by
    intro l _
    by_cases hx : x l = true
    · rw [hx]
      simp only [ite_true, true_and]
      exact prod_ite_pow _ x _
    · have hx' : x l = false := by
        cases hxb : x l with
        | false => rfl
        | true => exact absurd hxb hx
      rw [hx']
      simp
  rw [Finset.prod_congr rfl inner, prod_ite_pow]
  rw [mul_comm (wOn (kL r) x) (wOn (kR r) x), pow_mul]

/-- The normalisation of the graph state of `K_{r,r}`. -/
lemma plusState_add_self (r : ℕ) (x : BitString (r + r)) :
    plusState (r + r) x = ((2 : ℂ) ^ r)⁻¹ := by
  have h1 : (2 : ℝ) ^ (r + r) = ((2 : ℝ) ^ r) ^ 2 := by rw [pow_two, ← pow_add]
  have h2 : Real.sqrt ((2 : ℝ) ^ (r + r)) = (2 : ℝ) ^ r := by
    rw [h1, Real.sqrt_sq (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r)]
  unfold plusState
  rw [h2]
  have h3 : (((2 : ℝ) ^ r : ℝ) : ℂ) = (2 : ℂ) ^ r := by exact_mod_cast rfl
  rw [h3]

/-- **The amplitude of the graph state of `K_{r,r}`**: uniform, times the sign of the product of the
weights of the two shores. -/
lemma kState_apply (r : ℕ) (x : BitString (r + r)) :
    kState r x = ((2 : ℂ) ^ r)⁻¹ * (-1 : ℂ) ^ (wOn (kL r) x * wOn (kR r) x) := by
  unfold kState
  rw [graphState_apply, czPhase_kEdges, plusState_add_self, mul_comm]

/-! ### Signs -/

lemma neg_one_pow_eq_one_of_even {k : ℕ} (h : k % 2 = 0) : (-1 : ℂ) ^ k = 1 := by
  have hk : k = 2 * (k / 2) := by
    have h' := Nat.div_add_mod k 2
    omega
  rw [hk, pow_mul]
  norm_num

lemma neg_one_pow_eq_neg_one_of_odd {k : ℕ} (h : k % 2 = 1) : (-1 : ℂ) ^ k = -1 := by
  have hk : k = 2 * (k / 2) + 1 := by
    have h' := Nat.div_add_mod k 2
    omega
  rw [hk, pow_add, pow_mul, pow_one]
  norm_num

/-- `1 + (-1) ^ k` is `0` for odd `k` and `2` for even `k`. -/
lemma one_add_neg_one_pow (k : ℕ) : 1 + (-1 : ℂ) ^ k = if k % 2 = 1 then 0 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [neg_one_pow_eq_one_of_even h, h]
    norm_num
  · rw [neg_one_pow_eq_neg_one_of_odd h, h]
    norm_num

/-- A power of `-1` is real. -/
lemma star_neg_one_pow (k : ℕ) : star ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k := by
  rw [star_pow]
  congr 1
  simp

/-- A power of a real number is real. -/
lemma star_two_pow (k : ℕ) : star ((2 : ℂ) ^ k) = (2 : ℂ) ^ k := by
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := rfl
  rw [h2, ← Complex.ofReal_pow, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]

/-- The squared modulus of the normalisation of the graph state of `K_{r,r}`. -/
lemma normSq_const (r : ℕ) :
    ((2 : ℂ) ^ r)⁻¹ * star (((2 : ℂ) ^ r)⁻¹) = ((2 : ℂ) ^ (r + r))⁻¹ := by
  have h1 : ((2 : ℂ) ^ r)⁻¹ = (Complex.ofReal (((2 : ℝ) ^ r)⁻¹)) := by
    simp only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
  have h2 : ((2 : ℂ) ^ (r + r))⁻¹ = (Complex.ofReal (((2 : ℝ) ^ (r + r))⁻¹)) := by
    simp only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [h1, h2, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  rw [← mul_inv_rev, ← pow_add]

/-- Pulling the conjugated normalisation to the front. -/
lemma mul_star_split (C x y : ℂ) : C * x * (y * star C) = (C * star C) * (x * y) := by ring

/-- **The sign of the product of two amplitudes.** With the weights `α + γ₁`, `β + γ₂` of the first
string and `α' + γ₁`, `β' + γ₂` of the second, the sign of the product of the two amplitudes splits
into the sign of `α β + α' β'` and two factors that depend on `γ₁` and on `γ₂` only. -/
lemma phase_expand (α α' β β' γ₁ γ₂ : ℕ) :
    (-1 : ℂ) ^ ((α + γ₁) * (β + γ₂) + (α' + γ₁) * (β' + γ₂))
      = (-1 : ℂ) ^ (α * β + α' * β') * ((-1 : ℂ) ^ (β + β')) ^ γ₁
        * ((-1 : ℂ) ^ (α + α')) ^ γ₂ := by
  have hE : (α + γ₁) * (β + γ₂) + (α' + γ₁) * (β' + γ₂)
      = (α * β + α' * β') + (β + β') * γ₁ + (α + α') * γ₂ + 2 * (γ₁ * γ₂) := by ring
  rw [hE, pow_add, pow_add, pow_add, pow_mul, pow_mul]
  have h2 : ((-1 : ℂ) ^ (2 * (γ₁ * γ₂))) = 1 := by
    rw [pow_mul]
    norm_num
  rw [h2, mul_one]

/-- A power of `0` or `2`: the factor `2 ^ |X|`, times an indicator that vanishes exactly when the
base is `0` and `X` is not empty. -/
lemma pow_ite_zero_two_finset (c : Prop) [Decidable c] {ι : Type*} (X : Finset ι) :
    (if c then (0 : ℂ) else 2) ^ X.card = 2 ^ X.card * (if c ∧ X.Nonempty then 0 else 1) := by
  by_cases hc : c
  · by_cases hn : X.Nonempty
    · rw [ite_eq_left hc, ite_eq_left ⟨hc, hn⟩, zero_pow (Finset.card_ne_zero.mpr hn), mul_zero]
    · have hnc : ¬ 0 < X.card := fun h => hn (Finset.card_pos.mp h)
      have h0 : X.card = 0 := by omega
      rw [ite_eq_left hc, ite_eq_right (fun h => hn h.2), h0]
      simp
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.1), mul_one]

/-- The normalisation of the entries: `2 ^ (-(2r)) 2 ^ (r - a) 2 ^ (r - b) = 2 ^ (-(a + b))`. -/
lemma two_pow_normalize (r a b : ℕ) (ha : a ≤ r) (hb : b ≤ r) :
    ((2 : ℂ) ^ (r + r))⁻¹ * (2 : ℂ) ^ (r - a) * (2 : ℂ) ^ (r - b)
      = ((2 : ℂ) ^ (a + b))⁻¹ := by
  rw [mul_assoc, ← pow_add]
  have hE2 : r - a + (r - b) = (r + r) - (a + b) := by omega
  have hE : r + r = ((r + r) - (a + b)) + (a + b) := by omega
  rw [hE2]
  have hpow : (2 : ℂ) ^ (r + r) = (2 : ℂ) ^ ((r + r) - (a + b)) * (2 : ℂ) ^ (a + b) := by
    rw [← pow_add, ← hE]
  rw [hpow, mul_inv_rev]
  field_simp

/-! ### Weights of glued strings -/

lemma wOn_congr {n : ℕ} (T : Finset (Fin n)) (x y : BitString n) (h : ∀ q ∈ T, x q = y q) :
    wOn T x = wOn T y := by
  unfold wOn
  exact Finset.sum_congr rfl fun q hq => by rw [h q hq]

/-- On `A` the glued string reads the assignment `a`. -/
lemma wOn_A_glue_combine {n : ℕ} (A B : Finset (Fin n)) (hdisj : Disjoint A B) (a : ↥A → Bool)
    (b : ↥B → Bool) (c : ComplAssign (A ∪ B)) :
    wOn A (glueBits (A ∪ B) (combine A B a b) c) = wA A a := by
  refine (wA_eq_wOn A a _ fun q => ?_).symm
  rw [glueBits_of_mem (Finset.mem_union_left B q.2)]
  show (combine A B a b ⟨q.val, _⟩) = a q
  simp only [combine, show (q : Fin n) ∈ A from q.2, dite_true]

/-- On `B` the glued string reads the assignment `b`. -/
lemma wOn_B_glue_combine {n : ℕ} (A B : Finset (Fin n)) (hdisj : Disjoint A B) (a : ↥A → Bool)
    (b : ↥B → Bool) (c : ComplAssign (A ∪ B)) :
    wOn B (glueBits (A ∪ B) (combine A B a b) c) = wA B b := by
  refine (wA_eq_wOn B b _ fun q => ?_).symm
  rw [glueBits_of_mem (Finset.mem_union_right A q.2)]
  show (if h : (q : Fin n) ∈ A then a ⟨q, h⟩ else b ⟨q, _⟩) = b q
  rw [dite_eq_right fun h => Finset.disjoint_right.mp hdisj q.2 h]

/-- A power of the weight of a glued string on a set `X` of sites outside `T` is a product of
per-site factors read from the complement assignment `c`, indexed by the sites of `X` seen inside
the complement of `T`. -/
lemma pow_wOn_sdiff_glue {n : ℕ} (T X : Finset (Fin n)) (hX : ∀ q ∈ X, q ∉ T) (p : ↥T → Bool)
    (c : ComplAssign T) (z : ℂ)
    (Y : Finset (ComplIndex T))
    (hY : Y = Finset.univ.filter (fun q : ComplIndex T => (q : Fin n) ∈ X)) :
    z ^ wOn X (glueBits T p c) = ∏ q ∈ Y, z ^ (c q).toNat := by
  classical
  subst hY
  rw [wOn, ← Finset.prod_pow_eq_pow_sum]
  have himg : (Finset.univ.filter (fun q : ComplIndex T => (q : Fin n) ∈ X))
      = Finset.univ.image (fun q : ↥X =>
        (⟨(q : Fin n), mem_complFilter.mpr (hX q q.2)⟩ : ComplIndex T)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨⟨(q : Fin n), h⟩, rfl⟩
    · rintro ⟨q, -, rfl⟩
      exact q.2
  rw [himg, Finset.prod_image (fun q₁ q₂ h => by simp), ← Finset.prod_coe_sort X
    (fun q => z ^ (glueBits T p c q).toNat)]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [glueBits_of_not_mem (hX q q.2)]

/-- **Summing a product of per-site factors over all assignments.** When `X₁` and `X₂` partition
the sites, the sum over all assignments `f` of a product of factors read on `X₁` times a product of
factors read on `X₂` is the product of the two-term sums, over `X₁` and over `X₂`. Both hypotheses
are needed: a site in `X₁ ∩ X₂` couples the two factors, and a site outside `X₁ ∪ X₂` contributes
the two-term sum `1 + 1`. -/
lemma sum_assign_prod_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (X₁ X₂ : Finset ι)
    (hdisj : Disjoint X₁ X₂) (hcover : X₁ ∪ X₂ = Finset.univ) (g₁ g₂ : Bool → ℂ) :
    (∑ f : ι → Bool, (∏ q ∈ X₁, g₁ (f q)) * (∏ q ∈ X₂, g₂ (f q))) =
      (∏ _q ∈ X₁, (g₁ false + g₁ true)) * (∏ _q ∈ X₂, (g₂ false + g₂ true)) := by
  classical
  set G : ι → Bool → ℂ := fun q b => (if q ∈ X₁ then g₁ b else 1) * (if q ∈ X₂ then g₂ b else 1)
    with hG
  have e1 : (Finset.univ.filter (fun q : ι => q ∈ X₁)) = X₁ := by ext q; simp
  have e2 : (Finset.univ.filter (fun q : ι => q ∈ X₂)) = X₂ := by ext q; simp
  have t1 := Finset.prod_filter (s := Finset.univ) (fun q : ι => q ∈ X₁)
    (fun q => g₁ false + g₁ true)
  have t2 := Finset.prod_filter (s := Finset.univ) (fun q : ι => q ∈ X₂)
    (fun q => g₂ false + g₂ true)
  rw [e1] at t1
  rw [e2] at t2
  have hmem : ∀ q : ι, q ∈ X₁ ∨ q ∈ X₂ := by
    intro q
    have h := (Finset.mem_union.mp (hcover ▸ Finset.mem_univ q))
    simpa using h
  have hB : (∏ q ∈ X₁, (g₁ false + g₁ true)) * (∏ q ∈ X₂, (g₂ false + g₂ true))
      = ∏ q, ∑ b : Bool, G q b := by
    rw [t1, t2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    simp only [hG, Fintype.sum_bool]
    rcases hmem q with h1 | h1
    · have h2 : q ∉ X₂ := fun h => Finset.disjoint_left.mp hdisj h1 h
      simp only [ite_eq_left h1, ite_eq_right h2, mul_one]
      ring
    · have h2 : q ∉ X₁ := fun h => Finset.disjoint_right.mp hdisj h1 h
      simp only [ite_eq_right h2, ite_eq_left h1, one_mul]
      ring
  have hA' : ∀ f : ι → Bool,
      (∏ q ∈ X₁, g₁ (f q)) * (∏ q ∈ X₂, g₂ (f q)) = ∏ q, G q (f q) := by
    intro f
    have u1 := Finset.prod_filter (s := Finset.univ) (fun q : ι => q ∈ X₁) (fun q => g₁ (f q))
    have u2 := Finset.prod_filter (s := Finset.univ) (fun q : ι => q ∈ X₂) (fun q => g₂ (f q))
    rw [e1] at u1
    rw [e2] at u2
    rw [u1, u2, ← Finset.prod_mul_distrib, hG]
  have hu : (∏ q, ∑ b : Bool, G q b) = ∑ f : ι → Bool, ∏ q, G q (f q) := by
    simp only [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [hB]
  exact (Finset.sum_congr rfl fun f _ => hA' f).trans hu.symm

/-! ### The shores outside `A` and `B` -/

/-- Every site lies on one of the two shores. -/
lemma mem_kL_or_kR (r : ℕ) (q : Fin (r + r)) : q ∈ kL r ∨ q ∈ kR r := by
  rcases lt_or_ge q.val r with h | h
  · exact Or.inl (mem_kL.mpr h)
  · exact Or.inr (mem_kR.mpr h)

/-- `A` and `B` are disjoint: they lie on different shores. -/
lemma disjoint_of_kL_kR (r : ℕ) {A B : Finset (Fin (r + r))} (hA : A ⊆ kL r) (hB : B ⊆ kR r) :
    Disjoint A B := by
  rw [Finset.disjoint_left]
  intro i hiA hiB
  have h1 := mem_kL.mp (hA hiA)
  have h2 := mem_kR.mp (hB hiB)
  omega

/-- The sites of the left shore outside `A`, as sites of the complement of `A ∪ B`. -/
def compL (r : ℕ) (A B : Finset (Fin (r + r))) : Finset (ComplIndex (A ∪ B)) :=
  Finset.univ.filter (fun q => (q : Fin (r + r)) ∈ kL r \ A)

/-- The sites of the right shore outside `B`, as sites of the complement of `A ∪ B`. -/
def compR (r : ℕ) (A B : Finset (Fin (r + r))) : Finset (ComplIndex (A ∪ B)) :=
  Finset.univ.filter (fun q => (q : Fin (r + r)) ∈ kR r \ B)

lemma not_mem_union_of_mem_sdiff_kL (r : ℕ) {A B : Finset (Fin (r + r))} (hA : A ⊆ kL r)
    (hB : B ⊆ kR r) {q : Fin (r + r)} (hq : q ∈ kL r \ A) : q ∉ A ∪ B := by
  intro h
  rcases Finset.mem_union.mp h with h' | h'
  · exact (Finset.mem_sdiff.mp hq).2 h'
  · exact Finset.disjoint_left.mp (disjoint_kL_kR r) (Finset.mem_sdiff.mp hq).1 (hB h')

lemma not_mem_union_of_mem_sdiff_kR (r : ℕ) {A B : Finset (Fin (r + r))} (hA : A ⊆ kL r)
    (hB : B ⊆ kR r) {q : Fin (r + r)} (hq : q ∈ kR r \ B) : q ∉ A ∪ B := by
  intro h
  rcases Finset.mem_union.mp h with h' | h'
  · exact Finset.disjoint_left.mp (disjoint_kL_kR r) (hA h') (Finset.mem_sdiff.mp hq).1
  · exact (Finset.mem_sdiff.mp hq).2 h'

/-- The traced-out sites of the left shore, seen inside the complement of `A ∪ B`. -/
lemma compL_eq_image (r : ℕ) {A B : Finset (Fin (r + r))} (hA : A ⊆ kL r) (hB : B ⊆ kR r) :
    compL r A B = Finset.univ.image (fun q : ↥(kL r \ A) =>
      (⟨(q : Fin (r + r)), mem_complFilter.mpr (not_mem_union_of_mem_sdiff_kL r hA hB q.2)⟩ :
        ComplIndex (A ∪ B))) := by
  ext q
  simp only [compL, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    exact ⟨⟨(q : Fin (r + r)), h⟩, rfl⟩
  · rintro ⟨q, -, rfl⟩
    exact q.2

/-- There are as many traced-out sites on the left shore as sites of the left shore outside `A`. -/
lemma card_compL (r : ℕ) {A B : Finset (Fin (r + r))} (hA : A ⊆ kL r) (hB : B ⊆ kR r) :
    (compL r A B).card = (kL r \ A).card := by
  rw [compL_eq_image r hA hB]
  rw [Finset.card_image_of_injective _ (fun q₁ q₂ h => by simpa using h), Finset.card_univ,
    Fintype.card_coe]

/-- The traced-out sites of the right shore, seen inside the complement of `A ∪ B`. -/
lemma compR_eq_image (r : ℕ) {A B : Finset (Fin (r + r))} (hA : A ⊆ kL r) (hB : B ⊆ kR r) :
    compR r A B = Finset.univ.image (fun q : ↥(kR r \ B) =>
      (⟨(q : Fin (r + r)), mem_complFilter.mpr (not_mem_union_of_mem_sdiff_kR r hA hB q.2)⟩ :
        ComplIndex (A ∪ B))) := by
  ext q
  simp only [compR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    exact ⟨⟨(q : Fin (r + r)), h⟩, rfl⟩
  · rintro ⟨q, -, rfl⟩
    exact q.2

/-- There are as many traced-out sites on the right shore as sites of the right shore outside `B`. -/
lemma card_compR (r : ℕ) {A B : Finset (Fin (r + r))} (hA : A ⊆ kL r) (hB : B ⊆ kR r) :
    (compR r A B).card = (kR r \ B).card := by
  rw [compR_eq_image r hA hB]
  rw [Finset.card_image_of_injective _ (fun q₁ q₂ h => by simpa using h), Finset.card_univ,
    Fintype.card_coe]

/-- The two blocks of traced-out sites are disjoint. -/
lemma disjoint_compL_compR (r : ℕ) (A B : Finset (Fin (r + r))) :
    Disjoint (compL r A B) (compR r A B) := by
  rw [Finset.disjoint_left]
  intro q hqL hqR
  exact Finset.disjoint_left.mp (disjoint_kL_kR r)
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqL).2).1
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqR).2).1

/-- The two blocks of traced-out sites cover the complement of `A ∪ B`. -/
lemma compL_union_compR (r : ℕ) (A B : Finset (Fin (r + r))) :
    compL r A B ∪ compR r A B = Finset.univ := by
  ext q
  have hnot : (q : Fin (r + r)) ∉ A ∪ B := (Finset.mem_filter.mp q.2).2
  simp only [compL, compR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, Finset.mem_univ, iff_true]
  rcases mem_kL_or_kR r (q : Fin (r + r)) with h | h
  · exact Or.inl ⟨h, fun hAq => hnot (Finset.mem_union_left B hAq)⟩
  · exact Or.inr ⟨h, fun hBq => hnot (Finset.mem_union_right A hBq)⟩

/-- The weight of a glued string on the left shore splits at `A`. -/
lemma wOn_kL_glue (r : ℕ) {A B : Finset (Fin (r + r))} (hA : A ⊆ kL r) (p : ↥(A ∪ B) → Bool)
    (c : ComplAssign (A ∪ B)) :
    wOn (kL r) (glueBits (A ∪ B) p c)
      = wOn A (glueBits (A ∪ B) p c) + wOn (kL r \ A) (glueBits (A ∪ B) p c) := by
  have h := Finset.sum_sdiff (s₁ := A) (s₂ := kL r) (f := fun q => (glueBits (A ∪ B) p c q).toNat) hA
  exact h.symm.trans (add_comm _ _)

/-- The weight of a glued string on the right shore splits at `B`. -/
lemma wOn_kR_glue (r : ℕ) {A B : Finset (Fin (r + r))} (hB : B ⊆ kR r) (p : ↥(A ∪ B) → Bool)
    (c : ComplAssign (A ∪ B)) :
    wOn (kR r) (glueBits (A ∪ B) p c)
      = wOn B (glueBits (A ∪ B) p c) + wOn (kR r \ B) (glueBits (A ∪ B) p c) := by
  have h := Finset.sum_sdiff (s₁ := B) (s₂ := kR r) (f := fun q => (glueBits (A ∪ B) p c q).toNat) hB
  exact h.symm.trans (add_comm _ _)

/-- **The entries of the crossing marginal `ρ_{A ∪ B}` of the graph state of `K_{r,r}`.** With
`A` on the left shore and `B` on the right shore, the entry `(a b, a' b')` is
`2 ^ (-(|A| + |B|))` times the sign of `|a| |b| + |a'| |b'|`, times the indicator that `|b|` and
`|b'|` have the same parity (dropped when `A` is the whole left shore), times the indicator that
`|a|` and `|a'|` have the same parity (dropped when `B` is the whole right shore). -/
lemma rhoUnionSplit_kState (r : ℕ) {A B : Finset (Fin (r + r))} (hA : A ⊆ kL r)
    (hB : B ⊆ complFinset (kL r)) (hdisj : Disjoint A B) (a a' : ↥A → Bool) (b b' : ↥B → Bool) :
    rhoUnionSplit (kState r) (kL r) A B hA hB hdisj (a, b) (a', b') =
      ((2 : ℂ) ^ (A.card + B.card))⁻¹ * (-1 : ℂ) ^ (wA A a * wA B b + wA A a' * wA B b')
        * (if (kL r \ A).Nonempty ∧ (wA B b + wA B b') % 2 = 1 then (0 : ℂ) else 1)
        * (if (kR r \ B).Nonempty ∧ (wA A a + wA A a') % 2 = 1 then (0 : ℂ) else 1) := by
  classical
  have hBR : B ⊆ kR r := hB.trans_eq (complFinset_kL r)
  have hnotL : ∀ q ∈ kL r \ A, q ∉ A ∪ B := fun q hq => not_mem_union_of_mem_sdiff_kL r hA hBR hq
  have hnotR : ∀ q ∈ kR r \ B, q ∉ A ∪ B := fun q hq => not_mem_union_of_mem_sdiff_kR r hA hBR hq
  -- the value of one term of the sum
  have hterm : ∀ c : ComplAssign (A ∪ B),
      kState r (glueBits (A ∪ B) (combine A B a b) c)
          * star (kState r (glueBits (A ∪ B) (combine A B a' b') c))
        = (((2 : ℂ) ^ (r + r))⁻¹ * (-1 : ℂ) ^ (wA A a * wA B b + wA A a' * wA B b'))
          * ((∏ q ∈ compL r A B, ((-1 : ℂ) ^ (wA B b + wA B b')) ^ (c q).toNat)
            * (∏ q ∈ compR r A B, ((-1 : ℂ) ^ (wA A a + wA A a')) ^ (c q).toNat)) := by
    intro c
    have hAa : wOn A (glueBits (A ∪ B) (combine A B a b) c) = wA A a :=
      wOn_A_glue_combine A B hdisj a b c
    have hAa' : wOn A (glueBits (A ∪ B) (combine A B a' b') c) = wA A a' :=
      wOn_A_glue_combine A B hdisj a' b' c
    have hBb : wOn B (glueBits (A ∪ B) (combine A B a b) c) = wA B b :=
      wOn_B_glue_combine A B hdisj a b c
    have hBb' : wOn B (glueBits (A ∪ B) (combine A B a' b') c) = wA B b' :=
      wOn_B_glue_combine A B hdisj a' b' c
    -- outside `A ∪ B` both glued strings read `c`
    have hγ₁ : wOn (kL r \ A) (glueBits (A ∪ B) (combine A B a' b') c)
        = wOn (kL r \ A) (glueBits (A ∪ B) (combine A B a b) c) :=
      wOn_congr _ _ _ fun q hq => by
        rw [glueBits_of_not_mem (hnotL q hq), glueBits_of_not_mem (hnotL q hq)]
    have hγ₂ : wOn (kR r \ B) (glueBits (A ∪ B) (combine A B a' b') c)
        = wOn (kR r \ B) (glueBits (A ∪ B) (combine A B a b) c) :=
      wOn_congr _ _ _ fun q hq => by
        rw [glueBits_of_not_mem (hnotR q hq), glueBits_of_not_mem (hnotR q hq)]
    rw [kState_apply, kState_apply, wOn_kL_glue r hA, wOn_kL_glue r hA, wOn_kR_glue r hBR,
      wOn_kR_glue r hBR, hAa, hAa', hBb, hBb', hγ₁, hγ₂]
    rw [star_mul, star_neg_one_pow, mul_star_split, normSq_const, ← pow_add]
    rw [phase_expand (wA A a) (wA A a') (wA B b) (wA B b')
      (wOn (kL r \ A) (glueBits (A ∪ B) (combine A B a b) c))
      (wOn (kR r \ B) (glueBits (A ∪ B) (combine A B a b) c))]
    rw [pow_wOn_sdiff_glue (A ∪ B) (kL r \ A) hnotL _ c _ (compL r A B) rfl,
      pow_wOn_sdiff_glue (A ∪ B) (kR r \ B) hnotR _ c _ (compR r A B) rfl]
    ring
  -- the sum
  have hsum : (∑ c : ComplAssign (A ∪ B),
      kState r (glueBits (A ∪ B) (combine A B a b) c)
        * star (kState r (glueBits (A ∪ B) (combine A B a' b') c)))
      = (((2 : ℂ) ^ (r + r))⁻¹ * (-1 : ℂ) ^ (wA A a * wA B b + wA A a' * wA B b'))
        * ((∏ _q ∈ compL r A B, (1 + (-1 : ℂ) ^ (wA B b + wA B b')))
          * (∏ _q ∈ compR r A B, (1 + (-1 : ℂ) ^ (wA A a + wA A a')))) := by
    have hstep : (∑ c : ComplAssign (A ∪ B),
        (((2 : ℂ) ^ (r + r))⁻¹ * (-1 : ℂ) ^ (wA A a * wA B b + wA A a' * wA B b'))
          * ((∏ q ∈ compL r A B, ((-1 : ℂ) ^ (wA B b + wA B b')) ^ (c q).toNat)
            * (∏ q ∈ compR r A B, ((-1 : ℂ) ^ (wA A a + wA A a')) ^ (c q).toNat)))
        = (((2 : ℂ) ^ (r + r))⁻¹ * (-1 : ℂ) ^ (wA A a * wA B b + wA A a' * wA B b'))
          * ∑ c : ComplAssign (A ∪ B),
            (∏ q ∈ compL r A B, ((-1 : ℂ) ^ (wA B b + wA B b')) ^ (c q).toNat)
              * (∏ q ∈ compR r A B, ((-1 : ℂ) ^ (wA A a + wA A a')) ^ (c q).toNat) :=
      (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl (fun c _ => hterm c), hstep]
    rw [sum_assign_prod_prod (compL r A B) (compR r A B) (disjoint_compL_compR r A B)
      (compL_union_compR r A B) (fun x : Bool => ((-1 : ℂ) ^ (wA B b + wA B b')) ^ x.toNat)
      (fun x : Bool => ((-1 : ℂ) ^ (wA A a + wA A a')) ^ x.toNat)]
    simp only [Bool.toNat_false, Bool.toNat_true, pow_zero, pow_one]
  -- unfold the entry
  rw [rhoUnionSplit, Matrix.submatrix_apply, unionRhoRowEquiv_symm_eq_combine,
    unionRhoRowEquiv_symm_eq_combine, rho_apply, hsum]
  -- arithmetic
  have hcardL : (kL r \ A).card = r - A.card := by
    have h := Finset.card_sdiff_add_card (kL r) A
    rw [Finset.union_eq_left.mpr hA, card_kL] at h
    omega
  have hcardR : (kR r \ B).card = r - B.card := by
    have h := Finset.card_sdiff_add_card (kR r) B
    rw [Finset.union_eq_left.mpr hBR, card_kR] at h
    omega
  have hcardA : A.card ≤ r := by
    have h := Finset.card_le_card hA
    rw [card_kL] at h
    exact h
  have hcardB : B.card ≤ r := by
    have h := Finset.card_le_card hBR
    rw [card_kR] at h
    exact h
  simp only [one_add_neg_one_pow, Finset.prod_const, card_compL r hA hBR, card_compR r hA hBR]
  rw [pow_ite_zero_two_finset, pow_ite_zero_two_finset]
  simp only [and_comm]
  by_cases h1 : (kL r \ A).Nonempty ∧ (wA B b + wA B b') % 2 = 1
  · rw [ite_eq_left h1]
    ring
  · rw [ite_eq_right h1, mul_one]
    by_cases h2 : (kR r \ B).Nonempty ∧ (wA A a + wA A a') % 2 = 1
    · rw [ite_eq_left h2]
      ring
    · rw [ite_eq_right h2, mul_one]
      have hn := two_pow_normalize r A.card B.card hcardA hcardB
      rw [hcardL, hcardR]
      calc ((2 : ℂ) ^ (r + r))⁻¹ * (-1 : ℂ) ^ (wA A a * wA B b + wA A a' * wA B b')
            * ((2 : ℂ) ^ (r - A.card) * (2 : ℂ) ^ (r - B.card))
          = (((2 : ℂ) ^ (r + r))⁻¹ * (2 : ℂ) ^ (r - A.card) * (2 : ℂ) ^ (r - B.card))
            * (-1 : ℂ) ^ (wA A a * wA B b + wA A a' * wA B b') := by ring
        _ = ((2 : ℂ) ^ (A.card + B.card))⁻¹ * (-1 : ℂ) ^ (wA A a * wA B b + wA A a' * wA B b') := by
            rw [hn]
        _ = ((2 : ℂ) ^ (A.card + B.card))⁻¹ * (-1 : ℂ) ^ (wA A a * wA B b + wA A a' * wA B b') * 1 * 1 := by ring

/-! ### Two contradictions read off the entries of a Kronecker product -/

/-- **Four entries that a Kronecker product cannot have**: in a block with `X`-indices `x₁, x₂` and
`Y`-indices `y₁, y₂`, the two diagonal entries equal `c`, the off-diagonal entry of the first row
equals `c`, and the off-diagonal entry of the second row equals `-c`. -/
lemma kron_diag_contradiction {ι κ : Type*} (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ)
    (x₁ x₂ : ι) (y₁ y₂ : κ) {c : ℂ} (hc : c ≠ 0)
    (e₁₁ : X x₁ x₁ * Y y₁ y₁ = c) (e₂₁ : X x₂ x₂ * Y y₁ y₁ = c)
    (e₁₂ : X x₁ x₁ * Y y₁ y₂ = c) (e₂₂ : X x₂ x₂ * Y y₁ y₂ = -c) : False := by
  have h1 : (X x₁ x₁ * Y y₁ y₁) * (X x₂ x₂ * Y y₁ y₂) = c * -c := by rw [e₁₁, e₂₂]
  have h2 : (X x₂ x₂ * Y y₁ y₁) * (X x₁ x₁ * Y y₁ y₂) = c * c := by rw [e₂₁, e₁₂]
  have h3 : (X x₁ x₁ * Y y₁ y₁) * (X x₂ x₂ * Y y₁ y₂)
      = (X x₂ x₂ * Y y₁ y₁) * (X x₁ x₁ * Y y₁ y₂) := by ring
  rw [h1] at h3
  have h4 : c * -c = c * c := h3.trans h2
  have h5 : (2 : ℂ) * (c * c) = 0 := by linear_combination -h4
  exact hc (mul_self_eq_zero.mp (mul_eq_zero.mp h5 |>.resolve_left two_ne_zero))

/-- **Four entries that a Kronecker product cannot have**, with the roles of the two factors
exchanged. -/
lemma kron_diag_contradiction' {ι κ : Type*} (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ)
    (x₁ x₂ : ι) (y₁ y₂ : κ) {c : ℂ} (hc : c ≠ 0)
    (e₁₁ : X x₁ x₁ * Y y₁ y₁ = c) (e₁₂ : X x₁ x₁ * Y y₂ y₂ = c)
    (e₂₁ : X x₁ x₂ * Y y₁ y₁ = c) (e₂₂ : X x₁ x₂ * Y y₂ y₂ = -c) : False := by
  have h1 : (X x₁ x₁ * Y y₁ y₁) * (X x₁ x₂ * Y y₂ y₂) = c * -c := by rw [e₁₁, e₂₂]
  have h2 : (X x₁ x₂ * Y y₁ y₁) * (X x₁ x₁ * Y y₂ y₂) = c * c := by rw [e₂₁, e₁₂]
  have h3 : (X x₁ x₁ * Y y₁ y₁) * (X x₁ x₂ * Y y₂ y₂)
      = (X x₁ x₂ * Y y₁ y₁) * (X x₁ x₁ * Y y₂ y₂) := by ring
  rw [h1] at h3
  have h4 : c * -c = c * c := h3.trans h2
  have h5 : (2 : ℂ) * (c * c) = 0 := by linear_combination -h4
  exact hc (mul_self_eq_zero.mp (mul_eq_zero.mp h5 |>.resolve_left two_ne_zero))

/-- A proper subset leaves a site outside. -/
lemma sdiff_nonempty_of_ne {n : ℕ} {S T : Finset (Fin n)} (hTS : T ⊆ S) (h : T ≠ S) :
    (S \ T).Nonempty := by
  by_contra hn
  have he : S \ T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  have hsub : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp he
  exact h (Finset.Subset.antisymm hTS hsub)

/-- A positive power of `2` has a nonzero inverse. -/
lemma inv_two_pow_ne_zero (k : ℕ) : ((2 : ℂ) ^ k)⁻¹ ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ two_ne_zero)

/-! ### Two special assignments -/

/-- The all-`false` assignment on `A`. -/
def aFalse {n : ℕ} (A : Finset (Fin n)) : ↥A → Bool := fun _ => false

/-- The assignment on `A` with a single `true`, at `q₀`. -/
def aSingle {n : ℕ} (A : Finset (Fin n)) [DecidableEq ↥A] (q₀ : ↥A) : ↥A → Bool :=
  fun q => decide (q = q₀)

@[simp] lemma wA_aFalse {n : ℕ} (A : Finset (Fin n)) : wA A (aFalse A) = 0 := by simp [wA, aFalse]

lemma wA_aSingle {n : ℕ} (A : Finset (Fin n)) [DecidableEq ↥A] (q₀ : ↥A) :
    wA A (aSingle A q₀) = 1 := by
  rw [wA, Finset.sum_eq_single q₀]
  · simp [aSingle]
  · intro q _ hq
    simp [aSingle, hq]
  · intro h
    exact absurd (Finset.mem_univ q₀) h

/-- **The entries of the crossing marginal on two special assignments**: the choice `aSingle`
(`true`) or `aFalse` (`false`), independently on each side and for the row and the column. -/
lemma rhoUnionSplit_kState_basic (r : ℕ) {A B : Finset (Fin (r + r))} (hA : A ⊆ kL r)
    (hB : B ⊆ complFinset (kL r)) (hdisj : Disjoint A B) [DecidableEq ↥A] [DecidableEq ↥B]
    (q₀ : ↥A) (p₀ : ↥B) (i j i' j' : Bool) :
    rhoUnionSplit (kState r) (kL r) A B hA hB hdisj
        ((if i then aSingle A q₀ else aFalse A), (if j then aSingle B p₀ else aFalse B))
        ((if i' then aSingle A q₀ else aFalse A), (if j' then aSingle B p₀ else aFalse B))
      = ((2 : ℂ) ^ (A.card + B.card))⁻¹ * (-1 : ℂ) ^ (i.toNat * j.toNat + i'.toNat * j'.toNat)
        * (if (kL r \ A).Nonempty ∧ (j.toNat + j'.toNat) % 2 = 1 then (0 : ℂ) else 1)
        * (if (kR r \ B).Nonempty ∧ (i.toNat + i'.toNat) % 2 = 1 then (0 : ℂ) else 1) := by
  classical
  have h1 : ∀ i : Bool, wA A (if i then aSingle A q₀ else aFalse A) = i.toNat := by
    intro i
    cases i <;> simp [wA_aSingle]
  have h2 : ∀ j : Bool, wA B (if j then aSingle B p₀ else aFalse B) = j.toNat := by
    intro j
    cases j <;> simp [wA_aSingle]
  rw [rhoUnionSplit_kState r hA hB hdisj, h1 i, h1 i', h2 j, h2 j']

/-- The entries of a Kronecker product equal to the crossing marginal, read on the two special
assignments. -/
lemma entry_of_eq_kron {r : ℕ} {A B : Finset (Fin (r + r))} (hA : A ⊆ kL r) (hB : B ⊆ complFinset (kL r))
    (hdisj : Disjoint A B) [DecidableEq ↥A] [DecidableEq ↥B] (q₀ : ↥A) (p₀ : ↥B)
    {X : Matrix (↥A → Bool) (↥A → Bool) ℂ} {Y : Matrix (↥B → Bool) (↥B → Bool) ℂ}
    (h : rhoUnionSplit (kState r) (kL r) A B hA hB hdisj = kron X Y) (i j i' j' : Bool) :
    X (if i then aSingle A q₀ else aFalse A) (if i' then aSingle A q₀ else aFalse A)
        * Y (if j then aSingle B p₀ else aFalse B) (if j' then aSingle B p₀ else aFalse B)
      = ((2 : ℂ) ^ (A.card + B.card))⁻¹ * (-1 : ℂ) ^ (i.toNat * j.toNat + i'.toNat * j'.toNat)
        * (if (kL r \ A).Nonempty ∧ (j.toNat + j'.toNat) % 2 = 1 then (0 : ℂ) else 1)
        * (if (kR r \ B).Nonempty ∧ (i.toNat + i'.toNat) % 2 = 1 then (0 : ℂ) else 1) := by
  have h1 := congrFun (congrFun h
    ((if i then aSingle A q₀ else aFalse A), (if j then aSingle B p₀ else aFalse B)))
    ((if i' then aSingle A q₀ else aFalse A), (if j' then aSingle B p₀ else aFalse B))
  rw [kron_apply, rhoUnionSplit_kState_basic r hA hB hdisj q₀ p₀] at h1
  exact h1.symm

/-- **When `A` is the whole left shore, the crossing marginal is not a single Kronecker product**
(both shores are needed nonempty, through the witnesses `q₀` and `p₀`). -/
lemma not_eq_kron_of_eq_kL (r : ℕ) {A B : Finset (Fin (r + r))} (hA : A ⊆ kL r)
    (hB : B ⊆ complFinset (kL r)) (hdisj : Disjoint A B) (hAL : A = kL r)
    [DecidableEq ↥A] [DecidableEq ↥B] (q₀ : ↥A) (p₀ : ↥B)
    {X : Matrix (↥A → Bool) (↥A → Bool) ℂ} {Y : Matrix (↥B → Bool) (↥B → Bool) ℂ}
    (h : rhoUnionSplit (kState r) (kL r) A B hA hB hdisj = kron X Y) : False := by
  subst hAL
  have e₁₁ := entry_of_eq_kron hA hB hdisj q₀ p₀ h false false false false
  have e₂₁ := entry_of_eq_kron hA hB hdisj q₀ p₀ h true false true false
  have e₁₂ := entry_of_eq_kron hA hB hdisj q₀ p₀ h false false false true
  have e₂₂ := entry_of_eq_kron hA hB hdisj q₀ p₀ h true false true true
  simp at e₁₁ e₂₁ e₁₂ e₂₂
  exact kron_diag_contradiction X Y _ _ _ _ (inv_two_pow_ne_zero _) e₁₁ e₂₁ e₁₂ e₂₂

/-- **When `B` is the whole right shore, the crossing marginal is not a single Kronecker product**
(both shores are needed nonempty, through the witnesses `q₀` and `p₀`). -/
lemma not_eq_kron_of_eq_kR (r : ℕ) {A B : Finset (Fin (r + r))} (hA : A ⊆ kL r)
    (hB : B ⊆ complFinset (kL r)) (hdisj : Disjoint A B) (hBR : B = kR r)
    [DecidableEq ↥A] [DecidableEq ↥B] (q₀ : ↥A) (p₀ : ↥B)
    {X : Matrix (↥A → Bool) (↥A → Bool) ℂ} {Y : Matrix (↥B → Bool) (↥B → Bool) ℂ}
    (h : rhoUnionSplit (kState r) (kL r) A B hA hB hdisj = kron X Y) : False := by
  subst hBR
  have e₁₁ := entry_of_eq_kron hA hB hdisj q₀ p₀ h false false false false
  have e₁₂ := entry_of_eq_kron hA hB hdisj q₀ p₀ h false true false true
  have e₂₁ := entry_of_eq_kron hA hB hdisj q₀ p₀ h false false true false
  have e₂₂ := entry_of_eq_kron hA hB hdisj q₀ p₀ h false true true true
  simp at e₁₁ e₂₁ e₁₂ e₂₂
  exact kron_diag_contradiction' X Y _ _ _ _ (inv_two_pow_ne_zero _) e₁₁ e₁₂ e₂₁ e₂₂

/-! ### Which crossing pairs are correlated -/

/-- **When both shores keep a site outside `A` and `B`, the crossing marginal is a single Kronecker
product.** -/
lemma rhoUnionSplit_kState_eq_kron (r : ℕ) {A B : Finset (Fin (r + r))} (hA : A ⊆ kL r)
    (hB : B ⊆ complFinset (kL r)) (hdisj : Disjoint A B)
    (hAL : (kL r \ A).Nonempty) (hBR : (kR r \ B).Nonempty) :
    rhoUnionSplit (kState r) (kL r) A B hA hB hdisj
      = kron ((fun a a' : ↥A → Bool =>
          if (wA A a + wA A a') % 2 = 1 then (0 : ℂ) else ((2 : ℂ) ^ A.card)⁻¹) :
          Matrix (↥A → Bool) (↥A → Bool) ℂ)
        ((fun b b' : ↥B → Bool =>
          if (wA B b + wA B b') % 2 = 1 then (0 : ℂ) else ((2 : ℂ) ^ B.card)⁻¹) :
          Matrix (↥B → Bool) (↥B → Bool) ℂ) := by
  classical
  set X₀ : Matrix (↥A → Bool) (↥A → Bool) ℂ := fun a a' =>
    if (wA A a + wA A a') % 2 = 1 then (0 : ℂ) else ((2 : ℂ) ^ A.card)⁻¹ with hX₀
  set Y₀ : Matrix (↥B → Bool) (↥B → Bool) ℂ := fun b b' =>
    if (wA B b + wA B b') % 2 = 1 then (0 : ℂ) else ((2 : ℂ) ^ B.card)⁻¹ with hY₀
  funext p p'
  rcases p with ⟨a, b⟩
  rcases p' with ⟨a', b'⟩
  have hk : kron X₀ Y₀ (a, b) (a', b') = X₀ a a' * Y₀ b b' := kron_apply _ _ a b a' b'
  rw [hk, rhoUnionSplit_kState r hA hB hdisj]
  simp only [hX₀, hY₀]
  by_cases h1 : (wA B b + wA B b') % 2 = 1
  · simp [h1, hAL]
  · by_cases h2 : (wA A a + wA A a') % 2 = 1
    · simp [h2, hBR]
    · have hp1 : (wA B b + wA B b') % 2 = 0 := by omega
      have hp2 : (wA A a + wA A a') % 2 = 0 := by omega
      have hp1' : (wA B b + wA B b') % 2 = 0 := hp1
      have hp2' : (wA A a + wA A a') % 2 = 0 := hp2
      rw [Nat.add_mod] at hp1' hp2'
      have hb' : wA B b' % 2 = wA B b % 2 := by omega
      have ha' : wA A a' % 2 = wA A a % 2 := by omega
      have hsign : (-1 : ℂ) ^ (wA A a * wA B b + wA A a' * wA B b') = 1 := by
        apply neg_one_pow_eq_one_of_even
        rw [Nat.add_mod, Nat.mul_mod (wA A a) (wA B b) 2, Nat.mul_mod (wA A a') (wA B b') 2,
          ha', hb']
        rcases Nat.mod_two_eq_zero_or_one (wA A a) with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one (wA B b) with hb | hb <;> simp [ha, hb]
      rw [hsign]
      simp only [h1, h2, and_false, ite_false, mul_one]
      rw [pow_add, mul_inv_rev]
      ring

/-- **P39-4 (i) and (ii): the correlated crossing pairs of the graph state of `K_{r,r}`.** With
the cut `L`, the pair `(A, B)` is correlated exactly when both sets are nonempty and one of them
is the whole shore. -/
theorem corrPair_kState_iff (r : ℕ) {A B : Finset (Fin (r + r))} (hA : A ⊆ kL r) (hB : B ⊆ kR r) :
    CorrPair (kState r) (kL r) A B ↔ A.Nonempty ∧ B.Nonempty ∧ (A = kL r ∨ B = kR r) := by
  classical
  have hB' : B ⊆ complFinset (kL r) := hB.trans_eq (complFinset_kL r).symm
  have hdisj : Disjoint A B := disjoint_of_kL_kR r hA hB
  by_cases hA0 : A.Nonempty
  · by_cases hB0 : B.Nonempty
    · obtain ⟨q₀, hq₀⟩ := hA0
      obtain ⟨p₀, hp₀⟩ := hB0
      by_cases hL : A = kL r
      · constructor
        · intro _
          exact ⟨⟨q₀, hq₀⟩, ⟨p₀, hp₀⟩, Or.inl hL⟩
        · rintro ⟨hA1, hB1, -⟩
          refine ⟨hA, hB', hdisj, ?_⟩
          rintro ⟨X, Y, h⟩
          exact not_eq_kron_of_eq_kL r hA hB' hdisj hL ⟨q₀, hq₀⟩ ⟨p₀, hp₀⟩ h
      · by_cases hR : B = kR r
        · constructor
          · intro _
            exact ⟨⟨q₀, hq₀⟩, ⟨p₀, hp₀⟩, Or.inr hR⟩
          · rintro ⟨hA1, hB1, -⟩
            refine ⟨hA, hB', hdisj, ?_⟩
            rintro ⟨X, Y, h⟩
            exact not_eq_kron_of_eq_kR r hA hB' hdisj hR ⟨q₀, hq₀⟩ ⟨p₀, hp₀⟩ h
        · have hAL : (kL r \ A).Nonempty := sdiff_nonempty_of_ne hA hL
          have hBR : (kR r \ B).Nonempty := sdiff_nonempty_of_ne hB hR
          constructor
          · intro ⟨hA1, hB1, hd1, hc⟩
            exact absurd ⟨_, _, rhoUnionSplit_kState_eq_kron r hA1 hB1 hd1 hAL hBR⟩ hc
          · rintro ⟨hA1, hB1, hAlt⟩
            rcases hAlt with h | h
            · exact absurd h hL
            · exact absurd h hR
    · constructor
      · intro hcorr
        have hB0' : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB0
        subst hB0'
        exact absurd hcorr (corrPair_empty_right _ _ _)
      · intro h
        exact absurd h.2.1 hB0
  · constructor
    · intro hcorr
      have hA0' : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA0
      subst hA0'
      exact absurd hcorr (corrPair_empty_left _ _ _)
    · intro h
      exact absurd h.1 hA0

/-- **P39-4 (i), restated**: every crossing pair of total size at most `r` is uncorrelated, so every
crossing marginal of total size at most `r` is a product. -/
theorem not_corrPair_kState_of_card_le (r : ℕ) {A B : Finset (Fin (r + r))} (hA : A ⊆ kL r)
    (hB : B ⊆ kR r) (hle : A.card + B.card ≤ r) : ¬ CorrPair (kState r) (kL r) A B := by
  intro hcorr
  rw [corrPair_kState_iff r hA hB] at hcorr
  obtain ⟨hAne, hBne, hAlt⟩ := hcorr
  have hApos : 0 < A.card := Finset.card_pos.mpr hAne
  have hBpos : 0 < B.card := Finset.card_pos.mpr hBne
  rcases hAlt with h | h
  · have hAeq : A.card = r := by rw [h, card_kL]
    omega
  · have hBeq : B.card = r := by rw [h, card_kR]
    omega

/-- **P39-4 (ii), restated**: every nonempty `A ⊆ L` is correlated with the whole right shore. -/
theorem corrPair_kState_kR (r : ℕ) (hr : 0 < r) {A : Finset (Fin (r + r))} (hA : A ⊆ kL r)
    (hAne : A.Nonempty) : CorrPair (kState r) (kL r) A (kR r) := by
  have hRne : (kR r).Nonempty := Finset.card_pos.mp (by rw [card_kR]; exact hr)
  rw [corrPair_kState_iff r hA (subset_refl _)]
  exact ⟨hAne, hRne, Or.inr rfl⟩

/-! ### The tensor witness -/

/-- **P39-4 (iii): the tensor witness of the cut `L` of the graph state of `K_{r,r}` is `r + 1`.** -/
theorem tx_kState (r : ℕ) (hr : 0 < r) : tx (kState r) (kL r) = ((r + 1 : ℕ) : WithTop ℕ) := by
  classical
  have hLne : (kL r).Nonempty := Finset.card_pos.mp (by rw [card_kL]; exact hr)
  obtain ⟨q₀, hq₀⟩ := hLne
  have hcorr : CorrPair (kState r) (kL r) ({(q₀ : Fin (r + r))} : Finset (Fin (r + r))) (kR r) :=
    corrPair_kState_kR r hr (Finset.singleton_subset_iff.mpr hq₀) (Finset.singleton_nonempty _)
  have hle : tx (kState r) (kL r) ≤ ((r + 1 : ℕ) : WithTop ℕ) := by
    have h := tx_le_of_corrPair hcorr
    rw [Finset.card_singleton, card_kR] at h
    have hcast : ((r + 1 : ℕ) : WithTop ℕ) = ((1 + r : ℕ) : WithTop ℕ) := by
      congr 1
      omega
    rw [hcast]
    exact h
  have hno : ¬ HasWitnessLe (kState r) (kL r) r := by
    rintro ⟨A, B, hcorr', hle'⟩
    have hcorr'' := hcorr'
    rcases hcorr'' with ⟨hA, hB, hd, hc⟩
    exact not_corrPair_kState_of_card_le r hA (hB.trans_eq (complFinset_kL r)) hle' hcorr'
  have hlt : ((r : ℕ) : WithTop ℕ) < tx (kState r) (kL r) :=
    lt_of_not_ge (fun h => hno ((tx_le_iff_hasWitnessLe _ _ r).mp h))
  obtain ⟨m, hm2, hm1⟩ := WithTop.le_coe_iff.mp hle
  rw [hm2] at hlt
  have hrm : r ≤ m := le_of_lt (Nat.cast_lt.mp hlt)
  have hne : r ≠ m := fun h =>
    hno ((tx_le_iff_hasWitnessLe _ _ r).mp (by rw [hm2, h]; exact le_rfl))
  have hm1' : m ≤ r + 1 := by exact_mod_cast hm1
  rw [hm2]
  exact WithTop.coe_eq_coe.mpr (show m = r + 1 by omega)

/-! ### The rank of the cut matrix -/

/-- Every site of the left shore is adjacent, in `K_{r,r}`, to every site of the right shore. -/
lemma bipAdj_kEdges (r : ℕ) (i : ↥(kL r)) (j : ComplIndex (kL r)) :
    bipAdj (kEdges r) (kL r) i j = 1 := by
  unfold bipAdj kEdges
  have hi : ((i : Fin (r + r))) ∈ kL r := i.2
  have hjnot : (j : Fin (r + r)) ∉ kL r := (Finset.mem_filter.mp j.2).2
  have hjR : (j : Fin (r + r)) ∈ kR r := mem_kR.mpr (by have h1 := mem_kL.not.mp hjnot; omega)
  rw [ite_eq_left (Or.inl (Finset.mem_product.mpr ⟨hi, hjR⟩))]

/-- **The crossing map of `K_{r,r}` on the cut `L`** sends an assignment of the right shore to its
total parity, written on every site of the left shore. -/
lemma crossMap_kEdges (r : ℕ) (b : ComplIndex (kL r) → Bool) :
    crossMap (kEdges r) (kL r) b
      = (∑ j : ComplIndex (kL r), boolToF2 (b j)) • (fun _ => (1 : ZMod 2)) := by
  funext i
  simp only [crossMap, bipAdj_kEdges, one_mul, Pi.smul_apply, smul_eq_mul, mul_one]

/-- **The `F₂` rank of the cut `L` of `K_{r,r}` is one.** -/
lemma f2Rank_kEdges (r : ℕ) (hr : 0 < r) : f2Rank (kEdges r) (kL r) = 1 := by
  classical
  have hRne : (kR r).Nonempty := Finset.card_pos.mp (by rw [card_kR]; exact hr)
  obtain ⟨q, hq⟩ := hRne
  have hjnot : (q : Fin (r + r)) ∉ kL r := fun h => Finset.disjoint_left.mp (disjoint_kL_kR r) h hq
  obtain ⟨j₀⟩ : Nonempty (ComplIndex (kL r)) := ⟨⟨q, mem_complFilter.mpr hjnot⟩⟩
  have hLne : (kL r).Nonempty := Finset.card_pos.mp (by rw [card_kL]; exact hr)
  -- the span of the crossing image is the line of the constant functions
  have hspan : Submodule.span (ZMod 2) (Set.range (crossMap (kEdges r) (kL r)))
      = Submodule.span (ZMod 2) ({fun _ => (1 : ZMod 2)} : Set (↥(kL r) → ZMod 2)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨b, rfl⟩
      rw [crossMap_kEdges]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_le]
      rintro x rfl
      refine Submodule.subset_span ⟨fun j => decide (j = j₀), ?_⟩
      rw [crossMap_kEdges]
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (Finset.mem_univ j₀) h
  rw [f2Rank, hspan, finrank_span_singleton]
  intro h
  obtain ⟨i, hi⟩ := hLne
  have h1 := congrFun h ⟨i, hi⟩
  simp at h1

/-- **The cut matrix of `K_{r,r}` on the cut `L` has rank `2`.** -/
theorem cutRank_kState (r : ℕ) (hr : 0 < r) : cutRank (kState r) (kL r) = 2 := by
  have horiented : ∀ i j : Fin (r + r), (i, j) ∈ kEdges r → (j, i) ∉ kEdges r := by
    intro i j hij hj
    have h1 : i ∈ kL r ∧ j ∈ kR r := Finset.mem_product.mp hij
    have h2 : j ∈ kL r ∧ i ∈ kR r := Finset.mem_product.mp hj
    have hi := mem_kL.mp h1.1
    have hjR := mem_kR.mp h1.2
    have hjL := mem_kL.mp h2.1
    omega
  rw [kState, cutRank_graphState_eq_two_pow_f2Rank _ _ horiented, f2Rank_kEdges r hr, pow_one]

/-! ### The statement of P39-4 -/

/-- **P39-4.** For the graph state of `K_{r,r}` (`r ≥ 1`) and the cut `L`:
* every crossing pair of total size at most `r` is uncorrelated (every such crossing marginal is a
  product, exactly);
* every nonempty `A ⊆ L` is correlated with the whole right shore;
* so the tensor witness of the cut is `r + 1 = n / 2 + 1` with `n = 2r`;
* and the cut matrix has rank `2`. -/
theorem p39_4 (r : ℕ) (hr : 0 < r) :
    (∀ A B : Finset (Fin (r + r)), A ⊆ kL r → B ⊆ kR r → A.card + B.card ≤ r →
        ¬ CorrPair (kState r) (kL r) A B)
      ∧ (∀ A : Finset (Fin (r + r)), A ⊆ kL r → A.Nonempty → CorrPair (kState r) (kL r) A (kR r))
      ∧ tx (kState r) (kL r) = ((r + 1 : ℕ) : WithTop ℕ)
      ∧ cutRank (kState r) (kL r) = 2 :=
  ⟨fun A B hA hB => not_corrPair_kState_of_card_le r hA hB, fun A hA => corrPair_kState_kR r hr hA,
    tx_kState r hr, cutRank_kState r hr⟩

end

end QuantumComplexityTheory.Shallow2DBoundary.BipartiteMarginals
