/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.BipartiteThreshold

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P9.141, every crossing marginal of size at most `r` of the graph state of `K_{r,r}` is a product

Source: `RANK1-LOWER-P35.md`, §2.3, theorem P35-3 (a complete restatement of theorem P31-8). For
the graph state of `K_{r,r}` (`n = 2r`; one layer of long-range `CZ` gates on a product input) and
the cut `S = L`: `t_× (S) = r + 1 = n / 2 + 1`, and every `(A, B)` with `|A| + |B| ≤ r` satisfies
`ρ_{AB} = ρ_A ⊗ ρ_B`.

**What is proved (`p35_3`).**

* `tx (kState r) (kL r) = r + 1` and `r + 1 = (r + r) / 2 + 1`.
* No pair `(A, B)` with `A ⊆ L`, `B ⊆ R` and `|A| + |B| ≤ r` is correlated, in the sense of the
  repository (`¬ CorrPair`: the crossing marginal is a single Kronecker product).
* For such a pair with both sets nonempty, the product is the product of the two reduced states,
  literally: `rhoUnionSplit (kState r) (kL r) A B … = kron (rho (kState r) A) (rho (kState r) B)`
  (`rhoUnionSplit_kState_eq_kron_rho`). The reduced states themselves are computed
  (`rho_kState_left`, `rho_kState_right`): on a set `A` inside one shore, the entry `(a, a')` is
  `2 ^ (-|A|)` when `a` and `a'` have the same weight parity and `0` otherwise.

**Method.** The source uses the exact value `t_× = minwt (G \ 𝔄𝔅)` for stabilizer states (theorem
P31-6) and classifies the stabilizer elements by their support. Neither is formalised here. The
first two conclusions are read off `BipartiteMarginals.lean` (item P39-4), where they are proved
from the crossing marginals. The third is new: the shore reduced states are computed by the same
summation over the traced-out assignments as in P39-4 (`rho_shore`), and compared with the factors
exhibited there.

The numbers were checked numerically in a probe script and again in a probe script.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.BipartiteClassOutside

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.BipartiteMarginals

noncomputable section

variable {n : ℕ}

/-! ### Weights and signs -/

/-- The weight on a set splits along a subset. -/
lemma wOn_split {S T : Finset (Fin n)} (hTS : T ⊆ S) (x : BitString n) :
    wOn S x = wOn T x + wOn (S \ T) x := by
  unfold wOn
  have h := Finset.sum_sdiff (s₁ := T) (s₂ := S) (f := fun q => (x q).toNat) hTS
  exact h.symm.trans (add_comm _ _)

/-- Two assignments that agree outside the assigned set give glued strings of equal weight on
every set `X` outside the assigned set. -/
lemma wOn_glue_ext {T X : Finset (Fin n)} (hX : ∀ q ∈ X, q ∉ T) (p p' : ↥T → Bool)
    (c : ComplAssign T) : wOn X (glueBits T p c) = wOn X (glueBits T p' c) :=
  wOn_congr _ _ _ fun q hq => by
    rw [glueBits_of_not_mem (hX q hq), glueBits_of_not_mem (hX q hq)]

/-- The sign of the product of two amplitudes of the shore form: only the parity of the sum of the
two weights on `S` times the weight on `T` survives. -/
lemma phase_shore (α α' γ₁ γ₂ : ℕ) :
    (-1 : ℂ) ^ ((α + γ₁) * γ₂ + (α' + γ₁) * γ₂) = ((-1 : ℂ) ^ (α + α')) ^ γ₂ := by
  have hE : (α + γ₁) * γ₂ + (α' + γ₁) * γ₂ = (α + α') * γ₂ + 2 * (γ₁ * γ₂) := by ring
  rw [hE, pow_add, pow_mul]
  have h2 : ((-1 : ℂ) ^ (2 * (γ₁ * γ₂))) = 1 := by
    rw [pow_mul]
    norm_num
  rw [h2, mul_one]

/-! ### The sites of the complement -/

/-- The sites of `X` seen inside the complement of `A`. -/
def sitesIn (A X : Finset (Fin n)) : Finset (ComplIndex A) :=
  Finset.univ.filter (fun q => (q : Fin n) ∈ X)

@[simp] lemma mem_sitesIn {A X : Finset (Fin n)} {q : ComplIndex A} :
    q ∈ sitesIn A X ↔ (q : Fin n) ∈ X := by
  simp [sitesIn]

/-- For `X` disjoint from `A`, as many sites are seen inside the complement of `A` as `X` has. -/
lemma card_sitesIn {A X : Finset (Fin n)} (hX : ∀ q ∈ X, q ∉ A) : (sitesIn A X).card = X.card := by
  classical
  have himg : sitesIn A X = Finset.univ.image (fun q : ↥X =>
      (⟨(q : Fin n), mem_complFilter.mpr (hX q q.2)⟩ : ComplIndex A)) := by
    ext q
    simp only [sitesIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨⟨(q : Fin n), h⟩, Subtype.ext rfl⟩
    · rintro ⟨q, -, rfl⟩
      exact q.2
  rw [himg]
  rw [Finset.card_image_of_injective (s := (Finset.univ : Finset ↥X))
    (f := fun q : ↥X => (⟨(q : Fin n), mem_complFilter.mpr (hX q q.2)⟩ : ComplIndex A))
    (fun q₁ q₂ h => Subtype.ext (congrArg (fun q : ComplIndex A => (q : Fin n)) h))]
  rw [Finset.card_univ, Fintype.card_coe]

/-- **Summing a power of a sign over the traced-out assignments.** When `A ⊆ S` and `S`, `T`
cover all the sites, the sum over the assignments of the complement of `A` of `z ^ |c|_T` is
`(1 + z) ^ |T|` times `(1 + 1) ^ (|S| - |A|)`: the sites of `S` outside `A` contribute a factor
`2` each and the sites of `T` a factor `1 + z`. -/
lemma sum_pow_wOn_shore {S T A : Finset (Fin n)} (hST : Disjoint S T) (hcover : S ∪ T = Finset.univ)
    (hA : A ⊆ S) (a : ↥A → Bool) (z : ℂ) :
    (∑ c : ComplAssign A, z ^ wOn T (glueBits A a c))
      = ((1 + z) ^ T.card) * ((1 + 1) ^ (S.card - A.card)) := by
  classical
  have hnot : ∀ q ∈ T, q ∉ A := fun q hq hAq => Finset.disjoint_left.mp hST (hA hAq) hq
  have hnotS : ∀ q ∈ S \ A, q ∉ A := fun q hq => (Finset.mem_sdiff.mp hq).2
  have hdisj : Disjoint (sitesIn A T) (sitesIn A (S \ A)) := by
    rw [Finset.disjoint_left]
    intro q hqT hqS
    exact Finset.disjoint_left.mp hST (Finset.mem_sdiff.mp (mem_sitesIn.mp hqS)).1 (mem_sitesIn.mp hqT)
  have hcover' : sitesIn A T ∪ sitesIn A (S \ A) = Finset.univ := by
    ext q
    simp only [Finset.mem_union, mem_sitesIn, Finset.mem_univ, iff_true]
    by_cases h1 : (q : Fin n) ∈ T
    · exact Or.inl h1
    · have h2 : (q : Fin n) ∈ S := by
        have h3 : (q : Fin n) ∈ S ∪ T := by
          rw [hcover]
          exact Finset.mem_univ _
        rcases Finset.mem_union.mp h3 with h | h
        · exact h
        · exact absurd h h1
      exact Or.inr (Finset.mem_sdiff.mpr ⟨h2, fun hAq => (Finset.mem_filter.mp q.2).2 hAq⟩)
  have hprod : ∀ c : ComplAssign A, z ^ wOn T (glueBits A a c)
      = (∏ q ∈ sitesIn A T, (fun b : Bool => z ^ (b : Bool).toNat) (c q))
        * (∏ q ∈ sitesIn A (S \ A), (fun b : Bool => (1 : ℂ) ^ (b : Bool).toNat) (c q)) := by
    intro c
    rw [pow_wOn_sdiff_glue A T hnot a c z (sitesIn A T) rfl]
    simp only [one_pow, Finset.prod_const_one, mul_one]
  rw [Finset.sum_congr rfl (fun c _ => hprod c),
    sum_assign_prod_prod (sitesIn A T) (sitesIn A (S \ A)) hdisj hcover'
      (fun b : Bool => z ^ (b : Bool).toNat) (fun b : Bool => (1 : ℂ) ^ (b : Bool).toNat)]
  have hcs : (S \ A).card = S.card - A.card := by
    have h := Finset.card_sdiff_add_card S A
    rw [Finset.union_eq_left.mpr hA] at h
    omega
  simp only [Bool.toNat_false, Bool.toNat_true, pow_zero, pow_one,
    Finset.prod_const, card_sitesIn hnot, card_sitesIn hnotS, hcs]

/-! ### The reduced state on a set inside one shore -/

/-- **The reduced state on a set `A` inside one shore.** Let `S`, `T` partition the sites and let
the state have the amplitude `C (-1) ^ (|x_S| |x_T|)`. For `A ⊆ S` with `T` nonempty, the entry
`(a, a')` of the reduced state on `A` is `0` when the weights of `a` and `a'` have different
parities, and `(C * star C) 2 ^ (|S| + |T| - |A|)` otherwise. -/
lemma rho_shore {S T A : Finset (Fin n)} (hST : Disjoint S T) (hcover : S ∪ T = Finset.univ)
    (hA : A ⊆ S) (hT : T.Nonempty) {C : ℂ} {ψ : State n}
    (hψ : ∀ x, ψ x = C * (-1) ^ (wOn S x * wOn T x)) (a a' : ↥A → Bool) :
    rho ψ A a a' = if (wA A a + wA A a') % 2 = 1 then 0
      else (C * star C) * (2 : ℂ) ^ (S.card + T.card - A.card) := by
  classical
  have hnot : ∀ q ∈ T, q ∉ A := fun q hq hAq => Finset.disjoint_left.mp hST (hA hAq) hq
  have hnotS : ∀ q ∈ S \ A, q ∉ A := fun q hq => (Finset.mem_sdiff.mp hq).2
  have hcard : A.card ≤ S.card := Finset.card_le_card hA
  have hT0 : 0 < T.card := Finset.card_pos.mpr hT
  rw [rho_apply]
  -- one term of the sum
  have hterm : ∀ c : ComplAssign A, ψ (glueBits A a c) * star (ψ (glueBits A a' c))
      = (C * star C) * ((-1 : ℂ) ^ (wA A a + wA A a')) ^ wOn T (glueBits A a c) := by
    intro c
    have heq : wOn T (glueBits A a' c) = wOn T (glueBits A a c) := wOn_glue_ext hnot a' a c
    have heqS : wOn (S \ A) (glueBits A a' c) = wOn (S \ A) (glueBits A a c) :=
      wOn_glue_ext hnotS a' a c
    have hs : ∀ k : ℕ, star ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k := fun k => star_neg_one_pow k
    rw [hψ, hψ, wOn_split hA, wOn_split hA,
      ← wA_eq_wOn A a (glueBits A a c) (fun q => glueBits_of_mem q.2),
      ← wA_eq_wOn A a' (glueBits A a' c) (fun q => glueBits_of_mem q.2), heq, heqS, star_mul, hs,
      mul_star_split, ← pow_add, phase_shore]
  -- the sum over the traced-out assignments
  rw [Finset.sum_congr rfl (fun c _ => hterm c), ← Finset.mul_sum, sum_pow_wOn_shore hST hcover hA a]
  -- evaluate
  by_cases hp : (wA A a + wA A a') % 2 = 1
  · have hz : ((-1 : ℂ) ^ (wA A a + wA A a')) = -1 := neg_one_pow_eq_neg_one_of_odd hp
    rw [hz, ite_eq_left hp, add_neg_cancel, zero_pow (ne_of_gt hT0), zero_mul, mul_zero]
  · have hz : ((-1 : ℂ) ^ (wA A a + wA A a')) = 1 := neg_one_pow_eq_one_of_even (by omega)
    have hexp : T.card + (S.card - A.card) = S.card + T.card - A.card := by omega
    have h1 : (1 : ℂ) + 1 = 2 := by norm_num
    rw [hz, ite_eq_right hp, h1, ← pow_add, hexp]

/-! ### The two shores of `K_{r,r}` -/

/-- **The reduced state of the graph state of `K_{r,r}` on a set `A ⊆ L`.** -/
lemma rho_kState_left (r : ℕ) (hr : 0 < r) {A : Finset (Fin (r + r))} (hA : A ⊆ kL r)
    (a a' : ↥A → Bool) :
    rho (kState r) A a a' = if (wA A a + wA A a') % 2 = 1 then 0 else ((2 : ℂ) ^ A.card)⁻¹ := by
  have hRne : (kR r).Nonempty := Finset.card_pos.mp (by rw [card_kR]; exact hr)
  have h := rho_shore (disjoint_kL_kR r) (union_kL_kR r) hA hRne (C := ((2 : ℂ) ^ r)⁻¹) (kState_apply r) a a'
  rw [h]
  by_cases hp : (wA A a + wA A a') % 2 = 1
  · rw [ite_eq_left hp, ite_eq_left hp]
  · rw [ite_eq_right hp, ite_eq_right hp, normSq_const, card_kL, card_kR]
    have hAcard : A.card ≤ r := by
      have hAcard' := Finset.card_le_card hA
      rw [card_kL] at hAcard'
      exact hAcard'
    have hpow : (2 : ℂ) ^ (r + r) = (2 : ℂ) ^ (r + r - A.card) * (2 : ℂ) ^ A.card := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), mul_one]

/-- **The reduced state of the graph state of `K_{r,r}` on a set `B ⊆ R`.** -/
lemma rho_kState_right (r : ℕ) (hr : 0 < r) {B : Finset (Fin (r + r))} (hB : B ⊆ kR r)
    (b b' : ↥B → Bool) :
    rho (kState r) B b b' = if (wA B b + wA B b') % 2 = 1 then 0 else ((2 : ℂ) ^ B.card)⁻¹ := by
  have hLne : (kL r).Nonempty := Finset.card_pos.mp (by rw [card_kL]; exact hr)
  have hψ : ∀ x, kState r x = ((2 : ℂ) ^ r)⁻¹ * (-1) ^ (wOn (kR r) x * wOn (kL r) x) := by
    intro x
    rw [kState_apply, mul_comm (wOn (kL r) x) (wOn (kR r) x)]
  have h := rho_shore (disjoint_kL_kR r).symm (by rw [Finset.union_comm]; exact union_kL_kR r) hB hLne
    (C := ((2 : ℂ) ^ r)⁻¹) hψ b b'
  rw [h]
  by_cases hp : (wA B b + wA B b') % 2 = 1
  · rw [ite_eq_left hp, ite_eq_left hp]
  · rw [ite_eq_right hp, ite_eq_right hp, normSq_const, card_kL, card_kR]
    have hBcard : B.card ≤ r := by
      have hBcard' := Finset.card_le_card hB
      rw [card_kR] at hBcard'
      exact hBcard'
    have hpow : (2 : ℂ) ^ (r + r) = (2 : ℂ) ^ (r + r - B.card) * (2 : ℂ) ^ B.card := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), mul_one]

/-! ### The product of the two reduced states -/

/-- **The crossing marginal is the product of the two reduced states.** With `A` on the left shore
and `B` on the right shore, when both shores keep a site outside `A` and `B`, the crossing
marginal `ρ_{A ∪ B}` is `ρ_A ⊗ ρ_B`, with `ρ_A` and `ρ_B` the reduced states themselves. -/
theorem rhoUnionSplit_kState_eq_kron_rho (r : ℕ) (hr : 0 < r) {A B : Finset (Fin (r + r))}
    (hA : A ⊆ kL r) (hB : B ⊆ complFinset (kL r)) (hdisj : Disjoint A B)
    (hAL : (kL r \ A).Nonempty) (hBR : (kR r \ B).Nonempty) :
    rhoUnionSplit (kState r) (kL r) A B hA hB hdisj
      = kron (rho (kState r) A) (rho (kState r) B) := by
  have hBR' : B ⊆ kR r := hB.trans_eq (complFinset_kL r)
  rw [rhoUnionSplit_kState_eq_kron r hA hB hdisj hAL hBR]
  have hX : ((fun a a' : ↥A → Bool =>
      if (wA A a + wA A a') % 2 = 1 then (0 : ℂ) else ((2 : ℂ) ^ A.card)⁻¹) :
      Matrix (↥A → Bool) (↥A → Bool) ℂ) = rho (kState r) A := by
    funext a a'
    show (if (wA A a + wA A a') % 2 = 1 then (0 : ℂ) else ((2 : ℂ) ^ A.card)⁻¹) = _
    rw [rho_kState_left r hr hA]
  have hY : ((fun b b' : ↥B → Bool =>
      if (wA B b + wA B b') % 2 = 1 then (0 : ℂ) else ((2 : ℂ) ^ B.card)⁻¹) :
      Matrix (↥B → Bool) (↥B → Bool) ℂ) = rho (kState r) B := by
    funext b b'
    show (if (wA B b + wA B b') % 2 = 1 then (0 : ℂ) else ((2 : ℂ) ^ B.card)⁻¹) = _
    rw [rho_kState_right r hr hBR']
  exact congr (congrArg kron hX) hY

/-! ### The statement of P35-3 -/

/-- **Theorem P35-3, equation (2.5).** For the graph state of `K_{r,r}` (`r ≥ 1`) and the cut `L`:
`t_× = r + 1 = n / 2 + 1` with `n = r + r`; no crossing pair of total size at most `r` is
correlated; and for such a pair with both sets nonempty the crossing marginal is the product of the
two reduced states. -/
theorem p35_3 (r : ℕ) (hr : 0 < r) :
    tx (kState r) (kL r) = ((r + 1 : ℕ) : WithTop ℕ)
      ∧ r + 1 = (r + r) / 2 + 1
      ∧ ∀ A B : Finset (Fin (r + r)), ∀ (_hA : A ⊆ kL r), B ⊆ kR r → A.card + B.card ≤ r →
          ¬ CorrPair (kState r) (kL r) A B
          ∧ (A.Nonempty → B.Nonempty → ∀ (hB : B ⊆ complFinset (kL r)) (hdisj : Disjoint A B),
              rhoUnionSplit (kState r) (kL r) A B _hA hB hdisj
                = kron (rho (kState r) A) (rho (kState r) B)) := by
  refine ⟨tx_kState r hr, by omega, ?_⟩
  intro A B hA hB hle
  have hAcard : A.card ≤ r := by
    have h := Finset.card_le_card hA
    rw [card_kL] at h
    exact h
  have hBcard : B.card ≤ r := by
    have h := Finset.card_le_card hB
    rw [card_kR] at h
    exact h
  refine ⟨not_corrPair_kState_of_card_le r hA hB hle, ?_⟩
  intro hAne hBne hB' hdisj
  have hApos : 0 < A.card := Finset.card_pos.mpr hAne
  have hBpos : 0 < B.card := Finset.card_pos.mpr hBne
  have hAL : (kL r \ A).Nonempty := by
    refine sdiff_nonempty_of_ne hA fun h => ?_
    have hAc : A.card = r := by rw [h, card_kL]
    omega
  have hBRne : (kR r \ B).Nonempty := by
    refine sdiff_nonempty_of_ne hB fun h => ?_
    have hBc : B.card = r := by rw [h, card_kR]
    omega
  exact rhoUnionSplit_kState_eq_kron_rho r hr hA hB' hdisj hAL hBRne

end

end QuantumComplexityTheory.Shallow2DBoundary.BipartiteClassOutside
