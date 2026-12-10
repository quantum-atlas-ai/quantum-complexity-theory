/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.SliceDensity

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.154, the Markov slice bound (`12×`)

For the random-parameter field space of `P9.153` we prove the Markov bound used in §4.4 of the source
(C1ENUMI4-P37, proposition P37-3): if a hard set `A` has uniform mass at most `γ`, then the fraction of
`β` values whose slice contains `A` with density at least `t` is at most `γ / t`.

The slices (`SliceDensity.slice`) partition the field space (`Fields y b`): the map `(k, x) ↦ f k x`
is injective and the two finite types have the same cardinality, so it is a bijection. Double counting
over the partition gives `|A| = Σ_k |A ∩ S_k|`, and since every slice has the same size `2^(y+b)`,
Markov's inequality gives the bound.

The constants of the source: with `γ = 1/24`, `t = 1/2` gives `Pr ≤ 1/12` ("at least `11/12` of the
`β`-slices have success rate `< 1/2`"), `t = 1/4` gives `≤ 1/6`, and `t = 1/24` needs `Pr ≤ 1`, which
is vacuous. The constant loss is real: for `y ≥ 2` a set of uniform mass at most `1/24` can have a
slice of density at least `1/2`, so the conclusion cannot be upgraded to every slice.

## Contents

* `pair`, `pair_injective`, `pair_bijective`: the joint `(β, outcome)` parametrisation is a bijection;
* `exists_unique_slice`: every field lies in exactly one slice;
* `card_eq_sum_inter`: `|A| = Σ_k |A ∩ S_k|`;
* `markov_slice_bound`: `#{k : density ≥ t} · t ≤ γ · 4^y`;
* `markov_half`, `markov_quarter`, `markov_vacuous`, `ratio_table`: the constants of the source;
* `sharp_markov`: the `12×` loss is real.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.MarkovSliceBound

open QuantumComplexityTheory.Shallow2DBoundary.SliceDensity
open QuantumComplexityTheory.Shallow2DBoundary.BetaReparametrization
open scoped BigOperators

variable {y b : ℕ}

/-- **The joint parametrisation**: a `β` (as the coset data `k`) together with an outcome `x` gives a field. -/
def pair (y b : ℕ) (p : (Fin y → Fin 4) × (Fin (y + b) → Fin 2)) : Fields y b :=
  f y b p.1 p.2

/-- **The joint map is injective.** -/
theorem pair_injective (y b : ℕ) : Function.Injective (pair y b) := by
  rintro ⟨k, x⟩ ⟨k', x'⟩ h
  have hk : k = k' := by
    funext i
    have h1 := congrArg Prod.fst h
    have h2 := congrFun h1 i
    simp only [pair, f] at h2
    exact (m_inj h2).1
  have hx : x = x' := by
    funext i
    by_cases hi : (i : ℕ) < y
    · have h1 := congrArg Prod.fst h
      have h2 := congrFun h1 ⟨i, hi⟩
      simp only [pair, f] at h2
      rw [hk] at h2
      have h3 := (m_inj h2).2
      rwa [show (Fin.castAdd b ⟨i, hi⟩ : Fin (y + b)) = i by apply Fin.ext; simp] at h3
    · have h1 := congrArg Prod.snd h
      have h2 := congrFun h1 ⟨i - y, by omega⟩
      simp only [pair, f] at h2
      rwa [show (Fin.natAdd y ⟨i - y, by omega⟩ : Fin (y + b)) = i by apply Fin.ext; simp; omega] at h2
  subst hk
  subst hx
  rfl

/-- **The number of `β` values is `4 ^ y`.** -/
theorem card_beta (y : ℕ) : Fintype.card (Fin y → Fin 4) = 4 ^ y := by
  simp [Fintype.card_fin]

/-- **The number of fields is the number of `(β, outcome)` pairs.** -/
theorem card_fields_eq (y b : ℕ) : Fintype.card (Fields y b) = 4 ^ y * 2 ^ (y + b) := by
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
  rw [card_M, h8, h4, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  omega

/-- **The joint map is bijective.** -/
theorem pair_bijective (y b : ℕ) : Function.Bijective (pair y b) := by
  refine ⟨pair_injective y b, ?_⟩
  have hcard : Fintype.card ((Fin y → Fin 4) × (Fin (y + b) → Fin 2)) = Fintype.card (Fields y b) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [h4, h8, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  intro m
  have himg : Finset.univ.image (pair y b) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injective _ (pair_injective y b), Finset.card_univ]
    exact hcard
  have hm : m ∈ Finset.univ.image (pair y b) := by rw [himg]; exact Finset.mem_univ m
  obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hm
  exact ⟨p, hp⟩

/-- **Every field lies in exactly one slice.** -/
theorem exists_unique_slice (y b : ℕ) (m : Fields y b) : ∃! k : Fin y → Fin 4, m ∈ slice y b k := by
  obtain ⟨⟨k, x⟩, hkx⟩ := (pair_bijective y b).2 m
  refine ⟨k, ?_, ?_⟩
  · rw [← hkx]
    show pair y b (k, x) ∈ slice y b k
    unfold slice
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
  · intro k' hk'
    obtain ⟨x', -, hx'⟩ := Finset.mem_image.mp hk'
    have heq : pair y b (k', x') = pair y b (k, x) := by
      rw [show pair y b (k', x') = m from hx', hkx]
    exact congrArg Prod.fst (pair_injective y b heq)

/-- **Double counting**: `|A| = Σ_k |A ∩ S_k|`. -/
theorem card_eq_sum_inter (y b : ℕ) (A : Finset (Fields y b)) :
    A.card = ∑ k : Fin y → Fin 4, (A ∩ slice y b k).card := by
  classical
  have h1 : ∀ k : Fin y → Fin 4,
      (A ∩ slice y b k).card = ∑ m ∈ A, if m ∈ slice y b k then 1 else 0 := by
    intro k
    rw [Finset.sum_ite_mem]
    exact Finset.card_eq_sum_ones (A ∩ slice y b k)
  have h2 : ∀ m ∈ A, (∑ k : Fin y → Fin 4, if m ∈ slice y b k then 1 else 0) = 1 := by
    intro m _
    obtain ⟨k0, hk0, huniq⟩ := exists_unique_slice y b m
    have hset : (Finset.univ.filter (fun k : Fin y → Fin 4 => m ∈ slice y b k)) = {k0} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => huniq k h, fun h => h ▸ hk0⟩
    rw [Finset.sum_boole, hset]
    simp
  calc A.card = ∑ m ∈ A, 1 := Finset.card_eq_sum_ones A
    _ = ∑ m ∈ A, ∑ k : Fin y → Fin 4, (if m ∈ slice y b k then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro m hm
        rw [h2 m hm]
    _ = ∑ k : Fin y → Fin 4, ∑ m ∈ A, (if m ∈ slice y b k then 1 else 0) := Finset.sum_comm
    _ = ∑ k : Fin y → Fin 4, (A ∩ slice y b k).card := by
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [h1 k]

/-- **The Markov slice bound.** If `A` has uniform mass at most `γ`, then the number of `β` values whose
slice carries `A` with density at least `t` is at most `γ / t` of all `β` values:
`#{k : density ≥ t} · t ≤ γ · 4^y`. -/
theorem markov_slice_bound (y b : ℕ) (A : Finset (Fields y b)) {t γ : ℚ}
    (hA : (A.card : ℚ) ≤ γ * (Fintype.card (Fields y b) : ℚ)) :
    ((Finset.univ.filter fun k : Fin y → Fin 4 =>
        t * ((slice y b k).card : ℚ) ≤ ((A ∩ slice y b k).card : ℚ)).card : ℚ) * t
      ≤ γ * (Fintype.card (Fin y → Fin 4) : ℚ) := by
  classical
  set bad := Finset.univ.filter (fun k : Fin y → Fin 4 =>
    t * ((slice y b k).card : ℚ) ≤ ((A ∩ slice y b k).card : ℚ)) with hbad
  have hs : ∀ k : Fin y → Fin 4, ((slice y b k).card : ℚ) = (2 : ℚ) ^ (y + b) := by
    intro k
    rw [card_slice]
    push_cast
    rfl
  have hs0 : (0 : ℚ) < (2 : ℚ) ^ (y + b) := pow_pos (by norm_num) _
  -- each bad `k` contributes at least `2^(y+b) · t`
  have hpoint : ∀ k ∈ bad, (2 : ℚ) ^ (y + b) * t ≤ ((A ∩ slice y b k).card : ℚ) := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk |>.2
    rw [hs k] at hk'
    calc (2 : ℚ) ^ (y + b) * t = t * 2 ^ (y + b) := by ring
      _ ≤ ((A ∩ slice y b k).card : ℚ) := hk'
  have hc : (∑ k ∈ bad, ((2 : ℚ) ^ (y + b) * t))
      = (bad.card : ℚ) * ((2 : ℚ) ^ (y + b) * t) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hsum1 : (bad.card : ℚ) * ((2 : ℚ) ^ (y + b) * t)
      ≤ ∑ k ∈ bad, ((A ∩ slice y b k).card : ℚ) := by
    calc (bad.card : ℚ) * ((2 : ℚ) ^ (y + b) * t) = ∑ k ∈ bad, ((2 : ℚ) ^ (y + b) * t) := hc.symm
      _ ≤ ∑ k ∈ bad, ((A ∩ slice y b k).card : ℚ) := Finset.sum_le_sum hpoint
  have hsum2 : ∑ k ∈ bad, ((A ∩ slice y b k).card : ℚ) ≤ (A.card : ℚ) := by
    have hsub : ∑ k ∈ bad, ((A ∩ slice y b k).card : ℚ)
        ≤ ∑ k : Fin y → Fin 4, ((A ∩ slice y b k).card : ℚ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad) ?_
      intro k _ _
      exact_mod_cast Nat.zero_le _
    have hid : (A.card : ℚ) = ∑ k : Fin y → Fin 4, ((A ∩ slice y b k).card : ℚ) := by
      rw [card_eq_sum_inter y b A]
      push_cast
      rfl
    rw [hid]
    exact hsub
  -- combine with the mass hypothesis
  have hM : (Fintype.card (Fields y b) : ℚ) = (4 : ℚ) ^ y * (2 : ℚ) ^ (y + b) := by
    rw [card_fields_eq]
    push_cast
    ring
  have hA' : (A.card : ℚ) ≤ γ * ((4 : ℚ) ^ y * (2 : ℚ) ^ (y + b)) := by
    rw [← hM]; exact hA
  have hbound : (bad.card : ℚ) * ((2 : ℚ) ^ (y + b) * t)
      ≤ γ * (4 : ℚ) ^ y * (2 : ℚ) ^ (y + b) := by
    calc (bad.card : ℚ) * ((2 : ℚ) ^ (y + b) * t)
        ≤ ∑ k ∈ bad, ((A ∩ slice y b k).card : ℚ) := hsum1
      _ ≤ (A.card : ℚ) := hsum2
      _ ≤ γ * ((4 : ℚ) ^ y * (2 : ℚ) ^ (y + b)) := hA'
      _ = γ * (4 : ℚ) ^ y * (2 : ℚ) ^ (y + b) := by ring
  have hfin : (bad.card : ℚ) * t * (2 : ℚ) ^ (y + b)
      ≤ (γ * (4 : ℚ) ^ y) * (2 : ℚ) ^ (y + b) := by
    calc (bad.card : ℚ) * t * (2 : ℚ) ^ (y + b)
        = (bad.card : ℚ) * ((2 : ℚ) ^ (y + b) * t) := by ring
      _ ≤ γ * (4 : ℚ) ^ y * (2 : ℚ) ^ (y + b) := hbound
      _ = (γ * (4 : ℚ) ^ y) * (2 : ℚ) ^ (y + b) := by ring
  have := le_of_mul_le_mul_right hfin hs0
  calc (bad.card : ℚ) * t = (bad.card : ℚ) * t := rfl
    _ ≤ γ * (4 : ℚ) ^ y := this
    _ = γ * (Fintype.card (Fin y → Fin 4) : ℚ) := by rw [card_beta]; push_cast; ring

/-- **`γ = 1/24`, `t = 1/2`**: the bad slices are at most `1/12` of all `β` values, i.e. at least
`11/12` of the slices have `A`-density `< 1/2`. -/
theorem markov_half (y b : ℕ) (A : Finset (Fields y b))
    (hA : (A.card : ℚ) ≤ (1 / 24) * (Fintype.card (Fields y b) : ℚ)) :
    ((Finset.univ.filter fun k : Fin y → Fin 4 =>
        (1 / 2) * ((slice y b k).card : ℚ) ≤ ((A ∩ slice y b k).card : ℚ)).card : ℚ)
      ≤ (1 / 12) * (Fintype.card (Fin y → Fin 4) : ℚ) := by
  have h := markov_slice_bound y b A (t := 1 / 2) (γ := 1 / 24) hA
  linarith

/-- **`γ = 1/24`, `t = 1/2`, the `11/12` form**: at least `11/12` of the slices have `A`-density `< 1/2`. -/
theorem markov_eleven_twelfths (y b : ℕ) (A : Finset (Fields y b))
    (hA : (A.card : ℚ) ≤ (1 / 24) * (Fintype.card (Fields y b) : ℚ)) :
    (11 / 12) * (Fintype.card (Fin y → Fin 4) : ℚ)
      ≤ (Fintype.card (Fin y → Fin 4) : ℚ)
        - ((Finset.univ.filter fun k : Fin y → Fin 4 =>
            (1 / 2) * ((slice y b k).card : ℚ) ≤ ((A ∩ slice y b k).card : ℚ)).card : ℚ) := by
  have h := markov_half y b A hA
  have hN : (0 : ℚ) ≤ (Fintype.card (Fin y → Fin 4) : ℚ) := Nat.cast_nonneg _
  have hbad : ((Finset.univ.filter fun k : Fin y → Fin 4 =>
      ((slice y b k).card : ℚ) ≤ (1 / 2) * ((A ∩ slice y b k).card : ℚ)).card : ℚ)
      ≤ (Fintype.card (Fin y → Fin 4) : ℚ) := by
    exact_mod_cast Finset.card_le_univ _
  linarith

/-- **`γ = 1/24`, `t = 1/4`**: the bad slices are at most `1/6` of all `β` values. -/
theorem markov_quarter (y b : ℕ) (A : Finset (Fields y b))
    (hA : (A.card : ℚ) ≤ (1 / 24) * (Fintype.card (Fields y b) : ℚ)) :
    ((Finset.univ.filter fun k : Fin y → Fin 4 =>
        (1 / 4) * ((slice y b k).card : ℚ) ≤ ((A ∩ slice y b k).card : ℚ)).card : ℚ)
      ≤ (1 / 6) * (Fintype.card (Fin y → Fin 4) : ℚ) := by
  have h := markov_slice_bound y b A (t := 1 / 4) (γ := 1 / 24) hA
  linarith

/-- **`γ = t = 1/24` is vacuous**: the bound only says `≤ 1` (in ratio form) — no information. -/
theorem markov_vacuous (y b : ℕ) (A : Finset (Fields y b))
    (hA : (A.card : ℚ) ≤ (1 / 24) * (Fintype.card (Fields y b) : ℚ)) :
    ((Finset.univ.filter fun k : Fin y → Fin 4 =>
        (1 / 24) * ((slice y b k).card : ℚ) ≤ ((A ∩ slice y b k).card : ℚ)).card : ℚ)
      ≤ (Fintype.card (Fin y → Fin 4) : ℚ) := by
  have h := markov_slice_bound y b A (t := 1 / 24) (γ := 1 / 24) hA
  have hN : (0 : ℚ) ≤ (Fintype.card (Fin y → Fin 4) : ℚ) := Nat.cast_nonneg _
  nlinarith [h, hN]

/-- **The constants of the source's table E3**: `(1/24)/(1/2) = 1/12`, `(1/24)/(1/4) = 1/6`,
`(1/24)/(1/24) = 1`. -/
theorem ratio_table : (1 / 24 : ℚ) / (1 / 2) = 1 / 12 ∧ (1 / 24 : ℚ) / (1 / 4) = 1 / 6 ∧
    (1 / 24 : ℚ) / (1 / 24) = 1 := by
  norm_num

/-- **The `12×` loss is real.** For `y ≥ 2` a set of uniform mass at most `1/24` can have a slice of
`A`-density at least `1/2`: take half of one slice. So the Markov conclusion cannot be upgraded from
"typical slices" to "every slice". -/
theorem sharp_markov (y b : ℕ) (hy : 2 ≤ y) :
    ∃ A : Finset (Fields y b), 24 * A.card ≤ Fintype.card (Fields y b) ∧
      ∃ k : Fin y → Fin 4, 2 * (A ∩ slice y b k).card ≥ (slice y b k).card := by
  classical
  set k0 : Fin y → Fin 4 := fun _ => 0 with hk0
  obtain ⟨A, hAsub, hAcard⟩ :=
    Finset.exists_subset_card_eq (s := slice y b k0) (n := 2 ^ (y + b - 1)) (by
      rw [card_slice y b k0]
      exact pow_le_pow_right₀ (by norm_num) (by omega))
  have hpow : 2 ^ (y + b) = 2 * 2 ^ (y + b - 1) := by
    rw [← Nat.pow_succ']
    congr 1
    omega
  refine ⟨A, ?_, k0, ?_⟩
  · have hcardM := card_fields_eq y b
    have h12 : 12 ≤ 4 ^ y := by
      have h16 : (16 : ℕ) ≤ 4 ^ y := by
        calc (16 : ℕ) = 4 ^ 2 := by norm_num
          _ ≤ 4 ^ y := pow_le_pow_right₀ (by norm_num) hy
      omega
    calc 24 * A.card = 24 * 2 ^ (y + b - 1) := by rw [hAcard]
      _ = 12 * (2 * 2 ^ (y + b - 1)) := by ring
      _ = 12 * 2 ^ (y + b) := by rw [hpow]
      _ ≤ 4 ^ y * 2 ^ (y + b) := Nat.mul_le_mul_right _ h12
      _ = Fintype.card (Fields y b) := hcardM.symm
  · rw [Finset.inter_eq_left.mpr hAsub, hAcard, card_slice y b k0, hpow]

end QuantumComplexityTheory.Shallow2DBoundary.MarkovSliceBound
