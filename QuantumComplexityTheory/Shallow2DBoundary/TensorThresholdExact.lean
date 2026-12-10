/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.RankOnePureMarginal
import QuantumComplexityTheory.Shallow2DBoundary.ReducedStateFactorNormalized
import QuantumComplexityTheory.Shallow2DBoundary.Density

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P39-1, exact characterisation of the local-witness model

Source: `RANK1-COVER-P39.md` §2.1, theorem P39-1 (inventory: P39-1). The model is: a device `D` may
read the family `F_k(ψ, S)` of reduced states `ρ_{A∪B}` over all cross pairs with `|A| + |B| ≤ k`,
and must be **sound** (accept ⇒ cut rank at least two) and **complete** (rank at least two ⇒ accept).
The theorem says the completeness threshold is exactly
`t_⊗(ψ,S) = min {k : F_k(ψ,S) is not realized by any pure product state}`:

* (a) for `k < t_⊗` no sound and complete device reading only `F_k` exists;
* (b) for `k ≥ t_⊗` the device `D_⊗ : accept ⟺ F_k is not realized by a pure product state` is sound
  and complete;
* (c) hence the completeness threshold is exactly `t_⊗`.

**Minimal model.** `CrossMatches ψ φ S k` says that `φ` has the same `A∪B` marginals as `ψ` for all
cross pairs with `|A| + |B| ≤ k`; `RealizableByProduct ψ S k` says some normalized product state
across the cut `S` matches `F_k(ψ)`. A device is a function `State n → Bool`; "reads only `F_k`" is
the extensional property `ReadsCrossFamily`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.TensorThresholdExact

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-- **`F_k`-matching**: `φ` has the same `ρ_{A∪B}` as `ψ` for every cross pair with `|A|+|B| ≤ k`. -/
def CrossMatches {n : ℕ} (ψ φ : State n) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∀ A B : Finset (Fin n), A ⊆ S → B ⊆ complFinset S → Disjoint A B →
    A.card + B.card ≤ k → rho ψ (A ∪ B) = rho φ (A ∪ B)

/-- **`F_k` is realized by a pure product state**: some normalized product state across the cut
matches all the requested marginals. -/
def RealizableByProduct {n : ℕ} (ψ : State n) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ),
    (∑ x : BitString n, Complex.normSq (productState S u v x)) = 1 ∧
      CrossMatches ψ (productState S u v) S k

/-- **A device that only reads `F_k`**: its output is constant on the `F_k`-equivalence class. -/
def ReadsCrossFamily {n : ℕ} (D : State n → Bool) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∀ ψ φ : State n, CrossMatches ψ φ S k → D ψ = D φ

/-- **Soundness**: accepting a normalised pure state forces cut rank at least two. -/
def IsSoundDevice {n : ℕ} (D : State n → Bool) (S : Finset (Fin n)) : Prop :=
  ∀ ψ : State n, (∑ x : BitString n, Complex.normSq (ψ x)) = 1 → D ψ = true → 2 ≤ cutRank ψ S

/-! ### Monotonicity of the matching and realizability predicates -/

lemma crossMatches_self {n : ℕ} (ψ : State n) (S : Finset (Fin n)) (k : ℕ) :
    CrossMatches ψ ψ S k := by
  intro A B _ _ _ _
  rfl

lemma crossMatches_mono {n : ℕ} {ψ φ : State n} {S : Finset (Fin n)} {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) (hm : CrossMatches ψ φ S k₂) : CrossMatches ψ φ S k₁ := by
  intro A B hA hB hd hc
  exact hm A B hA hB hd (le_trans hc h)

/-- **Monotonicity of realizability**: matching more marginals is stronger, so realizability at
`k₂` implies realizability at every `k₁ ≤ k₂`. -/
lemma realizable_mono {n : ℕ} {ψ : State n} {S : Finset (Fin n)} {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) (hr : RealizableByProduct ψ S k₂) : RealizableByProduct ψ S k₁ := by
  obtain ⟨u, v, hnorm, hm⟩ := hr
  exact ⟨u, v, hnorm, crossMatches_mono h hm⟩

lemma not_realizable_of_le {n : ℕ} {ψ : State n} {S : Finset (Fin n)} {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) (hno : ¬ RealizableByProduct ψ S k₁) : ¬ RealizableByProduct ψ S k₂ :=
  fun hr => hno (realizable_mono h hr)

/-! ### The threshold `t_⊗` -/

/-- The masses of a normalized product state are one. -/
lemma product_masses_eq_one {n : ℕ} {S : Finset (Fin n)}
    {u : (↥S → Bool) → ℂ} {v : (↥(complFinset S) → Bool) → ℂ}
    (hnorm : (∑ x : BitString n, Complex.normSq (productState S u v x)) = 1) :
    (∑ a, Complex.normSq (u a)) * (∑ b, Complex.normSq (v b)) = 1 := by
  rw [← sum_normSq_productState S u v]
  exact hnorm

lemma left_ne_zero_of_normalized {n : ℕ} {S : Finset (Fin n)}
    {u : (↥S → Bool) → ℂ} {v : (↥(complFinset S) → Bool) → ℂ}
    (hnorm : (∑ x : BitString n, Complex.normSq (productState S u v x)) = 1) : u ≠ 0 := by
  intro hzero
  have hmass := product_masses_eq_one hnorm
  rw [hzero] at hmass
  simp at hmass

lemma right_ne_zero_of_normalized {n : ℕ} {S : Finset (Fin n)}
    {u : (↥S → Bool) → ℂ} {v : (↥(complFinset S) → Bool) → ℂ}
    (hnorm : (∑ x : BitString n, Complex.normSq (productState S u v x)) = 1) : v ≠ 0 := by
  intro hzero
  have hmass := product_masses_eq_one hnorm
  rw [hzero] at hmass
  simp at hmass

/-- **Existence of the threshold**: for a normalized state with cut rank at least two, at `k = n`
no product state matches all the requested marginals. -/
theorem exists_not_realizable {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (hψnorm : (∑ x : BitString n, Complex.normSq (ψ x)) = 1)
    (hψ : 2 ≤ cutRank ψ S) : ∃ k, ¬ RealizableByProduct ψ S k := by
  refine ⟨n, ?_⟩
  rintro ⟨u, v, hnorm, hm⟩
  -- the pair `(S, ∅)` is requested at `k = n`
  have hsub : S ⊆ S := subset_rfl
  have hempty : (∅ : Finset (Fin n)) ⊆ complFinset S := Finset.empty_subset _
  have hdisj : Disjoint S (∅ : Finset (Fin n)) := by simp
  have hcard : S.card + (∅ : Finset (Fin n)).card ≤ n := by
    have := Finset.card_le_univ S
    simp at this ⊢
    omega
  have hrho : rho ψ S = rho (productState S u v) S := by
    have h := hm S ∅ hsub hempty hdisj hcard
    rw [Finset.union_empty] at h
    exact h
  -- the product state has cut rank one, hence so does `ψ`
  have hu : u ≠ 0 := left_ne_zero_of_normalized hnorm
  have hv : v ≠ 0 := right_ne_zero_of_normalized hnorm
  have hprod : cutRank (productState S u v) S = 1 := cutRank_productState S u v hu hv
  have hψ1 : cutRank ψ S = 1 := by
    rw [← rho_rank_eq_cutRank, hrho, rho_rank_eq_cutRank]
    exact hprod
  omega

/-- **The threshold `t_⊗`**: the minimal `k` at which `F_k(ψ,S)` is not realized by any pure product
state. -/
noncomputable def tensorThreshold {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    (hψnorm : (∑ x : BitString n, Complex.normSq (ψ x)) = 1) (hψ : 2 ≤ cutRank ψ S) : ℕ := by
  classical
  exact Nat.find (exists_not_realizable hψnorm hψ)

lemma tensorThreshold_spec {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (hψnorm : (∑ x : BitString n, Complex.normSq (ψ x)) = 1) (hψ : 2 ≤ cutRank ψ S) :
    ¬ RealizableByProduct ψ S (tensorThreshold ψ S hψnorm hψ) := by
  classical
  exact Nat.find_spec (exists_not_realizable hψnorm hψ)

lemma realizable_of_lt_threshold {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (hψnorm : (∑ x : BitString n, Complex.normSq (ψ x)) = 1) (hψ : 2 ≤ cutRank ψ S)
    {k : ℕ} (hk : k < tensorThreshold ψ S hψnorm hψ) : RealizableByProduct ψ S k := by
  classical
  by_contra hcon
  have hle : tensorThreshold ψ S hψnorm hψ ≤ k :=
    Nat.find_min' (exists_not_realizable hψnorm hψ) hcon
  omega

lemma not_realizable_of_threshold_le {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (hψnorm : (∑ x : BitString n, Complex.normSq (ψ x)) = 1) (hψ : 2 ≤ cutRank ψ S)
    {k : ℕ} (hk : tensorThreshold ψ S hψnorm hψ ≤ k) : ¬ RealizableByProduct ψ S k :=
  not_realizable_of_le hk (tensorThreshold_spec hψnorm hψ)

/-! ### Part (a): no sound and complete device below the threshold -/

/-- **P39-1(a)**: below the threshold `t_⊗` there is no sound and complete device that only reads
`F_k`. -/
theorem no_sound_complete_device_below_threshold {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (hψnorm : (∑ x : BitString n, Complex.normSq (ψ x)) = 1) (hψ : 2 ≤ cutRank ψ S)
    {k : ℕ} (hk : k < tensorThreshold ψ S hψnorm hψ) (D : State n → Bool)
    (hread : ReadsCrossFamily D S k) (hsound : IsSoundDevice D S)
    (haccept : D ψ = true) : False := by
  obtain ⟨u, v, hnorm, hm⟩ := realizable_of_lt_threshold hψnorm hψ hk
  have hu : u ≠ 0 := left_ne_zero_of_normalized hnorm
  have hv : v ≠ 0 := right_ne_zero_of_normalized hnorm
  -- the instance is accepted by hypothesis
  -- `F_k` is the same for the product state, so it is accepted too
  have hDprod : D (productState S u v) = true := by
    rw [← hread ψ (productState S u v) hm]
    exact haccept
  -- soundness forces cut rank at least two on the product state
  have h2 := hsound (productState S u v) hnorm hDprod
  have h1 : cutRank (productState S u v) S = 1 := cutRank_productState S u v hu hv
  omega

/-! ### Part (b): the tensor device at and above the threshold -/

/-- **The `F_k`-device `D_⊗`**: accept iff `F_k(ψ,S)` is not realized by any pure product state. -/
def tensorDevice {n : ℕ} (S : Finset (Fin n)) (k : ℕ) (ψ : State n) : Bool := by
  classical
  exact if RealizableByProduct ψ S k then false else true

lemma tensorDevice_eq_false_iff {n : ℕ} (S : Finset (Fin n)) (k : ℕ) (ψ : State n) :
    tensorDevice S k ψ = false ↔ RealizableByProduct ψ S k := by
  classical
  unfold tensorDevice
  by_cases h : RealizableByProduct ψ S k
  · rw [ite_eq_left h]
    simp [h]
  · rw [ite_eq_right h]
    simp [h]

lemma tensorDevice_eq_true_iff {n : ℕ} (S : Finset (Fin n)) (k : ℕ) (ψ : State n) :
    tensorDevice S k ψ = true ↔ ¬ RealizableByProduct ψ S k := by
  classical
  unfold tensorDevice
  by_cases h : RealizableByProduct ψ S k
  · rw [ite_eq_left h]
    simp [h]
  · rw [ite_eq_right h]
    simp [h]

/-- `D_⊗` only reads `F_k`. -/
theorem tensorDevice_reads {n : ℕ} (S : Finset (Fin n)) (k : ℕ) :
    ReadsCrossFamily (tensorDevice S k) S k := by
  intro ψ φ hm
  have hiff : RealizableByProduct ψ S k ↔ RealizableByProduct φ S k := by
    constructor
    · rintro ⟨u, v, hnorm, hm'⟩
      refine ⟨u, v, hnorm, ?_⟩
      intro A B hA hB hd hc
      rw [← hm A B hA hB hd hc]
      exact hm' A B hA hB hd hc
    · rintro ⟨u, v, hnorm, hm'⟩
      refine ⟨u, v, hnorm, ?_⟩
      intro A B hA hB hd hc
      rw [hm A B hA hB hd hc]
      exact hm' A B hA hB hd hc
  by_cases h : RealizableByProduct ψ S k
  · rw [(tensorDevice_eq_false_iff S k ψ).mpr h, (tensorDevice_eq_false_iff S k φ).mpr (hiff.mp h)]
  · rw [(tensorDevice_eq_true_iff S k ψ).mpr h,
      (tensorDevice_eq_true_iff S k φ).mpr (fun hc => h (hiff.mpr hc))]

/-- **P39-1(b)**: at or above the threshold, `D_⊗` is sound. -/
theorem tensorDevice_isSound {n : ℕ} {S : Finset (Fin n)} {k : ℕ} :
    IsSoundDevice (tensorDevice S k) S := by
  intro ψ hnorm hψD
  by_contra hle
  push Not at hle
  have hψne : ψ ≠ 0 := by
    intro hzero
    rw [hzero] at hnorm
    simp at hnorm
  have hpos : 0 < cutRank ψ S := by
    rw [← rho_rank_eq_cutRank]
    exact rho_rank_pos hψne S
  -- cut rank one: the state is a product state across the cut
  have hcut : IsRankOneCut ψ S := by
    unfold IsRankOneCut
    omega
  obtain ⟨u, v, hu, hv, hψeq⟩ := (isRankOneCut_iff_exists_productState ψ S).mp hcut
  -- hence `F_k` is realized by `ψ` itself
  have hprod_norm : (∑ x : BitString n, Complex.normSq (productState S u v x)) = 1 := by
    rw [← hψeq]
    exact hnorm
  have hreal : RealizableByProduct ψ S k := by
    refine ⟨u, v, hprod_norm, ?_⟩
    rw [hψeq]
    exact crossMatches_self _ S k
  have := (tensorDevice_eq_true_iff S k ψ).mp hψD
  exact this hreal

/-- **P39-1(b), completeness on the instance**: at or above the threshold, `D_⊗` accepts the
instance `ψ` (which has cut rank at least two). -/
theorem tensorDevice_accepts_instance {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (hψnorm : (∑ x : BitString n, Complex.normSq (ψ x)) = 1) (hψ : 2 ≤ cutRank ψ S)
    {k : ℕ} (hk : tensorThreshold ψ S hψnorm hψ ≤ k) :
    tensorDevice S k ψ = true :=
  (tensorDevice_eq_true_iff S k ψ).mpr (not_realizable_of_threshold_le hψnorm hψ hk)

/-- **P39-1**: the local-witness model's completeness threshold is exactly `t_⊗`. -/
theorem localModel_threshold_exact {n : ℕ} {ψ : State n} {S : Finset (Fin n)}
    (hψnorm : (∑ x : BitString n, Complex.normSq (ψ x)) = 1) (hψ : 2 ≤ cutRank ψ S) :
    (∀ k, k < tensorThreshold ψ S hψnorm hψ → ∀ D : State n → Bool,
        ReadsCrossFamily D S k → IsSoundDevice D S → D ψ = true → False) ∧
      (ReadsCrossFamily (tensorDevice S (tensorThreshold ψ S hψnorm hψ)) S
          (tensorThreshold ψ S hψnorm hψ) ∧
        IsSoundDevice (tensorDevice S (tensorThreshold ψ S hψnorm hψ)) S ∧
          tensorDevice S (tensorThreshold ψ S hψnorm hψ) ψ = true) := by
  refine ⟨fun k hk D hread hsound hacc => ?_, ?_, ?_, ?_⟩
  · exact no_sound_complete_device_below_threshold hψnorm hψ hk D hread hsound hacc
  · exact tensorDevice_reads S _
  · exact tensorDevice_isSound
  · exact tensorDevice_accepts_instance hψnorm hψ (le_refl _)

end

end QuantumComplexityTheory.Shallow2DBoundary.TensorThresholdExact
