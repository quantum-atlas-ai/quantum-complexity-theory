/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.TensorThresholdExact
import QuantumComplexityTheory.Shallow2DBoundary.TensorWitness
import QuantumComplexityTheory.Shallow2DBoundary.CorrUpperClosure

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P39-2, exact power of algebraic witnesses

Source: `RANK1-COVER-P39.md` §2.2, proposition P39-2 (inventory: P39-2). A device that only sees the
correlation data `C_k(ψ,S) = { corr(A,B) : |A| + |B| ≤ k }` is sound and complete on an instance
exactly when `t_×(S) ≤ k`; in particular realignment rank, rank-product and local tensor-identity
devices cannot do better than `t_×` (they all factor through `C_k`).

**Minimal model.** `CorrMatches ψ φ S k` says the two states have the same `corr(A,B)` truth values for
all cross pairs with `|A|+|B| ≤ k`; a device is `State n → Bool`, and "only reads `C_k`" is the
extensional property `ReadsCorrFamily`. The repo's `tx ψ S : WithTop ℕ` (minimal witness size, `⊤`
when no correlated pair exists) is the `t_×` of the source.

**What is proved.** `algebraicWitness_exact`:
* if `k < t_×`, no device that reads only `C_k` can be sound and accept the instance (part (a) of
  the source: an uncorrelated normalised product state has the same `C_k`, soundness forces it to be
  rejected, so the instance is rejected too);
* if `t_× ≤ k`, the device `accept ⟺ HasWitnessLe ψ S k` reads only `C_k`, is sound, and accepts the
  instance.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.AlgebraicWitnessPower

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary
open QuantumComplexityTheory.Shallow2DBoundary.TensorThresholdExact (IsSoundDevice)

noncomputable section

/-- **`C_k`-matching**: the two states have the same correlation data `corr(A,B)` for all cross
pairs with `|A|+|B| ≤ k`. -/
def CorrMatches {n : ℕ} (ψ φ : State n) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∀ A B : Finset (Fin n), A ⊆ S → B ⊆ complFinset S → Disjoint A B →
    A.card + B.card ≤ k → (CorrPair ψ S A B ↔ CorrPair φ S A B)

/-- **A device that only reads the correlation data `C_k`.** -/
def ReadsCorrFamily {n : ℕ} (D : State n → Bool) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∀ ψ φ : State n, CorrMatches ψ φ S k → D ψ = D φ

/-! ### An uncorrelated normalised product state -/

/-- The delta amplitude on a finite Boolean cube. -/
def deltaFun {α : Type*} [DecidableEq α] (a₀ : α) (a : α) : ℂ :=
  if a = a₀ then 1 else 0

lemma sum_normSq_deltaFun {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    (∑ a, Complex.normSq (deltaFun a₀ a)) = 1 := by
  classical
  rw [Finset.sum_eq_single a₀]
  · simp [deltaFun]
  · intro b _ hb
    simp [deltaFun, hb]
  · intro h
    exact absurd (Finset.mem_univ a₀) h

/-- A normalised product state across the cut, with all correlation data vanishing. -/
theorem exists_uncorrelated_normalized_productState {n : ℕ} (S : Finset (Fin n)) :
    ∃ (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ),
      u ≠ 0 ∧ v ≠ 0 ∧
        (∑ x : BitString n, Complex.normSq (productState S u v x)) = 1 ∧
          ∀ A B : Finset (Fin n), ¬ CorrPair (productState S u v) S A B := by
  classical
  let u : (↥S → Bool) → ℂ := deltaFun (fun _ => false)
  let v : (↥(complFinset S) → Bool) → ℂ := deltaFun (fun _ => false)
  have hu : u ≠ 0 := by
    intro h
    have : u (fun _ => false) = 0 := by rw [h]; rfl
    simp [u, deltaFun] at this
  have hv : v ≠ 0 := by
    intro h
    have : v (fun _ => false) = 0 := by rw [h]; rfl
    simp [v, deltaFun] at this
  have hnorm : (∑ x : BitString n, Complex.normSq (productState S u v x)) = 1 := by
    rw [sum_normSq_productState]
    rw [sum_normSq_deltaFun, sum_normSq_deltaFun]
    norm_num
  refine ⟨u, v, hu, hv, hnorm, ?_⟩
  intro A B
  exact not_corrPair_of_isRankOneCut (isRankOneCut_productState S u v hu hv) A B

/-! ### Part (a): below `t_×` no sound device can accept -/

/-- **P39-2(a)**: below `t_×` no device that reads only `C_k` can be sound and accept the
instance. -/
theorem no_sound_device_below_tx {n : ℕ} {ψ : State n} {S : Finset (Fin n)} {k : ℕ}
    (hψnorm : (∑ x : BitString n, Complex.normSq (ψ x)) = 1)
    (hbelow : (k : WithTop ℕ) < tx ψ S) (D : State n → Bool)
    (hread : ReadsCorrFamily D S k) (hsound : IsSoundDevice D S) (haccept : D ψ = true) :
    False := by
  classical
  obtain ⟨u, v, hu, hv, hnormP, hnoP⟩ := exists_uncorrelated_normalized_productState S
  have hnoψ : ∀ A B : Finset (Fin n), A ⊆ S → B ⊆ complFinset S → Disjoint A B →
      A.card + B.card ≤ k → ¬ CorrPair ψ S A B := by
    intro A B hA hB hd hsize hc
    have hle : tx ψ S ≤ (A.card + B.card : WithTop ℕ) := tx_le_of_corrPair hc
    have hsize' : (A.card + B.card : WithTop ℕ) ≤ (k : WithTop ℕ) :=
      WithTop.coe_le_coe.mpr hsize
    exact absurd (le_trans hle hsize') (not_le.mpr hbelow)
  have hmatch : CorrMatches ψ (productState S u v) S k := by
    intro A B hA hB hd hsize
    constructor
    · intro hc
      exact absurd hc (hnoψ A B hA hB hd hsize)
    · intro hc
      exact absurd hc (hnoP A B)
  have hDsame : D ψ = D (productState S u v) := hread ψ (productState S u v) hmatch
  have hDprod : D (productState S u v) = true := by
    rw [← hDsame]
    exact haccept
  have h2 := hsound (productState S u v) hnormP hDprod
  have h1 : cutRank (productState S u v) S = 1 := cutRank_productState S u v hu hv
  omega

/-! ### Part (b): the correlation device at `t_× ≤ k` -/

/-- **The correlation device**: accept iff some correlated pair has size at most `k`. -/
def corrDevice {n : ℕ} (S : Finset (Fin n)) (k : ℕ) (ψ : State n) : Bool := by
  classical
  exact if HasWitnessLe ψ S k then true else false

lemma corrDevice_eq_true_iff {n : ℕ} (S : Finset (Fin n)) (k : ℕ) (ψ : State n) :
    corrDevice S k ψ = true ↔ HasWitnessLe ψ S k := by
  classical
  unfold corrDevice
  by_cases h : HasWitnessLe ψ S k
  · rw [ite_eq_left h]
    simp [h]
  · rw [ite_eq_right h]
    simp [h]

/-- `corrDevice` only reads `C_k`. -/
theorem corrDevice_reads {n : ℕ} (S : Finset (Fin n)) (k : ℕ) :
    ReadsCorrFamily (corrDevice S k) S k := by
  intro ψ φ hm
  have hiff : HasWitnessLe ψ S k ↔ HasWitnessLe φ S k := by
    constructor
    · rintro ⟨A, B, hc, hsize⟩
      exact ⟨A, B, (hm A B hc.1 hc.2.1 hc.2.2.1 hsize).mp hc, hsize⟩
    · rintro ⟨A, B, hc, hsize⟩
      exact ⟨A, B, (hm A B hc.1 hc.2.1 hc.2.2.1 hsize).mpr hc, hsize⟩
  by_cases h : HasWitnessLe ψ S k
  · rw [(corrDevice_eq_true_iff S k ψ).mpr h, (corrDevice_eq_true_iff S k φ).mpr (hiff.mp h)]
  · have hφ : ¬ HasWitnessLe φ S k := fun hc => h (hiff.mpr hc)
    have hψ' : corrDevice S k ψ = false := by
      rw [Bool.eq_false_iff]
      exact fun ht => h ((corrDevice_eq_true_iff S k ψ).mp ht)
    have hφ' : corrDevice S k φ = false := by
      rw [Bool.eq_false_iff]
      exact fun ht => hφ ((corrDevice_eq_true_iff S k φ).mp ht)
    rw [hψ', hφ']

/-- **P39-2(b), soundness**: the correlation device is sound. -/
theorem corrDevice_sound {n : ℕ} {S : Finset (Fin n)} {k : ℕ} :
    IsSoundDevice (corrDevice S k) S := by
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
  have hcut : IsRankOneCut ψ S := by
    unfold IsRankOneCut
    omega
  have hw := (corrDevice_eq_true_iff S k ψ).mp hψD
  obtain ⟨A, B, hc, _⟩ := hw
  exact not_corrPair_of_isRankOneCut hcut A B hc

/-- **P39-2(b), completeness on the instance**: at `t_× ≤ k` the correlation device accepts the
instance. -/
theorem corrDevice_accepts {n : ℕ} {ψ : State n} {S : Finset (Fin n)} {k : ℕ}
    (h : tx ψ S ≤ (k : WithTop ℕ)) : corrDevice S k ψ = true :=
  (corrDevice_eq_true_iff S k ψ).mpr ((tx_le_iff_hasWitnessLe ψ S k).mp h)

/-! ### The exact power of algebraic witnesses -/

/-- **P39-2**: the exact power of witnesses that only read the correlation data `C_k` is `t_×`:
below `t_×` no sound device can accept the instance, and at `t_× ≤ k` the correlation device is
sound, reads only `C_k`, and accepts the instance. -/
theorem algebraicWitness_exact {n : ℕ} {ψ : State n} {S : Finset (Fin n)} {k : ℕ}
    (hψnorm : (∑ x : BitString n, Complex.normSq (ψ x)) = 1) :
    ((k : WithTop ℕ) < tx ψ S → ∀ D : State n → Bool,
        ReadsCorrFamily D S k → IsSoundDevice D S → D ψ = true → False) ∧
      (tx ψ S ≤ (k : WithTop ℕ) →
        ReadsCorrFamily (corrDevice S k) S k ∧ IsSoundDevice (corrDevice S k) S ∧
          corrDevice S k ψ = true) := by
  refine ⟨fun hbelow D hread hsound haccept => ?_, fun hle => ?_⟩
  · exact no_sound_device_below_tx hψnorm hbelow D hread hsound haccept
  · exact ⟨corrDevice_reads S k, corrDevice_sound, corrDevice_accepts hle⟩

end

end QuantumComplexityTheory.Shallow2DBoundary.AlgebraicWitnessPower
