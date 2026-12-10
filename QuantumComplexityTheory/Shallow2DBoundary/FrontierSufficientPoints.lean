/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.FrontierCeiling

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The sufficient points on the frontier are pairwise incomparable

Source: `C1ENUMI5-P41.md`, §3.2, proposition P41-2b (and the conditional corollary P41-2c) (inventory: P41-2b).

**Sufficiency (`sufficient_points`).** For every `c` with `0 < c` and every `η < h - 2 ε / c` the premise
`C1enumi(c, η)` is sufficient (P41-1); the thresholds `1 / 24, 1 / 16, 5 / 72, 7 / 96` of the source for
`c = 1 / 4, 1 / 2, 3 / 4, 1` are `FrontierTheorem.threshold_table`.

**Incomparability.** The source shows one direction with a finite model (the point `(1 / 2, 1 / 16)` does not
imply `(1 / 4, 1 / 24)`) and states that the other direction is not established. In the minimal model more is
true, and with two atoms only:
* `counter_right`: if `c < c'`, `c ≥ 0`, `0 ≤ η ≤ 1` and `η' < 1`, there is a model with one machine where
  `C1enumi(c, η)` holds and `C1enumi(c', η')` fails.
* `counter_mass`: if `0 < η' < η ≤ 1`, there is a model with one machine where, for every tolerance below `1`,
  the success mass is the same number `m` with `η' < m ≤ η`; so `C1enumi(c, η)` holds and `C1enumi(c', η')`
  fails for every `c < 1` and every `c'`.
* `transfer_iff`: in the minimal model, `C1enumi(c, η)` implies `C1enumi(c', η')` in every model if and only if
  `c' ≤ c` and `η ≤ η'` (for `0 ≤ c < 1`, `0 ≤ η ≤ 1`, `η' < 1`; any `c'`; nonnegative targets). So the
  monotonicity lemma P41-2a is complete: it gives all the implications that hold in general.
* `p41_2b`: two frontier points `(c, h - 2 ε / c)` and `(c', h - 2 ε / c')` with `0 < c < c' < 1` and
  `ε > 0` imply each other in neither direction; `p41_2b_inst` is the instance `(1 / 2, 1 / 16)` versus
  `(1 / 4, 1 / 24)` of the source, `p41_2b_inst'` the instance `(1 / 2, 1 / 16)` versus `(1, 7 / 96)`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.FrontierSufficientPoints

open scoped _root_.Matrix BigOperators
open C1enumiMonotonicity (C1enumi RelSuccess C1enumi_mono_prod)
open FrontierTheorem (Prob Prob.mass Estimator C1enumiHeavy C1enumi.toHeavy p41_1_heavy p41_1)
open Classical

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ### 1. The sufficient points -/

/-- **Sufficiency of the frontier points.** For `0 < c` and `η < h - 2 ε / c` the premise is sufficient: there
is no sampler with `ℓ1` error `ε`. -/
theorem sufficient_points (ℬ : Set (Ω → ℝ)) (μ : Prob Ω) (f : Ω → ℝ) (H : Finset Ω) (hH : 1 / 12 ≤ μ.mass H)
    {ε c η : ℝ} (hc : 0 < c) (hη : η < 1 / 12 - 2 * ε / c)
    (hpremise : C1enumi ℬ μ.toMass f c η) :
    ¬ ∃ B ∈ ℬ, Estimator μ f ε (c / 2) (c / (2 + c)) B :=
  p41_1 ℬ μ f H hH hc hη hpremise

/-- The implication `C1enumi(c, η) ⇒ C1enumi(c', η')` in every finite model with a nonnegative target. -/
def FrontierImp (c η c' η' : ℝ) : Prop :=
  ∀ ⦃Ω : Type⦄ [Fintype Ω] [DecidableEq Ω] (ℬ : Set (Ω → ℝ)) (μ : Prob Ω) (f : Ω → ℝ),
    (∀ β, 0 ≤ f β) → C1enumi ℬ μ.toMass f c η → C1enumi ℬ μ.toMass f c' η'

/-! ### 2. Two-atom models -/

/-- Weights `(m, 1 - m)`. -/
def w2 (m : ℝ) : Fin 2 → ℝ := ![m, 1 - m]

/-- The probability space with weights `(m, 1 - m)`. -/
def P2 (m : ℝ) (hm : 0 ≤ m) (hm1 : m ≤ 1) : Prob (Fin 2) :=
  ⟨w2 m, fun i => by
    fin_cases i <;> simp [w2] <;> linarith, by simp [w2]⟩

lemma P2_w (m : ℝ) (hm : 0 ≤ m) (hm1 : m ≤ 1) (i : Fin 2) : (P2 m hm hm1).w i = w2 m i := rfl

/-- The masses of the relevant sets under weights `(m, 1 - m)`. -/
lemma masses_P2 (m : ℝ) (hm : 0 ≤ m) (hm1 : m ≤ 1) :
    (P2 m hm hm1).mass (∅ : Finset (Fin 2)) = 0 ∧ (P2 m hm hm1).mass ({0} : Finset (Fin 2)) = m ∧
      (P2 m hm hm1).mass ({0, 1} : Finset (Fin 2)) = 1 := by
  refine ⟨by simp [Prob.mass], ?_, ?_⟩
  · simp [Prob.mass, P2_w, w2]
  · simp [Prob.mass, P2_w, w2]

/-- The target `1` everywhere. -/
def f2c : Fin 2 → ℝ := fun _ => 1

lemma f2c_nonneg : ∀ i, 0 ≤ f2c i := fun _ => by simp [f2c]

/-- A machine with relative error `c` on the first atom and `d` on the second. -/
def Bc (c d : ℝ) : Fin 2 → ℝ := fun i => if i = 0 then 1 + c else 1 + d

lemma mem_Bc_zero (c d x : ℝ) (hc0 : 0 ≤ c) :
    ((0 : Fin 2) ∈ RelSuccess f2c x (Bc c d)) ↔ (c ≤ x) := by
  simp only [RelSuccess, Finset.mem_filter, Finset.mem_univ, true_and, f2c, mul_one]
  have h1 : |Bc c d 0 - 1| = c := by simp [Bc, abs_of_nonneg hc0]
  rw [h1]

lemma mem_Bc_one (c d x : ℝ) (hd0 : 0 ≤ d) :
    ((1 : Fin 2) ∈ RelSuccess f2c x (Bc c d)) ↔ (d ≤ x) := by
  simp only [RelSuccess, Finset.mem_filter, Finset.mem_univ, true_and, f2c, mul_one]
  have h1 : |Bc c d 1 - 1| = d := by simp [Bc, abs_of_nonneg hd0]
  rw [h1]

/-- The success set of the machine for `c ≤ d`: the first atom between `c` and `d`, both from `d` on,
nothing below `c`. -/
lemma success_Bc (c d x : ℝ) (hc0 : 0 ≤ c) (hcd : c ≤ d) :
    RelSuccess f2c x (Bc c d) =
      if d ≤ x then ({0, 1} : Finset (Fin 2)) else if c ≤ x then {0} else ∅ := by
  ext i
  have hi : (i : ℕ) < 2 := i.isLt
  have h0 : i = 0 ∨ i = 1 := by omega
  rcases h0 with rfl | rfl
  · rw [mem_Bc_zero c d x hc0]
    split_ifs with h1 h2
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact iff_of_true (hcd.trans h1) (Or.inl trivial)
    · simp only [Finset.mem_singleton]
      exact iff_of_true h2 trivial
    · simp only [Finset.notMem_empty, iff_false]
      exact fun hc => h2 hc
  · rw [mem_Bc_one c d x (hc0.trans hcd)]
    split_ifs with h1 h2
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact iff_of_true h1 (Or.inr trivial)
    · simp only [Finset.mem_singleton]
      exact iff_of_false h1 (fun hc => by simp at hc)
    · simp only [Finset.notMem_empty, iff_false]
      exact fun hc => h1 hc

/-- **A counterexample for `c < c'`.** With one machine on two atoms, `C1enumi(c, η)` holds and
`C1enumi(c', η')` fails. -/
theorem counter_right {c c' η η' : ℝ} (hcc : c < c') (hc0 : 0 ≤ c) (hη : 0 ≤ η) (hm1 : η ≤ 1)
    (hη' : η' < 1) :
    C1enumi {Bc c c'} (P2 η hη hm1).toMass f2c c η ∧
      ¬ C1enumi {Bc c c'} (P2 η hη hm1).toMass f2c c' η' := by
  have hmass := masses_P2 η hη hm1
  constructor
  · intro B hB
    simp only [Set.mem_singleton_iff] at hB
    subst hB
    rw [Prob.toMass_mass, success_Bc c c' c hc0 hcc.le, ite_eq_right (not_le.mpr hcc), ite_eq_left le_rfl,
      hmass.2.1]
  · intro h
    have h1 := h (Bc c c') (Set.mem_singleton _)
    rw [Prob.toMass_mass, success_Bc c c' c' hc0 hcc.le, ite_eq_left le_rfl, hmass.2.2] at h1
    linarith

/-- The target with a zero on the first atom. -/
def f2z : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1

/-- The zero machine. -/
def Bz : Fin 2 → ℝ := fun _ => 0

lemma f2z_nonneg : ∀ i, 0 ≤ f2z i := by
  intro i
  fin_cases i <;> simp [f2z]

/-- The zero machine succeeds exactly on the atom where the target vanishes, for every tolerance below `1`
(negative ones included). -/
lemma success_Bz_lt (x : ℝ) (hx : x < 1) : RelSuccess f2z x Bz = ({0} : Finset (Fin 2)) := by
  ext i
  fin_cases i
  · simp [RelSuccess, f2z, Bz]
  · simp [RelSuccess, f2z, Bz, not_le.mpr hx]

lemma success_Bz_ge (x : ℝ) (hx : 1 ≤ x) : RelSuccess f2z x Bz = ({0, 1} : Finset (Fin 2)) := by
  ext i
  fin_cases i <;> simp [RelSuccess, f2z, Bz, hx]

/-- **A counterexample for `η' < η`.** The zero machine has success mass `m` at every tolerance below `1`
(negative ones included), where `η' < m ≤ η`. So `C1enumi(c, η)` holds for `c < 1` and `C1enumi(c', η')` fails
for every `c'`. -/
theorem counter_mass (c c' η η' m : ℝ) (hc1 : c < 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hmη : m ≤ η)
    (hmη' : η' < m) :
    C1enumi {Bz} (P2 m hm0 hm1).toMass f2z c η ∧ ¬ C1enumi {Bz} (P2 m hm0 hm1).toMass f2z c' η' := by
  have hmass := masses_P2 m hm0 hm1
  constructor
  · intro B hB
    simp only [Set.mem_singleton_iff] at hB
    subst hB
    rw [Prob.toMass_mass, success_Bz_lt c hc1, hmass.2.1]
    exact hmη
  · intro h
    have h1 := h Bz (Set.mem_singleton _)
    rw [Prob.toMass_mass] at h1
    rcases lt_or_ge c' 1 with hc'1 | hc'1
    · rw [success_Bz_lt c' hc'1, hmass.2.1] at h1
      linarith
    · rw [success_Bz_ge c' hc'1, hmass.2.2] at h1
      linarith

/-! ### 3. Completeness of the monotonicity lemma -/

/-- **In the minimal model, the monotonicity lemma P41-2a gives all the implications that hold in general.**
`C1enumi(c, η) ⇒ C1enumi(c', η')` in every finite model with a nonnegative target if and only if `c' ≤ c` and
`η ≤ η'` (for `0 ≤ c < 1`, `0 ≤ η ≤ 1`, `η' < 1`; any `c'`). -/
theorem transfer_iff {c c' η η' : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hη : 0 ≤ η) (hm1 : η ≤ 1)
    (hη' : η' < 1) : FrontierImp c η c' η' ↔ c' ≤ c ∧ η ≤ η' := by
  constructor
  · intro h
    by_contra hcon
    rcases lt_or_ge c c' with hlt | hge
    · obtain ⟨hp, hn⟩ := counter_right hlt hc0 hη hm1 hη'
      exact hn (h {Bc c c'} (P2 η hη hm1) f2c f2c_nonneg hp)
    · have hη'η : η' < η := by
        by_contra hc
        exact hcon ⟨hge, le_of_not_gt hc⟩
      obtain ⟨m, hm0, hm1, hp, hn⟩ :
          ∃ m, ∃ _hm0 : 0 ≤ m, ∃ _hm1 : m ≤ 1,
            C1enumi {Bz} (P2 m _hm0 _hm1).toMass f2z c η ∧
            ¬ C1enumi {Bz} (P2 m _hm0 _hm1).toMass f2z c' η' := by
        by_cases hη'0 : 0 ≤ η'
        · exact ⟨(η + η') / 2, by linarith, by linarith,
            counter_mass c c' η η' _ hc1 (by linarith) (by linarith) (by linarith) (by linarith)⟩
        · exact ⟨η / 2, by linarith, by linarith,
            counter_mass c c' η η' _ hc1 (by linarith) (by linarith) (by linarith) (by linarith)⟩
      exact hn (h {Bz} (P2 m hm0 hm1) f2z f2z_nonneg hp)
  · rintro ⟨hc', hη⟩ _ _ _ ℬ μ f hf hpre
    exact C1enumi_mono_prod ℬ μ.toMass f hc' hη hf hpre

/-- The frontier threshold is strictly increasing in the tolerance. -/
lemma threshold_lt_threshold {ε c c' : ℝ} (hε : 0 < ε) (hc0 : 0 < c) (hcc : c < c') :
    1 / 12 - 2 * ε / c < 1 / 12 - 2 * ε / c' := by
  have h1 : 2 * ε / c' < 2 * ε / c := by
    rw [div_lt_div_iff₀ (lt_trans hc0 hcc) hc0]
    exact mul_lt_mul_of_pos_left hcc (mul_pos (by norm_num) hε)
  linarith

/-- **`P41-2b`.** Two frontier points `(c, h - 2 ε / c)` and `(c', h - 2 ε / c')` with `0 < c < c' < 1`
(the first one meaningful: `2 ε / c ≤ h`) imply each other in neither direction. -/
theorem p41_2b {ε c c' : ℝ} (hε : 0 < ε) (hc0 : 0 < c) (hcc : c < c') (hc'1 : c' < 1)
    (hδ : 2 * ε / c ≤ 1 / 12) :
    ¬ FrontierImp c (1 / 12 - 2 * ε / c) c' (1 / 12 - 2 * ε / c') ∧
      ¬ FrontierImp c' (1 / 12 - 2 * ε / c') c (1 / 12 - 2 * ε / c) := by
  have hc'0 : 0 < c' := lt_trans hc0 hcc
  have hpos : 0 < 2 * ε / c := div_pos (mul_pos (by norm_num) hε) hc0
  have hpos' : 0 < 2 * ε / c' := div_pos (mul_pos (by norm_num) hε) hc'0
  have hlt := threshold_lt_threshold hε hc0 hcc
  have hc1 : c < 1 := lt_trans hcc hc'1
  have hη : (0 : ℝ) ≤ 1 / 12 - 2 * ε / c := by linarith
  have hm1 : 1 / 12 - 2 * ε / c ≤ 1 := by linarith
  have hη' : 1 / 12 - 2 * ε / c' < 1 := by linarith
  have hη'0 : (0 : ℝ) ≤ 1 / 12 - 2 * ε / c' := by linarith
  constructor
  · intro h
    obtain ⟨h3, h4⟩ := (transfer_iff hc0.le hc1 hη hm1 hη').mp h
    linarith
  · intro h
    obtain ⟨h3, h4⟩ := (transfer_iff hc'0.le hc'1 hη'0 (by linarith) (by linarith)).mp h
    linarith

/-- The instance of the source: the point `(1 / 2, 1 / 16)` and the point `(1 / 4, 1 / 24)` imply each other
in neither direction. -/
theorem p41_2b_inst :
    ¬ FrontierImp (1 / 2) (1 / 16) (1 / 4) (1 / 24) ∧ ¬ FrontierImp (1 / 4) (1 / 24) (1 / 2) (1 / 16) := by
  have h := p41_2b (ε := 1 / 192) (c := 1 / 4) (c' := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact ⟨h.2, h.1⟩

/-- **A counterexample with the same success mass at two tolerances.** The machine succeeds on the first atom
only, at both tolerances `x` and `y`; so `C1enumi(x, η)` holds and `C1enumi(y, η')` fails when `η' < m ≤ η`. -/
theorem counter_Bc (a b x y η η' m : ℝ) (ha0 : 0 ≤ a) (hab : a ≤ b) (hax : a ≤ x) (hbx : x < b)
    (hay : a ≤ y) (hby : y < b) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hmη : m ≤ η) (hmη' : η' < m) :
    C1enumi {Bc a b} (P2 m hm0 hm1).toMass f2c x η ∧
      ¬ C1enumi {Bc a b} (P2 m hm0 hm1).toMass f2c y η' := by
  have hmass := masses_P2 m hm0 hm1
  constructor
  · intro B hB
    simp only [Set.mem_singleton_iff] at hB
    subst hB
    rw [Prob.toMass_mass, success_Bc a b x ha0 hab, ite_eq_right (not_le.mpr hbx), ite_eq_left hax, hmass.2.1]
    exact hmη
  · intro h
    have h1 := h (Bc a b) (Set.mem_singleton _)
    rw [Prob.toMass_mass, success_Bc a b y ha0 hab, ite_eq_right (not_le.mpr hby), ite_eq_left hay,
      hmass.2.1] at h1
    linarith

/-- The instance of the source for `(1 / 2, 1 / 16)` and `(1, 7 / 96)`: incomparable as well. -/
theorem p41_2b_inst' :
    ¬ FrontierImp (1 / 2) (1 / 16) 1 (7 / 96) ∧ ¬ FrontierImp 1 (7 / 96) (1 / 2) (1 / 16) := by
  constructor
  · intro h
    obtain ⟨h3, h4⟩ := (transfer_iff (c := 1 / 2) (c' := 1) (η := 1 / 16) (η' := 7 / 96) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp h
    norm_num at h3
  · intro h
    obtain ⟨hp, hn⟩ := counter_Bc (1 / 2) 2 1 (1 / 2) (7 / 96) (1 / 16) (13 / 192) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    exact hn (h {Bc (1 / 2) 2} (P2 (13 / 192) (by norm_num) (by norm_num)) f2c f2c_nonneg hp)

end

end QuantumComplexityTheory.Shallow2DBoundary.FrontierSufficientPoints
