/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.GadgetObstructionContinuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P27-11, the codimension obstruction: the rank-one parameter set has empty interior

Source: `RANK1-VERIFY-P27.md` §3.4, proposition P27-11 (inventory `P27-11`). The inventory's one-line
description of this row ("局域判据在参数空间上非单射") does not match the source proposition; what is
formalised here is the source proposition.

**Minimal model.** A template is a list of gates whose angles are read from a parameter vector
`p : Fin K → ℝ` (`TemplGate`: Hadamard and `CZ` are fixed, `RY`, `RZ` and `CPhase` carry an angle `p k`).
`templState T ψ₀ p` is the state after the instantiated template. The source parametrises the one-qubit
gates by the matrix elements; this model parametrises them by angles, which covers `U(2)` up to a global
phase. A phase does not change a rank.

**What is proved.**
* `cutRank_le_one_of_minors_zero`, `exists_minor_ne_zero_of_two_le_cutRank`, `minor_eq_zero_of_cutRank_le_one`:
  the cut matrix has rank at most one exactly when all of its `2 × 2` minors vanish.
* `analyticAt_templState`: every amplitude of the instantiated template is a real-analytic function of
  the parameters; so is every `2 × 2` minor of the cut matrix (`analyticAt_cutMinor`).
* `interior_rankOne_eq_empty` (P27-11): if some parameter point gives a cut of rank at least two, then
  the set of parameters giving a rank-one cut has empty interior. So `rank1` is a "knife-edge" condition:
  no promise gap, no approximation and no robustness can be encoded in it.

**How.** Induction on the template, with the entries of `RY`, `RZ` (`cos`, `sin` of half a coordinate)
and `CPhase` (`exp` of `i` times a coordinate) analytic; then the identity theorem for analytic functions
on the connected parameter space (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`,
`Convex.isPreconnected`). The rank facts are the two-row, two-column submatrix of the cut matrix: a
nonzero determinant forces rank `2` (`Matrix.rank_of_isUnit`), and vanishing minors put every row on one
line (`Matrix.rank_eq_finrank_span_row`).

**Not formalised.** The three "meanings" drawn from the proposition in the source (genericity, the
impossibility of gap reductions for NP- or `#P`-hardness, the conjunction with H1 and H3).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.GadgetObstructionInjectivity

open scoped BigOperators
open QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### 1. Two-by-two minors and the rank -/

/-- **The `2 × 2` minor** of the cut matrix with rows `a, a'` and columns `b, b'`. -/
def cutMinor {n : ℕ} (ψ : State n) (S : Finset (Fin n)) (a a' : ↥S → Bool) (b b' : ComplAssign S) : ℂ :=
  cutMatrix ψ S a b * cutMatrix ψ S a' b' - cutMatrix ψ S a b' * cutMatrix ψ S a' b

/-- **A nonzero `2 × 2` minor forces rank at least two.** -/
theorem two_le_rank_of_minor_ne_zero {m n : Type*} [Fintype n] [DecidableEq n] (M : Matrix m n ℂ)
    (a a' : m) (b b' : n) (h : M a b * M a' b' - M a b' * M a' b ≠ 0) : 2 ≤ M.rank := by
  have hsub : (M.submatrix ![a, a'] ![b, b']).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simpa using h
  have hu : IsUnit (M.submatrix ![a, a'] ![b, b']) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hsub)
  have hr : (M.submatrix ![a, a'] ![b, b']).rank = Fintype.card (Fin 2) := Matrix.rank_of_isUnit _ hu
  have hle := Matrix.rank_submatrix_le M ![a, a'] ![b, b']
  rw [hr] at hle
  simpa using hle

/-- **If the rows of `M` all lie on the line of one vector, the rank is at most one.** -/
lemma rank_le_one_of_rows_mem {m n : Type*} [Fintype n] [Finite m] {M : Matrix m n ℂ} (v : n → ℂ)
    (hv : ∀ a : m, M.row a ∈ Submodule.span ℂ (Set.range (fun _ : Fin 1 => v))) : M.rank ≤ 1 := by
  rw [Matrix.rank_eq_finrank_span_row]
  have hle : Submodule.span ℂ (Set.range M.row) ≤ Submodule.span ℂ (Set.range (fun _ : Fin 1 => v)) :=
    Submodule.span_le.2 fun y hy => by
      obtain ⟨a, rfl⟩ := hy
      exact hv a
  refine le_trans (Submodule.finrank_mono hle) ?_
  have hp : (Submodule.span ℂ (Set.range (fun _ : Fin 1 => v))).IsPrincipal :=
    ⟨v, by simp [Set.range_const]⟩
  exact (Submodule.finrank_le_one_iff_isPrincipal
    (W := Submodule.span ℂ (Set.range (fun _ : Fin 1 => v)))).mpr hp

/-- **The rank is at most one when all `2 × 2` minors vanish.** -/
theorem cutRank_le_one_of_minors_zero {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    (h : ∀ a a' : ↥S → Bool, ∀ b b' : ComplAssign S, cutMinor ψ S a a' b b' = 0) :
    cutRank ψ S ≤ 1 := by
  rw [cutRank]
  by_cases hex : ∃ a₀ : ↥S → Bool, (cutMatrix ψ S).row a₀ ≠ 0
  · obtain ⟨a₀, ha₀⟩ := hex
    obtain ⟨b₀, hb₀⟩ : ∃ b : ComplAssign S, cutMatrix ψ S a₀ b ≠ 0 := by
      obtain ⟨b, hb⟩ := Function.ne_iff.mp ha₀
      exact ⟨b, by simpa [Matrix.row_apply] using hb⟩
    refine rank_le_one_of_rows_mem ((cutMatrix ψ S).row a₀) ?_
    intro a
    have hmul : (cutMatrix ψ S).row a
        = (cutMatrix ψ S a b₀ / cutMatrix ψ S a₀ b₀) • (cutMatrix ψ S).row a₀ := by
      funext b
      have hm := h a a₀ b₀ b
      simp only [cutMinor] at hm
      simp only [Matrix.row_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hb₀]
      linear_combination -hm
    rw [hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · push Not at hex
    refine rank_le_one_of_rows_mem 0 ?_
    intro a
    have hz : (cutMatrix ψ S).row a = (0 : ComplAssign S → ℂ) := by
      funext b
      show (cutMatrix ψ S).row a b = (0 : ComplAssign S → ℂ) b
      exact congrFun (hex a) b
    rw [hz]
    exact Submodule.zero_mem _

/-- **A cut of rank at least two has a nonzero `2 × 2` minor.** -/
theorem exists_minor_ne_zero_of_two_le_cutRank {n : ℕ} (ψ : State n) (S : Finset (Fin n))
    (h₂ : 2 ≤ cutRank ψ S) :
    ∃ a a' : ↥S → Bool, ∃ b b' : ComplAssign S, cutMinor ψ S a a' b b' ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hle := cutRank_le_one_of_minors_zero ψ S hcon
  omega

/-- **Every `2 × 2` minor of a cut of rank at most one vanishes.** -/
theorem minor_eq_zero_of_cutRank_le_one {n : ℕ} (ψ : State n) (S : Finset (Fin n)) (a a' : ↥S → Bool)
    (b b' : ComplAssign S) (hle : cutRank ψ S ≤ 1) : cutMinor ψ S a a' b b' = 0 := by
  by_contra h
  have h2 : 2 ≤ cutRank ψ S := by
    rw [cutRank]
    exact two_le_rank_of_minor_ne_zero (cutMatrix ψ S) a a' b b' (by simpa [cutMinor] using h)
  omega

/-! ### 2. Templates: the angles are the parameters -/

/-- **A gate of a template**: its angles are read from a parameter vector. -/
inductive TemplGate (n K : ℕ) where
  | H (i : Fin n)
  | RY (i : Fin n) (k : Fin K)
  | RZ (i : Fin n) (k : Fin K)
  | CZ (i j : Fin n)
  | CPhase (i j : Fin n) (k : Fin K)

/-- The gate obtained by instantiating the template with the parameters `p`. -/
def TemplGate.inst {n K : ℕ} (p : Fin K → ℝ) : TemplGate n K → Gate n
  | TemplGate.H i => Gate.H i
  | TemplGate.RY i k => Gate.RY i (p k)
  | TemplGate.RZ i k => Gate.RZ i (p k)
  | TemplGate.CZ i j => Gate.CZ i j
  | TemplGate.CPhase i j k => Gate.CPhase i j (p k)

/-- **The state of the instantiated template**, from the initial state `ψ₀`: the gates are applied
from the end of the list to its head, as in `applyGates`. -/
def templState {n K : ℕ} : List (TemplGate n K) → State n → (Fin K → ℝ) → State n
  | [], ψ₀, _ => ψ₀
  | g :: T, ψ₀, p => applyGate (TemplGate.inst p g) (templState T ψ₀ p)

lemma templState_cons {n K : ℕ} (g : TemplGate n K) (T : List (TemplGate n K)) (ψ₀ : State n)
    (p : Fin K → ℝ) :
    templState (g :: T) ψ₀ p = applyGate (TemplGate.inst p g) (templState T ψ₀ p) := rfl

/-! ### 3. The amplitudes are analytic in the parameters -/

/-- A coordinate is analytic. -/
lemma analyticAt_coord {K : ℕ} (k : Fin K) (p : Fin K → ℝ) :
    AnalyticAt ℝ (fun q : Fin K → ℝ => q k) p :=
  (ContinuousLinearMap.proj k : (Fin K → ℝ) →L[ℝ] ℝ).analyticAt p

/-- Half a coordinate is analytic. -/
lemma analyticAt_coord_half {K : ℕ} (k : Fin K) (p : Fin K → ℝ) :
    AnalyticAt ℝ (fun q : Fin K → ℝ => q k / 2) p := by
  have h : (fun q : Fin K → ℝ => q k / 2) = fun q => (2⁻¹ : ℝ) * q k := by
    funext r
    simp [div_eq_mul_inv, mul_comm]
  rw [h]
  exact analyticAt_const.mul (analyticAt_coord k p)

/-- The `cos` of half a coordinate, as a complex number, is analytic. -/
lemma analyticAt_cos_half {K : ℕ} (k : Fin K) (p : Fin K → ℝ) :
    AnalyticAt ℝ (fun q : Fin K → ℝ => ((Real.cos (q k / 2) : ℝ) : ℂ)) p :=
  AnalyticAt.comp (g := Complex.ofRealCLM) (f := fun q : Fin K → ℝ => Real.cos (q k / 2))
    (Complex.ofRealCLM.analyticAt _) (Real.analyticAt_cos.comp (analyticAt_coord_half k p))

/-- The `sin` of half a coordinate, as a complex number, is analytic. -/
lemma analyticAt_sin_half {K : ℕ} (k : Fin K) (p : Fin K → ℝ) :
    AnalyticAt ℝ (fun q : Fin K → ℝ => ((Real.sin (q k / 2) : ℝ) : ℂ)) p :=
  AnalyticAt.comp (g := Complex.ofRealCLM) (f := fun q : Fin K → ℝ => Real.sin (q k / 2))
    (Complex.ofRealCLM.analyticAt _) (Real.analyticAt_sin.comp (analyticAt_coord_half k p))

/-- The controlling phase `e^{i p_k}` is analytic in the parameters. -/
lemma analyticAt_exp_i {K : ℕ} (k : Fin K) (p : Fin K → ℝ) :
    AnalyticAt ℝ (fun q : Fin K → ℝ => Complex.exp ((q k : ℂ) * Complex.I)) p := by
  have h1 : AnalyticAt ℝ (Complex.exp) ((p k : ℂ) * Complex.I) :=
    (analyticAt_cexp (z := (p k : ℂ) * Complex.I)).restrictScalars
  refine AnalyticAt.comp (g := Complex.exp) (f := fun q : Fin K → ℝ => ((q k : ℂ) * Complex.I)) h1 ?_
  have hinn : AnalyticAt ℝ (fun q : Fin K → ℝ => ((q k : ℝ) : ℂ)) p :=
    AnalyticAt.comp (g := Complex.ofRealCLM) (f := fun q : Fin K → ℝ => q k)
      (Complex.ofRealCLM.analyticAt (p k)) (analyticAt_coord k p)
  exact AnalyticAt.mul hinn analyticAt_const

/-- Each entry of an `RY` gate of the template is analytic in the parameters. -/
lemma analyticAt_ryEntry {K : ℕ} (k : Fin K) (p : Fin K → ℝ) (ai b : Bool) :
    AnalyticAt ℝ (fun q : Fin K → ℝ => ryMatrix (q k) (bitIdx ai) (bitIdx b)) p := by
  have hc : (fun q : Fin K → ℝ => ryMatrix (q k) (bitIdx false) (bitIdx false))
      = fun q : Fin K → ℝ => ((Real.cos (q k / 2) : ℝ) : ℂ) := by
    funext q
    simp [ryMatrix, bitIdx]
  have hc' : (fun q : Fin K → ℝ => ryMatrix (q k) (bitIdx true) (bitIdx true))
      = fun q : Fin K → ℝ => ((Real.cos (q k / 2) : ℝ) : ℂ) := by
    funext q
    simp [ryMatrix, bitIdx]
  have hs : (fun q : Fin K → ℝ => ryMatrix (q k) (bitIdx true) (bitIdx false))
      = fun q : Fin K → ℝ => ((Real.sin (q k / 2) : ℝ) : ℂ) := by
    funext q
    simp [ryMatrix, bitIdx]
  have hsn : (fun q : Fin K → ℝ => ryMatrix (q k) (bitIdx false) (bitIdx true))
      = fun q : Fin K → ℝ => (-((Real.sin (q k / 2) : ℝ) : ℂ) : ℂ) := by
    funext q
    simp [ryMatrix, bitIdx]
  cases ai <;> cases b
  · rw [hc]
    exact analyticAt_cos_half k p
  · rw [hsn]
    exact (analyticAt_sin_half k p).neg
  · rw [hs]
    exact analyticAt_sin_half k p
  · rw [hc']
    exact analyticAt_cos_half k p

/-- Each entry of an `RZ` gate of the template is analytic in the parameters. -/
lemma analyticAt_rzEntry {K : ℕ} (k : Fin K) (p : Fin K → ℝ) (ai b : Bool) :
    AnalyticAt ℝ (fun q : Fin K → ℝ => rzMatrix (q k) (bitIdx ai) (bitIdx b)) p := by
  have h01 : (fun q : Fin K → ℝ => rzMatrix (q k) (bitIdx false) (bitIdx true))
      = fun _ : Fin K → ℝ => (0 : ℂ) := by
    funext q
    simp [rzMatrix, bitIdx]
  have h10 : (fun q : Fin K → ℝ => rzMatrix (q k) (bitIdx true) (bitIdx false))
      = fun _ : Fin K → ℝ => (0 : ℂ) := by
    funext q
    simp [rzMatrix, bitIdx]
  have hp : (fun q : Fin K → ℝ => rzMatrix (q k) (bitIdx false) (bitIdx false))
      = fun q : Fin K → ℝ => ((Real.cos (q k / 2) : ℝ) : ℂ)
          + ((Real.sin (q k / 2) : ℝ) : ℂ) * Complex.I := by
    funext q
    simp [rzMatrix, bitIdx]
  have hm : (fun q : Fin K → ℝ => rzMatrix (q k) (bitIdx true) (bitIdx true))
      = fun q : Fin K → ℝ => ((Real.cos (q k / 2) : ℝ) : ℂ)
          - ((Real.sin (q k / 2) : ℝ) : ℂ) * Complex.I := by
    funext q
    simp [rzMatrix, bitIdx]
  have hci : AnalyticAt ℝ (fun q : Fin K → ℝ => ((Real.cos (q k / 2) : ℝ) : ℂ)) p :=
    analyticAt_cos_half k p
  have hsi : AnalyticAt ℝ (fun q : Fin K → ℝ => ((Real.sin (q k / 2) : ℝ) : ℂ) * Complex.I) p :=
    (analyticAt_sin_half k p).mul analyticAt_const
  cases ai <;> cases b
  · rw [hp]
    exact AnalyticAt.add hci hsi
  · rw [h01]
    exact analyticAt_const
  · rw [h10]
    exact analyticAt_const
  · rw [hm]
    exact AnalyticAt.add hci hsi.neg

/-- **Every amplitude of an instantiated template is a real-analytic function of the parameters.** -/
theorem analyticAt_templState {n K : ℕ} (T : List (TemplGate n K)) (ψ₀ : State n) (x : BitString n)
    (p : Fin K → ℝ) :
    AnalyticAt ℝ (fun q : Fin K → ℝ => templState T ψ₀ q x) p := by
  induction T generalizing x with
  | nil =>
      show AnalyticAt ℝ (fun _ : Fin K → ℝ => ψ₀ x) p
      exact analyticAt_const
  | cons g T ih =>
      simp only [templState_cons]
      have ihx : ∀ y : BitString n, AnalyticAt ℝ (fun q : Fin K → ℝ => templState T ψ₀ q y) p := ih
      cases g with
      | H i =>
          show AnalyticAt ℝ (fun q : Fin K → ℝ => ∑ b : Bool,
            hadamard (bitIdx (x i)) (bitIdx b) * templState T ψ₀ q (Function.update x i b)) p
          simp only [Fintype.sum_bool]
          exact AnalyticAt.add (analyticAt_const.mul (ihx _)) (analyticAt_const.mul (ihx _))
      | RY i k =>
          show AnalyticAt ℝ (fun q : Fin K → ℝ => ∑ b : Bool,
            ryMatrix (q k) (bitIdx (x i)) (bitIdx b) * templState T ψ₀ q (Function.update x i b)) p
          simp only [Fintype.sum_bool]
          exact AnalyticAt.add ((analyticAt_ryEntry k p _ _).mul (ihx _))
            ((analyticAt_ryEntry k p _ _).mul (ihx _))
      | RZ i k =>
          show AnalyticAt ℝ (fun q : Fin K → ℝ => ∑ b : Bool,
            rzMatrix (q k) (bitIdx (x i)) (bitIdx b) * templState T ψ₀ q (Function.update x i b)) p
          simp only [Fintype.sum_bool]
          exact AnalyticAt.add ((analyticAt_rzEntry k p _ _).mul (ihx _))
            ((analyticAt_rzEntry k p _ _).mul (ihx _))
      | CZ i j =>
          show AnalyticAt ℝ (fun q : Fin K → ℝ =>
            (if x i = true ∧ x j = true then -templState T ψ₀ q x else templState T ψ₀ q x)) p
          by_cases h : x i = true ∧ x j = true
          · simp only [h]
            exact (ihx x).neg
          · simp only [h, ite_false]
            exact ihx x
      | CPhase i j k =>
          show AnalyticAt ℝ (fun q : Fin K → ℝ =>
            (if x i = true ∧ x j = true
              then Complex.exp ((q k : ℂ) * Complex.I) * templState T ψ₀ q x
              else templState T ψ₀ q x)) p
          by_cases h : x i = true ∧ x j = true
          · simp only [h]
            exact (analyticAt_exp_i k p).mul (ihx x)
          · simp only [h, ite_false]
            exact ihx x

/-- **Every `2 × 2` minor of the cut matrix is a real-analytic function of the parameters.** -/
theorem analyticAt_cutMinor {n K : ℕ} (T : List (TemplGate n K)) (ψ₀ : State n) (S : Finset (Fin n))
    (a a' : ↥S → Bool) (b b' : ComplAssign S) (p : Fin K → ℝ) :
    AnalyticAt ℝ (fun q : Fin K → ℝ => cutMinor (templState T ψ₀ q) S a a' b b') p := by
  simp only [cutMinor, cutMatrix_apply_eq]
  exact AnalyticAt.add
    ((analyticAt_templState T ψ₀ _ p).mul (analyticAt_templState T ψ₀ _ p))
    (((analyticAt_templState T ψ₀ _ p).mul (analyticAt_templState T ψ₀ _ p)).neg)

/-! ### 4. P27-11: the rank-one parameter set has empty interior -/

/-- **P27-11 (the codimension obstruction).** Fix a template, an initial state and a cut. If some
parameter point gives a cut matrix of rank at least two, then the set of parameters for which the cut
has rank one has empty interior. -/
theorem interior_rankOne_eq_empty {n K : ℕ} (T : List (TemplGate n K)) (ψ₀ : State n)
    (S : Finset (Fin n)) (p₀ : Fin K → ℝ) (h₂ : 2 ≤ cutRank (templState T ψ₀ p₀) S) :
    interior {q : Fin K → ℝ | cutRank (templState T ψ₀ q) S = 1} = ∅ := by
  obtain ⟨a, a', b, b', hm⟩ := exists_minor_ne_zero_of_two_le_cutRank _ _ h₂
  have hz : interior {q : Fin K → ℝ | cutRank (templState T ψ₀ q) S ≤ 1} = ∅ := by
    by_contra hne
    obtain ⟨p₁, hp₁⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have han : AnalyticOnNhd ℝ (fun q : Fin K → ℝ => cutMinor (templState T ψ₀ q) S a a' b b')
        Set.univ := fun q _ => analyticAt_cutMinor T ψ₀ S a a' b b' q
    have hev : (fun q : Fin K → ℝ => cutMinor (templState T ψ₀ q) S a a' b b') =ᶠ[nhds p₁] 0 := by
      filter_upwards [IsOpen.mem_nhds isOpen_interior hp₁] with q hq
      have hq' : q ∈ {r : Fin K → ℝ | cutRank (templState T ψ₀ r) S ≤ 1} :=
        interior_subset hq
      exact minor_eq_zero_of_cutRank_le_one _ _ _ _ _ _ hq'
    have hEq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero han
      (Convex.isPreconnected convex_univ) (Set.mem_univ p₁) hev
    exact hm (hEq (Set.mem_univ p₀))
  have hsub : {q : Fin K → ℝ | cutRank (templState T ψ₀ q) S = 1}
      ⊆ {q : Fin K → ℝ | cutRank (templState T ψ₀ q) S ≤ 1} := fun _ hq => le_of_eq hq
  exact Set.subset_empty_iff.mp (hz ▸ interior_mono hsub)

end
