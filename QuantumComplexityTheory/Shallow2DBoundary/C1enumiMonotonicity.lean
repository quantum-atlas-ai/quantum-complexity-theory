/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.Basic

set_option autoImplicit false

/-!

# Tolerance and failure mass: how the premise `C1enumi(c, η)` is ordered

Source: `C1ENUMI5-P41.md`, §1.2 (the definition of the premise) and §3.1 (lemma P41-2a).

**The premise.** For a relative tolerance `c` and a failure mass `η`, `C1enumi(c, η)` says: no (polynomial-time)
machine `B` succeeds on a set of inputs of mass more than `η`, where `B` succeeds on `β` when
`|B(β) - f(β)| ≤ c * f(β)` for the target function `f` (`RelSuccess`, `C1enumi`).

**Lemma P41-2a (`p41_2a`).**
* If `c ≤ c'`, the `c`-success set is contained in the `c'`-success set, so `C1enumi(c', η) ⇒ C1enumi(c, η)`:
  at a fixed failure mass a larger tolerance is a stronger premise (`C1enumi_mono_tol`).
* If `η ≤ η'`, then `C1enumi(c, η) ⇒ C1enumi(c, η')`: at a fixed tolerance a larger failure mass is a weaker
  premise (`C1enumi_mono_fail`).
* Hence the premise is monotone in the strength order, the product order with the failure-mass axis reversed
  (`(c', η')` is at least as strong as `(c, η)` when `c ≤ c'` and `η' ≤ η`), and the frontier of sufficient
  points (those with no strictly stronger sufficient point) is an antichain, not a chain (`Frontier_eq_of_le`).
  Along it a larger tolerance goes with a larger failure mass: the tolerance constraint gets stronger and the
  failure-mass constraint is relaxed (`Frontier_snd_lt_of_fst_lt`).
* Both implications are strict in general: on two points, a machine that is right on one point and off by `1/2`
  on the other satisfies the premise at tolerance `2/5` and failure mass `3/4`, but not at tolerance `3/5`, and
  not at failure mass `1/4` (`not_C1enumi_ex_three_fifths`, `not_C1enumi_ex_quarter`).

**The model.** "Polynomial-time machine" is any family of functions `Ω → ℝ`; a probability space is a monotone
mass function on subsets (`Mass`). The lemma uses nothing more. The target `f` is nonnegative, as a counting
function is.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.C1enumiMonotonicity

open scoped _root_.Matrix BigOperators

noncomputable section

section Model

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- A finite probability space, by what is used here: a monotone mass function on subsets. -/
structure Mass (Ω : Type*) [Fintype Ω] [DecidableEq Ω] where
  mass : Finset Ω → ℝ
  mono : ∀ {A B : Finset Ω}, A ⊆ B → mass A ≤ mass B

/-- The relative success set of the machine `B` for the target `f` at the tolerance `c`. -/
def RelSuccess (f : Ω → ℝ) (c : ℝ) (B : Ω → ℝ) : Finset Ω :=
  Finset.univ.filter fun β => |B β - f β| ≤ c * f β

/-- The premise `C1enumi(c, η)`: no machine of the family `ℬ` succeeds on a set of mass more than `η`. -/
def C1enumi (ℬ : Set (Ω → ℝ)) (μ : Mass Ω) (f : Ω → ℝ) (c η : ℝ) : Prop :=
  ∀ B ∈ ℬ, μ.mass (RelSuccess f c B) ≤ η

variable (ℬ : Set (Ω → ℝ)) (μ : Mass Ω) (f : Ω → ℝ)

omit [DecidableEq Ω] in
/-- A larger tolerance admits every success of a smaller one, for a nonnegative target. -/
lemma RelSuccess_subset (hf : ∀ β, 0 ≤ f β) {c c' : ℝ} (h : c ≤ c') (B : Ω → ℝ) :
    RelSuccess f c B ⊆ RelSuccess f c' B := by
  intro β hβ
  simp only [RelSuccess, Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
  exact le_trans hβ (mul_le_mul_of_nonneg_right h (hf β))

/-- **Tolerance is monotone: at a fixed failure mass, a larger tolerance is a stronger premise.** -/
lemma C1enumi_mono_tol {c c' η : ℝ} (h : c ≤ c') (hf : ∀ β, 0 ≤ f β) (hη : C1enumi ℬ μ f c' η) :
    C1enumi ℬ μ f c η := by
  intro B hB
  exact le_trans (μ.mono (RelSuccess_subset f hf h B)) (hη B hB)

/-- **Failure mass is monotone: at a fixed tolerance, a larger failure mass is a weaker premise.** -/
lemma C1enumi_mono_fail {c η η' : ℝ} (h : η ≤ η') (hc : C1enumi ℬ μ f c η) : C1enumi ℬ μ f c η' :=
  fun B hB => le_trans (hc B hB) h

/-- **The premise is monotone in the strength order:** if `c ≤ c'` and `η' ≤ η` (the pair `(c', η')` is at
least as strong as `(c, η)`), then `C1enumi(c', η') ⇒ C1enumi(c, η)`. -/
lemma C1enumi_mono_prod {c c' η η' : ℝ} (hc : c ≤ c') (hη : η' ≤ η) (hf : ∀ β, 0 ≤ f β)
    (h : C1enumi ℬ μ f c' η') : C1enumi ℬ μ f c η :=
  C1enumi_mono_tol ℬ μ f hc hf (C1enumi_mono_fail ℬ μ f hη h)

/-- The sufficient pairs: a positive tolerance, a failure mass in `[0, 1]`, and the premise holds. -/
def Sufficient (ℬ : Set (Ω → ℝ)) (μ : Mass Ω) (f : Ω → ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.2 ∈ Set.Icc 0 1 ∧ C1enumi ℬ μ f p.1 p.2}

/-- A frontier point: sufficient, and no strictly stronger point (a larger tolerance with a failure mass that is
not larger) is sufficient. -/
def Frontier (ℬ : Set (Ω → ℝ)) (μ : Mass Ω) (f : Ω → ℝ) (p : ℝ × ℝ) : Prop :=
  Sufficient ℬ μ f p ∧ ∀ q, Sufficient ℬ μ f q → p.1 ≤ q.1 → q.2 ≤ p.2 → q = p

/-- **The frontier is an antichain:** a frontier point that is at least as strong as another frontier point
(larger-or-equal tolerance, smaller-or-equal failure mass) coincides with it. -/
lemma Frontier_eq_of_le (p q : ℝ × ℝ) (hp : Frontier ℬ μ f p) (hq : Frontier ℬ μ f q)
    (h1 : p.1 ≤ q.1) (h2 : q.2 ≤ p.2) : p = q :=
  (hp.2 q hq.1 h1 h2).symm

/-- **Along the frontier, a larger tolerance goes with a larger failure mass:** the tolerance constraint gets
stronger and the failure-mass constraint is relaxed. -/
lemma Frontier_snd_lt_of_fst_lt (p q : ℝ × ℝ) (hp : Frontier ℬ μ f p) (hq : Frontier ℬ μ f q)
    (h : p.1 < q.1) : p.2 < q.2 := by
  by_contra hcon
  have hle : q.2 ≤ p.2 := not_lt.mp hcon
  rw [Frontier_eq_of_le ℬ μ f p q hp hq (le_of_lt h) hle] at h
  exact lt_irrefl _ h

end Model

/-! ### A two-point example: both implications are strict -/

/-- The uniform mass on two points. -/
def cnt : Mass (Fin 2) where
  mass A := (A.card : ℝ) / 2
  mono := by
    intro A B h
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card h)) (by norm_num)

/-- A machine that is right on the point `0` and off by `1/2` on the point `1`. -/
def exB : Fin 2 → ℝ := fun b => if b = 0 then 1 else 3 / 2

lemma RelSuccess_ex_two_fifths : RelSuccess (fun _ => (1 : ℝ)) (2 / 5) exB = {0} := by
  ext b
  simp only [RelSuccess, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  fin_cases b <;> simp [exB] <;> norm_num

lemma RelSuccess_ex_three_fifths : RelSuccess (fun _ => (1 : ℝ)) (3 / 5) exB = Finset.univ := by
  ext b
  simp only [RelSuccess, Finset.mem_filter, Finset.mem_univ, iff_true]
  fin_cases b <;> simp [exB] <;> norm_num

lemma C1enumi_ex : C1enumi {exB} cnt (fun _ => (1 : ℝ)) (2 / 5) (3 / 4) := by
  intro B hB
  simp only [Set.mem_singleton_iff] at hB
  subst hB
  rw [RelSuccess_ex_two_fifths]
  show ((({0} : Finset (Fin 2)).card : ℝ)) / 2 ≤ 3 / 4
  norm_num

/-- In the example the premise at tolerance `2/5` does not give the premise at tolerance `3/5`: a larger
tolerance is strictly stronger. -/
lemma not_C1enumi_ex_three_fifths : ¬ C1enumi {exB} cnt (fun _ => (1 : ℝ)) (3 / 5) (3 / 4) := by
  intro h
  have h2 := h exB (Set.mem_singleton exB)
  rw [RelSuccess_ex_three_fifths] at h2
  have h3 : (((Finset.univ : Finset (Fin 2)).card : ℝ)) / 2 ≤ 3 / 4 := h2
  norm_num at h3

/-- In the example the premise at failure mass `3/4` does not give the premise at failure mass `1/4`: a
smaller failure mass is strictly stronger. -/
lemma not_C1enumi_ex_quarter : ¬ C1enumi {exB} cnt (fun _ => (1 : ℝ)) (2 / 5) (1 / 4) := by
  intro h
  have h2 := h exB (Set.mem_singleton exB)
  rw [RelSuccess_ex_two_fifths] at h2
  have h3 : ((({0} : Finset (Fin 2)).card : ℝ)) / 2 ≤ 1 / 4 := h2
  norm_num at h3

/-- **`P41-2a` (tolerance and failure-mass monotonicity of the premise).** -/
theorem p41_2a {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ℬ : Set (Ω → ℝ)) (μ : Mass Ω) {f : Ω → ℝ}
    (hf : ∀ β, 0 ≤ f β) :
    (∀ {c c' η : ℝ}, c ≤ c' → C1enumi ℬ μ f c' η → C1enumi ℬ μ f c η) ∧
    (∀ {c η η' : ℝ}, η ≤ η' → C1enumi ℬ μ f c η → C1enumi ℬ μ f c η') ∧
    (∀ {c c' η η' : ℝ}, c ≤ c' → η' ≤ η → C1enumi ℬ μ f c' η' → C1enumi ℬ μ f c η) ∧
    (∀ {p q : ℝ × ℝ}, Frontier ℬ μ f p → Frontier ℬ μ f q → p.1 ≤ q.1 → q.2 ≤ p.2 → p = q) ∧
    (∀ {p q : ℝ × ℝ}, Frontier ℬ μ f p → Frontier ℬ μ f q → p.1 < q.1 → p.2 < q.2) ∧
    ¬ (C1enumi {exB} cnt (fun _ => (1 : ℝ)) (2 / 5) (3 / 4) →
        C1enumi {exB} cnt (fun _ => (1 : ℝ)) (3 / 5) (3 / 4)) ∧
    ¬ (C1enumi {exB} cnt (fun _ => (1 : ℝ)) (2 / 5) (3 / 4) →
        C1enumi {exB} cnt (fun _ => (1 : ℝ)) (2 / 5) (1 / 4)) :=
  ⟨fun h => C1enumi_mono_tol ℬ μ f h hf, fun h => C1enumi_mono_fail ℬ μ f h,
    fun hc hη h => C1enumi_mono_prod ℬ μ f hc hη hf h, fun hp hq h => Frontier_eq_of_le ℬ μ f _ _ hp hq h,
    fun hp hq h => Frontier_snd_lt_of_fst_lt ℬ μ f _ _ hp hq h,
    fun h => not_C1enumi_ex_three_fifths (h C1enumi_ex),
    fun h => not_C1enumi_ex_quarter (h C1enumi_ex)⟩

end

end QuantumComplexityTheory.Shallow2DBoundary.C1enumiMonotonicity
