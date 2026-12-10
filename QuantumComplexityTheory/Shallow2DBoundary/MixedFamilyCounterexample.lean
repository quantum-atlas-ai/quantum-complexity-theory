/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ConsumerRequirements

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# A mixed family refutes an inference: anti-concentration and worst-case hardness do not give (A)

Source: `HARDNESS-STRONGER-P19.md`, §2.2, theorem P19-2 (inventory label P19-2, T9.44).

**The claim of the source.** Statement (A), "no `BPP ^ NP` machine approximates `q_ac(x | β)` to relative error `1 / 4` on a
set of instances of measure at least `1 / 24`", does not follow from "anti-concentration + worst-case `#P`-hardness":
there is a family that has both, and a machine that is relatively `1 / 4`-accurate on a set of measure `1 / 2`.

**The construction.** The instance space is `{0, 1} × Θ` with the half-and-half measure (`mixProb`: each branch has mass
`1 / 2`, `mixProb_branch`). The branch `0` carries any family `q` of output distributions, the branch `1` the uniform
distribution (`mixed`).

* **Anti-concentration with constant `1 / 2`** (`anticoncentration`): on the uniform branch every output has probability
  `1 / N ≥ 1 / (2 N)`, so the heavy set has measure at least `1 / 2`.
* **Worst-case hardness is unchanged** (`mixed_false`): the branch `0` is the original family, instance for instance. The
  hardness of a particular instance is a statement about complexity and stays a hypothesis here.
* **A machine that is accurate on measure `1 / 2`** (`machine_successes`): output the uniform distribution on the
  branch `1` (exact) and anything on the branch `0`.

**The conclusion** (`not_follows`, `inference_refuted`). The family does not refute the conclusion of Cor. 12 of L7 (its
branch `0` is the original family, hard to sample); it refutes the *form of the argument*.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.MixedFamilyCounterexample

open scoped _root_.Matrix BigOperators
open FrontierTheorem (Prob Prob.mass)

noncomputable section

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ] {X : Type*} [Fintype X] [DecidableEq X]

/-- A family of output distributions, indexed by the parameters `Θ`. -/
abbrev Family (Θ X : Type*) := Θ → X → ℝ

/-- The instance space of the mixed family: a bit and a parameter. -/
abbrev Inst (Θ : Type*) := Bool × Θ

/-- **The half-and-half measure**: every instance `(s, θ)` has weight `(1 / 2) ν θ`. -/
def mixProb (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1) : Prob (Inst Θ) where
  w q := (1 / 2) * ν q.2
  w_nonneg q := mul_nonneg (by norm_num) (hν0 q.2)
  sum_w := by
    simp only [Fintype.sum_prod_type, Fintype.univ_bool]
    rw [← Finset.mul_sum, hν1]
    norm_num

/-- The branch `b` of the instance space. -/
def branch (b : Bool) : Finset (Inst Θ) := Finset.univ.filter fun q => q.1 = b

omit [DecidableEq Θ] in
/-- **Each branch has mass `1 / 2`.** -/
lemma mixProb_branch (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1) (b : Bool) :
    (mixProb ν hν0 hν1).mass (branch b) = 1 / 2 := by
  simp only [Prob.mass, mixProb, branch, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.univ_bool]
  rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  have hb : ∀ b' : Bool, (∑ θ : Θ, if b' = b then (1 / 2) * ν θ else 0) =
      if b' = b then 1 / 2 else 0 := by
    intro b'
    by_cases h : b' = b
    · simp only [h, reduceIte]
      calc (∑ θ, (1 / 2) * ν θ) = (1 / 2) * ∑ θ, ν θ := by rw [Finset.mul_sum]
        _ = 1 / 2 := by rw [hν1]; norm_num
    · simp only [h, reduceIte]
      exact Finset.sum_eq_zero fun θ _ => rfl
  rw [hb true, hb false]
  cases b <;> simp

/-- The uniform distribution on the outputs. -/
def unifX : X → ℝ := fun _ => 1 / (Fintype.card X : ℝ)

/-- **The mixed family**: the given family on the branch `0`, the uniform distribution on the branch `1`. -/
def mixed (q : Family Θ X) : Inst Θ → X → ℝ := fun sθ => if sθ.1 then unifX else q sθ.2

omit [Fintype Θ] [DecidableEq Θ] [DecidableEq X] in
/-- **The branch `0` carries the original family unchanged.** -/
lemma mixed_false (q : Family Θ X) (θ : Θ) (x : X) : mixed q (false, θ) x = q θ x := by
  simp [mixed]

omit [Fintype Θ] [DecidableEq Θ] [DecidableEq X] in
/-- The branch `1` is the uniform distribution. -/
lemma mixed_true (q : Family Θ X) (θ : Θ) (x : X) : mixed q (true, θ) x = 1 / (Fintype.card X : ℝ) := by
  simp [mixed, unifX]

/-- The heavy instances: some output has probability at least `1 / (2 N)`. -/
def HeavySet (p : Inst Θ → X → ℝ) (μ : Prob (Inst Θ)) (N : ℕ) : ℝ :=
  μ.mass (Finset.univ.filter fun sθ => ∃ x, 1 / (2 * (N : ℝ)) ≤ p sθ x)

/-- The instances on which the machine `m` approximates the family `p` to relative error `c`. -/
def SuccSet (p : Inst Θ → X → ℝ) (m : Inst Θ → X → ℝ) (c : ℝ) : Finset (Inst Θ) :=
  Finset.univ.filter fun sθ => ∀ x, |m sθ x - p sθ x| ≤ c * p sθ x

omit [DecidableEq X] in
/-- **Anti-concentration with constant `1 / 2`**: the heavy set of the mixed family has measure at least `1 / 2`. -/
theorem anticoncentration (q : Family Θ X) (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1)
    (hN : 0 < Fintype.card X) :
    1 / 2 ≤ HeavySet (mixed q) (mixProb ν hν0 hν1) (Fintype.card X) := by
  obtain ⟨x0⟩ : Nonempty X := Fintype.card_pos_iff.1 hN
  have hN0 : (0 : ℝ) < Fintype.card X := by exact_mod_cast hN
  have hsub : branch true ⊆
      Finset.univ.filter fun sθ => ∃ x, 1 / (2 * ((Fintype.card X : ℕ) : ℝ)) ≤ mixed q sθ x := by
    intro sθ hsθ
    have hb : sθ.1 = true := (Finset.mem_filter.1 hsθ).2
    have hq : sθ = (true, sθ.2) := Prod.ext hb rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨x0, ?_⟩
    rw [show ((Fintype.card X : ℕ) : ℝ) = Fintype.card X from rfl, hq, mixed_true]
    exact (div_le_div_iff₀ (by positivity) hN0).mpr (by nlinarith)
  calc 1 / 2 = (mixProb ν hν0 hν1).mass (branch true) := (mixProb_branch ν hν0 hν1 true).symm
    _ ≤ (mixProb ν hν0 hν1).mass
        (Finset.univ.filter fun sθ => ∃ x, 1 / (2 * ((Fintype.card X : ℕ) : ℝ)) ≤ mixed q sθ x) :=
      (mixProb ν hν0 hν1).mass_mono hsub
    _ = HeavySet (mixed q) (mixProb ν hν0 hν1) (Fintype.card X) := rfl

/-- The machine of the construction: exact on the uniform branch, arbitrary on the other. -/
def machineM : Inst Θ → X → ℝ := fun sθ => if sθ.1 then unifX else 0

omit [DecidableEq Θ] [DecidableEq X] in
/-- **The machine is relatively `1 / 4`-accurate on the whole uniform branch.** -/
lemma machine_on_branch (q : Family Θ X) : branch true ⊆ SuccSet (mixed q) machineM (1 / 4) := by
  intro sθ hsθ
  have hb : sθ.1 = true := (Finset.mem_filter.1 hsθ).2
  have hq : sθ = (true, sθ.2) := Prod.ext hb rfl
  simp only [SuccSet, Finset.mem_filter, Finset.mem_univ, true_and]
  intro x
  rw [hq]
  simp [machineM, mixed, unifX]

omit [DecidableEq X] in
/-- **Its success set has measure at least `1 / 2`.** -/
theorem machine_successes (q : Family Θ X) (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1) :
    1 / 2 ≤ (mixProb ν hν0 hν1).mass (SuccSet (mixed q) machineM (1 / 4)) := by
  calc 1 / 2 = (mixProb ν hν0 hν1).mass (branch true) := (mixProb_branch ν hν0 hν1 true).symm
    _ ≤ (mixProb ν hν0 hν1).mass (SuccSet (mixed q) machineM (1 / 4)) :=
      (mixProb ν hν0 hν1).mass_mono (machine_on_branch q)

omit [DecidableEq X] in
/-- **Theorem P19-2.** The mixed family is anti-concentrated with constant `1 / 2`, and a machine is relatively
`1 / 4`-accurate on a set of instances of measure at least `1 / 2`, which is more than `1 / 24`. -/
theorem not_follows (q : Family Θ X) (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1)
    (hN : 0 < Fintype.card X) :
    1 / 2 ≤ HeavySet (mixed q) (mixProb ν hν0 hν1) (Fintype.card X) ∧
      1 / 24 < (mixProb ν hν0 hν1).mass (SuccSet (mixed q) machineM (1 / 4)) :=
  ⟨anticoncentration q ν hν0 hν1 hN,
    lt_of_lt_of_le (by norm_num) (machine_successes q ν hν0 hν1)⟩

omit [DecidableEq X] in
/-- **The inference is refuted.** For every family there is a machine whose success set has measure more than `1 / 24`,
although the mixed family is anti-concentrated with constant `1 / 2` and keeps every instance of the original family
on its branch `0`. -/
theorem inference_refuted (q : Family Θ X) (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1) :
    ¬ (∀ m : Inst Θ → X → ℝ, (mixProb ν hν0 hν1).mass (SuccSet (mixed q) m (1 / 4)) < 1 / 24) := by
  intro h
  have h1 := h machineM
  exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (by norm_num) (machine_successes q ν hν0 hν1)) h1)

end

end QuantumComplexityTheory.Shallow2DBoundary.MixedFamilyCounterexample
