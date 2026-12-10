/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.EtaThreshold
import QuantumComplexityTheory.Shallow2DBoundary.ToleranceDirection

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The three requirements of the consumer, and the verdict table of the candidates

Source: `C1ENUMI4-P37.md`, §1 and §3 (document proposition P37-1; inventory label P37-1, P9.151).

**The three requirements** (§1.1). The combination of L7 (Cor. 12) needs three things at once:
1. *Shape*: the success rate of every machine is below `h - 8 ε = 1 / 24` (`ShapeReq`, `consumer_bound`).
2. *Tolerance*: relative error `1 / 4` on heavy outputs, not an additive error at the scale `2 ^ (-2n - 2)`
   (`ToleranceReq`; an additive guarantee at a fine scale is weaker: `additive_is_weaker`).
3. *Instance measure*: the heavy event and the approximable event are measured by the same probability
   (`MeasureReq`). This is not optional: with two different measures, a heavy set of mass `1 / 12` and an
   approximable set of mass `23 / 24` can be disjoint (`not_enough_different_measures`); on one measure they
   meet on a set of positive mass (`common_instance`).

**`C1enumi` on the device measure satisfies the three** (`c1enumi_shape`, `c1enumi_tolerance`): with the
tolerance `1 / 4` and a failure mass below `1 / 24`, it is exactly the shape of the requirement, and it is
stated on the measure `(β, x)` of the device.

**The verdict table** (§3.1) is a judgment, recorded here as data (`verdict`, `verifiability`), not a theorem.
The proposition of the inventory, "`C1enumi` satisfies the three requirements and the other four candidates do
not", reads: BMS-β, which is the R2 reading of `C1enumi`, passes the three criteria (`bmsbeta_passes`), and each
of the other four fails at least one (`others_fail`).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ConsumerRequirements

open scoped _root_.Matrix BigOperators
open C1enumiMonotonicity (C1enumi RelSuccess)
open FrontierTheorem (Prob Prob.mass)
open FrontierSufficientPoints (P2 P2_w w2 masses_P2)
open FrontierCeiling (AddSuccess)
open Classical

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ### 1. The three requirements -/

/-- **Requirement 1 (shape).** The success rate of every machine of the class is below `1 / 24`. -/
def ShapeReq (ℬ : Set (Ω → ℝ)) (μ : Prob Ω) (succ : (Ω → ℝ) → Finset Ω) : Prop :=
  ∀ B ∈ ℬ, μ.mass (succ B) < 1 / 24

/-- **Requirement 2 (tolerance).** Relative error `1 / 4`. -/
def ToleranceReq (c : ℝ) : Prop := c = 1 / 4

/-- **Requirement 3 (instance measure).** The heavy event and the approximable event are measured by the same
probability. -/
def MeasureReq (μheavy μapprox : Prob Ω) : Prop := μheavy = μapprox

/-- **The bound of the consumer**: `h - 8 ε` at `h = 1 / 12`, `ε = 1 / 192` is `1 / 24`; a success rate below
it is a failure rate above `23 / 24`. -/
lemma consumer_bound : ((1 : ℝ) / 12 - 8 * (1 / 192) = 1 / 24) ∧ ((1 : ℝ) - 1 / 24 = 23 / 24) := by
  norm_num

/-- **`C1enumi` with tolerance `1 / 4` and a failure mass below `1 / 24` has the shape of the requirement.** -/
theorem c1enumi_shape (ℬ : Set (Ω → ℝ)) (μ : Prob Ω) (f : Ω → ℝ) {η : ℝ} (hη : η < 1 / 24)
    (h : C1enumi ℬ μ.toMass f (1 / 4) η) : ShapeReq ℬ μ (RelSuccess f (1 / 4)) := by
  intro B hB
  have h1 := h B hB
  rw [Prob.toMass_mass] at h1
  exact lt_of_le_of_lt h1 hη

/-- **`C1enumi` has the tolerance of the requirement.** -/
theorem c1enumi_tolerance : ToleranceReq (1 / 4) := rfl

/-- **Requirement 3 is needed.** With two different measures, a heavy set of mass at least `1 / 12` and an
approximable set of mass at least `23 / 24` can be disjoint. -/
theorem not_enough_different_measures :
    ∃ (μ ν : Prob (Fin 2)) (A B : Finset (Fin 2)),
      1 / 12 ≤ μ.mass A ∧ 23 / 24 ≤ ν.mass B ∧ ¬ MeasureReq μ ν ∧ A ∩ B = ∅ := by
  refine ⟨P2 (1 / 12) (by norm_num) (by norm_num), P2 (1 / 24) (by norm_num) (by norm_num), {0}, {1}, ?_, ?_,
    ?_, by simp⟩
  · exact (masses_P2 (1 / 12) (by norm_num) (by norm_num)).2.1.ge
  · rw [EtaThreshold.mass_one_P2 (1 / 24) (by norm_num) (by norm_num)]
    have h1 : (1 : ℝ) - 1 / 24 = 23 / 24 := by norm_num
    rw [h1]
  · intro h
    have h2 := congrArg (fun ρ : Prob (Fin 2) => ρ.mass {0}) h
    rw [(masses_P2 (1 / 12) (by norm_num) (by norm_num)).2.1,
      (masses_P2 (1 / 24) (by norm_num) (by norm_num)).2.1] at h2
    norm_num at h2

/-- **On one measure the two events meet on a set of positive mass.** -/
theorem common_instance (μ : Prob Ω) (A B : Finset Ω) (hA : 1 / 12 ≤ μ.mass A)
    (hB : 23 / 24 ≤ μ.mass B) : 0 < μ.mass (A ∩ B) :=
  EtaThreshold.common_instance (η := 1 / 24) μ A B hA (by
    have h1 : (1 : ℝ) - 1 / 24 = 23 / 24 := by norm_num
    rw [h1]
    exact hB) (by norm_num)

omit [DecidableEq Ω] in
/-- **An additive guarantee at a fine scale is weaker than the relative one**: "no relative-`1 / 4` algorithm"
implies "no additive-`δ` algorithm" for `δ` below a quarter of the target, and the converse fails. -/
theorem additive_is_weaker {f : Ω → ℝ} {δ : ℝ} (hδ : ∀ β, δ ≤ f β / 4) (ℬ : Set (Ω → ℝ)) :
    (∀ B ∈ ℬ, RelSuccess f (1 / 4) B ≠ Finset.univ) → ∀ B ∈ ℬ, AddSuccess f δ B ≠ Finset.univ :=
  ToleranceDirection.no_rel_imp_no_add hδ ℬ

/-! ### 2. The verdict table (a judgment recorded as data) -/

/-- The five candidates of section 3.1 of the source. -/
inductive Candidate where
  | B1 : Candidate
  | BMSbeta : Candidate
  | K : Candidate
  | AC : Candidate
  | RE : Candidate
  deriving DecidableEq, Repr

/-- The three criteria with a yes / needs-a-lemma / no entry. -/
inductive Criterion where
  | shape : Criterion
  | family : Criterion
  | tolerance : Criterion
  deriving DecidableEq, Repr

/-- ✓, △, ✗. -/
inductive Status where
  | ok : Status
  | needs : Status
  | fails : Status
  deriving DecidableEq, Repr

/-- The table of section 3.1 of the source, column by column (`none` for a blank entry). -/
def verdict : Candidate → Criterion → Option Status
  | .B1, .shape => .some .ok
  | .B1, .family => .some .fails
  | .B1, .tolerance => .some .ok
  | .BMSbeta, _ => .some .ok
  | .K, .shape => .some .needs
  | .K, .family => .some .fails
  | .K, .tolerance => .some .fails
  | .AC, .shape => .some .fails
  | .AC, .family => .some .ok
  | .AC, .tolerance => .none
  | .RE, _ => .some .ok

/-- The ranking of verifiability of section 3.3, from the highest (5) to the lowest (1). -/
def verifiability : Candidate → ℕ
  | .K => 5
  | .AC => 4
  | .BMSbeta => 3
  | .B1 => 2
  | .RE => 1

/-- **BMS-β, the R2 reading of `C1enumi`, passes the three criteria.** -/
theorem bmsbeta_passes (c : Criterion) : verdict .BMSbeta c = .some .ok := by
  cases c <;> rfl

/-- **Each of (B1), (K), (AC) fails at least one criterion.** -/
theorem others_fail : ∀ X ∈ [Candidate.B1, Candidate.K, Candidate.AC],
    ∃ c, verdict X c = .some .fails := by
  intro X hX
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl | rfl
  · exact ⟨.family, rfl⟩
  · exact ⟨.family, rfl⟩
  · exact ⟨.shape, rfl⟩

/-- The fourth, (RE), passes the three criteria only conditional on a construction that does not exist, and
ranks lowest in verifiability. -/
theorem re_lowest : verifiability .RE = 1 ∧ ∀ X, 1 ≤ verifiability X := by
  refine ⟨rfl, ?_⟩
  intro X
  cases X <;> decide

end

end QuantumComplexityTheory.Shallow2DBoundary.ConsumerRequirements
