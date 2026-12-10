import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.Density
import QuantumComplexityTheory.Shallow2DBoundary.Rank
import QuantumComplexityTheory.Shallow2DBoundary.StripRank

/-!

# shallow-2d formalization: the single-qubit purity criterion is not sound

The candidate criterion "a cut `S` is rank one if some single site `u ∈ S` has a
mixed reduced state `ρ_u`" is **not sound**: a rank-one cut can hide internal
entanglement, so a single-site marginal can still be mixed.

This file records the smallest explicit counterexample, on three qubits. The
state is the (unnormalized) Bell pair on qubits `0,1` tensored with `|0⟩` on
qubit `2`:

`bellZero x = 1` iff `x 0 = x 1` and `x 2 = false`, and `0` otherwise.

The cut `S = {0,1} | {2}` is a product cut, hence has rank one
(`cutRank_bellZero`), while the single-site reduced state at qubit `0` is the
`2 × 2` identity matrix (`rho_bellZero_zero`), which has rank two
(`rank_rho_bellZero_zero`). Consequently a mixed single-site marginal does not
force the cut rank to be at least two (`qubitPurity_not_sound`).

Proof outline.

* `cutMatrix_bellZero` writes the cut matrix across `{0,1} | {2}` as the outer
  product `vecMulVec bellZeroU bellZeroV` of the two local factors;
  `cutRank_bellZero` then applies `rank_vecMulVec_eq_one` to the nonvanishing
  factors.
* `bellZero_glue_zero` evaluates `bellZero` on a state glued from an assignment
  on `{0}` and one on the complement `{1,2}`; the partial trace over `{1,2}` of
  the two-qubit Bell pair leaves the identity on site `0`, which is the content
  of `rho_bellZero_zero` (the sum over the four complement assignments collapses
  to the witness `complZeroWitness`).
* `rank_rho_bellZero_zero` reads the rank off `Matrix.rank_one`.

Normalization. `State n` carries no normalization predicate; the conclusions are
unaffected by rescaling the state by a nonzero scalar, and `bellZero` is used
unnormalized (`∑ x, ‖bellZero x‖² = 2`) only to keep the amplitudes equal to
`0` and `1`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-- The unnormalized three-qubit state `Bell(0,1) ⊗ |0⟩₂`. -/
def bellZero : State 3 :=
  fun x => if x 0 = x 1 ∧ x 2 = false then 1 else 0

/-- The left factor of `bellZero` across the cut `{0,1} | {2}`. -/
def bellZeroU : (↥({0, 1} : Finset (Fin 3)) → Bool) → ℂ :=
  fun a => if a ⟨0, by decide⟩ = a ⟨1, by decide⟩ then 1 else 0

/-- The right factor of `bellZero` across the cut `{0,1} | {2}`. -/
def bellZeroV (b : ComplAssign ({0, 1} : Finset (Fin 3))) : ℂ :=
  if b ⟨2, by decide⟩ = false then 1 else 0

lemma bellZeroU_ne_zero : bellZeroU ≠ 0 := by
  intro h
  have h0 := congrFun h (fun _ => false)
  simp [bellZeroU] at h0

lemma bellZeroV_ne_zero : bellZeroV ≠ 0 := by
  intro h
  have h0 := congrFun h (fun _ => false)
  simp [bellZeroV] at h0

/-- The cut matrix at `{0,1}` is the outer product of the two local factors. -/
lemma cutMatrix_bellZero :
    cutMatrix bellZero ({0, 1} : Finset (Fin 3)) =
      Matrix.vecMulVec bellZeroU bellZeroV := by
  funext a b
  rw [cutMatrix_apply_eq]
  simp only [bellZero, bellZeroU, bellZeroV, Matrix.vecMulVec_apply, glueBits]
  by_cases h1 : a ⟨0, by decide⟩ = a ⟨1, by decide⟩ <;>
    by_cases h2 : b ⟨2, by decide⟩ = false <;>
    simp [h1, h2]

/-- **The cut `{0,1} | {2}` of `bellZero` has rank one.** -/
theorem cutRank_bellZero : cutRank bellZero ({0, 1} : Finset (Fin 3)) = 1 := by
  unfold cutRank
  rw [cutMatrix_bellZero]
  exact rank_vecMulVec_eq_one _ _ bellZeroU_ne_zero bellZeroV_ne_zero

/-! ### The single-site reduced state -/

/-- Evaluating `bellZero` after gluing an assignment on `{0}` with one on the
complement `{1,2}`. -/
lemma bellZero_glue_zero (a : ↥({0} : Finset (Fin 3)) → Bool)
    (c : ComplAssign ({0} : Finset (Fin 3))) :
    bellZero (glueBits ({0} : Finset (Fin 3)) a c) =
      if a ⟨0, by decide⟩ = c ⟨1, by decide⟩ ∧ c ⟨2, by decide⟩ = false then 1 else 0 := by
  rw [bellZero]
  simp only [glueBits]
  by_cases h1 : a ⟨0, by decide⟩ = c ⟨1, by decide⟩ <;>
    by_cases h2 : c ⟨2, by decide⟩ = false <;> simp [h1, h2]

/-- The complement assignment on `{1,2}` that carries the bit of `a` at site `1`
and the zero bit at site `2`; this is the unique complement assignment on which
`bellZero` does not vanish. -/
def complZeroWitness (a : ↥({0} : Finset (Fin 3)) → Bool) :
    ComplAssign ({0} : Finset (Fin 3)) :=
  fun q => if (q : Fin 3) = 1 then a ⟨0, by decide⟩ else false

@[simp] lemma complZeroWitness_one (a : ↥({0} : Finset (Fin 3)) → Bool) :
    complZeroWitness a ⟨1, by decide⟩ = a ⟨0, by decide⟩ := by
  simp [complZeroWitness]

@[simp] lemma complZeroWitness_two (a : ↥({0} : Finset (Fin 3)) → Bool) :
    complZeroWitness a ⟨2, by decide⟩ = false := by
  simp [complZeroWitness]

/-- Assignments on the complement of `{0}` are determined by their values at
sites `1` and `2`. -/
lemma complAssign_zero_ext {c c' : ComplAssign ({0} : Finset (Fin 3))}
    (h1 : c ⟨1, by decide⟩ = c' ⟨1, by decide⟩)
    (h2 : c ⟨2, by decide⟩ = c' ⟨2, by decide⟩) : c = c' := by
  funext q
  obtain ⟨k, hk⟩ := q
  fin_cases k
  · exact absurd hk (by simp)
  · simpa using h1
  · simpa using h2

/-- Assignments on the singleton `{0}` are determined by their value at `0`. -/
lemma fun_zero_ext {a b : ↥({0} : Finset (Fin 3)) → Bool}
    (h : a ⟨0, by decide⟩ = b ⟨0, by decide⟩) : a = b := by
  funext q
  obtain ⟨k, hk⟩ := q
  have hk0 : k = 0 := by simpa using hk
  subst hk0
  simpa using h

/-- Pointwise form of `rho_bellZero_zero`: the partial trace over `{1,2}` of
`bellZero` is the identity matrix on the assignment space of `{0}`. -/
lemma rho_bellZero_zero_apply (a b : ↥({0} : Finset (Fin 3)) → Bool) :
    rho bellZero ({0} : Finset (Fin 3)) a b = if a = b then 1 else 0 := by
  rw [rho_apply]
  have hterm : ∀ c : ComplAssign ({0} : Finset (Fin 3)),
      bellZero (glueBits ({0} : Finset (Fin 3)) a c) *
          star (bellZero (glueBits ({0} : Finset (Fin 3)) b c)) =
        if (a ⟨0, by decide⟩ = c ⟨1, by decide⟩ ∧ c ⟨2, by decide⟩ = false ∧
          b ⟨0, by decide⟩ = c ⟨1, by decide⟩) then 1 else 0 := by
    intro c
    rw [bellZero_glue_zero a c, bellZero_glue_zero b c]
    by_cases h1 : a ⟨0, by decide⟩ = c ⟨1, by decide⟩ <;>
      by_cases h2 : c ⟨2, by decide⟩ = false <;>
      by_cases h3 : b ⟨0, by decide⟩ = c ⟨1, by decide⟩ <;> simp [h1, h2, h3]
  simp only [hterm]
  rw [Finset.sum_eq_single (complZeroWitness a)]
  · simp only [complZeroWitness_one, complZeroWitness_two, true_and]
    by_cases hba : b ⟨0, by decide⟩ = a ⟨0, by decide⟩
    · rw [ite_eq_left hba, ite_eq_left (fun_zero_ext hba.symm)]
    · rw [ite_eq_right hba, ite_eq_right (fun h => hba (by rw [h]))]
  · intro c _ hc
    by_cases hcond : a ⟨0, by decide⟩ = c ⟨1, by decide⟩ ∧ c ⟨2, by decide⟩ = false ∧
        b ⟨0, by decide⟩ = c ⟨1, by decide⟩
    · exact absurd (complAssign_zero_ext (by rw [← hcond.1, complZeroWitness_one])
        (by rw [hcond.2.1, complZeroWitness_two])) hc
    · simp [hcond]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The reduced state of `bellZero` on the single site `{0}` is the identity. -/
theorem rho_bellZero_zero : rho bellZero ({0} : Finset (Fin 3)) = 1 := by
  ext a b
  rw [Matrix.one_apply, rho_bellZero_zero_apply a b]

/-- **The reduced state on site `0` has rank two.** -/
theorem rank_rho_bellZero_zero : (rho bellZero ({0} : Finset (Fin 3))).rank = 2 := by
  rw [rho_bellZero_zero, Matrix.rank_one]
  simp

/-- **The single-qubit purity criterion is not sound.** A rank-one cut can have
a mixed single-site marginal, so a mixed `ρ_u` does not imply cut rank `≥ 2`. -/
theorem qubitPurity_not_sound :
    cutRank bellZero ({0, 1} : Finset (Fin 3)) = 1 ∧
      (rho bellZero ({0} : Finset (Fin 3))).rank = 2 :=
  ⟨cutRank_bellZero, rank_rho_bellZero_zero⟩

end

end QuantumComplexityTheory.Shallow2DBoundary
