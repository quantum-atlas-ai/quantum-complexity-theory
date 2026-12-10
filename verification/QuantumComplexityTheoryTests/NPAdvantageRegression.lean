import Qatlib.Concepts.CodingDecoding.DecoderCapacity.Basic
import QuantumComplexityTheory.NPAdvantage.ClassicalImageSearch
import QuantumComplexityTheory.NPAdvantage.QualitySuccess
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.CodingDecoding.DecoderCapacity
open QuantumComplexityTheory.NpAdvantage.ClassicalScan

/-! Full frozen helper types and concrete B/Bᵀ consumers. These do not certify
natural-instance quantum advantage or an arbitrary-matrix elimination program. -/
set_option autoImplicit false

open Matrix Qatlib

-- G1a: all binders and the image rank are retained.
example : ∀ (K ι κ : Type) [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [Fintype κ]
    (syndrome : (ι → K) →ₗ[K] (κ → K)) (decode : (κ → K) → (ι → K))
    (errors : Finset (ι → K)),
    (Qatlib.Concepts.CodingDecoding.DecoderCapacity.correctErrors syndrome decode errors).card ≤
      Fintype.card K ^ Module.finrank K (LinearMap.range syndrome) :=
  Qatlib.Concepts.CodingDecoding.DecoderCapacity.decoder_capacity

-- G1b: pure uniqueness uses twice the radius, not the quality theorem's +1.
example : ∀ (K ι κ : Type) [Field K] [DecidableEq K] [Fintype ι]
    (syndrome : (ι → K) →ₗ[K] (κ → K)) (radius : ℕ),
    Qatlib.Concepts.CodingDecoding.DecoderCapacity.KernelSeparated syndrome radius →
      Set.InjOn syndrome {e | hammingNorm e ≤ radius} :=
  Qatlib.Concepts.CodingDecoding.DecoderCapacity.lowWeight_injective

example : ∀ (K ι κ ρ : Type) [Zero K] [Fintype κ] [DecidableEq K]
    (evaluate : (ι → K) → (κ → K)) (lift : (ρ → K) → (ι → K))
    (target : κ → K) (candidates : List (ρ → K)),
    (∀ z, z ∈ candidates) →
    (∀ x, ∃ z, evaluate (lift z) = evaluate x) →
    ∀ x, QuantumComplexityTheory.NPAdvantage.residualScore evaluate target
      (QuantumComplexityTheory.NPAdvantage.imageSearch evaluate lift target candidates) ≤
      QuantumComplexityTheory.NPAdvantage.residualScore evaluate target x :=
  QuantumComplexityTheory.NPAdvantage.imageSearch_optimal

example : ∀ (K : Type) [Fintype K] [DecidableEq K] (r : ℕ)
    (candidates : List (Fin r → K)),
    candidates.Nodup → (∀ z, z ∈ candidates) →
      candidates.length = Fintype.card K ^ r :=
  QuantumComplexityTheory.NPAdvantage.coefficientEnumeration_length

-- Paper matrix orientation: B has constraint rows and assignment columns.
example (K ι κ : Type) [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [Fintype κ] (B : Matrix ι κ K)
    (decode : (κ → K) → (ι → K)) (errors : Finset (ι → K)) :
    (Qatlib.Concepts.CodingDecoding.DecoderCapacity.correctErrors B.transpose.mulVecLin decode errors).card ≤
      Fintype.card K ^ Module.finrank K (LinearMap.range B.transpose.mulVecLin) :=
  Qatlib.Concepts.CodingDecoding.DecoderCapacity.decoder_capacity K ι κ B.transpose.mulVecLin decode errors

-- G3: the full finite per-input-law contract is retained.
example : ∀ (X : Type) [Fintype X] [DecidableEq X] (p : FinDist X)
    (score : X → ℝ) (mean threshold : ℝ),
    threshold < 1 → (∀ x, score x ≤ 1) → mean ≤ p.expect score →
    (mean - threshold) / (1 - threshold) ≤
      QuantumComplexityTheory.NpAdvantage.ClassicalScan.qualitySuccess p score threshold :=
  QuantumComplexityTheory.NpAdvantage.ClassicalScan.qualitySuccess_lower

-- The asserted mean, if established for a particular output law, suffices for 2/3.
-- This does not assert that DQI attains this mean.
example {X : Type} [Fintype X] [DecidableEq X] (p : FinDist X)
    (score : X → ℝ) (hscore : ∀ x, score x ≤ 1)
    (hmean : (5 / 6 : ℝ) ≤ p.expect score) :
    (2 / 3 : ℝ) ≤ QuantumComplexityTheory.NpAdvantage.ClassicalScan.qualitySuccess p score (1 / 2) := by
  have h := QuantumComplexityTheory.NpAdvantage.ClassicalScan.qualitySuccess_lower X p score (5 / 6) (1 / 2)
    (by norm_num) hscore hmean
  norm_num at h
  exact h

-- Threshold equality is included in the actual success event.
example {X : Type} [Fintype X] [DecidableEq X] (p : FinDist X) :
    QuantumComplexityTheory.NpAdvantage.ClassicalScan.qualitySuccess p (fun _ => 0) 0 = 1 := by
  classical
  simp [QuantumComplexityTheory.NpAdvantage.ClassicalScan.qualitySuccess, Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect, p.sum_one]

namespace NPAdvantageRegression

private def B : Matrix (Fin 2) (Fin 1) (ZMod 2) := ![![1], ![1]]
private def target : Fin 2 → ZMod 2 := ![0, 1]
private def coefficients : List (Fin 1 → ZMod 2) := [![0], ![1]]

-- Same public B: classical optimization scans its image and returns an assignment.
example : ∀ x : Fin 1 → ZMod 2,
    QuantumComplexityTheory.NPAdvantage.residualScore B.mulVec target
      (QuantumComplexityTheory.NPAdvantage.imageSearch B.mulVec id target coefficients) ≤
      QuantumComplexityTheory.NPAdvantage.residualScore B.mulVec target x := by
  apply QuantumComplexityTheory.NPAdvantage.imageSearch_optimal (ZMod 2) (Fin 1) (Fin 2) (Fin 1)
    B.mulVec id target coefficients
  · decide
  · intro x
    exact ⟨x, rfl⟩

example : QuantumComplexityTheory.NPAdvantage.imageSearch B.mulVec id target coefficients = ![1] := by decide
example : ∀ x : Fin 1 → ZMod 2,
    QuantumComplexityTheory.NPAdvantage.residualScore B.mulVec target x = 1 := by decide

-- Sparse repeated rows give a real low-weight syndrome collision for Bᵀ.
example : ¬ ∃ decode : (Fin 1 → ZMod 2) → (Fin 2 → ZMod 2),
    ∀ e, hammingNorm e ≤ 1 → decode (B.transpose.mulVecLin e) = e := by
  rintro ⟨decode, hdecode⟩
  have hleft := hdecode ![1, 0] (by decide)
  have hright := hdecode ![0, 1] (by decide)
  have hsyndrome : B.transpose.mulVecLin ![1, 0] =
      B.transpose.mulVecLin ![0, 1] := by decide
  have heq : (![1, 0] : Fin 2 → ZMod 2) = ![0, 1] :=
    hleft.symm.trans ((congrArg decode hsyndrome).trans hright)
  have hcoordinate := congrArg (fun e => e 0) heq
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  exact hne hcoordinate

-- A nonzero kernel with minimum nonzero weight 3 gives genuine radius-1 uniqueness.
private def parityB : Matrix (Fin 3) (Fin 2) (ZMod 2) :=
  ![![1, 0], ![1, 1], ![0, 1]]

example : Set.InjOn parityB.transpose.mulVecLin
    {e : Fin 3 → ZMod 2 | hammingNorm e ≤ 1} := by
  apply Qatlib.Concepts.CodingDecoding.DecoderCapacity.lowWeight_injective (ZMod 2) (Fin 3) (Fin 2)
    parityB.transpose.mulVecLin 1
  unfold KernelSeparated
  decide +kernel

-- Zero-dimensional coefficient space is not empty.
example : ([] : List (Fin 0 → ZMod 2)).length ≠ Fintype.card (ZMod 2) ^ 0 := by decide
example : QuantumComplexityTheory.NPAdvantage.scanMin (fun x : ℕ => x) 7 [] = 7 := rfl

end NPAdvantageRegression
