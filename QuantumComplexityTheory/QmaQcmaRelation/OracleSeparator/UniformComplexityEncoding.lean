/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

import QuantumComplexityTheory.QmaQcmaRelation.OracleSeparator.UniformComplexityEncodingClassical
import Qatlib.Papers.QMAvsQCMA25.OracleSeparator.CumulativeSamplerProgram
open Qatlib.Papers.QMAvsQCMA25.OracleSeparator

set_option warningAsError false
open Qatlib.Concepts.QmaCompleteness.WitnessSampler Qatlib.Concepts.QmaCompleteness.WitnessSampler.SeparatingQMAFromQCMAWithAClassicalOracle2025 Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery

open Qatlib.Foundations.PureStateMath

open Qatlib.Papers.QMAvsQCMA25.Forrelation Qatlib.Concepts.WalshMoment.Forrelation
open Qatlib.Concepts.QmaCompleteness.WitnessSampler

namespace QuantumComplexityTheory.QmaQcmaRelation.OracleSeparator

open Qatlib

set_option autoImplicit false

/-- No pair of Boolean register families satisfies `LegacyOutQCMASpectral`. -/
theorem legacy_outQCMASpectral_false (S U : ∀ n, Reg n → Bool) :
    ¬ LegacyOutQCMASpectral S U := by
  classical
  intro hout
  let zero : ℕ → ℕ := fun _ => 0
  obtain ⟨n, hbad⟩ := hout 1 zero zero (by norm_num)
    (by intro; norm_num [zero]) (by intro; norm_num [zero])
  let C : TOCircuit (ForrSpace n (Fin (zero n) → Bool)) := []
  let E : Finset (ForrSpace n (Fin (zero n) → Bool)) :=
    if spectralLangMem S U n then Finset.univ else ∅
  have hC : IsUnitaryTOCircuit C := by
    intro G hG
    simp [C] at hG
  have hS : TOQueryCountS C ≤ zero n := by
    change TOQueryCountS ([] : TOCircuit _) ≤ 0
    simp [TOQueryCountS]
  have hU : TOQueryCountU C ≤ zero n := by
    change TOQueryCountU ([] : TOCircuit _) ≤ 0
    simp [TOQueryCountU]
  have hrun (w : Fin (zero n) → Bool) :
      TORun (forrPhaseOracleS n (S n) (Fin (zero n) → Bool))
          (forrPhaseOracleU n (U n) (Fin (zero n) → Bool)) C
          (classicalWitnessEmbed n (zero n) w) =
        classicalWitnessEmbed n (zero n) w := rfl
  by_cases hy : spectralLangMem S U n
  · have hlt := (hbad C E hC hS hU).1 hy (fun i => Fin.elim0 i)
    have hnorm : Normalized (classicalWitnessEmbed n (zero n) (fun i => Fin.elim0 i)) := by
      exact normalized_ket _
    have htotal := measureProb_univ hnorm
    rw [show E = Finset.univ by simp [E, hy], hrun _, htotal] at hlt
    norm_num at hlt
  · obtain ⟨w, hgt⟩ := (hbad C E hC hS hU).2 hy
    rw [show E = (∅ : Finset (ForrSpace n (Fin (zero n) → Bool))) by simp [E, hy],
      hrun w] at hgt
    norm_num [MeasureProb] at hgt

/-- The legacy uniform complexity encoding proposition is false. -/
theorem legacy_uniformComplexityEncoding_false : ¬ LegacyUniformComplexityEncoding := by
  rintro ⟨S, U, _, _, hout⟩
  exact legacy_outQCMASpectral_false S U hout

end QuantumComplexityTheory.QmaQcmaRelation.OracleSeparator
