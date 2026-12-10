/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

import Qatlib.Concepts.WalshMoment.Forrelation.SpectralLanguage
import Qatlib.Papers.QMAvsQCMA25.OracleSeparator.CumulativeSamplerProgram
import Qatlib.Papers.QMAvsQCMA25.Forrelation.MarriottWatrousAmplificationStat
open Qatlib.Papers.QMAvsQCMA25.OracleSeparator

set_option warningAsError false
open Qatlib.Concepts.QmaCompleteness.WitnessSampler Qatlib.Concepts.QmaCompleteness.WitnessSampler.SeparatingQMAFromQCMAWithAClassicalOracle2025 Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery

open Qatlib.Foundations.PureStateMath

open Qatlib.Papers.QMAvsQCMA25.Forrelation Qatlib.Concepts.WalshMoment.Forrelation
open Qatlib.Concepts.QmaCompleteness.WitnessSampler

namespace QuantumComplexityTheory.QmaQcmaRelation.OracleSeparator

open Qatlib

def LegacyInQMASpectral (S U : ∀ n, Reg n → Bool) : Prop :=
  ∀ n : ℕ,
    ∃ (qB : ℕ) (C : TOCircuit (ForrSpace n (Reg n × Bool)))
      (E : Finset (ForrSpace n (Reg n × Bool))),
      IsUnitaryTOCircuit C ∧
      TOQueryCountS C ≤ qB ∧
      TOQueryCountU C ≤ qB ∧
      (spectralLangMem S U n →
        ∃ ψ : QState (Reg n), Normalized ψ ∧
          2 / 3 ≤ MeasureProb
            (TORun (forrBitOracleS n (S n) (Reg n × Bool))
              (forrBitOracleU n (U n) (Reg n × Bool)) C (witnessEmbed n ψ)) E) ∧
      (¬spectralLangMem S U n →
        ∀ ψ : QState (Reg n), Normalized ψ →
          MeasureProb
            (TORun (forrBitOracleS n (S n) (Reg n × Bool))
              (forrBitOracleU n (U n) (Reg n × Bool)) C (witnessEmbed n ψ)) E ≤
            1 / 3)

def LegacyOutQCMASpectral (S U : ∀ n, Reg n → Bool) : Prop :=
  ∀ (a : ℝ) (t q : ℕ → ℕ),
    0 < a →
    (∀ n : ℕ, (t n : ℝ) ≤ a * (n : ℝ) ^ a) →
    (∀ n : ℕ, (q n : ℝ) ≤ a * (n : ℝ) ^ a) →
    ∃ n : ℕ,
      ∀ (C : TOCircuit (ForrSpace n (Fin (q n) → Bool)))
        (E : Finset (ForrSpace n (Fin (q n) → Bool))),
        IsUnitaryTOCircuit C →
        TOQueryCountS C ≤ t n →
        TOQueryCountU C ≤ t n →
        (spectralLangMem S U n →
          ∀ w : Fin (q n) → Bool,
            MeasureProb
              (TORun (forrPhaseOracleS n (S n) (Fin (q n) → Bool))
                (forrPhaseOracleU n (U n) (Fin (q n) → Bool)) C
                (classicalWitnessEmbed n (q n) w)) E <
              2 / 3) ∧
        (¬spectralLangMem S U n →
          ∃ w : Fin (q n) → Bool,
            1 / 3 <
              MeasureProb
                (TORun (forrPhaseOracleS n (S n) (Fin (q n) → Bool))
                  (forrPhaseOracleU n (U n) (Fin (q n) → Bool)) C
                  (classicalWitnessEmbed n (q n) w)) E)

def LegacyUniformComplexityEncoding : Prop :=
  ∃ S U : ∀ n, Reg n → Bool,
    spectralPromiseComplete S U ∧ LegacyInQMASpectral S U ∧ LegacyOutQCMASpectral S U

end QuantumComplexityTheory.QmaQcmaRelation.OracleSeparator
