/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.CMIConditionalJointKL
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

/-! Consumer of the joint-conditional divergence for the three singleton registers. -/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

private def regA : Finset (Fin 3) := {0}
private def regB : Finset (Fin 3) := {1}
private def regC : Finset (Fin 3) := {2}

/-- The three-bit identity includes distributions whose conditioning masses vanish. -/
theorem jointConditionalKLRegression (p : Prob 3) (hp : ∀ z, 0 ≤ p z) :
    classicalCMI p regA regB regC =
      ∑ b : ↥regB → Bool, marginal p regB b *
        klDiv
          (fun ac : (↥regA → Bool) × (↥regC → Bool) =>
            marginal p (regA ∪ regB ∪ regC) (glue3 regA regB regC ac.1 b ac.2) /
              marginal p regB b)
          (fun ac =>
            (marginal p (regA ∪ regB) (combine regA regB ac.1 b) / marginal p regB b) *
              (marginal p (regB ∪ regC) (combine regB regC b ac.2) / marginal p regB b)) :=
  classicalCMI_eq_average_joint_klDiv p hp (by decide) (by decide) (by decide)

open Lean in
run_cmd do
  for decl in [``classicalCMI_eq_average_joint_klDiv,
      ``jointConditionalKLRegression] do
    for axiomName in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom in {decl}: {axiomName}"

end QuantumComplexityTheory.Shallow2DBoundary
