/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.LocalZPurity
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace QuantumComplexityTheory.Shallow2DBoundary

/-- A pure bit on the right register remains pure after adjoining an arbitrary left state. -/
theorem localZPurityRegression (left : State 1) (u : Fin 2 → Bool → ℂ)
    (h : IsZPureVec (u 1)) :
    IsZPureAt (tensorState left (localProductState u)) (Fin.natAdd 1 (1 : Fin 2)) :=
  isZPureAt_tensorState_localProductState left u 1 h

open Lean in
run_cmd do
  for decl in [``localZPurityRegression, ``isZPureAt_localProductState,
      ``isZPureAt_tensorState_localProductState] do
    for axiomName in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom in {decl}: {axiomName}"

end QuantumComplexityTheory.Shallow2DBoundary
