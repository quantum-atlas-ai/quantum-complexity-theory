module

import QuantumComplexityTheory.Shallow2DBoundary.HaarConditionalTV
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-! Check a binary chain step and the exact terminal parity loss in integer mass units. -/

set_option autoImplicit false
set_option warningAsError true

open QuantumComplexityTheory.Shallow2DBoundary.HaarConditionalTV

example (w z : Nat) (p q : Bool → Nat) (hq : q false + q true = 10) :
    variation (extend w p) (extend z q) ≤
      (Int.ofNat w - Int.ofNat z).natAbs * 10 +
        w * ((Int.ofNat (p false) - Int.ofNat (q false)).natAbs +
          (Int.ofNat (p true) - Int.ofNat (q true)).natAbs) := by
  simpa only [variation, hq] using variation_extend_le w z p q

example : ([(1, true), (3, false)].map parityVariation).sum = 24 := by decide

run_cmd
  for decl in [``variation_extend_same_history, ``variation_extend_same_kernel,
      ``variation_triangle, ``variation_extend_le, ``parityVariation_eq,
      ``chainParityVariation] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
