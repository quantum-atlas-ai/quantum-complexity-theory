import QuantumComplexityTheory.Shallow2DBoundary.CMIAdditivityFam
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Specialize the generic product bounds to the classical finite-bit CMI. -/

set_option autoImplicit false
set_option warningAsError true

open QuantumComplexityTheory.Shallow2DBoundary
open scoped BigOperators

variable {n k : ℕ} (Q : Fin k → Finset (Fin n))
variable (hQ : ∀ i : Fin n, ∃! j : Fin k, i ∈ Q j)
variable (q : (j : Fin k) → Conf ↥(Q j) → ℝ) (hq : ∀ j, ∑ z, q j z = 1)

example (A B C : Finset (Fin n))
    (h : ∀ j, gCMI (q j) (partIn (Q j) A) (partIn (Q j) B) (partIn (Q j) C) = 0) :
    classicalCMI (prodDist Q q) A B C = 0 := by
  rw [← gCMI_eq_classicalCMI]
  exact gCMI_prodDist_eq_zero Q hQ q hq A B C h

example (A B C : Finset (Fin n)) {M : ℝ}
    (hM : ∀ j, gCMI (q j) (partIn (Q j) A) (partIn (Q j) B) (partIn (Q j) C) ≤ M) :
    classicalCMI (prodDist Q q) A B C ≤ (k : ℝ) * M := by
  rw [← gCMI_eq_classicalCMI]
  simpa only [Fintype.card_fin] using gCMI_prodDist_le_card_mul Q hQ q hq A B C hM

run_cmd
  for decl in [``gCMI_prodDist_eq_zero, ``gCMI_prodDist_le_card_mul,
      ``gCMI_eq_classicalCMI] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
