import QuantumComplexityTheory.BQPPH.ExplicitScore
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
/-!
# Exact Boolean phase elimination steps

The four-entry identity is the local step in R01's quadratic elimination. The
second identity explains the constraint that appears on eliminating a variable
with a higher-degree coefficient. No full polynomial-time elimination program
or uniform complexity-class conclusion is asserted here.
-/
namespace QuantumComplexityTheory.BQPPH
open scoped BigOperators

/-- Eliminate a pair whose mixed quadratic coefficient is one. -/
theorem quadratic_pair_elimination (l h r : Bool) :
    (∑ a : Bool, ∑ b : Bool,
      intSign ((a && b) ^^ ((a && l) ^^ ((b && h) ^^ r)))) =
    2 * intSign (r ^^ (l && h)) := by
  cases l <;> cases h <;> cases r <;> norm_num [intSign, Fintype.sum_bool]

/-- Eliminating a variable imposes that its coefficient is zero. -/
theorem constrained_variable_elimination (q r : Bool) :
    (∑ a : Bool, intSign ((a && q) ^^ r)) =
      if q then 0 else 2 * intSign r := by
  cases q <;> cases r <;> norm_num [intSign, Fintype.sum_bool]

end QuantumComplexityTheory.BQPPH
