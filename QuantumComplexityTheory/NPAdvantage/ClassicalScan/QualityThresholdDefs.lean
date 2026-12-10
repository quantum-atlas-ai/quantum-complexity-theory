/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

import Qatlib.Concepts.MonteCarloMean.FinDistBounds.Estimator
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

set_option autoImplicit false

namespace QuantumComplexityTheory.NpAdvantage.ClassicalScan

noncomputable def qualitySuccess {X : Type*} [Fintype X] [DecidableEq X]
    (p : FinDist X) (score : X → ℝ) (threshold : ℝ) : ℝ := by
  classical
  exact p.expect (fun x => if threshold ≤ score x then 1 else 0)

end QuantumComplexityTheory.NpAdvantage.ClassicalScan
