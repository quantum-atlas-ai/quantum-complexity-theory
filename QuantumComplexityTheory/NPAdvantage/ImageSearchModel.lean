import Mathlib.InformationTheory.Hamming
import Mathlib.Data.List.Defs
/-! Explicit finite coefficient scanning for the classical comparison in the
image-search model. The lift and its complete candidate list are public input;
constructing them from an arbitrary matrix is a separate obligation. -/
set_option autoImplicit false

namespace QuantumComplexityTheory.NPAdvantage

/-- Scan a supplied list, retaining a candidate of least score. -/
def scanMin {X : Type*} (score : X → ℕ) (initial : X) (candidates : List X) : X :=
  candidates.foldl (fun a b => if score b ≤ score a then b else a) initial

/-- Number of unsatisfied finite-field linear constraints. -/
def residualScore {K ι κ : Type*} [Fintype κ] [DecidableEq K]
    (evaluate : (ι → K) → (κ → K)) (target : κ → K) (x : ι → K) : ℕ :=
  hammingDist (evaluate x) target

/-- Return an assignment, rather than only an optimal syndrome value. -/
def imageSearch {K ι κ ρ : Type*} [Zero K] [Fintype κ] [DecidableEq K]
    (evaluate : (ι → K) → (κ → K)) (lift : (ρ → K) → (ι → K))
    (target : κ → K) (candidates : List (ρ → K)) : ι → K :=
  lift (scanMin (fun z => residualScore evaluate target (lift z)) 0 candidates)

end QuantumComplexityTheory.NPAdvantage
