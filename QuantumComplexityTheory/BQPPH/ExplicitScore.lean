import Mathlib.Analysis.SpecialFunctions.Sqrt
import Qatlib.Concepts.WalshMoment.Forrelation.Score
/-!
# Integer representation of explicit two-fold Forrelation

These definitions expose the full truth tables, each with 2^n entries. They do
not model efficient access to a succinct table description. The normalized score
uses the Walsh kernel from Raz–Tal §3.1; the integer numerator supports exact
promise thresholds without floating-point certificates.
-/
namespace QuantumComplexityTheory.BQPPH

open scoped BigOperators

abbrev Bits (n : ℕ) := Fin n → Bool

/-- Boolean phase sign as an integer. -/
def intSign (b : Bool) : ℤ := if b then -1 else 1

/-- Unnormalized Walsh kernel, with the binary dot product in the exponent. -/
def walshSign {n : ℕ} (x y : Bits n) : ℤ :=
  (-1) ^ (∑ i : Fin n, if x i && y i then 1 else 0 : ℕ)

/-- The exact signed double sum on the full input tables. -/
def numerator {n : ℕ} (f g : Bits n → Bool) : ℤ :=
  ∑ x, ∑ y, intSign (f x) * walshSign x y * intSign (g y)

/-- The conventional normalized Forrelation, S / (N sqrt N), N = 2^n. -/
noncomputable def normalizedScore {n : ℕ} (f g : Bits n → Bool) : ℝ :=
  (numerator f g : ℝ) / ((2 ^ n : ℝ) * Real.sqrt (2 ^ n : ℝ))

/-- The real normalized Walsh kernel. -/
noncomputable def walshKernel {n : ℕ} (x y : Bits n) : ℝ :=
  (walshSign x y : ℝ) / Real.sqrt (2 ^ n : ℝ)

/-- Full summand enumeration; its cardinality counts terms, not machine steps.
The choice of List ordering is noncomputable; this is no runtime implementation. -/
noncomputable def summands (n : ℕ) : List (Bits n × Bits n) :=
  (Finset.univ : Finset (Bits n × Bits n)).toList

end QuantumComplexityTheory.BQPPH
