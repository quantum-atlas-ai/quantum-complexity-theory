import QuantumComplexityTheory.Shallow2DBoundary.SingleCrossing
import QuantumComplexityTheory.Shallow2DBoundary.DiagonalSupport
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!

# shallow-2d formalization: the graph-state layer

This file is **infrastructure** for the graph-state/ stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`): it introduces the uniform superposition
`plusState` and the graph state `graphState G` — the state produced by applying a
`CZ` layer on the edge set `G` to the uniform superposition — and records only its
most basic properties.

* §1 the uniform superposition `plusState n` and its normalisation
  (`sum_normSq_plusState`), together with the number of basis strings
  (`card_bitString`);
* §2 the graph state `graphState G`, its amplitude formula
  (`graphState_apply`), its normalisation (`sum_normSq_graphState`) and the
  pointwise nonvanishing (`graphState_ne_zero`).

Boundary: this is a definition layer only.  It does **not** treat the stabilizer
group of a graph state, the minimum weight of a stabilizer element, or `t_×`.
Nothing here is claimed as `P9.118`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. The uniform superposition `|+^n⟩` -/

/-- The uniform superposition on `n` qubits: every computational-basis amplitude is
the real number `1 / √(2^n)`. -/
def plusState (n : ℕ) : State n :=
  fun _ => ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹

/-- The number of `n`-bit strings is `2^n`. -/
lemma card_bitString (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by
  simp [BitString]

/-- Every amplitude of the uniform superposition has squared norm `2^{-n}`. -/
lemma normSq_plusState_apply {n : ℕ} (x : BitString n) :
    Complex.normSq (plusState n x) = ((2 : ℝ) ^ n)⁻¹ := by
  have h : plusState n x = (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) := by
    simp [plusState, Complex.ofReal_inv]
  rw [h, Complex.normSq_ofReal, ← sq, inv_pow, Real.sq_sqrt (by positivity)]

/-- **The uniform superposition is normalised.** -/
lemma sum_normSq_plusState (n : ℕ) :
    ∑ x : BitString n, Complex.normSq (plusState n x) = 1 := by
  rw [Finset.sum_congr rfl (fun x _ => normSq_plusState_apply x)]
  rw [Finset.sum_const, Finset.card_univ, card_bitString, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ n))

/-- The `normSq` of the uniform superposition, in the notation of `Basic.lean`. -/
lemma normSq_plusState (n : ℕ) : normSq (plusState n) = 1 :=
  sum_normSq_plusState n

/-- Every amplitude of the uniform superposition is nonzero. -/
lemma plusState_ne_zero {n : ℕ} (x : BitString n) : plusState n x ≠ 0 := by
  intro h
  have h0 : Complex.normSq (plusState n x) = 0 := by rw [h]; simp
  rw [normSq_plusState_apply x, inv_eq_zero] at h0
  exact (ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)) h0

/-! ## 2. Graph states -/

/-- The graph state of the edge set `G` on `n` qubits: the uniform superposition with
one `CZ` per edge of `G`.  Here `G` is a symmetric, loop-free edge set of the
underlying graph; the `CZ` layer only reads the unordered pairs, so the convention
does not affect the amplitudes. -/
def graphState {n : ℕ} (G : Finset (Fin n × Fin n)) : State n :=
  applyCZLayer G (plusState n)

/-- **Amplitude formula.**  The graph-state amplitude at `x` is the `CZ` phase of `x`
times the uniform amplitude. -/
theorem graphState_apply {n : ℕ} (G : Finset (Fin n × Fin n)) (x : BitString n) :
    graphState G x = czPhase G x * plusState n x := rfl

/-- The `CZ` layer phase is a product of factors `±1`, hence has squared norm one. -/
lemma normSq_czPhase {n : ℕ} (G : Finset (Fin n × Fin n)) (x : BitString n) :
    Complex.normSq (czPhase G x) = 1 := by
  unfold czPhase
  induction G using Finset.induction with
  | empty => simp
  | insert e G he ih =>
    rw [Finset.prod_insert he, Complex.normSq_mul, ih]
    split <;> simp

/-- The graph state has the same squared-norm profile as the uniform superposition:
the `CZ` layer only changes phases. -/
lemma normSq_graphState_apply {n : ℕ} (G : Finset (Fin n × Fin n)) (x : BitString n) :
    Complex.normSq (graphState G x) = Complex.normSq (plusState n x) := by
  rw [graphState_apply, Complex.normSq_mul, normSq_czPhase, one_mul]

/-- **The graph state is normalised.** -/
theorem sum_normSq_graphState {n : ℕ} (G : Finset (Fin n × Fin n)) :
    ∑ x : BitString n, Complex.normSq (graphState G x) = 1 := by
  rw [Finset.sum_congr rfl (fun x _ => normSq_graphState_apply G x)]
  exact sum_normSq_plusState n

/-- The `normSq` of the graph state, in the notation of `Basic.lean`. -/
theorem normSq_graphState {n : ℕ} (G : Finset (Fin n × Fin n)) :
    normSq (graphState G) = 1 :=
  sum_normSq_graphState G

/-- Every amplitude of the graph state is nonzero: both the `CZ` phase and the uniform
amplitude are nonzero. -/
lemma graphState_ne_zero {n : ℕ} (G : Finset (Fin n × Fin n)) (x : BitString n) :
    graphState G x ≠ 0 := by
  rw [graphState_apply]
  exact mul_ne_zero (czPhase_ne_zero G x) (plusState_ne_zero x)

end

end QuantumComplexityTheory.Shallow2DBoundary
