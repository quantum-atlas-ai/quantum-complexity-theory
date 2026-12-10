import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic

/-!

# shallow-2d formalization: tensor product basics (phase 1c, minimal)

Definitions and a few elementary lemmas for splitting an `(m+n)`-bit register
into its first `m` and last `n` bits, and for the tensor product of states.
This file does not state any research result.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

/-- Concatenate an `m`-bit string and an `n`-bit string. -/
def appendBit {m n : ℕ} (a : BitString m) (b : BitString n) : BitString (m + n) :=
  Fin.append a b

/-- The first `m` bits of an `(m+n)`-bit string. -/
def leftPart {m n : ℕ} (x : BitString (m + n)) : BitString m :=
  fun i => x (Fin.castAdd n i)

/-- The last `n` bits of an `(m+n)`-bit string. -/
def rightPart {m n : ℕ} (x : BitString (m + n)) : BitString n :=
  fun j => x (Fin.natAdd m j)

/-- Tensor product of two states, on the concatenated register. -/
def tensorState {m n : ℕ} (ψ : State m) (φ : State n) : State (m + n) :=
  fun x => ψ (leftPart x) * φ (rightPart x)

/-- The first `m` positions of `Fin (m+n)`. -/
def leftBits (m n : ℕ) : Finset (Fin (m + n)) :=
  Finset.univ.filter (fun q => q.val < m)

/-- The last `n` positions of `Fin (m+n)`. -/
def rightBits (m n : ℕ) : Finset (Fin (m + n)) :=
  Finset.univ.filter (fun q => m ≤ q.val)

lemma leftPart_appendBit {m n : ℕ} (a : BitString m) (b : BitString n) :
    leftPart (appendBit a b) = a := by
  funext i
  simp [leftPart, appendBit]

lemma rightPart_appendBit {m n : ℕ} (a : BitString m) (b : BitString n) :
    rightPart (appendBit a b) = b := by
  funext j
  simp [rightPart, appendBit]

lemma tensorState_apply {m n : ℕ} (ψ : State m) (φ : State n)
    (a : BitString m) (b : BitString n) :
    tensorState ψ φ (appendBit a b) = ψ a * φ b := by
  simp [tensorState, leftPart_appendBit, rightPart_appendBit]

lemma mem_leftBits {m n : ℕ} {q : Fin (m + n)} :
    q ∈ leftBits m n ↔ q.val < m := by
  simp [leftBits]

lemma mem_rightBits {m n : ℕ} {q : Fin (m + n)} :
    q ∈ rightBits m n ↔ m ≤ q.val := by
  simp [rightBits]

lemma leftBits_disjoint_rightBits (m n : ℕ) :
    Disjoint (leftBits m n) (rightBits m n) := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  rw [mem_leftBits] at hq
  rw [mem_rightBits] at hq'
  omega

lemma leftBits_union_rightBits (m n : ℕ) :
    leftBits m n ∪ rightBits m n = Finset.univ := by
  ext q
  simp only [Finset.mem_union, mem_leftBits, mem_rightBits, Finset.mem_univ, iff_true]
  omega

/-! ### Splitting and re-concatenating bit strings -/

/-- Re-concatenating the two parts of a split bit string returns the original string. -/
lemma appendBit_leftPart_rightPart {m n : ℕ} (x : BitString (m + n)) :
    appendBit (leftPart x) (rightPart x) = x := by
  unfold appendBit leftPart rightPart
  exact Fin.append_castAdd_natAdd

lemma appendBit_injective {m n : ℕ} {a a' : BitString m} {b b' : BitString n}
    (h : appendBit a b = appendBit a' b') : a = a' ∧ b = b' := by
  constructor
  · have h1 := congrArg leftPart h
    simpa [leftPart_appendBit] using h1
  · have h2 := congrArg rightPart h
    simpa [rightPart_appendBit] using h2

lemma appendBit_surjective {m n : ℕ} (x : BitString (m + n)) :
    ∃ a : BitString m, ∃ b : BitString n, appendBit a b = x :=
  ⟨leftPart x, rightPart x, appendBit_leftPart_rightPart x⟩

/-- Splitting an `(m+n)`-bit string into its first `m` and last `n` bits. -/
def bitSplitEquiv (m n : ℕ) : BitString (m + n) ≃ BitString m × BitString n where
  toFun x := (leftPart x, rightPart x)
  invFun p := appendBit p.1 p.2
  left_inv x := appendBit_leftPart_rightPart x
  right_inv p := by
    obtain ⟨a, b⟩ := p
    simp only [leftPart_appendBit, rightPart_appendBit]

/-- Reindexing a sum over `(m+n)`-bit strings by the split into `m` and `n` bits. -/
lemma sum_bitString_split {m n : ℕ} (f : BitString (m + n) → ℝ) :
    (∑ x, f x) = ∑ p : BitString m × BitString n, f (appendBit p.1 p.2) := by
  refine Fintype.sum_equiv (bitSplitEquiv m n) f (fun p => f (appendBit p.1 p.2)) ?_
  intro x
  simp [bitSplitEquiv, appendBit_leftPart_rightPart]

/-- **Squared norm of a tensor product is the product of the squared norms.** -/
lemma normSq_tensorState {m n : ℕ} (ψ : State m) (φ : State n) :
    normSq (tensorState ψ φ) = normSq ψ * normSq φ := by
  unfold normSq
  rw [sum_bitString_split (fun x => Complex.normSq (tensorState ψ φ x))]
  rw [Fintype.sum_prod_type]
  simp only [tensorState_apply, Complex.normSq_mul]
  exact (Finset.sum_mul_sum _ _ _ _).symm

/-- The same identity spelled out with the defining sums. -/
lemma sum_normSq_tensorState {m n : ℕ} (ψ : State m) (φ : State n) :
    (∑ x : BitString (m + n), Complex.normSq (tensorState ψ φ x)) =
      (∑ a : BitString m, Complex.normSq (ψ a)) *
        (∑ b : BitString n, Complex.normSq (φ b)) :=
  normSq_tensorState ψ φ

/-! ### The natural cut of a tensor product -/

/-- Reassemble an `(m+n)`-bit string from an assignment on the first `m` qubits and
one on the remaining `n` qubits; this is the string read off by `cutMatrix`. -/
def cutString {m n : ℕ} (a : ↥(leftBits m n) → Bool)
    (b : ↥(Finset.univ.filter (fun q : Fin (m + n) => q ∉ leftBits m n)) → Bool) :
    BitString (m + n) :=
  fun q => if h : q ∈ leftBits m n then a ⟨q, h⟩ else b ⟨q, by simp [Finset.mem_filter, h]⟩

/-- The `m`-bit string named by a row index of the natural cut. -/
def leftAssignment {m n : ℕ} (a : ↥(leftBits m n) → Bool) : BitString m :=
  fun i => a ⟨Fin.castAdd n i, mem_leftBits.mpr (by simp [Fin.castAdd])⟩

/-- The `n`-bit string named by a column index of the natural cut. -/
def rightAssignment {m n : ℕ}
    (b : ↥(Finset.univ.filter (fun q : Fin (m + n) => q ∉ leftBits m n)) → Bool) :
    BitString n :=
  fun j => b ⟨Fin.natAdd m j, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_leftBits]
    simp [Fin.natAdd]⟩

/-- The string read off by the natural cut is the concatenation of the two
assignments it encodes. -/
lemma cutString_eq_appendBit {m n : ℕ} (a : ↥(leftBits m n) → Bool)
    (b : ↥(Finset.univ.filter (fun q : Fin (m + n) => q ∉ leftBits m n)) → Bool) :
    cutString a b = appendBit (leftAssignment a) (rightAssignment b) := by
  funext q
  by_cases hq : q.val < m
  · have hmem : q ∈ leftBits m n := mem_leftBits.mpr hq
    have hsplit : q = Fin.castAdd n ⟨q.val, hq⟩ := Fin.ext rfl
    have hcut : cutString a b q =
        a ⟨Fin.castAdd n ⟨q.val, hq⟩, mem_leftBits.mpr (by simpa using hq)⟩ := by
      simp only [cutString]
      rw [dite_eq_left hmem]
      exact congrArg a (Subtype.ext (Fin.ext rfl))
    have happ : appendBit (leftAssignment a) (rightAssignment b) q
        = leftAssignment a ⟨q.val, hq⟩ := by
      conv_lhs => rw [hsplit]
      rw [appendBit, Fin.append_left]
    rw [hcut, happ]
    exact congrArg a (Subtype.ext (Fin.ext rfl))
  · have hnot : q ∉ leftBits m n := by
      simp only [mem_leftBits]
      omega
    have hq' : m ≤ q.val := by omega
    have hsplit : q = Fin.natAdd m ⟨q.val - m, by omega⟩ := Fin.ext (by
      simp only [Fin.natAdd, Fin.val_mk]
      omega)
    have hcut : cutString a b q =
        b ⟨Fin.natAdd m ⟨q.val - m, by omega⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_leftBits]
          simp [Fin.natAdd]⟩ := by
      simp only [cutString]
      rw [dite_eq_right hnot]
      exact congrArg b (Subtype.ext (Fin.ext (by simp [Fin.natAdd]; omega)))
    have happ : appendBit (leftAssignment a) (rightAssignment b) q
        = rightAssignment b ⟨q.val - m, by omega⟩ := by
      conv_lhs => rw [hsplit]
      rw [appendBit, Fin.append_right]
    rw [hcut, happ]
    simp [rightAssignment]

/-- Every row assignment is the first part of some split. -/
lemma leftAssignment_surjective {m n : ℕ} :
    Function.Surjective (@leftAssignment m n) := by
  intro x
  refine ⟨fun q => x ⟨q.1.val, mem_leftBits.mp q.2⟩, ?_⟩
  funext i
  simp [leftAssignment]

/-- Every column assignment is the second part of some split. -/
lemma rightAssignment_surjective {m n : ℕ} :
    Function.Surjective (@rightAssignment m n) := by
  intro x
  refine ⟨fun q => x ⟨q.1.val - m, by
    have h := q.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_leftBits] at h
    have hlt : q.1.val < m + n := q.1.isLt
    omega⟩, ?_⟩
  funext j
  simp [rightAssignment, Fin.natAdd]

/-- The cut matrix of a tensor product across the natural cut is an outer product. -/
lemma cutMatrix_tensorState {m n : ℕ} (ψ : State m) (φ : State n) :
    cutMatrix (tensorState ψ φ) (leftBits m n) =
      Matrix.vecMulVec (fun a => ψ (leftAssignment a))
        (fun b => φ (rightAssignment b)) := by
  funext a b
  show tensorState ψ φ (cutString a b) = ψ (leftAssignment a) * φ (rightAssignment b)
  rw [cutString_eq_appendBit, tensorState_apply]

/-- A nonzero state gives a nonzero row vector at the natural cut. -/
lemma leftAssignment_ne_zero {m n : ℕ} (ψ : State m) (hψ : ψ ≠ 0) :
    (fun a : ↥(leftBits m n) → Bool => ψ (leftAssignment a)) ≠ 0 := by
  intro h
  apply hψ
  funext x
  obtain ⟨a, ha⟩ := leftAssignment_surjective (m := m) (n := n) x
  have h0 : ψ (leftAssignment a) = 0 := congrFun h a
  rwa [ha] at h0

/-- A nonzero state gives a nonzero column vector at the natural cut. -/
lemma rightAssignment_ne_zero {m n : ℕ} (φ : State n) (hφ : φ ≠ 0) :
    (fun b : ↥(Finset.univ.filter (fun q : Fin (m + n) => q ∉ leftBits m n)) → Bool =>
      φ (rightAssignment b)) ≠ 0 := by
  intro h
  apply hφ
  funext x
  obtain ⟨b, hb⟩ := rightAssignment_surjective (m := m) (n := n) x
  have h0 : φ (rightAssignment b) = 0 := congrFun h b
  rwa [hb] at h0

/-- **The natural cut of a nonzero tensor product has rank one.** -/
lemma cutRank_tensorState {m n : ℕ} (ψ : State m) (φ : State n)
    (hψ : ψ ≠ 0) (hφ : φ ≠ 0) :
    cutRank (tensorState ψ φ) (leftBits m n) = 1 := by
  unfold cutRank
  rw [cutMatrix_tensorState]
  exact rank_vecMulVec_eq_one _ _ (leftAssignment_ne_zero ψ hψ) (rightAssignment_ne_zero φ hφ)

/-- The same statement in the bundled `IsRankOneCut` form. -/
lemma isRankOneCut_tensorState {m n : ℕ} (ψ : State m) (φ : State n)
    (hψ : ψ ≠ 0) (hφ : φ ≠ 0) :
    IsRankOneCut (tensorState ψ φ) (leftBits m n) :=
  cutRank_tensorState ψ φ hψ hφ

/-! ### Partial trace (definition only) -/

/-- Reduced density matrix on the first `m` bits, tracing out the last `n` bits:
`ρ a a' = ∑ b, ψ (a ++ b) * conj (ψ (a' ++ b))`.

Only the definition is given here; positivity, unit trace and compatibility
with tensor products are **not** proved in this phase. -/
def pureStatePartialTraceRight {m n : ℕ} (ψ : State (m + n)) :
    Matrix (BitString m) (BitString m) ℂ :=
  fun a a' => ∑ b : BitString n, ψ (appendBit a b) * star (ψ (appendBit a' b))

end QuantumComplexityTheory.Shallow2DBoundary
