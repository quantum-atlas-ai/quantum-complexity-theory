import QuantumComplexityTheory.Shallow2DBoundary.GraphPauliUnitary

/-!

# shallow-2d formalization: Pauli actions preserve the inner product

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It continues `GraphPauli.lean`, `GraphPauliProd.lean`
and `GraphPauliUnitary.lean`, which define the Pauli string `PauliString n`, its action
`pauliApply`, the induced bit flip `pauliFlip`, the product/phase calculus, and prove
that the action preserves the total squared norm and is injective.  Here we prove the
stronger statement that a Pauli action preserves the **inner product** on states.

* §1 the pointwise identity `star_mul_pauliApply` (and its conjugate-free companion
  `mul_pauliApply`): the only scalar in `pauliApply` is the real sign
  `(-1) ^ k`, so `star s * s = 1` makes it cancel;
* §2 the inner-product preservation `dotProduct_star_pauliApply`
  (`⟨Pψ|Pφ⟩ = ⟨ψ|φ⟩`), and the companion `dotProduct_pauliApply` for the
  conjugate-free bilinear form that Mathlib's `dotProduct` denotes;
* §3 the derived invariance of the Pauli expectation,
  `pauliExpectation (pauliApply P ψ) P = pauliExpectation ψ P`, obtained from §2 by
  taking `φ = P ψ`.

**Scope.**  This is the **inner-product / state-action** reading of unitarity.  It does
**not** build a matrix representation of `pauliApply`, does not invoke
`sum_normSq_mulVec_of_unitary`, and does not prove surjectivity.  It contains no
anticommutation statement, no "expectation is zero off the stabiliser group", no
stabiliser group, and no minimum weight or `t_×`.  It does not claim any of `P9.116`,
`P9.117`, `P9.118`, `P9.141`.

Boundary: this is an inner-product layer only.  `P9.116` / `P9.118` and the companion
anticommutation / vanishing-expectation statements are **not** part of this file.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open Matrix
open scoped Matrix

/-! ## 1. Pointwise inner product -/

/-- The sign `(-1) ^ k` is fixed by complex conjugation: it is a real number. -/
lemma star_neg_one_pow (k : ℕ) : (starRingEnd ℂ) ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k := by
  simp

/-- The sign `(-1) ^ k`, conjugated on one side, multiplies to `1`. -/
lemma star_mul_neg_one_pow_self (k : ℕ) :
    (starRingEnd ℂ) ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
  rw [star_neg_one_pow, ← mul_pow]
  norm_num

/-- The sign `(-1) ^ k` squares to `1`. -/
lemma neg_one_pow_mul_self (k : ℕ) : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
  rw [← mul_pow]
  norm_num

/-- **Pointwise inner-product identity of a Pauli action.**  Conjugating one side of the
`Z` sign and multiplying by the other side cancels it (`star s * s = 1`), and the `X`
part only moves the argument from `x` to `pauliFlip P x` on both sides. -/
lemma star_mul_pauliApply {n : ℕ} (P : PauliString n) (ψ φ : State n) (x : BitString n) :
    (starRingEnd ℂ) (pauliApply P ψ x) * pauliApply P φ x =
      (starRingEnd ℂ) (ψ (pauliFlip P x)) * φ (pauliFlip P x) := by
  rw [pauliApply_apply, pauliApply_apply, map_mul, star_neg_one_pow]
  set s : ℂ := (-1) ^ (P.zset.filter (fun i => x i = true)).card
  have hss : s * s = 1 := neg_one_pow_mul_self _
  calc s * (starRingEnd ℂ) (ψ (pauliFlip P x)) * (s * φ (pauliFlip P x))
      = (s * s) * ((starRingEnd ℂ) (ψ (pauliFlip P x)) * φ (pauliFlip P x)) := by
        ring
    _ = (starRingEnd ℂ) (ψ (pauliFlip P x)) * φ (pauliFlip P x) := by
        rw [hss, one_mul]

/-- **Pointwise product identity of a Pauli action**, without conjugation.  The same
sign `s = ±1` appears on both factors, so `s * s = 1` cancels it. -/
lemma mul_pauliApply {n : ℕ} (P : PauliString n) (ψ φ : State n) (x : BitString n) :
    pauliApply P ψ x * pauliApply P φ x = ψ (pauliFlip P x) * φ (pauliFlip P x) := by
  rw [pauliApply_apply, pauliApply_apply]
  set s : ℂ := (-1) ^ (P.zset.filter (fun i => x i = true)).card
  have hss : s * s = 1 := neg_one_pow_mul_self _
  calc s * ψ (pauliFlip P x) * (s * φ (pauliFlip P x))
      = (s * s) * (ψ (pauliFlip P x) * φ (pauliFlip P x)) := by ring
    _ = ψ (pauliFlip P x) * φ (pauliFlip P x) := by rw [hss, one_mul]

/-! ## 2. Inner-product preservation -/

/-- **A Pauli action preserves the inner product** `⟨ψ|φ⟩ = ∑ x, conj (ψ x) * φ x`.
Summing §1 over all basis strings and reindexing by the involutive equivalence
`pauliFlipEquiv P` gives the claim. -/
theorem dotProduct_star_pauliApply {n : ℕ} (P : PauliString n) (ψ φ : State n) :
    star (pauliApply P ψ) ⬝ᵥ pauliApply P φ = star ψ ⬝ᵥ φ := by
  rw [dotProduct, dotProduct]
  calc ∑ x, star (pauliApply P ψ) x * pauliApply P φ x
      = ∑ x, star (ψ (pauliFlip P x)) * φ (pauliFlip P x) :=
        Finset.sum_congr rfl (fun x _ => star_mul_pauliApply P ψ φ x)
    _ = ∑ x, star (ψ x) * φ x := by
        simpa using (pauliFlipEquiv P).sum_comp (fun x => star (ψ x) * φ x)

/-- **A Pauli action preserves the conjugate-free bilinear form** that Mathlib's
`dotProduct` denotes, `∑ x, ψ x * φ x`.  This is not the Hilbert inner product; it holds
because the `Z` sign is real with `s * s = 1`. -/
theorem dotProduct_pauliApply {n : ℕ} (P : PauliString n) (ψ φ : State n) :
    dotProduct (pauliApply P ψ) (pauliApply P φ) = dotProduct ψ φ := by
  rw [dotProduct, dotProduct]
  calc ∑ x, pauliApply P ψ x * pauliApply P φ x
      = ∑ x, ψ (pauliFlip P x) * φ (pauliFlip P x) :=
        Finset.sum_congr rfl (fun x _ => mul_pauliApply P ψ φ x)
    _ = ∑ x, ψ x * φ x := by
        simpa using (pauliFlipEquiv P).sum_comp (fun x => ψ x * φ x)

/-! ## 3. Invariance of the Pauli expectation -/

/-- **The expectation of `P` in the state `P ψ` is the expectation in `ψ`.**  The
expectation `pauliExpectation ψ P = ⟨ψ| P ψ⟩` is the inner product of `ψ` with `P ψ`;
applying §2 with `φ = P ψ` turns `⟨P ψ| P (P ψ)⟩` into `⟨ψ| P ψ⟩`. -/
theorem pauliExpectation_pauliApply {n : ℕ} (P : PauliString n) (ψ : State n) :
    pauliExpectation (pauliApply P ψ) P = pauliExpectation ψ P :=
  dotProduct_star_pauliApply P ψ (pauliApply P ψ)

end

end QuantumComplexityTheory.Shallow2DBoundary
