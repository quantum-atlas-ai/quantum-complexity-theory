import QuantumComplexityTheory.Shallow2DBoundary.GraphPauliProd

/-!

# shallow-2d formalization: norm preservation and injectivity of Pauli actions

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It continues `GraphPauli.lean` and `GraphPauliProd.lean`,
which define the Pauli string `PauliString n`, its action `pauliApply`, the induced bit
flip `pauliFlip` and the product/phase calculus, and proves that the action of a Pauli
string is **norm preserving** (hence injective).

* §1 the pointwise norm preservation
  `Complex.normSq (pauliApply P ψ x) = Complex.normSq (ψ (pauliFlip P x))`: the only
  scalar in `pauliApply` is `(-1) ^ k`, which has squared norm `1`;
* §2 the bit flip as an involutive equivalence `pauliFlipEquiv P`, and the total norm
  preservation `∑ x, ‖pauliApply P ψ x‖² = ∑ x, ‖ψ x‖²` obtained by reindexing;
* §3 the square of a Pauli action is a scalar:
  `pauliApply P (pauliApply P ψ) = pauliPhase P P • ψ`, using
  `pauliApply_mul` and `pauliMul P P = ⟨∅, ∅⟩`;
* §4 injectivity `Function.Injective (pauliApply P)`, from §3 and
  `pauliPhase P P = ±1`.

**Scope.**  This is the **state-action** reading of unitarity: it preserves the total
squared norm and is injective.  It does **not** build a matrix representation of
`pauliApply`, does not invoke `sum_normSq_mulVec_of_unitary`, and does not prove
surjectivity (which would need the finite-dimensional rank argument).  It does not
touch the expectation of a non-stabiliser Pauli string (no "expectation is zero"), the
stabiliser group, the minimum weight or `t_×`, and it does not claim any of `P9.116`,
`P9.117`, `P9.118`, `P9.141`.

Boundary: this is a norm/injectivity layer only.  The "expectation is `0` off the
stabiliser group" statement, `t_×`, and the paper-level claims `P9.116` / `P9.118` are
**not** part of this file.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. Pointwise norm preservation -/

/-- A power of `(-1)` has squared norm `1`. -/
lemma normSq_neg_one_pow (k : ℕ) : Complex.normSq ((-1 : ℂ) ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Complex.normSq_mul, ih, Complex.normSq_neg, Complex.normSq_one, mul_one]

/-- **Pointwise norm preservation of a Pauli action.**  The `Z` sign is `±1` and the
`X` part only permutes the computational-basis strings, so the squared norm at `x` is
the squared norm of `ψ` at the flipped string. -/
lemma normSq_pauliApply {n : ℕ} (P : PauliString n) (ψ : State n) (x : BitString n) :
    Complex.normSq (pauliApply P ψ x) = Complex.normSq (ψ (pauliFlip P x)) := by
  rw [pauliApply_apply, Complex.normSq_mul, normSq_neg_one_pow, one_mul]

/-! ## 2. Total norm preservation -/

/-- **The bit flip of a Pauli string as an equivalence** of the computational basis:
`pauliFlip P` is an involution (`pauliFlip_self`). -/
def pauliFlipEquiv {n : ℕ} (P : PauliString n) : BitString n ≃ BitString n where
  toFun := pauliFlip P
  invFun := pauliFlip P
  left_inv := pauliFlip_self P
  right_inv := pauliFlip_self P

/-- The equivalence `pauliFlipEquiv P` acts by `pauliFlip P`. -/
@[simp] lemma pauliFlipEquiv_apply {n : ℕ} (P : PauliString n) (x : BitString n) :
    pauliFlipEquiv P x = pauliFlip P x := rfl

/-- **Total norm preservation of a Pauli action.**  Reindexing the sum by the
involutive bit flip turns the sum of the norms of `pauliApply P ψ` into that of `ψ`. -/
theorem sum_normSq_pauliApply {n : ℕ} (P : PauliString n) (ψ : State n) :
    ∑ x, Complex.normSq (pauliApply P ψ x) = ∑ x, Complex.normSq (ψ x) := by
  calc ∑ x, Complex.normSq (pauliApply P ψ x)
      = ∑ x, Complex.normSq (ψ (pauliFlip P x)) :=
        Finset.sum_congr rfl (fun x _ => normSq_pauliApply P ψ x)
    _ = ∑ x, Complex.normSq (ψ x) := by
        simpa using (pauliFlipEquiv P).sum_comp (fun x => Complex.normSq (ψ x))

/-- The same statement in terms of the squared norm `normSq` of `Basic.lean`. -/
theorem normSq_pauliApply_state {n : ℕ} (P : PauliString n) (ψ : State n) :
    normSq (pauliApply P ψ) = normSq ψ :=
  sum_normSq_pauliApply P ψ

/-- A Pauli string is its own inverse under `pauliMul`: both sets cancel by symmetric
difference. -/
@[simp] lemma pauliMul_self {n : ℕ} (P : PauliString n) :
    pauliMul P P = ({ xset := ∅, zset := ∅ } : PauliString n) := by
  cases P with
  | mk xset zset => simp [pauliMul]

/-! ## 3. The square of a Pauli action is a scalar -/

/-- **Applying the same Pauli string twice is scalar multiplication.**  By
`pauliApply_mul` the composite is `pauliPhase P P • pauliApply (pauliMul P P)`, and
`pauliMul P P` is the trivial string, which acts as the identity. -/
theorem pauliApply_pauliApply {n : ℕ} (P : PauliString n) (ψ : State n) :
    pauliApply P (pauliApply P ψ) = pauliPhase P P • ψ := by
  rw [pauliApply_mul, pauliMul_self, pauliApply_empty]

/-! ## 4. Injectivity -/

/-- The self-phase `pauliPhase P P` is nonzero: it is `±1`. -/
lemma pauliPhase_self_ne_zero {n : ℕ} (P : PauliString n) : pauliPhase P P ≠ 0 := by
  rcases pauliPhase_eq_one_or_neg_one P P with h | h <;> simp [h]

/-- **The action of a Pauli string is injective.**  If `pauliApply P ψ = pauliApply P φ`,
applying `pauliApply P` once more gives `c • ψ = c • φ` with `c = pauliPhase P P = ±1`,
and `c ≠ 0` lets us cancel. -/
theorem pauliApply_injective {n : ℕ} (P : PauliString n) :
    Function.Injective (pauliApply P : State n → State n) := by
  intro ψ φ h
  have h2 : pauliPhase P P • ψ = pauliPhase P P • φ := by
    have := congrArg (pauliApply P) h
    rwa [pauliApply_pauliApply, pauliApply_pauliApply] at this
  funext x
  have hx := congrFun h2 x
  simp only [Pi.smul_apply, smul_eq_mul] at hx
  exact mul_left_cancel₀ (pauliPhase_self_ne_zero P) hx

end

end QuantumComplexityTheory.Shallow2DBoundary
