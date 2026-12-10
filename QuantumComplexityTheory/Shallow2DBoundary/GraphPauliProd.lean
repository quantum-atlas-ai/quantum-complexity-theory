import QuantumComplexityTheory.Shallow2DBoundary.GraphPauli
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.Ring.Parity

/-!

# shallow-2d formalization: Pauli products and the composite phase

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It continues `GraphPauli.lean`, which defines the Pauli
string `PauliString n` (`xset`, `zset`) and its action `pauliApply`, and supplies the
**product** of two Pauli strings together with the **composite phase** produced when one
action is applied after another.

* §1 the product `pauliMul P Q`: the `X` and `Z` bits combine by symmetric difference;
* §2 the composite phase `pauliPhase P Q = (-1)^{|P.xset ∩ Q.zset|}` and the fact that it
  is `±1`;
* §3 the composition law
  `pauliApply P (pauliApply Q ψ) = pauliPhase P Q • pauliApply (pauliMul P Q) ψ`:
  the `X` flips compose to the symmetric difference, the `Z` signs multiply, and the only
  leftover is the anticommutation of the `X` part of `P` with the `Z` part of `Q`.

**Sign convention.**  `GraphPauli.pauliApply P` realises the operator `Z^{zset} X^{xset}`
(the `X` part acts first on the state).  Composing `P` after `Q` therefore picks up the
anticommutation of `P`'s `X` with `Q`'s `Z`, i.e. the sign
`(-1)^{|P.xset ∩ Q.zset|}`, *not* `(-1)^{|P.zset ∩ Q.xset|}`.  This is the sign
`pauliPhase` records; `GraphPauli`'s documentation already notes that the two orderings
differ by the global constant `(-1)^{|xset ∩ zset|}`.

Boundary: this is a multiplication layer only.  It does **not** define products of
stabilizer generators, the stabilizer group, the minimum weight of a stabilizer element,
or `t_×`, and it does not claim any of `P9.116`, `P9.117`, `P9.118`, `P9.141`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped symmDiff

/-! ## 1. The product of two Pauli strings -/

/-- **The product of two Pauli strings**: the `X` factors and `Z` factors both combine by
symmetric difference, because acting with the same factor twice on one qubit cancels. -/
def pauliMul {n : ℕ} (P Q : PauliString n) : PauliString n where
  xset := P.xset ∆ Q.xset
  zset := P.zset ∆ Q.zset

/-- The `X` part of a product is the symmetric difference of the `X` parts. -/
@[simp] lemma pauliMul_xset {n : ℕ} (P Q : PauliString n) :
    (pauliMul P Q).xset = P.xset ∆ Q.xset := rfl

/-- The `Z` part of a product is the symmetric difference of the `Z` parts. -/
@[simp] lemma pauliMul_zset {n : ℕ} (P Q : PauliString n) :
    (pauliMul P Q).zset = P.zset ∆ Q.zset := rfl

/-- **The bit flips compose.**  Flipping the bits of `P` and then those of `Q` is the same
as flipping the bits of their product: on each qubit an odd number of the two `X` factors
flips it. -/
lemma pauliFlip_mul {n : ℕ} (P Q : PauliString n) (x : BitString n) :
    pauliFlip Q (pauliFlip P x) = pauliFlip (pauliMul P Q) x := by
  funext i
  by_cases hP : i ∈ P.xset <;> by_cases hQ : i ∈ Q.xset <;>
    simp [pauliFlip, pauliMul, hP, hQ, Finset.mem_symmDiff]

/-! ## 2. The composite phase -/

/-- **The composite phase of `P` after `Q`**: the anticommutation sign of the `X` part of
`P` with the `Z` part of `Q`.  It is the only scalar not captured by the product
`pauliMul P Q`, because `PauliString` stores no global phase. -/
def pauliPhase {n : ℕ} (P Q : PauliString n) : ℂ :=
  (-1 : ℂ) ^ (P.xset ∩ Q.zset).card

/-- **The composite phase is `±1`.** -/
lemma pauliPhase_eq_one_or_neg_one {n : ℕ} (P Q : PauliString n) :
    pauliPhase P Q = 1 ∨ pauliPhase P Q = -1 := by
  unfold pauliPhase
  rcases Nat.even_or_odd (P.xset ∩ Q.zset).card with h | h
  · exact Or.inl (Even.neg_one_pow h)
  · exact Or.inr (Odd.neg_one_pow h)

/-! ## 3. The composition law

The computation is pointwise.  Write `T = {i | x i = true}`.  Flipping the `P` bits turns
`T` into `P.xset ∆ T`, so the two signs are

`(-1)^{|P.zset ∩ T|} · (-1)^{|Q.zset ∩ (P.xset ∆ T)|}`

on the left and

`(-1)^{|P.xset ∩ Q.zset|} · (-1)^{|(P.zset ∆ Q.zset) ∩ T|}`

on the right.  Both sides factor over qubits; the scalar identity below is checked one
qubit at a time. -/

/-- A product of `pauliSign` over a set is `(-1)` to the number of `true` bits, written as
a product over the whole qubit set.  This is `prod_pauliSign` rephrased with an indicator
so that products over different sets can be compared qubit by qubit. -/
lemma neg_one_pow_filter_card_eq_prod {n : ℕ} (s : Finset (Fin n)) (x : BitString n) :
    (-1 : ℂ) ^ (s.filter (fun i => x i = true)).card
      = ∏ i : Fin n, (if i ∈ s then pauliSign (x i) else 1) := by
  rw [← prod_pauliSign x s]
  exact (Finset.prod_ite_mem_eq s (fun i => pauliSign (x i))).symm

/-- `(-1)` to the cardinality of a set, written as a product of per-qubit indicators. -/
lemma neg_one_pow_card_eq_prod_ite {n : ℕ} (s : Finset (Fin n)) :
    (-1 : ℂ) ^ s.card = ∏ i : Fin n, (if i ∈ s then (-1 : ℂ) else 1) := by
  rw [Finset.prod_ite_mem_eq s (fun _ => (-1 : ℂ)), Finset.prod_const]

/-- **The scalar identity, one qubit at a time.**  For a single qubit the two sides agree;
the `X`-flip of `P` contributes a sign exactly when the qubit lies in `P.xset`, and the
`Z` factors combine by symmetric difference. -/
lemma local_sign_identity {n : ℕ} (P Q : PauliString n) (x : BitString n) (i : Fin n) :
    (if i ∈ P.zset then pauliSign (x i) else 1) *
        (if i ∈ Q.zset then pauliSign (pauliFlip P x i) else 1)
      = (if i ∈ P.xset ∩ Q.zset then (-1 : ℂ) else 1) *
        (if i ∈ P.zset ∆ Q.zset then pauliSign (x i) else 1) := by
  by_cases hx : i ∈ P.xset <;> by_cases hz : i ∈ P.zset <;>
    by_cases hq : i ∈ Q.zset <;> cases hb : x i <;>
    simp [pauliFlip, pauliSign, hx, hz, hq, hb, Finset.mem_symmDiff, Finset.mem_inter]

/-- **The pointwise phase identity.**  The product of the two `Z`-signs produced by
applying `Q` and then `P` equals the composite phase times the `Z`-sign of the product. -/
lemma pauliPhase_apply_identity {n : ℕ} (P Q : PauliString n) (x : BitString n) :
    (-1 : ℂ) ^ (P.zset.filter (fun i => x i = true)).card *
        (-1 : ℂ) ^ (Q.zset.filter (fun i => (pauliFlip P x) i = true)).card
      = (-1 : ℂ) ^ (P.xset ∩ Q.zset).card *
        (-1 : ℂ) ^ ((P.zset ∆ Q.zset).filter (fun i => x i = true)).card := by
  have ha := neg_one_pow_filter_card_eq_prod P.zset x
  have hb := neg_one_pow_filter_card_eq_prod Q.zset (pauliFlip P x)
  have hc := neg_one_pow_card_eq_prod_ite (P.xset ∩ Q.zset)
  have hd := neg_one_pow_filter_card_eq_prod (P.zset ∆ Q.zset) x
  rw [ha, hb, hc, hd]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => local_sign_identity P Q x i)

/-- **Composition of Pauli actions.**  Applying `Q` and then `P` is the action of the
product `pauliMul P Q`, up to the composite phase `pauliPhase P Q`. -/
theorem pauliApply_mul {n : ℕ} (P Q : PauliString n) (ψ : State n) :
    pauliApply P (pauliApply Q ψ) = pauliPhase P Q • pauliApply (pauliMul P Q) ψ := by
  funext x
  simp only [pauliApply_apply, pauliFlip_mul, Pi.smul_apply, smul_eq_mul, pauliPhase,
    pauliMul_zset]
  rw [← mul_assoc, ← mul_assoc, pauliPhase_apply_identity]

end

end QuantumComplexityTheory.Shallow2DBoundary
