import QuantumComplexityTheory.Shallow2DBoundary.GraphPauliSelfAdjoint
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!

# shallow-2d formalization: Pauli matrices and their orthogonality

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It continues `GraphPauli.lean` (`PauliString`,
`pauliApply`, `pauliFlip`), `GraphPauliProd.lean` (the product and the composite
phase) and `GraphPauliSelfAdjoint.lean` (the `Z` sign `pauliZSign` and the
no-overlap condition `IsHermitianPauli`), and gives the **matrix** reading of a
Pauli string:

* §1 the Pauli matrix `pauliMatrix P : Matrix (BitString n) (BitString n) ℂ`,
  `pauliMatrix P y x = pauliZSign P x` if `y = pauliFlip P x` and `0` otherwise:
  a permutation-with-signs matrix in which row `y` meets column `x` exactly when the
  `X` part sends `x` to `y`, and the entry is the `Z` sign at `x`;
* §2 the matrix–vector product `pauliMatrix P *ᵥ ψ`.  With `c = (-1)^{|xset ∩ zset|}`
  (`= pauliPhase P P`) one has `pauliMatrix P *ᵥ ψ = c • pauliApply P ψ`; for a Pauli
  string with **no `X`/`Z` overlap** (`IsHermitianPauli P`) the constant is `1` and
  the two sides agree, `pauliMatrix_mulVec_eq_pauliApply`;
* §3 the conjugate transpose `(pauliMatrix P)ᴴ` and the **orthogonality relation**
  `Matrix.trace ((pauliMatrix P)ᴴ * pauliMatrix Q) = if P = Q then 2^n else 0`,
  with `2^n = Fintype.card (BitString n)`.

**Sign convention.**  The matrix defined here represents the operator
`X^{xset} Z^{zset}`: acting on the basis ket `|x⟩` it gives
`(-1)^{zset · x} |x ⊕ xset⟩`, i.e. `pauliZSign P x` in the flipped slot.  The state
action `pauliApply P` realises `Z^{zset} X^{xset}` (the `Z` sign is read at the
**original** string, then the `X` part flips).  The two operators differ by the global
constant `(-1)^{|xset ∩ zset|}`, because `Z^z X^x = (-1)^{|xset ∩ zset|} X^x Z^z`.
This is precisely `pauliPhase P P`, so §2 records the general identity with the
constant and recovers the literal identity `pauliMatrix P *ᵥ ψ = pauliApply P ψ`
exactly when the Pauli string has disjoint `X`/`Z` parts.  That hypothesis holds for
every graph-state stabilizer generator (`isHermitianPauli_stabilizerPauli`), which is
the use case of the shallow-2d line.

**Boundary.**  This file stops at the Pauli matrix, its action on a state and the
trace orthogonality.  It does **not** prove an expansion of an arbitrary matrix in the
Pauli basis (no "Pauli transfer matrix", no completeness/decomposition theorem), does
**not** define or estimate `t_×`, the minimum weight of a stabilizer element, the
subgroups `𝔄` / `𝔅`, or any threshold equality, and does **not** claim any of
`P9.116`, `P9.117`, `P9.118`, `P9.141`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped Matrix symmDiff
open Classical

variable {n : ℕ}

/-! ## 1. The Pauli matrix -/

/-- **The Pauli matrix of a Pauli string.**  Row `y`, column `x` is the `Z` sign
`pauliZSign P x` when the `X` part sends `x` to `y` (`y = pauliFlip P x`) and `0`
otherwise.  Every row and every column has a single nonzero entry, so the matrix is a
permutation-with-signs matrix; it represents the operator `X^{xset} Z^{zset}`. -/
def pauliMatrix (P : PauliString n) : Matrix (BitString n) (BitString n) ℂ :=
  fun y x => if y = pauliFlip P x then pauliZSign P x else 0

/-- The defining equation of `pauliMatrix`, as a rewrite rule. -/
@[simp] lemma pauliMatrix_apply (P : PauliString n) (y x : BitString n) :
    pauliMatrix P y x = if y = pauliFlip P x then pauliZSign P x else 0 := rfl

/-- The nonzero entry of column `x` sits in row `pauliFlip P x` and equals the `Z`
sign at `x`. -/
@[simp] lemma pauliMatrix_apply_flip (P : PauliString n) (x : BitString n) :
    pauliMatrix P (pauliFlip P x) x = pauliZSign P x := by
  simp [pauliMatrix]

/-- Every other entry of column `x` is zero. -/
lemma pauliMatrix_apply_of_ne {P : PauliString n} {y x : BitString n}
    (h : y ≠ pauliFlip P x) : pauliMatrix P y x = 0 := by
  simp [pauliMatrix, h]

/-! ## 2. The matrix–vector product and the state action -/

/-- **The `mulVec` computation.**  For fixed row `y` the sum over columns collapses to
the single column `x = pauliFlip P y`, because `y = pauliFlip P x` forces
`x = pauliFlip P y` by the involution `pauliFlip_self`.  The surviving term carries
the `Z` sign evaluated at the **flipped** string. -/
@[simp] lemma pauliMatrix_mulVec_apply (P : PauliString n) (ψ : State n)
    (y : BitString n) :
    (pauliMatrix P *ᵥ ψ) y = pauliZSign P (pauliFlip P y) * ψ (pauliFlip P y) := by
  rw [Matrix.mulVec_apply_eq_sum]
  rw [Finset.sum_eq_single (pauliFlip P y)]
  · rw [pauliMatrix_apply, ite_eq_left (pauliFlip_self P y).symm]
  · intro x _ hx
    have hne : y ≠ pauliFlip P x := by
      intro hyx
      exact hx (by rw [hyx, pauliFlip_self])
    rw [pauliMatrix_apply_of_ne hne, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Flipping the `X` part changes the `Z` sign by the global constant
`(-1)^{|xset ∩ zset|}`: only the qubits carrying both an `X` and a `Z` factor have
their bit flipped inside `zset`, and each such flip multiplies the sign by `-1`.

This is the general form of `pauliZSign_flip_eq`, which assumes the two sets are
disjoint. -/
lemma pauliZSign_pauliFlip (P : PauliString n) (x : BitString n) :
    pauliZSign P (pauliFlip P x)
      = (-1 : ℂ) ^ (P.xset ∩ P.zset).card * pauliZSign P x := by
  have hP : pauliZSign P x
      = ∏ i : Fin n, (if i ∈ P.zset then pauliSign (x i) else 1) := by
    rw [pauliZSign, neg_one_pow_filter_card_eq_prod]
  have hflip : pauliZSign P (pauliFlip P x)
      = ∏ i : Fin n, (if i ∈ P.zset then pauliSign (pauliFlip P x i) else 1) := by
    rw [pauliZSign, neg_one_pow_filter_card_eq_prod]
  have hconst : (∏ i : Fin n, (if i ∈ P.xset ∩ P.zset then (-1 : ℂ) else 1))
      = (-1 : ℂ) ^ (P.xset ∩ P.zset).card := by
    rw [← neg_one_pow_card_eq_prod_ite]
  rw [hflip, hP, ← hconst, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hx : i ∈ P.xset <;> by_cases hz : i ∈ P.zset <;>
    cases hb : x i <;>
    simp [pauliFlip, pauliSign, hx, hz, hb, Finset.mem_inter]

/-- **The matrix–vector product is the state action up to the global constant**
`c = (-1)^{|xset ∩ zset|}`, the self-phase `pauliPhase P P`.  The matrix reads the
`Z` sign after the flip while `pauliApply` reads it before, and the two readings
differ exactly by `c`. -/
theorem pauliMatrix_mulVec_eq_smul_pauliApply (P : PauliString n) (ψ : State n) :
    pauliMatrix P *ᵥ ψ
      = ((-1 : ℂ) ^ (P.xset ∩ P.zset).card) • pauliApply P ψ := by
  funext y
  rw [pauliMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
    pauliApply_eq_pauliZSign_mul, pauliZSign_pauliFlip]
  ring

/-- **The matrix acts as `pauliApply`** when the Pauli string has no `X`/`Z` overlap
(`IsHermitianPauli P`): the correcting constant `(-1)^{|xset ∩ zset|}` is then
`(-1)^0 = 1`.  This is the requested matrix–action identity, stated in the only case
in which it holds literally. -/
theorem pauliMatrix_mulVec_eq_pauliApply (P : PauliString n) (h : IsHermitianPauli P)
    (ψ : State n) : pauliMatrix P *ᵥ ψ = pauliApply P ψ := by
  rw [pauliMatrix_mulVec_eq_smul_pauliApply]
  have hinter : P.xset ∩ P.zset = ∅ := Finset.disjoint_iff_inter_eq_empty.mp h
  rw [hinter, Finset.card_empty, pow_zero, one_smul]

/-- The matrix of a graph-state stabilizer generator acts as its Pauli action.  The
generator has `xset = {i}` and a neighbour set not containing `i`, so the no-overlap
hypothesis is discharged by `isHermitianPauli_stabilizerPauli`. -/
theorem pauliMatrix_stabilizerPauli_mulVec {n : ℕ} (G : Finset (Fin n × Fin n))
    (i : Fin n) (hG : IsSimpleGraphAt G i) (ψ : State n) :
    pauliMatrix (stabilizerPauli G i) *ᵥ ψ = pauliApply (stabilizerPauli G i) ψ :=
  pauliMatrix_mulVec_eq_pauliApply _ (isHermitianPauli_stabilizerPauli G i hG) ψ

/-! ## 3. Conjugate transpose and orthogonality -/

/-- **The conjugate transpose** of a Pauli matrix is again a permutation-with-signs
matrix, with the flip transposed: `(pauliMatrix P)ᴴ y x` is the `Z` sign at `y` when
`x = pauliFlip P y`.  The entries are real, so conjugation does not change the sign
(`pauliZSign_star`). -/
@[simp] lemma conjTranspose_pauliMatrix_apply (P : PauliString n) (y x : BitString n) :
    (pauliMatrix P)ᴴ y x = if x = pauliFlip P y then pauliZSign P y else 0 := by
  rw [Matrix.conjTranspose_apply, pauliMatrix_apply]
  by_cases h : x = pauliFlip P y <;> simp [h, pauliZSign_star]

/-- **Entrywise product of the conjugate transpose with a Pauli matrix.**  The middle
sum over `y` has a single nonzero term, at `y = pauliFlip P a`: the column `a` of
`(pauliMatrix P)ᴴ` is supported there.  The entry is nonzero exactly when the two
flips agree on `a` and `b`, and then equals the product of the two `Z` signs. -/
lemma conjTranspose_mul_pauliMatrix_apply (P Q : PauliString n) (a b : BitString n) :
    ((pauliMatrix P)ᴴ * pauliMatrix Q) a b
      = if pauliFlip P a = pauliFlip Q b then pauliZSign P a * pauliZSign Q b else 0 := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (pauliFlip P a)]
  · rw [conjTranspose_pauliMatrix_apply, ite_eq_left rfl, pauliMatrix_apply]
    by_cases h : pauliFlip P a = pauliFlip Q b
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  · intro y _ hy
    rw [conjTranspose_pauliMatrix_apply, ite_eq_right hy, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The trace as a single sum over the basis.**  Only the diagonal entries of
`(pauliMatrix P)ᴴ * pauliMatrix Q` survive, and the entry at `x` is the product of
the two `Z` signs, kept only when the two `X` flips agree at `x`. -/
lemma trace_conjTranspose_mul_pauliMatrix_eq_sum (P Q : PauliString n) :
    Matrix.trace ((pauliMatrix P)ᴴ * pauliMatrix Q)
      = ∑ x : BitString n,
          if pauliFlip P x = pauliFlip Q x then pauliZSign P x * pauliZSign Q x else 0 := by
  rw [Matrix.trace]
  exact Finset.sum_congr rfl (fun x _ => conjTranspose_mul_pauliMatrix_apply P Q x x)

/-- **Two Pauli strings have the same bit flip iff their `X` parts agree.**  A single
witness string `x` already determines this: if the flips agree at `x`, then for every
qubit membership in `xset` forces the same membership in the other `X` set, because
`!b ≠ b`. -/
lemma pauliFlip_eq_pauliFlip_iff (P Q : PauliString n) (x : BitString n) :
    pauliFlip P x = pauliFlip Q x ↔ P.xset = Q.xset := by
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    constructor
    · intro hPi
      by_contra hQi
      rw [pauliFlip_of_mem P x hPi, pauliFlip_of_not_mem Q x hQi] at hi
      cases hx : x i <;> simp [hx] at hi
    · intro hQi
      by_contra hPi
      rw [pauliFlip_of_not_mem P x hPi, pauliFlip_of_mem Q x hQi] at hi
      cases hx : x i <;> simp [hx] at hi
  · intro h
    funext i
    rw [pauliFlip, pauliFlip, h]

/-- **The flip condition is constant in `x`.**  Since `pauliFlip P x = pauliFlip Q x`
holds for one `x` exactly when it holds for all of them, the indicator in the trace
sum can be pulled out as a case split on `P.xset = Q.xset`. -/
lemma sum_ite_pauliFlip_eq (P Q : PauliString n) :
    (∑ x : BitString n,
        if pauliFlip P x = pauliFlip Q x then pauliZSign P x * pauliZSign Q x else 0)
      = if P.xset = Q.xset then ∑ x : BitString n, pauliZSign P x * pauliZSign Q x
        else 0 := by
  by_cases h : P.xset = Q.xset
  · rw [ite_eq_left h]
    exact Finset.sum_congr rfl
      (fun x _ => ite_eq_left ((pauliFlip_eq_pauliFlip_iff P Q x).mpr h))
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero (fun x _ => ?_)
    exact ite_eq_right (fun hh => h ((pauliFlip_eq_pauliFlip_iff P Q x).mp hh))

/-- **The product of two `Z` signs is the sign of the symmetric difference.**  Qubits
in both or in neither `zset` contribute `pauliSign (x i)² = 1`; only qubits carrying a
`Z` factor in exactly one of the two strings contribute a sign. -/
lemma pauliZSign_mul_eq_prod (P Q : PauliString n) (x : BitString n) :
    pauliZSign P x * pauliZSign Q x
      = ∏ i : Fin n, if i ∈ P.zset ∆ Q.zset then pauliSign (x i) else 1 := by
  have hP : pauliZSign P x
      = ∏ i : Fin n, (if i ∈ P.zset then pauliSign (x i) else 1) := by
    rw [pauliZSign, neg_one_pow_filter_card_eq_prod]
  have hQ : pauliZSign Q x
      = ∏ i : Fin n, (if i ∈ Q.zset then pauliSign (x i) else 1) := by
    rw [pauliZSign, neg_one_pow_filter_card_eq_prod]
  rw [hP, hQ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hp : i ∈ P.zset <;> by_cases hq : i ∈ Q.zset <;>
    simp [hp, hq, Finset.mem_symmDiff, pauliSign_mul_self]

/-- **The number of basis strings is `2^n`**, as a complex number.  This casts
`GraphState.card_bitString` to `ℂ`. -/
lemma card_bitString_cast (n : ℕ) : (Fintype.card (BitString n) : ℂ) = 2 ^ n := by
  rw [card_bitString, Nat.cast_pow]
  norm_num

/-- **A product of single-qubit signs summed over the whole basis.**  The sum factors
over qubits; a qubit in `S` contributes `pauliSign false + pauliSign true = 1 - 1 = 0`,
a qubit outside `S` contributes `1 + 1 = 2`.  Hence the total is `0` as soon as `S` is
nonempty, and the number of basis strings otherwise. -/
lemma sum_prod_pauliSign (S : Finset (Fin n)) :
    (∑ x : BitString n, ∏ i : Fin n, if i ∈ S then pauliSign (x i) else 1)
      = if S.Nonempty then 0 else (Fintype.card (BitString n) : ℂ) := by
  have hsplit : (∑ x : BitString n, ∏ i : Fin n, if i ∈ S then pauliSign (x i) else 1)
      = ∏ i : Fin n, ∑ b : Bool, (if i ∈ S then pauliSign b else 1) := by
    have h := Finset.sum_prod_piFinset (κ := Bool) (ι := Fin n) (Finset.univ : Finset Bool)
      (fun (i : Fin n) (b : Bool) => if i ∈ S then pauliSign b else 1)
    rw [Fintype.piFinset_univ] at h
    exact h
  rw [hsplit]
  have hfactor : ∀ i : Fin n, (∑ b : Bool, (if i ∈ S then pauliSign b else 1))
      = if i ∈ S then 0 else 2 := by
    intro i
    by_cases hi : i ∈ S <;> simp [hi, pauliSign]
  rw [Finset.prod_congr rfl (fun i _ => hfactor i)]
  by_cases hS : S.Nonempty
  · rw [ite_eq_left hS]
    obtain ⟨i, hi⟩ := hS
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  · rw [ite_eq_right hS]
    have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [hempty]
    have hconst : ∀ i : Fin n, (if i ∈ (∅ : Finset (Fin n)) then (0 : ℂ) else 2) = 2 := by
      intro i
      simp
    rw [Finset.prod_congr rfl (fun i _ => hconst i), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, card_bitString_cast]

/-- **The sum of a product of two `Z` signs.**  By `pauliZSign_mul_eq_prod` it is the
sum of the single-qubit product of `pauliZSign_mul_eq_prod`'s indicator over
`P.zset ∆ Q.zset`, so `sum_prod_pauliSign` applies. -/
lemma sum_pauliZSign_mul (P Q : PauliString n) :
    (∑ x : BitString n, pauliZSign P x * pauliZSign Q x)
      = if (P.zset ∆ Q.zset).Nonempty then 0 else (Fintype.card (BitString n) : ℂ) := by
  rw [Finset.sum_congr rfl (fun x _ => pauliZSign_mul_eq_prod P Q x)]
  exact sum_prod_pauliSign (P.zset ∆ Q.zset)

/-- **Orthogonality of the Pauli matrices.**  The trace of `(pauliMatrix P)ᴴ *
pauliMatrix Q` is `2^n` when `P = Q` and `0` otherwise, where `2^n` is the number of
computational-basis strings.

* `P = Q`: every term of the trace sum is `pauliZSign P x * pauliZSign P x = 1`, and
  there are `Fintype.card (BitString n)` of them;
* `P.xset ≠ Q.xset`: the flips never agree, so every term is `0`;
* `P.xset = Q.xset` but `P.zset ≠ Q.zset`: the symmetric difference
  `P.zset ∆ Q.zset` is nonempty, and the sum of the signs factors over qubits with
  one factor `1 - 1 = 0`. -/
theorem trace_conjTranspose_mul_pauliMatrix (P Q : PauliString n) :
    Matrix.trace ((pauliMatrix P)ᴴ * pauliMatrix Q)
      = if P = Q then (Fintype.card (BitString n) : ℂ) else 0 := by
  rw [trace_conjTranspose_mul_pauliMatrix_eq_sum, sum_ite_pauliFlip_eq]
  by_cases hx : P.xset = Q.xset
  · rw [ite_eq_left hx, sum_pauliZSign_mul]
    by_cases hz : P.zset = Q.zset
    · have hPQ : P = Q := by cases P; cases Q; simp_all
      rw [ite_eq_right (by simp [hz]), ite_eq_left hPQ]
    · rw [ite_eq_left (by simpa using hz), ite_eq_right (fun h => hz (by rw [h]))]
  · rw [ite_eq_right hx, ite_eq_right (fun h => hx (by rw [h]))]

/-- **Norm of a Pauli matrix**: the diagonal orthogonality in the `P = Q` case. -/
theorem trace_conjTranspose_mul_pauliMatrix_self (P : PauliString n) :
    Matrix.trace ((pauliMatrix P)ᴴ * pauliMatrix P)
      = (Fintype.card (BitString n) : ℂ) := by
  rw [trace_conjTranspose_mul_pauliMatrix, ite_eq_left rfl]

/-- **Distinct Pauli matrices are trace orthogonal.** -/
theorem trace_conjTranspose_mul_pauliMatrix_of_ne {P Q : PauliString n} (h : P ≠ Q) :
    Matrix.trace ((pauliMatrix P)ᴴ * pauliMatrix Q) = 0 := by
  rw [trace_conjTranspose_mul_pauliMatrix, ite_eq_right h]

/-- **Different `X` parts give zero trace.**  This is the first of the two vanishing
cases, isolated for reuse: if `P.xset ≠ Q.xset`, then no string is fixed by both
flips at once. -/
theorem trace_conjTranspose_mul_pauliMatrix_eq_zero_of_xset_ne
    {P Q : PauliString n} (h : P.xset ≠ Q.xset) :
    Matrix.trace ((pauliMatrix P)ᴴ * pauliMatrix Q) = 0 := by
  rw [trace_conjTranspose_mul_pauliMatrix_eq_sum, sum_ite_pauliFlip_eq, ite_eq_right h]

/-- **Same `X` part, different `Z` part gives zero trace.**  This is the second
vanishing case: with `P.zset ∆ Q.zset ≠ ∅` the sign sum factors over qubits and picks
up a factor `1 - 1 = 0`. -/
theorem trace_conjTranspose_mul_pauliMatrix_eq_zero_of_zset_ne
    {P Q : PauliString n} (hx : P.xset = Q.xset) (hz : P.zset ≠ Q.zset) :
    Matrix.trace ((pauliMatrix P)ᴴ * pauliMatrix Q) = 0 := by
  rw [trace_conjTranspose_mul_pauliMatrix_eq_sum, sum_ite_pauliFlip_eq, ite_eq_left hx,
    sum_pauliZSign_mul, ite_eq_left (by simpa using hz)]

end

end QuantumComplexityTheory.Shallow2DBoundary
