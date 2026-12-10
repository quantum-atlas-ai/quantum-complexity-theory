import QuantumComplexityTheory.Shallow2DBoundary.PauliBasisOn
import QuantumComplexityTheory.Shallow2DBoundary.StabilizerCorrWitness

set_option autoImplicit false

/-!

# shallow-2d formalization: products of Pauli matrices on two disjoint blocks span

This file supplies the **product-spanning half** of the key step towards `P9.116`
recorded in the shallow-2d workspace.  The target statement has two parts:

1. every Pauli string on the register restricts to two strings on disjoint blocks
   `A` and `B`, and the two restrictions multiply back to the restriction on `A ∪ B`;
2. the Kronecker products of the Pauli matrices on `A` and on `B`, taken over all
   pairs of Pauli strings, span the whole matrix space of the pair of blocks (and,
   after reindexing the pair as the union, the matrix space of `A ∪ B`).

The restriction `pauliRestrict` and its basic API already live in
`StabilizerCorrWitness.lean`; this file **reuses** that definition instead of
introducing a second copy, so that the two files speak about the same object.

## Contents

* §1 `inter_symmDiff_inter_eq_inter_union` and
  `pauliMul_pauliRestrict_union`: for `Disjoint A B`,
  `pauliMul (pauliRestrict P A) (pauliRestrict P B) = pauliRestrict P (A ∪ B)`;
* §2 `pauliProductFamily A B`: the family
  `(P_A, P_B) ↦ pauliMatrixOn P_A ⊗ pauliMatrixOn P_B` on the product of the two
  assignment spaces, together with its conjugate transpose;
* §3 `trace_conjTranspose_mul_pauliProductFamily`: trace orthogonality of the
  product family, inherited from the orthogonality of the two site-set Pauli bases;
* §4 the cardinality/dimension count: the index type of the product family has the
  same cardinality as the dimension of the target matrix space;
* §5 `linearIndependent_pauliProductFamily` and `span_pauliProducts_eq_top`: the
  product family is linearly independent and therefore spans the matrix space on the
  pair of blocks;
* §6 `span_pauliProducts_union_eq_top`: after reindexing the pair `(A, B)` as the
  union `A ∪ B` via `ThreeBlock.unionAssignEquiv`, the same family spans the matrix
  space on `A ∪ B`;
* §7 `trace_kron_product`: the trace of a Kronecker product factors.

**Boundary.**  This file only proves the **product-spanning** statement and the
factorisation of a Pauli string into its two block restrictions.  It does **not**
derive the expectation factorisation from spanning, does **not** define or estimate
`t_×`, the minimum weight of a stabilizer element, the subgroups `𝔄` / `𝔅`, or any
threshold equality, and does **not** claim any of `P9.116`, `P9.117`, `P9.118`,
`P9.141`.  It does not modify any existing module.
-/

open scoped Matrix symmDiff
open Classical

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

variable {n : ℕ}

/-! ## 1. Restriction and the product decomposition -/

/-- **The symmetric difference of two intersections is the intersection with the union**,
provided the two sets are disjoint.  This is the set-level content of
`pauliMul_pauliRestrict_union`: the `X` (and `Z`) parts of the two restrictions
overlap only where `A` and `B` do. -/
theorem inter_symmDiff_inter_eq_inter_union {α : Type*} [DecidableEq α]
    (a A B : Finset α) (h : Disjoint A B) :
    (a ∩ A) ∆ (a ∩ B) = a ∩ (A ∪ B) := by
  ext i
  simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_union]
  have hi : i ∈ A → i ∉ B := fun hA => Finset.disjoint_left.mp h hA
  tauto

/-- **Multiplying the two restrictions of a Pauli string recovers the restriction to
the union.**  The `X` and `Z` parts combine by symmetric difference, and on disjoint
regions the symmetric difference of the two intersections is the intersection with the
union. -/
theorem pauliMul_pauliRestrict_union {n : ℕ} {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (P : PauliString n) :
    pauliMul (pauliRestrict P A) (pauliRestrict P B) = pauliRestrict P (A ∪ B) := by
  obtain ⟨px, pz⟩ := P
  simp only [pauliRestrict, pauliMul, inter_symmDiff_inter_eq_inter_union _ _ _ hdisj]

/-! ## 2. The family of products of Pauli matrices on two disjoint blocks -/

/-- **The family of Kronecker products of Pauli matrices on `A` and on `B`.**
Both factors are the site-set Pauli matrices `pauliMatrixOn`, indexed by all Pauli
strings of the respective block size.  The result is indexed by the product of the
two assignment spaces, which is the matrix space of the ordered pair of blocks. -/
def pauliProductFamily (A B : Finset (Fin n)) :
    PauliString (Fintype.card ↥A) × PauliString (Fintype.card ↥B) →
      Matrix ((↥A → Bool) × (↥B → Bool)) ((↥A → Bool) × (↥B → Bool)) ℂ :=
  fun p => kron (pauliMatrixOn (ι := ↥A) p.1) (pauliMatrixOn (ι := ↥B) p.2)

/-- The conjugate transpose of a product is the product of the conjugate transposes. -/
theorem conjTranspose_pauliProductFamily (A B : Finset (Fin n))
    (p : PauliString (Fintype.card ↥A) × PauliString (Fintype.card ↥B)) :
    (pauliProductFamily A B p)ᴴ =
      kron (pauliMatrixOn (ι := ↥A) p.1)ᴴ (pauliMatrixOn (ι := ↥B) p.2)ᴴ := by
  rw [pauliProductFamily, kron_eq_kronecker, kron_eq_kronecker]
  exact Matrix.conjTranspose_kronecker _ _

/-! ## 3. Trace orthogonality of the product family -/

private theorem trace_pauli_with_enumeration {ι : Type*} [Fintype ι]
    (enumeration : Fintype (ι → Bool)) (P Q : PauliString (Fintype.card ι)) :
    letI := enumeration
    Matrix.trace ((pauliMatrixOn P)ᴴ * pauliMatrixOn Q) =
      if P = Q then (Fintype.card (ι → Bool) : ℂ) else 0 := by
  have h : enumeration = Pi.instFintype (β := fun _ : ι => Bool) := Subsingleton.elim _ _
  rw [h]
  exact trace_conjTranspose_mul_pauliMatrixOn P Q

/-- **Trace orthogonality of the product family.**  The product family inherits the
trace orthogonality of the two site-set Pauli bases: the trace of a product of
Kronecker products is the product of the two traces, and each factor is diagonal in
the Pauli index. -/
theorem trace_conjTranspose_mul_pauliProductFamily (A B : Finset (Fin n))
    (p q : PauliString (Fintype.card ↥A) × PauliString (Fintype.card ↥B)) :
    Matrix.trace ((pauliProductFamily A B p)ᴴ * pauliProductFamily A B q) =
      if p = q then
        ((Fintype.card (↥A → Bool) : ℂ) * (Fintype.card (↥B → Bool) : ℂ))
      else 0 := by
  rw [conjTranspose_pauliProductFamily, pauliProductFamily, trace_kron_mul_kron]
  calc
    _ = (if p.1 = q.1 then (Fintype.card (↥A → Bool) : ℂ) else 0) *
        (if p.2 = q.2 then (Fintype.card (↥B → Bool) : ℂ) else 0) := by
      exact congrArg₂ (· * ·)
        (trace_pauli_with_enumeration _ p.1 q.1) (trace_pauli_with_enumeration _ p.2 q.2)
    _ = _ := by
      by_cases h : p = q
      · rw [ite_eq_left h, ite_eq_left (congrArg Prod.fst h),
          ite_eq_left (congrArg Prod.snd h)]
      · rw [ite_eq_right h]
        by_cases h1 : p.1 = q.1
        · have h2 : p.2 ≠ q.2 := fun hh => h (Prod.ext h1 hh)
          rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]

/-! ## 4. Cardinality and dimension -/

/-- The dimension of the matrix space on a product index type. -/
theorem finrank_matrix_prod {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] :
    Module.finrank ℂ (Matrix (α × β) (α × β) ℂ)
      = Fintype.card α ^ 2 * Fintype.card β ^ 2 := by
  rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod]
  ring

/-- **The index type of the product family has the dimension of the target matrix
space.**  Both sides count the same number of independent matrix entries: `2^{2|A|}`,
`2^{2|B|}` Pauli strings and `2^{|A|}`, `2^{|B|}` bit strings per block. -/
theorem card_pauliProductFamily (A B : Finset (Fin n)) :
    Fintype.card (PauliString (Fintype.card ↥A) × PauliString (Fintype.card ↥B))
      = Module.finrank ℂ
          (Matrix ((↥A → Bool) × (↥B → Bool)) ((↥A → Bool) × (↥B → Bool)) ℂ) := by
  have hpow : ∀ a : ℕ, 2 ^ (2 * a) = (2 ^ a) ^ 2 := by
    intro a
    rw [mul_comm, pow_mul]
  rw [Fintype.card_prod, card_pauliString, card_pauliString, finrank_matrix_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_bool]
  rw [hpow (Fintype.card ↥A), hpow (Fintype.card ↥B)]

/-! ## 5. Linear independence and spanning -/

/-- **The product family is linearly independent.**  Applying the trace pairing against
a fixed product collapses the combination to a single coefficient times the nonzero
factor `card (↥A → Bool) * card (↥B → Bool)`. -/
theorem linearIndependent_pauliProductFamily (A B : Finset (Fin n)) :
    LinearIndependent ℂ (pauliProductFamily A B) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  have h := congrArg
    (fun M => Matrix.trace ((pauliProductFamily A B q)ᴴ * M)) hc
  rw [Matrix.mul_zero, Matrix.trace_zero] at h
  have hterm : ∀ p, Matrix.trace
        ((pauliProductFamily A B q)ᴴ * (c p • pauliProductFamily A B p)) =
      c p * Matrix.trace ((pauliProductFamily A B q)ᴴ * pauliProductFamily A B p) := by
    intro p
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.mul_sum, Matrix.trace_sum] at h
  rw [Finset.sum_congr rfl (fun p _ => hterm p)] at h
  have hsingle : (∑ p, c p *
        Matrix.trace ((pauliProductFamily A B q)ᴴ * pauliProductFamily A B p)) =
      c q * ((Fintype.card (↥A → Bool) : ℂ) *
        (Fintype.card (↥B → Bool) : ℂ)) := by
    rw [Finset.sum_eq_single q]
    · rw [trace_conjTranspose_mul_pauliProductFamily, ite_eq_left rfl]
    · intro p _ hpq
      rw [trace_conjTranspose_mul_pauliProductFamily,
        ite_eq_right (fun hqp => hpq hqp.symm), mul_zero]
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  rw [hsingle] at h
  have hcardA : (Fintype.card (↥A → Bool) : ℂ) ≠ 0 := by
    rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_ne_zero _ (by norm_num)
  have hcardB : (Fintype.card (↥B → Bool) : ℂ) ≠ 0 := by
    rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero hcardA hcardB)

/-- **The product family spans the matrix space on the pair of blocks.**  Linear
independence plus the cardinality count of §4. -/
theorem span_pauliProducts_eq_top (A B : Finset (Fin n)) :
    Submodule.span ℂ (Set.range (pauliProductFamily A B)) = ⊤ := by
  refine LinearIndependent.span_eq_top_of_card_eq_finrank'
    (linearIndependent_pauliProductFamily A B) ?_
  exact card_pauliProductFamily A B

/-! ## 6. The same family on the union of the two blocks -/

/-- **The product family spans the matrix space on `A ∪ B`** after reindexing the
pair of blocks as the union.  This is `span_pauliProducts_eq_top` transported along the
linear equivalence `Matrix.reindex` of the assignment splitting
`ThreeBlock.unionAssignEquiv`. -/
theorem span_pauliProducts_union_eq_top {n : ℕ} {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) :
    Submodule.span ℂ (Set.range (fun p :
        PauliString (Fintype.card ↥A) × PauliString (Fintype.card ↥B) =>
      (pauliProductFamily A B p).submatrix (unionAssignEquiv hdisj)
        (unionAssignEquiv hdisj))) = ⊤ := by
  let e : ((↥A → Bool) × (↥B → Bool)) ≃ (↥(A ∪ B) → Bool) :=
    (unionAssignEquiv hdisj).symm
  let f : Matrix ((↥A → Bool) × (↥B → Bool)) ((↥A → Bool) × (↥B → Bool)) ℂ →ₗ[ℂ]
      Matrix (↥(A ∪ B) → Bool) (↥(A ∪ B) → Bool) ℂ :=
    (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap
  have hf : Function.Surjective f := (Matrix.reindexLinearEquiv ℂ ℂ e e).surjective
  have hmap := Submodule.map_span f (Set.range (pauliProductFamily A B))
  rw [span_pauliProducts_eq_top A B, Submodule.map_top,
    LinearMap.range_eq_top.mpr hf] at hmap
  have himage : f '' Set.range (pauliProductFamily A B) =
      Set.range (fun p : PauliString (Fintype.card ↥A) × PauliString (Fintype.card ↥B) =>
        (pauliProductFamily A B p).submatrix e.symm e.symm) := by
    ext M
    constructor
    · rintro ⟨M', ⟨p, rfl⟩, rfl⟩
      exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨pauliProductFamily A B p, ⟨p, rfl⟩, rfl⟩
  rw [himage] at hmap
  exact hmap.symm

/-! ## 7. Trace factorisation -/

/-- **The trace of a Kronecker product factors.**  This is the trace factorisation
behind the orthogonality statement, isolated as a reusable identity. -/
theorem trace_kron_product {α γ : Type*} [Fintype α] [Fintype γ]
    (M₁ : Matrix α α ℂ) (M₂ : Matrix γ γ ℂ) :
    Matrix.trace (kron M₁ M₂) = Matrix.trace M₁ * Matrix.trace M₂ := by
  rw [trace_kron]

end

end QuantumComplexityTheory.Shallow2DBoundary
