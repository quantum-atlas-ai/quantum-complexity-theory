import QuantumComplexityTheory.Shallow2DBoundary.PauliTrace
import QuantumComplexityTheory.Shallow2DBoundary.RhoMarginal
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

set_option autoImplicit false

/-!

# shallow-2d formalization: expectation factorisation for a product reduced state

This file proves the **product-case expectation factorisation** of the graph-state /
stabilizer line.  It takes the matrix-trace form of the Pauli expectation
(`PauliTrace.pauliExpectation_eq_matrix_trace`) together with the marginal-consistency
layer of `RhoMarginal.lean`, and shows:

> if the reduced state of `ψ` on `A ∪ B` is the Kronecker product `X ⊗ Y` across the
> cut `A | B`, and two Pauli strings `P`, `Q` are supported on `A` and `B`
> respectively, then `⟨ψ| P Q |ψ⟩ = ⟨ψ|P|ψ⟩ · ⟨ψ|Q|ψ⟩`.

The proof route is the one anticipated by `PauliTrace`:

* §1 a Pauli submatrix `pauliSubmatrixOn T R` on an **arbitrary** site set `T`, which
  agrees with `pauliSubmatrix R` when `T = pauliSupport R`;
* §2 the trace formula on a superset of the support,
  `pauliExpectation_eq_matrix_trace_of_subset`:
  `pauliExpectation ψ R = trace (pauliSubmatrixOn T R * rho ψ T)` whenever
  `pauliSupport R ⊆ T`.  This lets all three expectations be read on the **same**
  index set `A ∪ B`;
* §3 support calculus for `pauliMul P Q` when the two supports are disjoint: the
  `X` and `Z` parts of the product are the disjoint unions of the parts of `P` and
  `Q`;
* §4 the **Kronecker compatibility** of the submatrix:
  `(pauliSubmatrixOn (A ∪ B) (pauliMul P Q)).submatrix e.symm e.symm
     = kron (pauliSubmatrixOn A P) (pauliSubmatrixOn B Q)`,
  where `e = unionRhoRowEquiv hA hB hdisj` reindexes assignments on `A ∪ B` as pairs
  of assignments on `A` and `B`.  The two one-sided cases are obtained by specialising
  to the trivial string;
* §5 the **main theorem**
  `pauliExpectation_pauliMul_of_rhoUnionSplit_eq_kron`.

**Boundary.**  This file stops at the factorisation of a Pauli *expectation* in a
product reduced state.  It does **not** define or estimate `t_×`, the minimum weight of
a stabilizer element, the one-sided subgroups `𝔄` / `𝔅`, or any threshold equality, and
it does **not** claim `P9.116` or `P9.118`.  It does **not** treat a general
(entangled) reduced state, and it does not touch any inventory row.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators symmDiff

noncomputable section

variable {n : ℕ}

/-! ## 1. The Pauli submatrix on an arbitrary site set -/

/-- **The Pauli submatrix on a site set `T`.**  Row `a` has a single nonzero entry, in
the column `flipLeft T R a` produced by the `X` part of `R`, and that entry is the `Z`
sign `signLeft T R a`.  For `T = pauliSupport R` this is exactly `pauliSubmatrix R`; for
a larger `T` the matrix simply acts as the identity on the extra sites. -/
def pauliSubmatrixOn (T : Finset (Fin n)) (R : PauliString n) :
    Matrix (↥T → Bool) (↥T → Bool) ℂ :=
  fun a b => if b = flipLeft T R a then signLeft T R a else 0

/-- On the support, `pauliSubmatrixOn` is the submatrix of `PauliTrace.lean`. -/
lemma pauliSubmatrixOn_support (R : PauliString n) :
    pauliSubmatrixOn (pauliSupport R) R = pauliSubmatrix R :=
  rfl

/-- The defining equation of `pauliSubmatrixOn`, as a rewrite rule. -/
@[simp] lemma pauliSubmatrixOn_apply (T : Finset (Fin n)) (R : PauliString n)
    (a b : ↥T → Bool) :
    pauliSubmatrixOn T R a b =
      if b = flipLeft T R a then signLeft T R a else 0 :=
  rfl

/-- A column different from the flipped assignment carries the entry `0`. -/
lemma pauliSubmatrixOn_apply_of_ne (T : Finset (Fin n)) (R : PauliString n)
    {a b : ↥T → Bool} (h : b ≠ flipLeft T R a) :
    pauliSubmatrixOn T R a b = 0 := by
  simp [pauliSubmatrixOn_apply, h]

/-- **The submatrix of the trivial string is the identity.** -/
lemma pauliSubmatrixOn_one (T : Finset (Fin n)) :
    pauliSubmatrixOn T (1 : PauliString n) = 1 := by
  ext a b
  rw [pauliSubmatrixOn_apply, Matrix.one_apply]
  have hflip : flipLeft T (1 : PauliString n) a = a := by
    funext i
    simp [flipLeft]
  have hsign : signLeft T (1 : PauliString n) a = 1 := by
    simp [signLeft]
  rw [hflip, hsign]
  by_cases h : b = a
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h hh.symm)]

/-! ## 2. The expectation as a matrix trace on a superset of the support -/

/-- **The Pauli expectation read through `rho` on a superset `T` of the support.**
Reindexing `pauliExpectation_eq_sum_flip` along `cutSplitEquiv T` splits the sum into an
assignment `a` on `T` and one on its complement; the sign and the flip only see `a`
because `pauliSupport R ⊆ T`, and the inner sum over the complement is the `rho` entry
`rho ψ T (flipLeft T R a) a`.  This is
`PauliExpectationLocal.pauliExpectation_eq_sum_rho` with `pauliSupport R` replaced by any
containing `T`. -/
theorem pauliExpectation_eq_sum_rho_of_subset {ψ : State n} {R : PauliString n}
    {T : Finset (Fin n)} (h : pauliSupport R ⊆ T) :
    pauliExpectation ψ R =
      ∑ a : ↥T → Bool, signLeft T R a * rho ψ T (flipLeft T R a) a := by
  rw [pauliExpectation_eq_sum_flip]
  rw [← Equiv.sum_comp (cutSplitEquiv T)
    (fun x : BitString n => star (ψ x) * pauliSignAt R x * ψ (pauliFlip R x))]
  rw [Fintype.sum_prod_type]
  change ∑ a : ↥T → Bool, ∑ c : ComplAssign T,
      star (ψ (glueBits T a c)) * pauliSignAt R (glueBits T a c)
          * ψ (pauliFlip R (glueBits T a c))
      = ∑ a : ↥T → Bool, signLeft T R a * rho ψ T (flipLeft T R a) a
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hstep : ∀ c : ComplAssign T,
      star (ψ (glueBits T a c)) * pauliSignAt R (glueBits T a c)
          * ψ (pauliFlip R (glueBits T a c))
        = signLeft T R a *
            (star (ψ (glueBits T a c)) * ψ (glueBits T (flipLeft T R a) c)) := by
    intro c
    rw [pauliSignAt_glueBits (fun i hi => h (Finset.mem_union_right _ hi)) a c,
      pauliFlip_glueBits (fun i hi => h (Finset.mem_union_left _ hi)) a c]
    ring
  rw [Finset.sum_congr rfl (fun c _ => hstep c), ← Finset.mul_sum, rho_apply]
  congr 1
  exact Finset.sum_congr rfl (fun c _ => mul_comm _ _)

/-- **The diagonal entries of `pauliSubmatrixOn T R * rho ψ T` collapse.**  Every term in
the matrix product with `b ≠ flipLeft T R a` vanishes, leaving the single summand of the
sum form. -/
theorem pauliSubmatrixOn_mul_rho_apply {n : ℕ} (ψ : State n) (T : Finset (Fin n))
    (R : PauliString n) (a : ↥T → Bool) :
    (pauliSubmatrixOn T R * rho ψ T) a a =
      signLeft T R a * rho ψ T (flipLeft T R a) a := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (flipLeft T R a)]
  · simp [pauliSubmatrixOn_apply]
  · intro b _ hb
    rw [pauliSubmatrixOn_apply_of_ne T R hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The Pauli expectation is the trace of the submatrix times `rho` on any superset of
the support.**  Writing the trace as the diagonal sum and applying
`pauliSubmatrixOn_mul_rho_apply` turns the right-hand side into the right-hand side of
`pauliExpectation_eq_sum_rho_of_subset`. -/
theorem pauliExpectation_eq_matrix_trace_of_subset {ψ : State n} {R : PauliString n}
    {T : Finset (Fin n)} (h : pauliSupport R ⊆ T) :
    pauliExpectation ψ R = Matrix.trace (pauliSubmatrixOn T R * rho ψ T) := by
  rw [pauliExpectation_eq_sum_rho_of_subset h, Matrix.trace]
  exact Finset.sum_congr rfl (fun a _ => (pauliSubmatrixOn_mul_rho_apply ψ T R a).symm)

/-! ## 3. Support calculus for a product of strings with disjoint supports -/

/-- The supports of two strings supported in disjoint regions are disjoint. -/
lemma disjoint_pauliSupport_of_subsets {P Q : PauliString n} {A B : Finset (Fin n)}
    (hPA : pauliSupport P ⊆ A) (hQB : pauliSupport Q ⊆ B) (hdisj : Disjoint A B) :
    Disjoint (pauliSupport P) (pauliSupport Q) :=
  hdisj.mono hPA hQB

/-- On a site of `A`, membership in the `X` part of `pauliMul P Q` is membership in the
`X` part of `P`, provided `Q` is supported in `B` disjoint from `A`. -/
lemma mem_xset_pauliMul_left {P Q : PauliString n} {A B : Finset (Fin n)}
    (hQB : pauliSupport Q ⊆ B) (hdisj : Disjoint A B) {i : Fin n} (hiA : i ∈ A) :
    i ∈ (pauliMul P Q).xset ↔ i ∈ P.xset := by
  have hiQ : i ∉ Q.xset := fun h =>
    Finset.disjoint_left.mp hdisj hiA (hQB (Finset.mem_union_left Q.zset h))
  rw [pauliMul_xset, Finset.mem_symmDiff]
  tauto

/-- On a site of `B`, membership in the `X` part of `pauliMul P Q` is membership in the
`X` part of `Q`, provided `P` is supported in `A` disjoint from `B`. -/
lemma mem_xset_pauliMul_right {P Q : PauliString n} {A B : Finset (Fin n)}
    (hPA : pauliSupport P ⊆ A) (hdisj : Disjoint A B) {i : Fin n} (hiB : i ∈ B) :
    i ∈ (pauliMul P Q).xset ↔ i ∈ Q.xset := by
  have hiP : i ∉ P.xset := fun h =>
    Finset.disjoint_left.mp hdisj (hPA (Finset.mem_union_left P.zset h)) hiB
  rw [pauliMul_xset, Finset.mem_symmDiff]
  tauto

/-- On a site of `A`, membership in the `Z` part of `pauliMul P Q` is membership in the
`Z` part of `P`. -/
lemma mem_zset_pauliMul_left {P Q : PauliString n} {A B : Finset (Fin n)}
    (hQB : pauliSupport Q ⊆ B) (hdisj : Disjoint A B) {i : Fin n} (hiA : i ∈ A) :
    i ∈ (pauliMul P Q).zset ↔ i ∈ P.zset := by
  have hiQ : i ∉ Q.zset := fun h =>
    Finset.disjoint_left.mp hdisj hiA (hQB (Finset.mem_union_right Q.xset h))
  rw [pauliMul_zset, Finset.mem_symmDiff]
  tauto

/-- On a site of `B`, membership in the `Z` part of `pauliMul P Q` is membership in the
`Z` part of `Q`. -/
lemma mem_zset_pauliMul_right {P Q : PauliString n} {A B : Finset (Fin n)}
    (hPA : pauliSupport P ⊆ A) (hdisj : Disjoint A B) {i : Fin n} (hiB : i ∈ B) :
    i ∈ (pauliMul P Q).zset ↔ i ∈ Q.zset := by
  have hiP : i ∉ P.zset := fun h =>
    Finset.disjoint_left.mp hdisj (hPA (Finset.mem_union_right P.xset h)) hiB
  rw [pauliMul_zset, Finset.mem_symmDiff]
  tauto

/-- With disjoint supports, the `Z` part of the product is the union of the `Z` parts. -/
lemma pauliMul_zset_eq_union_of_disjoint {P Q : PauliString n}
    (h : Disjoint (pauliSupport P) (pauliSupport Q)) :
    (pauliMul P Q).zset = P.zset ∪ Q.zset := by
  rw [pauliMul_zset, Finset.symmDiff_eq_union]
  exact h.mono Finset.subset_union_right Finset.subset_union_right

/-! ## 4. Kronecker compatibility of the reindexed submatrix -/

/-- Applying the reindexing on a site of `A`, with the membership proof in `A ∪ B`
supplied explicitly. -/
private lemma unionRhoRowEquiv_symm_apply_left {S A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B)
    (p : ↥A → Bool) (k : ↥B → Bool) {i : Fin n} (hiA : i ∈ A) (hiAB : i ∈ A ∪ B) :
    (unionRhoRowEquiv hA hB hdisj).symm (p, k) ⟨i, hiAB⟩ = p ⟨i, hiA⟩ := by
  have h : (⟨i, hiAB⟩ : ↥(A ∪ B)) = ⟨i, Finset.mem_union_left B hiA⟩ := Subtype.ext rfl
  rw [h, unionRhoRowEquiv_symm_left hA hB hdisj p k hiA]

/-- Applying the reindexing on a site of `B`, with the membership proof in `A ∪ B`
supplied explicitly. -/
private lemma unionRhoRowEquiv_symm_apply_right {S A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B)
    (p : ↥A → Bool) (k : ↥B → Bool) {i : Fin n} (hiB : i ∈ B) (hiAB : i ∈ A ∪ B) :
    (unionRhoRowEquiv hA hB hdisj).symm (p, k) ⟨i, hiAB⟩ = k ⟨i, hiB⟩ := by
  have h : (⟨i, hiAB⟩ : ↥(A ∪ B)) = ⟨i, Finset.mem_union_right A hiB⟩ := Subtype.ext rfl
  rw [h, unionRhoRowEquiv_symm_right hA hB hdisj p k hiB]

/-- **The flip of the product splits across the two sides.**  Reindexing an assignment
`p` on `A` and `k` on `B` and applying the flip of `pauliMul P Q` corresponds exactly to
flipping `p` with `P` and `k` with `Q`.  The two directions of the equivalence are both
needed: the forward one to read the defining `if` of the submatrix, the backward one to
identify the column. -/
lemma unionRhoRowEquiv_symm_eq_flipLeft_pauliMul_iff {S A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B)
    {P Q : PauliString n} (hPA : pauliSupport P ⊆ A) (hQB : pauliSupport Q ⊆ B)
    (p p' : ↥A → Bool) (k k' : ↥B → Bool) :
    (unionRhoRowEquiv hA hB hdisj).symm (p', k') =
        flipLeft (A ∪ B) (pauliMul P Q) ((unionRhoRowEquiv hA hB hdisj).symm (p, k))
      ↔ p' = flipLeft A P p ∧ k' = flipLeft B Q k := by
  constructor
  · intro h
    have hp : p' = flipLeft A P p := by
      funext i
      have hv := congrFun h ⟨(i : Fin n), Finset.mem_union_left B i.2⟩
      rw [unionRhoRowEquiv_symm_left hA hB hdisj p' k' i.2] at hv
      simp only [flipLeft, unionRhoRowEquiv_symm_left hA hB hdisj p k i.2,
        mem_xset_pauliMul_left hQB hdisj i.2] at hv
      simpa [flipLeft] using hv
    have hk : k' = flipLeft B Q k := by
      funext i
      have hv := congrFun h ⟨(i : Fin n), Finset.mem_union_right A i.2⟩
      rw [unionRhoRowEquiv_symm_right hA hB hdisj p' k' i.2] at hv
      simp only [flipLeft, unionRhoRowEquiv_symm_right hA hB hdisj p k i.2,
        mem_xset_pauliMul_right hPA hdisj i.2] at hv
      simpa [flipLeft] using hv
    exact ⟨hp, hk⟩
  · rintro ⟨hp, hk⟩
    funext j
    obtain ⟨i, hiAB⟩ := j
    by_cases hiA : i ∈ A
    · rw [unionRhoRowEquiv_symm_apply_left hA hB hdisj p' k' hiA hiAB, hp]
      simp only [flipLeft, unionRhoRowEquiv_symm_apply_left hA hB hdisj p k hiA hiAB,
        mem_xset_pauliMul_left hQB hdisj hiA]
    · have hiB : i ∈ B := by
        rcases Finset.mem_union.mp hiAB with h | h
        · exact absurd h hiA
        · exact h
      rw [unionRhoRowEquiv_symm_apply_right hA hB hdisj p' k' hiB hiAB, hk]
      simp only [flipLeft, unionRhoRowEquiv_symm_apply_right hA hB hdisj p k hiB hiAB,
        mem_xset_pauliMul_right hPA hdisj hiB]

/-- **The `Z` sign of the product is the product of the two one-sided signs.**  Because
the `Z` parts are contained in the disjoint sets `A` and `B`, the filter of the union
splits into the two filters and the cardinalities add. -/
lemma signLeft_pauliMul_union {S A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B)
    {P Q : PauliString n} (hPA : pauliSupport P ⊆ A) (hQB : pauliSupport Q ⊆ B)
    (p : ↥A → Bool) (k : ↥B → Bool) :
    signLeft (A ∪ B) (pauliMul P Q)
        ((unionRhoRowEquiv hA hB hdisj).symm (p, k)) =
      signLeft A P p * signLeft B Q k := by
  have hdPQ : Disjoint (pauliSupport P) (pauliSupport Q) :=
    disjoint_pauliSupport_of_subsets hPA hQB hdisj
  have hz : (pauliMul P Q).zset = P.zset ∪ Q.zset :=
    pauliMul_zset_eq_union_of_disjoint hdPQ
  have hPf : P.zset.filter (fun i => extendLeft (A ∪ B)
        ((unionRhoRowEquiv hA hB hdisj).symm (p, k)) i = true)
      = P.zset.filter (fun i => extendLeft A p i = true) := by
    apply Finset.filter_congr
    intro i hi
    have hiA : i ∈ A := hPA (Finset.mem_union_right P.xset hi)
    have h1 : extendLeft (A ∪ B) ((unionRhoRowEquiv hA hB hdisj).symm (p, k)) i =
        (unionRhoRowEquiv hA hB hdisj).symm (p, k)
          ⟨i, Finset.mem_union_left B hiA⟩ := by
      simp [extendLeft, glueBits, Finset.mem_union_left B hiA]
    rw [h1, unionRhoRowEquiv_symm_left hA hB hdisj p k hiA]
    simp [extendLeft, glueBits, hiA]
  have hQf : Q.zset.filter (fun i => extendLeft (A ∪ B)
        ((unionRhoRowEquiv hA hB hdisj).symm (p, k)) i = true)
      = Q.zset.filter (fun i => extendLeft B k i = true) := by
    apply Finset.filter_congr
    intro i hi
    have hiB : i ∈ B := hQB (Finset.mem_union_right Q.xset hi)
    have h1 : extendLeft (A ∪ B) ((unionRhoRowEquiv hA hB hdisj).symm (p, k)) i =
        (unionRhoRowEquiv hA hB hdisj).symm (p, k)
          ⟨i, Finset.mem_union_right A hiB⟩ := by
      simp [extendLeft, glueBits, Finset.mem_union_right A hiB]
    rw [h1, unionRhoRowEquiv_symm_right hA hB hdisj p k hiB]
    simp [extendLeft, glueBits, hiB]
  have hdisjFilter : Disjoint
      (P.zset.filter (fun i => extendLeft A p i = true))
      (Q.zset.filter (fun i => extendLeft B k i = true)) :=
    (hdPQ.mono Finset.subset_union_right Finset.subset_union_right).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  simp only [signLeft, hz]
  rw [Finset.filter_union, hPf, hQf, Finset.card_union_of_disjoint hdisjFilter, pow_add]

/-- **Kronecker compatibility of the Pauli submatrix.**  For two strings with disjoint
supports contained in `A` and `B`, the submatrix of the product on `A ∪ B`, reindexed by
`unionRhoRowEquiv`, is the Kronecker product of the two one-sided submatrices.  The proof
is entrywise: the `if` of the definition is matched across the reindexing by
`unionRhoRowEquiv_symm_eq_flipLeft_pauliMul_iff`, and the sign factors by
`signLeft_pauliMul_union`. -/
theorem pauliSubmatrixOn_union_submatrix_eq_kron {S A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B)
    {P Q : PauliString n} (hPA : pauliSupport P ⊆ A) (hQB : pauliSupport Q ⊆ B) :
    (pauliSubmatrixOn (A ∪ B) (pauliMul P Q)).submatrix
        (unionRhoRowEquiv hA hB hdisj).symm (unionRhoRowEquiv hA hB hdisj).symm =
      kron (pauliSubmatrixOn A P) (pauliSubmatrixOn B Q) := by
  ext x y
  obtain ⟨p, k⟩ := x
  obtain ⟨p', k'⟩ := y
  have hiff :=
    unionRhoRowEquiv_symm_eq_flipLeft_pauliMul_iff hA hB hdisj hPA hQB p p' k k'
  have hsign := signLeft_pauliMul_union hA hB hdisj hPA hQB p k
  simp only [Matrix.submatrix_apply, kron_apply, pauliSubmatrixOn]
  by_cases hp : p' = flipLeft A P p <;> by_cases hk : k' = flipLeft B Q k
  · rw [ite_eq_left (hiff.mpr ⟨hp, hk⟩), ite_eq_left hp, ite_eq_left hk, hsign]
  · rw [ite_eq_right (fun h => hk (hiff.mp h).2), ite_eq_left hp, ite_eq_right hk, mul_zero]
  · rw [ite_eq_right (fun h => hp (hiff.mp h).1), ite_eq_right hp, ite_eq_left hk, zero_mul]
  · rw [ite_eq_right (fun h => hp (hiff.mp h).1), ite_eq_right hp, ite_eq_right hk, mul_zero]

/-- **The one-sided specialisation.**  A string supported in `A` has submatrix
`kron (pauliSubmatrixOn A P) 1` on `A ∪ B`. -/
lemma pauliSubmatrixOn_union_submatrix_eq_kron_one {S A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B)
    {P : PauliString n} (hPA : pauliSupport P ⊆ A) :
    (pauliSubmatrixOn (A ∪ B) P).submatrix
        (unionRhoRowEquiv hA hB hdisj).symm (unionRhoRowEquiv hA hB hdisj).symm =
      kron (pauliSubmatrixOn A P) (1 : Matrix (↥B → Bool) (↥B → Bool) ℂ) := by
  have h1B : pauliSupport (1 : PauliString n) ⊆ B := by
    rw [pauliSupport_one]
    exact Finset.empty_subset B
  have h := pauliSubmatrixOn_union_submatrix_eq_kron hA hB hdisj (P := P) (Q := 1) hPA h1B
  rwa [show pauliMul P (1 : PauliString n) = P from pauliMul_one P,
    pauliSubmatrixOn_one] at h

/-- The mirror one-sided specialisation: a string supported in `B` has submatrix
`kron 1 (pauliSubmatrixOn B Q)` on `A ∪ B`. -/
lemma pauliSubmatrixOn_union_submatrix_eq_one_kron {S A B : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B)
    {Q : PauliString n} (hQB : pauliSupport Q ⊆ B) :
    (pauliSubmatrixOn (A ∪ B) Q).submatrix
        (unionRhoRowEquiv hA hB hdisj).symm (unionRhoRowEquiv hA hB hdisj).symm =
      kron (1 : Matrix (↥A → Bool) (↥A → Bool) ℂ) (pauliSubmatrixOn B Q) := by
  have h1A : pauliSupport (1 : PauliString n) ⊆ A := by
    rw [pauliSupport_one]
    exact Finset.empty_subset A
  have h := pauliSubmatrixOn_union_submatrix_eq_kron hA hB hdisj (P := 1) (Q := Q) h1A hQB
  rwa [show pauliMul (1 : PauliString n) Q = Q from one_pauliMul Q,
    pauliSubmatrixOn_one] at h

/-! ## 5. Trace algebra for Kronecker products -/

/-- **Trace of a product of Kronecker products.**  `trace ((M₁ ⊗ M₂) (N₁ ⊗ N₂))` is the
product of the two traces `trace (M₁ N₁)` and `trace (M₂ N₂)`, by
`Matrix.mul_kronecker_mul` and `trace_kron`. -/
theorem trace_kron_mul_kron {α β : Type*} [Fintype α] [Fintype β]
    (M₁ N₁ : Matrix α α ℂ) (M₂ N₂ : Matrix β β ℂ) :
    Matrix.trace (kron M₁ M₂ * kron N₁ N₂) =
      Matrix.trace (M₁ * N₁) * Matrix.trace (M₂ * N₂) := by
  rw [show kron M₁ M₂ * kron N₁ N₂ = kron (M₁ * N₁) (M₂ * N₂) from by
    rw [kron_eq_kronecker M₁ M₂, kron_eq_kronecker N₁ N₂,
      kron_eq_kronecker (M₁ * N₁) (M₂ * N₂)]
    exact (Matrix.mul_kronecker_mul M₁ N₁ M₂ N₂).symm]
  rw [trace_kron]

/-! ## 6. The main theorem: expectation factorisation -/

/-- **Expectation factorisation in a product reduced state.**  Let `A ⊆ S`,
`B ⊆ Sᶜ` with `Disjoint A B`, and suppose the reduced state of `ψ` on `A ∪ B` is the
Kronecker product `X ⊗ Y` across the cut `A | B` (as witnessed by
`rhoUnionSplit ψ S A B hA hB hdisj = kron X Y`).  If `P` and `Q` are Pauli strings
supported in `A` and `B` respectively, then the expectation of the product is the
product of the expectations:
`⟨ψ| P Q |ψ⟩ = ⟨ψ|P|ψ⟩ · ⟨ψ|Q|ψ⟩`.

All three expectations are read on the common index set `A ∪ B` by
`pauliExpectation_eq_matrix_trace_of_subset`; the reindexed submatrices become
`kron M_P 1`, `kron 1 M_Q` and `kron M_P M_Q`, and the trace of a product of Kronecker
products is the product of the two traces.  The total mass `trace (kron X Y) = 1`
(equal to `trace ρ_{A ∪ B}` by `htrace`) is exactly `trace X * trace Y`, which closes
the computation. -/
theorem pauliExpectation_pauliMul_of_rhoUnionSplit_eq_kron {ψ : State n}
    {S A B : Finset (Fin n)} (hA : A ⊆ S) (hB : B ⊆ complFinset S)
    (hdisj : Disjoint A B) (P Q : PauliString n) (hPA : pauliSupport P ⊆ A)
    (hQB : pauliSupport Q ⊆ B)
    (X : Matrix (↥A → Bool) (↥A → Bool) ℂ)
    (Y : Matrix (↥B → Bool) (↥B → Bool) ℂ)
    (hX : rhoUnionSplit ψ S A B hA hB hdisj = kron X Y)
    (htrace : Matrix.trace (rho ψ (A ∪ B)) = 1) :
    pauliExpectation ψ (pauliMul P Q) =
      pauliExpectation ψ P * pauliExpectation ψ Q := by
  classical
  have hPX : pauliSupport P ⊆ A ∪ B := hPA.trans Finset.subset_union_left
  have hQX : pauliSupport Q ⊆ A ∪ B := hQB.trans Finset.subset_union_right
  have hPQX : pauliSupport (pauliMul P Q) ⊆ A ∪ B :=
    (pauliSupport_pauliMul_subset P Q).trans (Finset.union_subset hPX hQX)
  -- The reduced state reindexed across the cut is the assumed Kronecker product.
  have hrho : (rho ψ (A ∪ B)).submatrix
      (unionRhoRowEquiv hA hB hdisj).symm (unionRhoRowEquiv hA hB hdisj).symm =
      kron X Y := by
    change rhoUnionSplit ψ S A B hA hB hdisj = kron X Y
    exact hX
  -- Reading an expectation on `A ∪ B` and reindexing the trace.
  have hreindex : ∀ (R : PauliString n), pauliSupport R ⊆ A ∪ B →
      pauliExpectation ψ R = Matrix.trace
        ((pauliSubmatrixOn (A ∪ B) R).submatrix
            (unionRhoRowEquiv hA hB hdisj).symm (unionRhoRowEquiv hA hB hdisj).symm *
          (rho ψ (A ∪ B)).submatrix
            (unionRhoRowEquiv hA hB hdisj).symm (unionRhoRowEquiv hA hB hdisj).symm) := by
    intro R hR
    rw [pauliExpectation_eq_matrix_trace_of_subset hR]
    rw [← trace_submatrix_equiv (pauliSubmatrixOn (A ∪ B) R * rho ψ (A ∪ B))
      (unionRhoRowEquiv hA hB hdisj)]
    rw [Matrix.submatrix_mul _ _ _ _ _ (unionRhoRowEquiv hA hB hdisj).symm.bijective]
  have hPrew := hreindex P hPX
  have hQrew := hreindex Q hQX
  have hPQrew := hreindex (pauliMul P Q) hPQX
  -- The three reindexed submatrices are Kronecker products.
  have hPsub := pauliSubmatrixOn_union_submatrix_eq_kron_one hA hB hdisj hPA
  have hQsub := pauliSubmatrixOn_union_submatrix_eq_one_kron hA hB hdisj hQB
  have hPQsub := pauliSubmatrixOn_union_submatrix_eq_kron hA hB hdisj hPA hQB
  -- The total mass of the product is one.
  have hkron_trace : Matrix.trace (kron X Y) = Matrix.trace (rho ψ (A ∪ B)) := by
    rw [← hrho]
    exact trace_submatrix_equiv (rho ψ (A ∪ B)) (unionRhoRowEquiv hA hB hdisj)
  have htrXY : Matrix.trace X * Matrix.trace Y = 1 := by
    rw [← trace_kron X Y, hkron_trace, htrace]
  -- Evaluate each of the three expectations.
  have hPfinal : pauliExpectation ψ P =
      Matrix.trace (pauliSubmatrixOn A P * X) * Matrix.trace Y := by
    rw [hPrew, hPsub, hrho, trace_kron_mul_kron]
    simp
  have hQfinal : pauliExpectation ψ Q =
      Matrix.trace X * Matrix.trace (pauliSubmatrixOn B Q * Y) := by
    rw [hQrew, hQsub, hrho, trace_kron_mul_kron]
    simp
  have hPQfinal : pauliExpectation ψ (pauliMul P Q) =
      Matrix.trace (pauliSubmatrixOn A P * X) *
        Matrix.trace (pauliSubmatrixOn B Q * Y) := by
    rw [hPQrew, hPQsub, hrho, trace_kron_mul_kron]
  rw [hPQfinal, hPfinal, hQfinal]
  rw [show (Matrix.trace (pauliSubmatrixOn A P * X) * Matrix.trace Y) *
        (Matrix.trace X * Matrix.trace (pauliSubmatrixOn B Q * Y))
      = (Matrix.trace (pauliSubmatrixOn A P * X) *
          Matrix.trace (pauliSubmatrixOn B Q * Y)) *
          (Matrix.trace X * Matrix.trace Y) from by ring,
    htrXY, mul_one]

end

end QuantumComplexityTheory.Shallow2DBoundary
