import QuantumComplexityTheory.Shallow2DBoundary.GraphPauliInner
import QuantumComplexityTheory.Shallow2DBoundary.GraphPauliWeight

/-!

# shallow-2d formalization: Pauli strings without `X`/`Z` overlap are self-adjoint

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It continues `GraphPauli.lean` (`PauliString`,
`pauliApply`, `pauliFlip`), `GraphPauliInner.lean` (inner-product calculus of a Pauli
action, the real `Z` sign, the flip equivalence) and `GraphPauliWeight.lean` (the
neighbour set `N_G(i)` and the two components of `stabilizerPauli G i`).  Here we
isolate the condition that makes a Pauli string **Hermitian**, and prove that its
action is self-adjoint for the bilinear form of `Basic.lean`.

* §1 the condition `IsHermitianPauli P` (`Disjoint P.xset P.zset`) and the explicit
  `Z` sign `pauliZSign P x = (-1)^{|zset ∩ {x = 1}|}`, with
  `pauliApply P ψ x = pauliZSign P x * ψ (pauliFlip P x)` and the reality
  `star (pauliZSign P x) = pauliZSign P x`;
* §2 flip invariance of the sign: under `Disjoint P.xset P.zset` the flip changes no
  bit of `zset`, so `pauliZSign P (pauliFlip P x) = pauliZSign P x`;
* §3 self-adjointness of the action,
  `dotProduct (pauliApply P ψ) φ = dotProduct ψ (pauliApply P φ)` for the
  (conjugate-free) `dotProduct` of `Basic.lean`, and the Hilbert-inner-product
  companion `star (pauliApply P ψ) ⬝ᵥ φ = star ψ ⬝ᵥ pauliApply P φ`.  Both proofs
  reindex by the flip equivalence `pauliFlipEquiv P` and then apply §2;
* §4 the generator `stabilizerPauli G i` satisfies the condition:
  `IsHermitianPauli (stabilizerPauli G i)` when `G` is simple at `i`, because its
  `X` part is `{i}` and its `Z` part is `neighborSet G i`, which does not contain
  `i`; hence the generator's Pauli action is self-adjoint as well.

**Scope.**  This is a **self-adjointness** layer only.  It contains no
anticommutation statement for two Pauli strings, no statement that the expectation off
the stabiliser group vanishes, no matrix representation of `pauliApply`, no stabiliser
group, no minimum weight and no `t_×`.  It does not claim any of `P9.116`, `P9.117`,
`P9.118`, `P9.141`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open Matrix
open scoped Matrix

/-! ## 1. The Hermitian condition and the explicit `Z` sign -/

/-- **A Pauli string is Hermitian** when no qubit carries both an `X` and a `Z`
factor.  Since `PauliString` stores no global `±1`/`±i` scalar and every qubit then
carries at most one of `X`, `Z`, the action is a genuine Hermitian Pauli operator. -/
def IsHermitianPauli {n : ℕ} (P : PauliString n) : Prop :=
  Disjoint P.xset P.zset

/-- The Hermitian condition in pointwise form: a qubit in the `X` part is not in the
`Z` part. -/
lemma isHermitianPauli_iff_forall {n : ℕ} (P : PauliString n) :
    IsHermitianPauli P ↔ ∀ i, i ∈ P.xset → i ∉ P.zset :=
  Finset.disjoint_left

/-- **The `Z` sign of a Pauli string at a basis string**, written as an explicit
function: `(-1)` to the number of `zset` qubits that are `1` in `x`.  This is exactly
the scalar appearing in `pauliApply`. -/
def pauliZSign {n : ℕ} (P : PauliString n) (x : BitString n) : ℂ :=
  (-1 : ℂ) ^ (P.zset.filter (fun i => x i = true)).card

/-- The `Z` sign is the product of the single-qubit signs over `zset`. -/
lemma pauliZSign_eq_prod {n : ℕ} (P : PauliString n) (x : BitString n) :
    pauliZSign P x = ∏ j ∈ P.zset, pauliSign (x j) :=
  (prod_pauliSign x P.zset).symm

/-- **The action of a Pauli string in terms of the explicit `Z` sign**: `pauliApply`
multiplies the flipped amplitude by `pauliZSign`. -/
lemma pauliApply_eq_pauliZSign_mul {n : ℕ} (P : PauliString n) (ψ : State n)
    (x : BitString n) :
    pauliApply P ψ x = pauliZSign P x * ψ (pauliFlip P x) := rfl

/-- The `Z` sign is real: complex conjugation fixes it. -/
lemma pauliZSign_star {n : ℕ} (P : PauliString n) (x : BitString n) :
    star (pauliZSign P x) = pauliZSign P x :=
  star_neg_one_pow _

/-- The `Z` sign is `±1`, hence a unit. -/
lemma pauliZSign_mul_self {n : ℕ} (P : PauliString n) (x : BitString n) :
    pauliZSign P x * pauliZSign P x = 1 :=
  neg_one_pow_mul_self _

/-! ## 2. Flip invariance of the sign -/

/-- Under `IsHermitianPauli P` the flip leaves every `zset` bit unchanged (the two
sets are disjoint), so filtering `zset` by the flipped string is the same filter. -/
lemma filter_zset_pauliFlip {n : ℕ} (P : PauliString n) (h : IsHermitianPauli P)
    (x : BitString n) :
    P.zset.filter (fun i => pauliFlip P x i = true)
      = P.zset.filter (fun i => x i = true) := by
  refine Finset.filter_congr (fun i hi => ?_)
  rw [pauliFlip_of_not_mem P x (Finset.disjoint_right.mp h hi)]

/-- **The `Z` sign is invariant under the `X` flip** when the two parts are disjoint:
flipping `xset` cannot change any bit of `zset`. -/
lemma pauliZSign_flip_eq {n : ℕ} (P : PauliString n) (h : IsHermitianPauli P)
    (x : BitString n) :
    pauliZSign P (pauliFlip P x) = pauliZSign P x := by
  unfold pauliZSign
  rw [filter_zset_pauliFlip P h x]

/-! ## 3. Self-adjointness of a Hermitian Pauli action -/

/-- **A Pauli action with disjoint `X`/`Z` parts is self-adjoint** for the
conjugate-free bilinear form `dotProduct u v = ∑ x, u x * v x` of `Basic.lean`:
`∑ x, (s x * ψ (flip x)) * φ x = ∑ x, ψ x * (s x * φ (flip x))`.  Reindexing the
left side by `y = flip x` gives `∑ y, s (flip y) * ψ y * φ (flip y)`, and §2 replaces
`s (flip y)` by `s y`. -/
theorem dotProduct_pauliApply_selfAdjoint {n : ℕ} (P : PauliString n)
    (h : IsHermitianPauli P) (ψ φ : State n) :
    dotProduct (pauliApply P ψ) φ = dotProduct ψ (pauliApply P φ) := by
  rw [dotProduct, dotProduct]
  calc ∑ x, pauliApply P ψ x * φ x
      = ∑ x, pauliZSign P x * ψ (pauliFlip P x) * φ x :=
        Finset.sum_congr rfl (fun x _ => by rw [pauliApply_eq_pauliZSign_mul])
    _ = ∑ x, pauliZSign P (pauliFlip P x) * ψ x * φ (pauliFlip P x) := by
        rw [← (pauliFlipEquiv P).sum_comp
          (fun x => pauliZSign P (pauliFlip P x) * ψ x * φ (pauliFlip P x))]
        simp [pauliFlip_self]
    _ = ∑ x, ψ x * (pauliZSign P x * φ (pauliFlip P x)) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [pauliZSign_flip_eq P h x]
        ring
    _ = ∑ x, ψ x * pauliApply P φ x :=
        Finset.sum_congr rfl (fun x _ => by rw [pauliApply_eq_pauliZSign_mul])

/-- **Hermitian-inner-product form of self-adjointness**: for disjoint `X`/`Z` parts,
`⟨P ψ, φ⟩ = ⟨ψ, P φ⟩` with `⟨u, v⟩ = ∑ x, conj (u x) * v x`, i.e. the Mathlib
`dotProduct` with the left argument conjugated.  This is the form usually called
self-adjointness; the reality `star (pauliZSign P x) = pauliZSign P x` supplies the
conjugated sign, and §2 the flip invariance. -/
theorem dotProduct_star_pauliApply_selfAdjoint {n : ℕ} (P : PauliString n)
    (h : IsHermitianPauli P) (ψ φ : State n) :
    star (pauliApply P ψ) ⬝ᵥ φ = star ψ ⬝ᵥ pauliApply P φ := by
  rw [dotProduct, dotProduct]
  calc ∑ x, star (pauliApply P ψ) x * φ x
      = ∑ x, pauliZSign P x * star (ψ (pauliFlip P x)) * φ x :=
        Finset.sum_congr rfl (fun x _ => by
          rw [Pi.star_apply, pauliApply_eq_pauliZSign_mul, star_mul, pauliZSign_star]
          ring)
    _ = ∑ x, pauliZSign P (pauliFlip P x) * star (ψ x) *
          φ (pauliFlip P x) := by
        rw [← (pauliFlipEquiv P).sum_comp
          (fun x => pauliZSign P (pauliFlip P x) * star (ψ x) *
            φ (pauliFlip P x))]
        simp [pauliFlip_self]
    _ = ∑ x, star (ψ x) * (pauliZSign P x * φ (pauliFlip P x)) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [pauliZSign_flip_eq P h x]
        ring
    _ = ∑ x, star ψ x * pauliApply P φ x :=
        Finset.sum_congr rfl (fun x _ => by
          rw [Pi.star_apply, pauliApply_eq_pauliZSign_mul])

/-! ## 4. The graph-state stabilizer generator is Hermitian -/

/-- **The generator `X_i ∏_{j ∈ N_G(i)} Z_j` has disjoint `X`/`Z` parts** when `G` is
simple at `i`: the `X` part is `{i}` and the `Z` part is `neighborSet G i`, and
`i ∉ neighborSet G i` by `not_mem_neighborSet_self`. -/
lemma isHermitianPauli_stabilizerPauli {n : ℕ} (G : Finset (Fin n × Fin n))
    (i : Fin n) (h : IsSimpleGraphAt G i) :
    IsHermitianPauli (stabilizerPauli G i) := by
  unfold IsHermitianPauli
  rw [stabilizerPauli_xset_eq_singleton, stabilizerPauli_zset_eq_neighborSet]
  exact Finset.disjoint_singleton_left.mpr (not_mem_neighborSet_self h)

/-- **The Pauli action of a stabilizer generator is self-adjoint** for the bilinear
form of `Basic.lean`, combining §3 with `isHermitianPauli_stabilizerPauli`. -/
theorem dotProduct_stabilizerPauli_selfAdjoint {n : ℕ}
    (G : Finset (Fin n × Fin n)) (i : Fin n) (h : IsSimpleGraphAt G i)
    (ψ φ : State n) :
    dotProduct (pauliApply (stabilizerPauli G i) ψ) φ
      = dotProduct ψ (pauliApply (stabilizerPauli G i) φ) :=
  dotProduct_pauliApply_selfAdjoint _ (isHermitianPauli_stabilizerPauli G i h) ψ φ

/-- **The Pauli action of a stabilizer generator is self-adjoint** in the
Hilbert-inner-product form. -/
theorem dotProduct_star_stabilizerPauli_selfAdjoint {n : ℕ}
    (G : Finset (Fin n × Fin n)) (i : Fin n) (h : IsSimpleGraphAt G i)
    (ψ φ : State n) :
    star (pauliApply (stabilizerPauli G i) ψ) ⬝ᵥ φ
      = star ψ ⬝ᵥ pauliApply (stabilizerPauli G i) φ :=
  dotProduct_star_pauliApply_selfAdjoint _ (isHermitianPauli_stabilizerPauli G i h) ψ φ

end

end QuantumComplexityTheory.Shallow2DBoundary
