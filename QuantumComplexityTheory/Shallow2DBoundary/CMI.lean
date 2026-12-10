import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Entropy

/-!

# shallow-2d formalization: the conditional mutual information (B-class infrastructure)

The B-class rows of the shallow-2d inventory are stated in terms of the
**conditional mutual information** of a tripartition `A | B | C` of the sites,

`I(A : C | B) = S(AB) + S(BC) - S(B) - S(ABC)`,

where `S(X)` is the von Neumann entropy of the reduced density matrix `rho ψ X`
from `Density.lean`, computed by `vnEntropy` from `Entropy.lean`. This file
supplies that definition together with the identities that hold purely
algebraically, i.e. without any entropy inequality:

* `entropy ψ X` is the shorthand `vnEntropy (rho ψ X) (rho_isHermitian ψ X)`, and
  `entropy_eq_vnEntropy_psd` rewrites it through the canonical positive
  semidefinite Hermiticity proof;
* `cmi ψ A B C` is the expression above, with the unions `A ∪ B`, `B ∪ C` and
  `A ∪ B ∪ C` on the three pairs and the full triple;
* `mutualInfo ψ A B = S(A) + S(B) - S(AB)` and
  `condEntropy ψ A B = S(AB) - S(B)` are the usual derived quantities;
* `cmi_symm` records the symmetry in the two conditioning-compatible slots,
  `cmi ψ A B C = cmi ψ C B A`;
* `cmi_eq_mutualInfo_sub` and `cmi_eq_condEntropy_sub` record the two standard
  telescoping identities, `CMI = I(A : BC) - I(A : B)` and
  `CMI = S(A | B) - S(A | BC)`;
* `cmi_empty_left` and `cmi_empty_right` record the degenerate cases with a
  trivial slot, where the conditional mutual information vanishes identically;
* `rho_trace_eq_one_of_norm` turns a normalized state (`∑ x, ‖ψ x‖² = 1`) into
  `tr (rho ψ X) = 1` for every `X`, using the trace identity of `Density.lean`;
* `rho_univ_eq_vecMulVec` and `entropy_univ_eq_zero_of_norm` show that the
  reduced density matrix on **all** sites is a rank-one outer product, hence has
  zero entropy: this is the `S(ABC) = 0` of a pure state on a cover
  `A ∪ B ∪ C = univ`;
* `cmi_eq_of_pure` is the resulting pure-state form
  `CMI = S(AB) + S(BC) - S(B)`, and `cmi_eq_of_tripartition_pure` adds the
  pairwise-disjointness and cover hypotheses through `IsTripartition`;
* `entropy_eq_zero_of_product` and `cmi_eq_zero_of_product` show that a
  normalized product state has zero conditional mutual information across any
  tripartition.

Scope. Every statement here is either a definition, an algebraic rearrangement
of the definition, or an application of the rank-one entropy vanishing from
`Entropy.lean`. This file does **not** prove subadditivity, strong
subadditivity (`cmi_nonneg`), monotonicity, or the Araki–Lieb inequality, and it
does not prove the complement identity `S(X) = S(Xᶜ)` for pure states. It does
not touch any inventory row, and in particular makes no claim about `P9.78`,
`C9.38`, or the shallow-2d problem as a whole. The unproved items are listed in
the directory README (phase 2ad).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-! ### Entropy of a boundary set -/

/-- **The von Neumann entropy of the reduced density matrix on `X`.** This is
the `S(X)` of the entropy and mutual-information formulas: the entropy
`vnEntropy (rho ψ X)` of the partial trace of `|ψ⟩⟨ψ|` over the complement of
`X`. -/
noncomputable def entropy {n : ℕ} (ψ : State n) (X : Finset (Fin n)) : ℝ :=
  vnEntropy (rho ψ X) (rho_isHermitian ψ X)

/-- **The entropy through the canonical positive semidefinite Hermiticity
proof.** The two proofs are proofs of a proposition, so they agree by proof
irrelevance; this lemma makes that rewriting explicit for the entropy bounds of
`Entropy.lean`, which are all stated with `(rho_posSemidef ψ X).1`. -/
theorem entropy_eq_vnEntropy_psd {n : ℕ} (ψ : State n) (X : Finset (Fin n)) :
    entropy ψ X = vnEntropy (rho ψ X) (rho_posSemidef ψ X).1 :=
  congrArg (fun h => vnEntropy (rho ψ X) h) (Subsingleton.elim _ _)

/-! ### Conditional mutual information and its derived quantities -/

/-- **The conditional mutual information of a tripartition** `A | B | C`:

`I(A : C | B) = S(AB) + S(BC) - S(B) - S(ABC)`.

No disjointness or covering assumption is built into the definition; the
pure-state and product-state theorems below add the hypotheses they need. -/
noncomputable def cmi {n : ℕ} (ψ : State n) (A B C : Finset (Fin n)) : ℝ :=
  entropy ψ (A ∪ B) + entropy ψ (B ∪ C) - entropy ψ B - entropy ψ (A ∪ B ∪ C)

/-- **The mutual information** `I(A : B) = S(A) + S(B) - S(AB)`. -/
noncomputable def mutualInfo {n : ℕ} (ψ : State n) (A B : Finset (Fin n)) : ℝ :=
  entropy ψ A + entropy ψ B - entropy ψ (A ∪ B)

/-- **The conditional entropy** `S(A | B) = S(AB) - S(B)`. -/
noncomputable def condEntropy {n : ℕ} (ψ : State n) (A B : Finset (Fin n)) : ℝ :=
  entropy ψ (A ∪ B) - entropy ψ B

/-- **A tripartition of the sites**: `A`, `B`, `C` are pairwise disjoint and
together cover all `n` sites. This packages the hypotheses under which `S(ABC)`
is the entropy of the whole pure state. -/
def IsTripartition {n : ℕ} (A B C : Finset (Fin n)) : Prop :=
  Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Finset.univ

/-! ### Algebraic identities -/

/-- **Symmetry in the two sites adjacent to the conditioner**:
`I(A : C | B) = I(C : A | B)`. The two entropies of the pairs are exchanged and
the conditioning terms are unchanged. -/
theorem cmi_symm {n : ℕ} (ψ : State n) (A B C : Finset (Fin n)) :
    cmi ψ A B C = cmi ψ C B A := by
  unfold cmi
  have hAB : A ∪ B = B ∪ A := Finset.union_comm A B
  have hBC : B ∪ C = C ∪ B := Finset.union_comm B C
  have hABC : A ∪ B ∪ C = C ∪ B ∪ A := by
    rw [Finset.union_comm (A ∪ B) C, Finset.union_comm A B, Finset.union_assoc]
  -- `hABC` is used first so that the `union_comm` rewrites do not fire inside it.
  rw [hABC, hAB, hBC]
  ring

/-- **A trivial right slot**: `I(A : ∅ | B) = 0`. -/
theorem cmi_empty_right {n : ℕ} (ψ : State n) (A B : Finset (Fin n)) :
    cmi ψ A B ∅ = 0 := by
  unfold cmi
  simp only [Finset.union_empty]
  ring

/-- **A trivial left slot**: `I(∅ : C | B) = 0`. -/
theorem cmi_empty_left {n : ℕ} (ψ : State n) (B C : Finset (Fin n)) :
    cmi ψ ∅ B C = 0 := by
  unfold cmi
  simp only [Finset.empty_union]
  ring

/-- **`CMI` as a difference of mutual informations**:
`I(A : C | B) = I(A : BC) - I(A : B)`. This is the form in which the
monotonicity of mutual information would be stated; the inequality itself is
not proved here. -/
theorem cmi_eq_mutualInfo_sub {n : ℕ} (ψ : State n) (A B C : Finset (Fin n)) :
    cmi ψ A B C = mutualInfo ψ A (B ∪ C) - mutualInfo ψ A B := by
  unfold cmi mutualInfo
  have h : A ∪ (B ∪ C) = A ∪ B ∪ C := (Finset.union_assoc A B C).symm
  rw [h]
  ring

/-- **`CMI` as a difference of conditional entropies**:
`I(A : C | B) = S(A | B) - S(A | BC)`. -/
theorem cmi_eq_condEntropy_sub {n : ℕ} (ψ : State n) (A B C : Finset (Fin n)) :
    cmi ψ A B C = condEntropy ψ A B - condEntropy ψ A (B ∪ C) := by
  unfold cmi condEntropy
  have h : A ∪ (B ∪ C) = A ∪ B ∪ C := (Finset.union_assoc A B C).symm
  rw [h]
  ring

/-! ### Normalized states: the trace of `rho` is one -/

/-- **The reduced density matrix of a normalized state has trace one.** The
trace of `rho ψ X` is the total mass `∑ x, ‖ψ x‖²` regardless of `X`
(`rho_trace_eq_coe_sum_normSq`), so normalization transfers to every boundary
set. -/
theorem rho_trace_eq_one_of_norm {n : ℕ} (ψ : State n)
    (h : ∑ x : BitString n, Complex.normSq (ψ x) = 1) (X : Finset (Fin n)) :
    (rho ψ X).trace = 1 := by
  rw [rho_trace_eq_coe_sum_normSq, ← Complex.ofReal_sum, h]
  norm_num

/-! ### The whole state: rank one and zero entropy -/

/-- The unique assignment on the complement of `Finset.univ` (an empty index
set). -/
def complUnivDefault {n : ℕ} : ComplAssign (Finset.univ : Finset (Fin n)) :=
  fun q => False.elim (by simpa using q.2)

/-- The complement of `Finset.univ` carries a subsingleton of assignments: there
is nothing to assign. -/
theorem complAssign_univ_subsingleton {n : ℕ} :
    Subsingleton (ComplAssign (Finset.univ : Finset (Fin n))) :=
  ⟨fun _ _ => by funext q; exact False.elim (by simpa using q.2)⟩

/-- **The reduced density matrix on all sites is a rank-one outer product.**
There is a single assignment on the empty complement, so the defining sum of
`rho` collapses to one term, and `rho ψ univ` is the outer product of the
amplitude vector with its conjugate. -/
theorem rho_univ_eq_vecMulVec {n : ℕ} (ψ : State n) :
    rho ψ (Finset.univ : Finset (Fin n)) =
      Matrix.vecMulVec (fun a => ψ (glueBits Finset.univ a complUnivDefault))
        (fun b => star (ψ (glueBits Finset.univ b complUnivDefault))) := by
  funext a b
  rw [rho_apply, Matrix.vecMulVec_apply]
  rw [Finset.sum_eq_single complUnivDefault]
  · intro c _ hc
    exact absurd (complAssign_univ_subsingleton.elim c complUnivDefault) hc
  · intro h
    exact absurd (Finset.mem_univ complUnivDefault) h

/-- **A pure state has zero entropy on the whole system**: for a normalized
state the reduced density matrix on `univ` is a rank-one matrix of trace one,
so its von Neumann entropy vanishes. This is the `S(ABC) = 0` used for
tripartitions of a pure state. -/
theorem entropy_univ_eq_zero_of_norm {n : ℕ} (ψ : State n)
    (h : ∑ x : BitString n, Complex.normSq (ψ x) = 1) :
    entropy ψ (Finset.univ : Finset (Fin n)) = 0 := by
  rw [entropy_eq_vnEntropy_psd]
  refine vnEntropy_eq_zero_of_rank_le_one (rho ψ Finset.univ)
    (rho_posSemidef ψ Finset.univ) (rho_trace_eq_one_of_norm ψ h Finset.univ) ?_
  rw [rho_univ_eq_vecMulVec]
  exact Matrix.rank_vecMulVec_le _ _

/-! ### Pure states: the pure-state form of the CMI -/

/-- **The pure-state form of the conditional mutual information.** If the three
regions cover all sites, no entropy term remains for `ABC`: the whole state is
pure, so `S(ABC) = 0`, and

`I(A : C | B) = S(AB) + S(BC) - S(B)`.

This is the form in which the shallow-2d statement is usually written. -/
theorem cmi_eq_of_pure {n : ℕ} (ψ : State n) {A B C : Finset (Fin n)}
    (hcover : A ∪ B ∪ C = Finset.univ)
    (hnorm : ∑ x : BitString n, Complex.normSq (ψ x) = 1) :
    cmi ψ A B C = entropy ψ (A ∪ B) + entropy ψ (B ∪ C) - entropy ψ B := by
  unfold cmi
  rw [hcover, entropy_univ_eq_zero_of_norm ψ hnorm]
  ring

/-- **The pure-state form for a genuine tripartition.** The pairwise
disjointness and the cover come from `IsTripartition`; the conclusion is the
same reduction to three entropy terms. -/
theorem cmi_eq_of_tripartition_pure {n : ℕ} (ψ : State n) {A B C : Finset (Fin n)}
    (htri : IsTripartition A B C)
    (hnorm : ∑ x : BitString n, Complex.normSq (ψ x) = 1) :
    cmi ψ A B C = entropy ψ (A ∪ B) + entropy ψ (B ∪ C) - entropy ψ B :=
  cmi_eq_of_pure ψ htri.2.2.2 hnorm

/-! ### Product states -/

/-- **A normalized product state has zero entropy on every boundary set.** Its
reduced density matrix is a rank-one outer product (`rho_productVec_rank_le_one`)
and has trace one by normalization. -/
theorem entropy_eq_zero_of_product {n : ℕ} (φ : Fin n → Bool → ℂ)
    (h : ∑ x : BitString n, Complex.normSq (productVec φ x) = 1)
    (X : Finset (Fin n)) :
    entropy (productVec φ) X = 0 := by
  rw [entropy_eq_vnEntropy_psd]
  refine vnEntropy_eq_zero_of_rank_le_one (rho (productVec φ) X)
    (rho_posSemidef (productVec φ) X) (rho_trace_eq_one_of_norm (productVec φ) h X) ?_
  exact rho_productVec_rank_le_one φ X

/-- **The conditional mutual information of a normalized product state
vanishes** on every tripartition: all four entropies in the definition are
zero. -/
theorem cmi_eq_zero_of_product {n : ℕ} (φ : Fin n → Bool → ℂ)
    (h : ∑ x : BitString n, Complex.normSq (productVec φ x) = 1)
    (A B C : Finset (Fin n)) :
    cmi (productVec φ) A B C = 0 := by
  unfold cmi
  rw [entropy_eq_zero_of_product φ h, entropy_eq_zero_of_product φ h,
    entropy_eq_zero_of_product φ h, entropy_eq_zero_of_product φ h]
  ring

end

end QuantumComplexityTheory.Shallow2DBoundary
