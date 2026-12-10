import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import QuantumComplexityTheory.Shallow2DBoundary.Rank
import QuantumComplexityTheory.Shallow2DBoundary.StripRank
import QuantumComplexityTheory.Shallow2DBoundary.Density
import QuantumComplexityTheory.Shallow2DBoundary.ReducedStateFactor

set_option autoImplicit false

/-!

# shallow-2d formalization: the normalised reduced-state factorisation of P9.86

`ReducedStateFactor.lean` proves the **local** form of P9.86: for a product state
`ψ = productState S u v`, the reduced state on `A ∪ B` (`A ⊆ S`, `B ⊆ Sᶜ`) is, after
reindexing, the Kronecker product of the two *block* reduced states
`rhoOn S u A` and `rhoOn (complFinset S) v B`
(`ReducedStateFactor.rho_union_eq_kron_rhoOn`).

The block states are partial traces of the **local factors** `u`, `v`, not of `ψ`;
they carry the total mass of the other factor. This file records the bookkeeping that
turns the local statement into the statement about the reduced states of `ψ`:

* `rho_twoStripState_eq_smul_rhoOn`: for any `T ⊆ S`, the reduced state of
  `ψ` on `T` is the block state on `T` scaled by the squared norm of the factor
  living on the other block,
  `rho ψ T = (∑ b, ‖v b‖²) • rhoOn S u T`;
* `rho_A_eq_smul_rhoOn` / `rho_B_eq_smul_rhoOn`: the two specialisations to
  `A ⊆ S` and `B ⊆ Sᶜ`;
* `sum_normSq_productState`:
  `∑ x, ‖ψ x‖² = (∑ a, ‖u a‖²) * (∑ b, ‖v b‖²)`, the total mass of a product state
  is the product of the masses of its factors;
* `mul_sum_normSq_eq_one_of_normalized`: for a normalised `ψ` the two factor masses
  multiply to one;
* `rho_union_eq_kron_of_normalized`: **P9.86 in normalised form**,
  `(rho ψ (A ∪ B)).submatrix e.symm e.symm = kron (rho ψ A) (rho ψ B)` for
  `e = unionRhoRowEquiv hA hB hdisj`, assuming only that `ψ` is normalised;
* `rho_union_eq_smul_kron_of_productState`: the **un-normalised** form. Without the
  normalisation hypothesis the two sides still differ only by the scalar
  `(∑|u|²) · (∑|v|²)`:
  `(rho ψ (A ∪ B)).submatrix e.symm e.symm = ((∑|u|²) * (∑|v|²)) • kron (rho ψ A) (rho ψ B)`.
  This is why dropping normalisation is not a counterexample to P9.86: the naive
  identity `ρ_{A∪B} = ρ_A ⊗ ρ_B` fails only by that scalar.

Scope. Only reduced density matrices of product states are treated, and only the
normalisation bookkeeping around the local factorisation is added. Nothing here
defines or uses the conditional mutual information, entropy inequalities, the causal
cone, or any inventory row; no claim is made about P9.87/P9.88 or about the shallow-2d
simulation problem as a whole. `ReducedStateFactor.lean` is imported unmodified.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped ComplexConjugate BigOperators

noncomputable section

/-! ### Restricting a glued bit string -/

/-- The bit string glued from `a` on `S` and `c` outside `S` restricts to `a` on `S`. -/
lemma restrictBits_glueBits_self {n : ℕ} (S : Finset (Fin n)) (a : ↥S → Bool)
    (c : ComplAssign S) : restrictBits S (glueBits S a c) = a := by
  funext q
  show (if h : (q : Fin n) ∈ S then a ⟨q.1, h⟩
    else c ⟨q.1, mem_complFilter.mpr h⟩) = a q
  rw [dite_eq_left q.2]

/-- The bit string glued from `a` on `S` and `c` outside `S` restricts to `c` outside
`S`. -/
lemma restrictBits_glueBits_compl {n : ℕ} (S : Finset (Fin n)) (a : ↥S → Bool)
    (c : ComplAssign S) : restrictBits (complFinset S) (glueBits S a c) = c := by
  funext q
  have hq : (q : Fin n) ∉ S := mem_complFinset.mp q.2
  show (if h : (q : Fin n) ∈ S then a ⟨q.1, h⟩
    else c ⟨q.1, mem_complFilter.mpr h⟩) = c q
  rw [dite_eq_right hq]
  rfl

/-! ### Splitting an assignment outside `T` over `S \ T` and `Sᶜ`

`rho ψ T` sums over the assignments on the complement of `T`. For `T ⊆ S` those
assignments split into one on `S \ T` (the side still traced out inside `S`) and one on
`Sᶜ` (the side where the second factor of `productState S u v` lives). -/

/-- **Splitting an assignment on the complement of `T`.** For `T ⊆ S` and an
identification `U = Sᶜ` of the second block, assignments outside `T` split into an
assignment on `S \ T` and one on `U`. -/
def complAssignSplitOfEq {n : ℕ} {R1 R2 T : Finset (Fin n)} (hT : T ⊆ R1)
    (hR2 : R2 = complFinset R1) :
    ComplAssign T ≃ ((↥(relCompl R1 T) → Bool) × (↥R2 → Bool)) where
  toFun c :=
    (fun q : ↥(relCompl R1 T) => c ⟨q.1, mem_complFilter.mpr (mem_relCompl.mp q.2).2⟩,
     fun q : ↥R2 =>
       c ⟨q.1, mem_complFilter.mpr (fun hqT => (mem_complFinset.mp (hR2 ▸ q.2)) (hT hqT))⟩)
  invFun p := fun q =>
    if h : (q : Fin n) ∈ R1 then
      p.1 ⟨q.1, mem_relCompl.mpr ⟨h, mem_complFilter.mp q.2⟩⟩
    else p.2 ⟨q.1, hR2.symm ▸ mem_complFinset.mpr h⟩
  left_inv c := by
    funext q
    dsimp only
    by_cases h : (q : Fin n) ∈ R1
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext q
      dsimp only
      rw [dite_eq_left (mem_relCompl.mp q.2).1]
    · funext q
      have hqR1 : (q : Fin n) ∉ R1 := mem_complFinset.mp (hR2 ▸ q.2)
      dsimp only
      rw [dite_eq_right hqR1]

/-- The value of `complAssignSplitOfEq.symm`. -/
@[simp]
lemma complAssignSplitOfEq_symm_apply {n : ℕ} {R1 R2 T : Finset (Fin n)} (hT : T ⊆ R1)
    (hR2 : R2 = complFinset R1)
    (p : (↥(relCompl R1 T) → Bool) × (↥R2 → Bool))
    (q : ↥(Finset.univ.filter (fun q : Fin n => q ∉ T))) :
    (complAssignSplitOfEq hT hR2).symm p q =
      if h : (q : Fin n) ∈ R1 then
        p.1 ⟨q.1, mem_relCompl.mpr ⟨h, mem_complFilter.mp q.2⟩⟩
      else p.2 ⟨q.1, hR2.symm ▸ mem_complFinset.mpr h⟩ :=
  rfl

/-- Restricting `glueBits T a c` to the block `R1` gives the join of `a` with the first
half of the split assignment `c`. -/
lemma restrictBits_glueBits_of_subset_left {n : ℕ} {R1 R2 T : Finset (Fin n)}
    (hT : T ⊆ R1) (hR2 : R2 = complFinset R1) (a : ↥T → Bool)
    (p : (↥(relCompl R1 T) → Bool) × (↥R2 → Bool)) :
    restrictBits R1 (glueBits T a ((complAssignSplitOfEq hT hR2).symm p)) =
      joinAssign R1 T a p.1 := by
  funext q
  by_cases hqT : (q : Fin n) ∈ T
  · rw [restrictBits, glueBits, dite_eq_left hqT, joinAssign, dite_eq_left hqT]
  · rw [restrictBits, glueBits, dite_eq_right hqT, joinAssign, dite_eq_right hqT,
      complAssignSplitOfEq_symm_apply, dite_eq_left q.2]

/-- Restricting `glueBits T a c` to the second block `R2 = R1ᶜ` gives the second half of
the split assignment `c`. -/
lemma restrictBits_glueBits_of_subset_right {n : ℕ} {R1 R2 T : Finset (Fin n)}
    (hT : T ⊆ R1) (hR2 : R2 = complFinset R1) (a : ↥T → Bool)
    (p : (↥(relCompl R1 T) → Bool) × (↥R2 → Bool)) :
    restrictBits R2 (glueBits T a ((complAssignSplitOfEq hT hR2).symm p)) = p.2 := by
  funext q
  have hqR1 : (q : Fin n) ∉ R1 := mem_complFinset.mp (hR2 ▸ q.2)
  have hqT : (q : Fin n) ∉ T := fun h => hqR1 (hT h)
  rw [restrictBits, glueBits, dite_eq_right hqT, complAssignSplitOfEq_symm_apply,
    dite_eq_right hqR1]

/-! ### The reduced state of a product state is a scaled block state -/

/-- **The reduced state on a subset of the first block.** For a product state across
`R1 | R2` and any `T ⊆ R1`, the reduced state of `ψ` on `T` is the block reduced state of
the factor `φ1` scaled by the squared norm of `φ2`. -/
theorem rho_twoStripState_eq_smul_rhoOn {n : ℕ} {R1 R2 T : Finset (Fin n)}
    (hT : T ⊆ R1) (hR2 : R2 = complFinset R1)
    (φ1 : (↥R1 → Bool) → ℂ) (φ2 : (↥R2 → Bool) → ℂ) :
    rho (twoStripState R1 R2 φ1 φ2) T =
      (∑ b, Complex.normSq (φ2 b)) • rhoOn R1 φ1 T := by
  classical
  funext a b
  rw [rho_apply, Matrix.smul_apply, rhoOn_apply]
  rw [← Equiv.sum_comp (complAssignSplitOfEq (R2 := R2) hT hR2).symm
    (fun c => twoStripState R1 R2 φ1 φ2 (glueBits T a c) *
      star (twoStripState R1 R2 φ1 φ2 (glueBits T b c)))]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ p : (↥(relCompl R1 T) → Bool) × (↥R2 → Bool),
      twoStripState R1 R2 φ1 φ2 (glueBits T a ((complAssignSplitOfEq hT hR2).symm p)) *
        star (twoStripState R1 R2 φ1 φ2
          (glueBits T b ((complAssignSplitOfEq hT hR2).symm p))) =
      (φ1 (joinAssign R1 T a p.1) * star (φ1 (joinAssign R1 T b p.1))) *
        ((Complex.normSq (φ2 p.2) : ℝ) : ℂ) := by
    intro p
    have hmul : φ2 p.2 * star (φ2 p.2) = ((Complex.normSq (φ2 p.2) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    rw [twoStripState, twoStripState,
      restrictBits_glueBits_of_subset_left hT hR2 a p,
      restrictBits_glueBits_of_subset_left hT hR2 b p,
      restrictBits_glueBits_of_subset_right hT hR2 a p,
      restrictBits_glueBits_of_subset_right hT hR2 b p]
    calc (φ1 (joinAssign R1 T a p.1) * φ2 p.2) *
          star (φ1 (joinAssign R1 T b p.1) * φ2 p.2)
        = (φ1 (joinAssign R1 T a p.1) * star (φ1 (joinAssign R1 T b p.1))) *
            (φ2 p.2 * star (φ2 p.2)) := by
          rw [star_mul]
          ring
      _ = (φ1 (joinAssign R1 T a p.1) * star (φ1 (joinAssign R1 T b p.1))) *
            ((Complex.normSq (φ2 p.2) : ℝ) : ℂ) := by rw [hmul]
  have hsum : ((∑ p2 : ↥R2 → Bool, Complex.normSq (φ2 p2) : ℝ) : ℂ)
      = ∑ p2 : ↥R2 → Bool, ((Complex.normSq (φ2 p2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
  rw [Finset.sum_congr rfl (fun p1 _ => Finset.sum_congr rfl (fun p2 _ => hterm (p1, p2)))]
  have hstep : ∀ p1 : ↥(relCompl R1 T) → Bool,
      (∑ p2 : ↥R2 → Bool, (φ1 (joinAssign R1 T a p1) *
          star (φ1 (joinAssign R1 T b p1))) * ((Complex.normSq (φ2 p2) : ℝ) : ℂ)) =
        (φ1 (joinAssign R1 T a p1) * star (φ1 (joinAssign R1 T b p1))) *
          ((∑ p2 : ↥R2 → Bool, Complex.normSq (φ2 p2) : ℝ) : ℂ) := by
    intro p1
    rw [← Finset.mul_sum, hsum]
  rw [Finset.sum_congr rfl (fun p1 _ => hstep p1)]
  rw [Complex.real_smul, ← Finset.sum_mul]
  exact mul_comm _ _

/-- **The reduced state on a piece of the first block.** For `A ⊆ S`, the reduced state
of `productState S u v` on `A` is the block state of `u` on `A`, scaled by the squared
norm of `v`. -/
theorem rho_A_eq_smul_rhoOn {n : ℕ} {S A : Finset (Fin n)}
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ) (hA : A ⊆ S) :
    rho (productState S u v) A = (∑ b, Complex.normSq (v b)) • rhoOn S u A := by
  have h := rho_twoStripState_eq_smul_rhoOn (R1 := S) (R2 := complFinset S)
    (T := A) hA rfl u v
  rwa [← productState_eq_twoStripState] at h

/-- **The reduced state on a piece of the second block.** For `B ⊆ Sᶜ`, the reduced state
of `productState S u v` on `B` is the block state of `v` on `B`, scaled by the squared
norm of `u`. -/
theorem rho_B_eq_smul_rhoOn {n : ℕ} {S B : Finset (Fin n)}
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ)
    (hB : B ⊆ complFinset S) :
    rho (productState S u v) B =
      (∑ a, Complex.normSq (u a)) • rhoOn (complFinset S) v B := by
  have h := rho_twoStripState_eq_smul_rhoOn (R1 := complFinset S) (R2 := S)
    (T := B) hB (complFinset_complFinset S).symm v u
  rwa [twoStripState_comm, ← productState_eq_twoStripState] at h

/-! ### The total mass of a product state -/

/-- **The squared norm of a product state is the product of the squared norms of its
factors.** -/
theorem sum_normSq_productState {n : ℕ} (S : Finset (Fin n))
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ) :
    (∑ x : BitString n, Complex.normSq (productState S u v x))
      = (∑ a, Complex.normSq (u a)) * (∑ b, Complex.normSq (v b)) := by
  classical
  rw [← Equiv.sum_comp (cutSplitEquiv S)
    (fun x => Complex.normSq (productState S u v x))]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ p : (↥S → Bool) × ComplAssign S,
      Complex.normSq (productState S u v (cutSplitEquiv S p))
        = Complex.normSq (u p.1) * Complex.normSq (v p.2) := by
    intro p
    have hp : cutSplitEquiv S p = glueBits S p.1 p.2 := rfl
    rw [hp, productState_apply, restrictBits_glueBits_self,
      restrictBits_glueBits_compl, Complex.normSq_mul]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hterm (x, y)))]
  have hstep : ∀ a : ↥S → Bool,
      (∑ c : ComplAssign S, Complex.normSq (u a) * Complex.normSq (v c))
        = Complex.normSq (u a) * ∑ c : ComplAssign S, Complex.normSq (v c) := by
    intro a
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun a _ => hstep a)]
  rw [← Finset.sum_mul]
  rfl

/-- **A normalised product state has factor masses multiplying to one.** -/
theorem mul_sum_normSq_eq_one_of_normalized {n : ℕ} {S : Finset (Fin n)}
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ)
    (hnorm : ∑ x : BitString n, Complex.normSq (productState S u v x) = 1) :
    (∑ a, Complex.normSq (u a)) * (∑ b, Complex.normSq (v b)) = 1 := by
  rw [← sum_normSq_productState S u v]
  exact hnorm

/-! ### Normalised reduced-state factorisation -/

/-- Scaling the two arguments of a Kronecker product multiplies the result by the
product of the scalars. -/
lemma kron_smul_smul {m n p q : Type*} (A : Matrix m n ℂ) (B : Matrix p q ℂ)
    (c₁ c₂ : ℝ) : kron (c₁ • A) (c₂ • B) = (c₁ * c₂) • kron A B := by
  simp only [kron]
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]

/-- If the two real scalars multiply to one, scaling the two arguments of a Kronecker
product by them does not change it. -/
lemma kron_smul_smul_eq_kron_of_mul_eq_one {m n p q : Type*} (A : Matrix m n ℂ)
    (B : Matrix p q ℂ) (c₁ c₂ : ℝ) (h : c₁ * c₂ = 1) :
    kron A B = kron (c₁ • A) (c₂ • B) := by
  rw [kron_smul_smul, h, one_smul]

/-- **P9.86, normalised reduced-state factorisation.** If `ψ = productState S u v` is
normalised (`∑ x, ‖ψ x‖² = 1`), then for `A ⊆ S`, `B ⊆ Sᶜ` with `A`, `B` disjoint, the
reduced state of `ψ` on `A ∪ B`, reindexed by `unionRhoRowEquiv`, is the Kronecker
product of the reduced states of `ψ` on `A` and on `B`. -/
theorem rho_union_eq_kron_of_normalized {n : ℕ} {S A B : Finset (Fin n)}
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ)
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B)
    (hnorm : ∑ x : BitString n, Complex.normSq (productState S u v x) = 1) :
    (rho (productState S u v) (A ∪ B)).submatrix
        (unionRhoRowEquiv hA hB hdisj).symm (unionRhoRowEquiv hA hB hdisj).symm =
      kron (rho (productState S u v) A) (rho (productState S u v) B) := by
  have hmass := mul_sum_normSq_eq_one_of_normalized u v hnorm
  have hcomm : (∑ b, Complex.normSq (v b)) * (∑ a, Complex.normSq (u a)) = 1 := by
    rw [mul_comm]
    exact hmass
  calc (rho (productState S u v) (A ∪ B)).submatrix
        (unionRhoRowEquiv hA hB hdisj).symm (unionRhoRowEquiv hA hB hdisj).symm
      = kron (rhoOn S u A) (rhoOn (complFinset S) v B) :=
        rho_union_eq_kron_rhoOn u v hA hB hdisj
    _ = kron ((∑ b, Complex.normSq (v b)) • rhoOn S u A)
          ((∑ a, Complex.normSq (u a)) • rhoOn (complFinset S) v B) :=
        kron_smul_smul_eq_kron_of_mul_eq_one _ _ _ _ hcomm
    _ = kron (rho (productState S u v) A) (rho (productState S u v) B) := by
        rw [← rho_A_eq_smul_rhoOn u v hA, ← rho_B_eq_smul_rhoOn u v hB]

/-- **The un-normalised form of P9.86.** Without the normalisation hypothesis the two
sides differ exactly by the total mass `(∑|u|²) · (∑|v|²) = ‖ψ‖²`:
`kron (rho ψ A) (rho ψ B) = ‖ψ‖² • (rho ψ (A ∪ B)).submatrix`. In particular dropping
normalisation is not a counterexample to the factorisation. -/
theorem kron_rho_eq_smul_rho_union_of_productState {n : ℕ} {S A B : Finset (Fin n)}
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ)
    (hA : A ⊆ S) (hB : B ⊆ complFinset S) (hdisj : Disjoint A B) :
    kron (rho (productState S u v) A) (rho (productState S u v) B) =
      ((∑ a, Complex.normSq (u a)) * (∑ b, Complex.normSq (v b))) •
        (rho (productState S u v) (A ∪ B)).submatrix
          (unionRhoRowEquiv hA hB hdisj).symm (unionRhoRowEquiv hA hB hdisj).symm := by
  rw [rho_union_eq_kron_rhoOn u v hA hB hdisj, rho_A_eq_smul_rhoOn u v hA,
    rho_B_eq_smul_rhoOn u v hB, kron_smul_smul, mul_comm]

end

end QuantumComplexityTheory.Shallow2DBoundary
