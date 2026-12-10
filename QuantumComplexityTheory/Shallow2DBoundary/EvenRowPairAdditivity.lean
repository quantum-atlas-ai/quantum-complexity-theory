import QuantumComplexityTheory.Shallow2DBoundary.BlockProductApply
import QuantumComplexityTheory.Shallow2DBoundary.CMIAdditivityFam

set_option autoImplicit false

/-!

# `T9.53`: the output distribution of the `V_even` circuit and additivity of the CMI

`BlockProductApply.lean` proves that the output probability of a blockwise circuit on a
block product state factorises over the blocks:
`‖ψ x‖² = ∏_A ‖ψ_A (x ↾ A)‖²`.
This file packages those local factors as a genuine product distribution and applies the
independence lemma `L9.52` (`CMIAdditivityFam.gCMI_prodDist`) to obtain the additivity of
the CMI over the row pairs:

* `localProb`: the local output distribution of a block, `a ↦ ‖ψ_A a‖²`;
* `existsUnique_mem_subtype_of_pairwiseDisjoint_cover`: a pairwise disjoint covering
  family of blocks, indexed by its own subtype, satisfies the unique-block hypothesis
  `∀ i, ∃! A, i ∈ A` used by `ProductDist.lean`;
* `gCMI_prodBlocks`: `L9.52` for a `Finset`-indexed family of blocks (the subtype form of
  `CMIAdditivityFam.gCMI_prodFam`);
* `evenOutput_prob_eq_prodDist`: the `V_even` output distribution is the product
  distribution `prodDist` of the row-pair local distributions;
* `evenOutput_cmi_additive` (**`T9.53`, distribution/CMI level**): for regions
  `X, Y, Z`, the CMI of the whole `W × H` output equals the sum, over the row pairs, of
  the CMIs of the local output distributions on the corresponding parts
  `X ∩ A`, `Y ∩ A`, `Z ∩ A` of each row pair;
* `evenOutput_gCMI_additive`: the same statement in the generic form `gCMI` on the whole
  register, matching the shape of `CMIAdditivityFam.gCMI_prodFam`.

Hypotheses and scope.  The additivity needs the local blocks to be normalised,
`∑ a, localProb A a = 1`: the entropy additivity `shannonEntropy_pi_dep` behind `L9.52`
is false without it.  Normalisation of the local output is **not proved here**: it would
require the unitarity of the gates, which this development does not establish.  The
theorems below therefore take it as an explicit hypothesis `hq`.  Likewise nothing here
proves the `δ_*` estimate `δ_* ≤ ∑_j δ_*^{(j)}` of `T9.53`: the distribution identity and
the CMI additivity are proved, and `δ_*` is not touched.  See `README.md`, inventory row
`T9.53`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-! ### 1. The local output distribution of a block -/

/-- **The local output distribution of a block.**  For a circuit `C` and an input block
product state with local factors `φ`, the block `A` contributes the distribution
`a ↦ ‖applyCircuitOn A (restrictCircuit A C) (φ A) a‖²` on the configurations of `A`. -/
def localProb {n : ℕ} {P : Finset (Finset (Fin n))}
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (C : List (List (Gate n))) (A : ↥P) :
    (↥(A : Finset (Fin n)) → Bool) → ℝ :=
  fun a =>
    Complex.normSq
      (applyCircuitOn (A : Finset (Fin n))
        (restrictCircuit (A : Finset (Fin n)) C) (φ A) a)

/-- The entries of `localProb`. -/
theorem localProb_apply {n : ℕ} {P : Finset (Finset (Fin n))}
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (C : List (List (Gate n))) (A : ↥P) (a : ↥(A : Finset (Fin n)) → Bool) :
    localProb φ C A a =
      Complex.normSq
        (applyCircuitOn (A : Finset (Fin n))
          (restrictCircuit (A : Finset (Fin n)) C) (φ A) a) := rfl

/-- **The local output distribution is nonnegative** (as a sum of squares). -/
theorem localProb_nonneg {n : ℕ} {P : Finset (Finset (Fin n))}
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (C : List (List (Gate n))) (A : ↥P) (a : ↥(A : Finset (Fin n)) → Bool) :
    0 ≤ localProb φ C A a :=
  Complex.normSq_nonneg _

/-! ### 2. `L9.52` for a `Finset`-indexed family of blocks -/

/-- **A pairwise disjoint covering family, indexed by its own subtype, gives the
unique-block hypothesis.**  The family `P : Finset (Finset ι)` is indexed by `↥P`; every
site belongs to exactly one member. -/
theorem existsUnique_mem_subtype_of_pairwiseDisjoint_cover {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Finset (Finset ι)}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ) :
    ∀ i : ι, ∃! A : ↥P, i ∈ (A : Finset ι) := by
  classical
  intro i
  obtain ⟨A, hA, hi⟩ :=
    Finset.mem_biUnion.mp (by rw [hcover]; exact Finset.mem_univ i)
  refine ⟨⟨A, hA⟩, hi, ?_⟩
  rintro ⟨B, hB⟩ hiB
  have hBA : B = A := by
    by_contra hne
    exact (Finset.disjoint_left.mp (hdisj B hB A hA hne)) hiB hi
  subst hBA
  exact Subtype.ext rfl

/-- **`L9.52` for a `Finset`-indexed family of blocks** (the subtype form of
`CMIAdditivityFam.gCMI_prodFam`).  If the blocks of `P` are pairwise disjoint and cover
the sites, `q A` is a normalised distribution on the block `A`, and `prodDist` is the
product distribution on all sites, then the CMI of the product is the sum of the block
CMIs on the parts `A ∩ X`, `A ∩ Y`, `A ∩ Z`. -/
theorem gCMI_prodBlocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Finset (Finset ι)}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (q : (A : ↥P) → Conf ↥(A : Finset ι) → ℝ)
    (hq : ∀ A : ↥P, ∑ z, q A z = 1) (X Y Z : Finset ι) :
    gCMI (prodDist (fun A : ↥P => (A : Finset ι)) q) X Y Z
      = ∑ A : ↥P, gCMI (q A) (partIn (A : Finset ι) X) (partIn (A : Finset ι) Y)
          (partIn (A : Finset ι) Z) :=
  gCMI_prodDist (fun A : ↥P => (A : Finset ι))
    (existsUnique_mem_subtype_of_pairwiseDisjoint_cover hdisj hcover) q hq X Y Z

/-! ### 3. The `V_even` output distribution as a product distribution -/

variable (W H : ℕ)

/-- **The output distribution of the `V_even` circuit is the product of the row-pair
local distributions.**  On a `gridStripFamily W H` block product state, the output
distribution `x ↦ ‖ψ x‖²` is `prodDist` of the local distributions `localProb` of the
row pairs. -/
theorem evenOutput_prob_eq_prodDist (L₁ L₂ L₃ L₄ : List (Gate (W * H)))
    (h₁ : IsOneQubitLayer L₁) (h₂ : IsOneQubitLayer L₂)
    (h₃ : IsOneQubitLayer L₃) (h₄ : IsOneQubitLayer L₄)
    (φ : (A : ↥(gridStripFamily W H)) →
      (↥(A : Finset (Fin (W * H))) → Bool) → ℂ) :
    (fun x : BitString (W * H) =>
        prob (applyCircuit (evenCircuit W H L₁ L₂ L₃ L₄)
          (blockProduct (gridStripFamily W H) φ)) x) =
      prodDist (fun A : ↥(gridStripFamily W H) => (A : Finset (Fin (W * H))))
        (localProb φ (evenCircuit W H L₁ L₂ L₃ L₄)) := by
  funext x
  rw [evenCircuit_prob W H L₁ L₂ L₃ L₄ h₁ h₂ h₃ h₄ φ x]
  rfl

/-- **`T9.53`, distribution level.**  The output distribution of the `V_even` circuit on a
row-pair block product state is the product, over the row pairs, of the local output
distributions:
`p x = ∏_A p_A (x ↾ A)`.  This is `evenOutput_prob_eq_prodDist` written with the product
unfolded. -/
theorem evenOutput_prob_apply (L₁ L₂ L₃ L₄ : List (Gate (W * H)))
    (h₁ : IsOneQubitLayer L₁) (h₂ : IsOneQubitLayer L₂)
    (h₃ : IsOneQubitLayer L₃) (h₄ : IsOneQubitLayer L₄)
    (φ : (A : ↥(gridStripFamily W H)) →
      (↥(A : Finset (Fin (W * H))) → Bool) → ℂ)
    (x : BitString (W * H)) :
    prob (applyCircuit (evenCircuit W H L₁ L₂ L₃ L₄)
        (blockProduct (gridStripFamily W H) φ)) x =
      ∏ A : ↥(gridStripFamily W H),
        localProb φ (evenCircuit W H L₁ L₂ L₃ L₄) A
          (restrictBits (A : Finset (Fin (W * H))) x) := by
  rw [evenCircuit_prob W H L₁ L₂ L₃ L₄ h₁ h₂ h₃ h₄ φ x]
  rfl

/-! ### 4. Additivity of the CMI over the row pairs -/

/-- **`T9.53`, CMI level.**  For the `V_even` depth-3 `H,V,H` circuit on a `W × H` grid
and a row-pair block product input, if the local output distributions of the row pairs are
normalised, then the CMI of the whole output is the sum, over the row pairs `A`, of the
CMIs of the local output distributions on the parts `X ∩ A`, `Y ∩ A`, `Z ∩ A`:

`I_p(X : Z | Y) = ∑_A I_{p_A}(X_A : Z_A | Y_A)`.

The local CMIs are the generic `gCMI` on the block configuration space `↥A → Bool`;
`gCMI` is the block-index generalisation of `classicalCMI` (`gCMI_eq_classicalCMI`). -/
theorem evenOutput_cmi_additive (L₁ L₂ L₃ L₄ : List (Gate (W * H)))
    (h₁ : IsOneQubitLayer L₁) (h₂ : IsOneQubitLayer L₂)
    (h₃ : IsOneQubitLayer L₃) (h₄ : IsOneQubitLayer L₄)
    (φ : (A : ↥(gridStripFamily W H)) →
      (↥(A : Finset (Fin (W * H))) → Bool) → ℂ)
    (hq : ∀ A : ↥(gridStripFamily W H),
      ∑ a : ↥(A : Finset (Fin (W * H))) → Bool,
        localProb φ (evenCircuit W H L₁ L₂ L₃ L₄) A a = 1)
    (X Y Z : Finset (Fin (W * H))) :
    classicalCMI
        (fun x : BitString (W * H) =>
          prob (applyCircuit (evenCircuit W H L₁ L₂ L₃ L₄)
            (blockProduct (gridStripFamily W H) φ)) x) X Y Z =
      ∑ A : ↥(gridStripFamily W H),
        gCMI (localProb φ (evenCircuit W H L₁ L₂ L₃ L₄) A)
          (partIn (A : Finset (Fin (W * H))) X)
          (partIn (A : Finset (Fin (W * H))) Y)
          (partIn (A : Finset (Fin (W * H))) Z) := by
  rw [← gCMI_eq_classicalCMI,
    evenOutput_prob_eq_prodDist W H L₁ L₂ L₃ L₄ h₁ h₂ h₃ h₄ φ]
  exact gCMI_prodBlocks gridStripFamily_pairwiseDisjoint gridStripFamily_biUnion
    (localProb φ (evenCircuit W H L₁ L₂ L₃ L₄)) hq X Y Z

/-- **`T9.53`, CMI level, whole-register form.**  The same additivity with both sides
written as `gCMI` on the full register `Fin (W * H)`, matching the shape of
`CMIAdditivityFam.gCMI_prodFam`. -/
theorem evenOutput_gCMI_additive (L₁ L₂ L₃ L₄ : List (Gate (W * H)))
    (h₁ : IsOneQubitLayer L₁) (h₂ : IsOneQubitLayer L₂)
    (h₃ : IsOneQubitLayer L₃) (h₄ : IsOneQubitLayer L₄)
    (φ : (A : ↥(gridStripFamily W H)) →
      (↥(A : Finset (Fin (W * H))) → Bool) → ℂ)
    (hq : ∀ A : ↥(gridStripFamily W H),
      ∑ a : ↥(A : Finset (Fin (W * H))) → Bool,
        localProb φ (evenCircuit W H L₁ L₂ L₃ L₄) A a = 1)
    (X Y Z : Finset (Fin (W * H))) :
    gCMI
        (fun x : BitString (W * H) =>
          prob (applyCircuit (evenCircuit W H L₁ L₂ L₃ L₄)
            (blockProduct (gridStripFamily W H) φ)) x) X Y Z =
      ∑ A : ↥(gridStripFamily W H),
        gCMI (localProb φ (evenCircuit W H L₁ L₂ L₃ L₄) A)
          (partIn (A : Finset (Fin (W * H))) X)
          (partIn (A : Finset (Fin (W * H))) Y)
          (partIn (A : Finset (Fin (W * H))) Z) := by
  rw [evenOutput_prob_eq_prodDist W H L₁ L₂ L₃ L₄ h₁ h₂ h₃ h₄ φ]
  exact gCMI_prodBlocks gridStripFamily_pairwiseDisjoint gridStripFamily_biUnion
    (localProb φ (evenCircuit W H L₁ L₂ L₃ L₄)) hq X Y Z

end

end QuantumComplexityTheory.Shallow2DBoundary
