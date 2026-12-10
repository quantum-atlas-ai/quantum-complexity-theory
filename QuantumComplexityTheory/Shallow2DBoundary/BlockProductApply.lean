import QuantumComplexityTheory.Shallow2DBoundary.RowPairDecomposition

set_option autoImplicit false

/-!

# `T9.53`, step 1: pointwise amplitudes and probabilities of a block product output

`RowPairDecomposition.lean` proves that a circuit whose gates all lie in blocks of a
pairwise disjoint family `P` acts blockwise:
`applyCircuit C (blockProduct P φ) = blockProduct P (fun A => applyCircuitOn A C (φ A))`.

This file records the **pointwise** form of that statement, which is what the
distribution-level arguments need:

* `applyCircuit_blockProduct_apply`: the amplitude at a bit string `x` of the output of
  such a circuit is the product, over the blocks, of the local output amplitude
  evaluated at the restriction `x ↾ A`;
* `applyCircuit_blockProduct_prob`: the probability `‖ψ x‖²` of the output is the
  product of the local probabilities `‖ψ_A (x ↾ A)‖²` (`Complex.normSq` is
  multiplicative, `normSq_finset_prod`);
* `evenCircuit_apply` and `evenCircuit_prob`: the specializations to the `V_even`
  depth-3 `H,V,H` circuit `RowPairDecomp.evenCircuit` of a `W × H` grid, with blocks the
  row-pair strips `gridStripFamily W H`.

Scope. These are amplitude identities. Normalisation of the output distribution is
*not* claimed: nothing here proves that the local factors are normalised or that the
circuit is unitary. `EvenRowPairAdditivity.lean` uses these identities to derive the
output distribution and the additivity of the CMI, taking the normalisation of the
local blocks as an explicit hypothesis. See `README.md`, inventory row `T9.53`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-! ### 1. `Complex.normSq` of a finite product -/

/-- **`Complex.normSq` is multiplicative over a finite product.**  This is
`Complex.normSq_mul` iterated over a `Finset`; it is the algebraic step that turns a
product amplitude into a product distribution. -/
theorem normSq_finset_prod {ι : Type*} (t : Finset ι) (f : ι → ℂ) :
    Complex.normSq (∏ i ∈ t, f i) = ∏ i ∈ t, Complex.normSq (f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
      rw [Finset.prod_insert hat, Finset.prod_insert hat, Complex.normSq_mul, ih]

/-- **`Complex.normSq` of a product over a fintype.** -/
theorem normSq_univ_prod {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    Complex.normSq (∏ i, f i) = ∏ i, Complex.normSq (f i) :=
  normSq_finset_prod Finset.univ f

/-! ### 2. The pointwise amplitude of a blockwise circuit -/

/-- **The amplitude of the output of a blockwise circuit.**  If every gate of `C` lies
in a block of the pairwise disjoint family `P`, the output amplitude at `x` is the
product over the blocks of the local output amplitude at `x ↾ A`, the local state being
evolved by the gates of `C` that lie in `A` (equivalently, by `C` itself). -/
theorem applyCircuit_blockProduct_apply {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (C : List (List (Gate n)))
    (hC : ∀ L ∈ C, ∀ g ∈ L, ∃ A : ↥P, GateWithin (A : Finset (Fin n)) g)
    (x : BitString n) :
    applyCircuit C (blockProduct P φ) x =
      ∏ A : ↥P,
        applyCircuitOn (A : Finset (Fin n))
          (restrictCircuit (A : Finset (Fin n)) C) (φ A)
          (restrictBits (A : Finset (Fin n)) x) := by
  rw [applyCircuit_blockProduct_restrict hdisj φ C hC, blockProduct_apply]

/-- **The amplitude of the output of a blockwise circuit, with the restricted circuit
written as `C`.**  The two local operators agree (`applyCircuitOn_restrictCircuit`), so
this form is often the more convenient one. -/
theorem applyCircuit_blockProduct_apply' {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (C : List (List (Gate n)))
    (hC : ∀ L ∈ C, ∀ g ∈ L, ∃ A : ↥P, GateWithin (A : Finset (Fin n)) g)
    (x : BitString n) :
    applyCircuit C (blockProduct P φ) x =
      ∏ A : ↥P,
        applyCircuitOn (A : Finset (Fin n)) C (φ A)
          (restrictBits (A : Finset (Fin n)) x) := by
  rw [applyCircuit_blockProduct_apply hdisj φ C hC x]
  simp only [applyCircuitOn_restrictCircuit]

/-- **The probability of the output of a blockwise circuit factorises over the
blocks.**  This is the distribution-level form of
`applyCircuit_blockProduct_restrict`: `‖ψ x‖² = ∏_A ‖ψ_A (x ↾ A)‖²`. -/
theorem applyCircuit_blockProduct_prob {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (C : List (List (Gate n)))
    (hC : ∀ L ∈ C, ∀ g ∈ L, ∃ A : ↥P, GateWithin (A : Finset (Fin n)) g)
    (x : BitString n) :
    prob (applyCircuit C (blockProduct P φ)) x =
      ∏ A : ↥P,
        Complex.normSq
          (applyCircuitOn (A : Finset (Fin n))
            (restrictCircuit (A : Finset (Fin n)) C) (φ A)
            (restrictBits (A : Finset (Fin n)) x)) := by
  unfold prob
  rw [applyCircuit_blockProduct_apply hdisj φ C hC x, normSq_univ_prod]

/-! ### 3. The `V_even` depth-3 `H,V,H` specialization -/

variable (W H : ℕ)

/-- **`T9.53`, amplitude form.**  For the `V_even` depth-3 `H,V,H` circuit
`RowPairDecomp.evenCircuit` of the `W × H` grid, whose gates all lie in row-pair
strips, the output amplitude at `x` is the product over the row pairs of the local
output amplitude at the restriction of `x` to that row pair. -/
theorem evenCircuit_apply (L₁ L₂ L₃ L₄ : List (Gate (W * H)))
    (h₁ : IsOneQubitLayer L₁) (h₂ : IsOneQubitLayer L₂)
    (h₃ : IsOneQubitLayer L₃) (h₄ : IsOneQubitLayer L₄)
    (φ : (A : ↥(gridStripFamily W H)) →
      (↥(A : Finset (Fin (W * H))) → Bool) → ℂ)
    (x : BitString (W * H)) :
    applyCircuit (evenCircuit W H L₁ L₂ L₃ L₄)
        (blockProduct (gridStripFamily W H) φ) x =
      ∏ A : ↥(gridStripFamily W H),
        applyCircuitOn (A : Finset (Fin (W * H)))
          (restrictCircuit (A : Finset (Fin (W * H)))
            (evenCircuit W H L₁ L₂ L₃ L₄)) (φ A)
          (restrictBits (A : Finset (Fin (W * H))) x) :=
  applyCircuit_blockProduct_apply gridStripFamily_pairwiseDisjoint φ
    (evenCircuit W H L₁ L₂ L₃ L₄)
    (evenCircuit_gateWithin W H L₁ L₂ L₃ L₄ h₁ h₂ h₃ h₄) x

/-- **`T9.53`, probability form.**  The output probability of the `V_even` circuit on a
row-pair block product state is the product, over the row pairs, of the local output
probabilities.  This is the exact tensor decomposition of the output distribution that
`T9.53` asks for. -/
theorem evenCircuit_prob (L₁ L₂ L₃ L₄ : List (Gate (W * H)))
    (h₁ : IsOneQubitLayer L₁) (h₂ : IsOneQubitLayer L₂)
    (h₃ : IsOneQubitLayer L₃) (h₄ : IsOneQubitLayer L₄)
    (φ : (A : ↥(gridStripFamily W H)) →
      (↥(A : Finset (Fin (W * H))) → Bool) → ℂ)
    (x : BitString (W * H)) :
    prob (applyCircuit (evenCircuit W H L₁ L₂ L₃ L₄)
        (blockProduct (gridStripFamily W H) φ)) x =
      ∏ A : ↥(gridStripFamily W H),
        Complex.normSq
          (applyCircuitOn (A : Finset (Fin (W * H)))
            (restrictCircuit (A : Finset (Fin (W * H)))
              (evenCircuit W H L₁ L₂ L₃ L₄)) (φ A)
            (restrictBits (A : Finset (Fin (W * H))) x)) :=
  applyCircuit_blockProduct_prob gridStripFamily_pairwiseDisjoint φ
    (evenCircuit W H L₁ L₂ L₃ L₄)
    (evenCircuit_gateWithin W H L₁ L₂ L₃ L₄ h₁ h₂ h₃ h₄) x

end

end QuantumComplexityTheory.Shallow2DBoundary
