/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.CliffordTruncation
import QuantumComplexityTheory.Shallow2DBoundary.CutInducedBlocks
import QuantumComplexityTheory.Shallow2DBoundary.EffectiveComponents
import QuantumComplexityTheory.Shallow2DBoundary.AverageDeviationCMI

set_option autoImplicit false

/-!

# Entropy additivity for block product states

A block product state is a tensor product of local factors, one per block of a
pairwise disjoint covering family `P`. Its Born distribution factorizes over the
blocks (already proved in `CutInducedBlocks.lean`). This file proves the missing
entropy-side statement: the region entropy of the Born distribution is additive
over the blocks,

`H(S) = ∑_A c_A · H( local marginal of φ_A on S ∩ A )`,

with constants `c_A` that do not depend on `S`. This is the hypothesis
`regionEntropy p S = ∑ b ∈ P, g b (S ∩ b)` of
`classicalCMI_eq_zero_of_block_additive`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-! ### 1. Splitting an assignment on a cut into one piece per block -/

/-- A covering family contains a block through every site. -/
lemma exists_mem_of_cover {n : ℕ} {P : Finset (Finset (Fin n))}
    (hcover : P.biUnion id = Finset.univ) (q : Fin n) :
    ∃ B, B ∈ P ∧ q ∈ B := by
  refine Finset.mem_biUnion.mp ?_
  rw [show P.biUnion (fun B : Finset (Fin n) => B) = Finset.univ from hcover]
  exact Finset.mem_univ q

/-- A block of `P` through the site `q`. -/
def coverBlock {n : ℕ} (P : Finset (Finset (Fin n))) (hcover : P.biUnion id = Finset.univ)
    (q : Fin n) : Finset (Fin n) := Classical.choose (exists_mem_of_cover hcover q)

lemma coverBlock_mem {n : ℕ} {P : Finset (Finset (Fin n))} (hcover : P.biUnion id = Finset.univ)
    (q : Fin n) : coverBlock P hcover q ∈ P :=
  (Classical.choose_spec (exists_mem_of_cover hcover q)).1

lemma mem_coverBlock {n : ℕ} {P : Finset (Finset (Fin n))} (hcover : P.biUnion id = Finset.univ)
    (q : Fin n) : q ∈ coverBlock P hcover q :=
  (Classical.choose_spec (exists_mem_of_cover hcover q)).2

/-- Two blocks of a pairwise disjoint family cannot share a site. -/
lemma eq_of_mem_two_blocks {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) {A B : Finset (Fin n)}
    (hA : A ∈ P) (hB : B ∈ P) {q : Fin n} (hqA : q ∈ A) (hqB : q ∈ B) : A = B := by
  by_contra h
  exact Finset.disjoint_left.mp (hdisj A hA B hB h) hqA hqB

/-- Evaluating a block-indexed family on the piece at `q` only depends on the
site `q`, not on which block through `q` is used to label it. -/
lemma eval_coverBlock {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) (hcover : P.biUnion id = Finset.univ)
    {S : Finset (Fin n)} (f : ∀ A : ↥P, (↥(S ∩ (A : Finset (Fin n))) → Bool))
    (q : Fin n) (hqS : q ∈ S) (A : ↥P) (hqA : q ∈ (A : Finset (Fin n))) :
    f ⟨coverBlock P hcover q, coverBlock_mem hcover q⟩
        ⟨q, Finset.mem_inter.mpr ⟨hqS, mem_coverBlock hcover q⟩⟩ =
      f A ⟨q, Finset.mem_inter.mpr ⟨hqS, hqA⟩⟩ := by
  have hBA : coverBlock P hcover q = (A : Finset (Fin n)) :=
    eq_of_mem_two_blocks hdisj (coverBlock_mem hcover q) A.2 (mem_coverBlock hcover q) hqA
  have h : (⟨coverBlock P hcover q, coverBlock_mem hcover q⟩ : ↥P) = A := Subtype.ext hBA
  subst h
  rfl

/-- **An assignment on `S` is one piece per block.** -/
def splitAssignEquiv {n : ℕ} (P : Finset (Finset (Fin n)))
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ) (S : Finset (Fin n)) :
    (↥S → Bool) ≃ ∀ A : ↥P, (↥(S ∩ (A : Finset (Fin n))) → Bool) where
  toFun a := fun A => cutPieceAssign S A a
  invFun f q :=
    f ⟨coverBlock P hcover (q : Fin n), coverBlock_mem hcover _⟩
      ⟨q, Finset.mem_inter.mpr ⟨q.2, mem_coverBlock hcover _⟩⟩
  left_inv := by
    intro a
    funext q
    rfl
  right_inv := by
    intro f
    funext A t
    exact eval_coverBlock hdisj hcover f (t : Fin n) (Finset.mem_inter.mp t.2).1 A
      (Finset.mem_inter.mp t.2).2

/-- **Fubini over the blocks**: summing a product of block functions over the
assignments of `S` is the product of the local sums. -/
lemma sum_prod_cutPieceAssign {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ) (S : Finset (Fin n))
    (u : (A : ↥P) → (↥(S ∩ (A : Finset (Fin n))) → Bool) → ℝ) :
    ∑ a : ↥S → Bool, ∏ A : ↥P, u A (cutPieceAssign S A a)
      = ∏ A : ↥P, ∑ b : ↥(S ∩ (A : Finset (Fin n))) → Bool, u A b := by
  classical
  have h := Fintype.prod_sum (ι := ↥P)
    (κ := fun A : ↥P => (↥(S ∩ (A : Finset (Fin n))) → Bool)) (R := ℝ) (fun A b => u A b)
  refine Eq.trans (Fintype.sum_equiv (splitAssignEquiv P hdisj hcover S)
    (fun a => ∏ A : ↥P, u A (cutPieceAssign S A a))
    (fun x => ∏ A : ↥P, u A (x A)) (fun a => rfl)) ?_
  exact h.symm

/-- **The local marginal masses sum to the local total mass**, whatever the
subsets `T ⊆ A`. -/
lemma sum_marginalMassOn {n : ℕ} (A : Finset (Fin n)) (σ : (↥A → Bool) → ℂ)
    {T : Finset (Fin n)} (h : T ⊆ A) :
    ∑ b : ↥T → Bool, marginalMassOn A σ T h b = ∑ y : ↥A → Bool, Complex.normSq (σ y) := by
  classical
  simp only [marginalMassOn]
  exact Finset.sum_fiberwise_of_maps_to (fun y _ => Finset.mem_univ _) _

/-! ### 2. The Born distribution of a block product state -/

/-- The marginal of the Born distribution is the unnormalised marginal mass. -/
lemma marginal_eq_marginalMass {n : ℕ} (ψ : State n) (S : Finset (Fin n)) (a : ↥S → Bool) :
    marginal (genProb ψ) S a = marginalMass ψ S a := by
  classical
  unfold marginal marginalMass genProb
  rw [Finset.sum_filter]
  have h1 : (∑ c : ComplAssign S, Complex.normSq (ψ (glueBits S a c))) =
      ∑ q : (↥S → Bool) × ComplAssign S,
        (if q.1 = a then Complex.normSq (ψ (glueBits S q.1 q.2)) else 0) := by
    rw [Fintype.sum_prod_type]
    simp
  have h2 : (∑ q : (↥S → Bool) × ComplAssign S,
        (if q.1 = a then Complex.normSq (ψ (glueBits S q.1 q.2)) else 0)) =
      ∑ x : BitString n, (if restrictBits S x = a then Complex.normSq (ψ x) else 0) := by
    refine Fintype.sum_equiv (cutSplitEquiv S) _ _ (fun q => ?_)
    obtain ⟨x, c⟩ := q
    change (if x = a then Complex.normSq (ψ (glueBits S x c)) else 0) =
      (if restrictBits S (glueBits S x c) = a then Complex.normSq (ψ (glueBits S x c)) else 0)
    rw [restrictBits_glueBits_eq]
  exact h1.trans h2

/-- **The marginal of the Born distribution of a block product is the product of
the local marginal masses.** -/
lemma marginal_blockProduct {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    {S : Finset (Fin n)} (a : ↥S → Bool) :
    marginal (genProb (blockProduct P φ)) S a =
      ∏ A : ↥P, marginalMassOn (A : Finset (Fin n)) (φ A)
        (S ∩ (A : Finset (Fin n))) Finset.inter_subset_right
        (cutPieceAssign S (A : Finset (Fin n)) a) := by
  rw [marginal_eq_marginalMass]
  exact marginalMass_blockProduct hdisj hcover φ a

/-- A product of masses times the logarithm of the product. -/
lemma mul_log_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ x ∈ s, f x) * Real.log (∏ x ∈ s, f x) = (∏ x ∈ s, f x) * ∑ x ∈ s, Real.log (f x) := by
  by_cases h : ∏ x ∈ s, f x = 0
  · rw [h]
    simp
  · have hf : ∀ x ∈ s, f x ≠ 0 := by
      intro x hx h0
      exact h (Finset.prod_eq_zero hx h0)
    rw [Real.log_prod hf]

/-- The weight that equals `v` on the block `a₀` and `1` on every other block. -/
def blockWeight {n : ℕ} {P : Finset (Finset (Fin n))} (S : Finset (Fin n)) (a₀ : ↥P)
    (v : (↥(S ∩ (a₀ : Finset (Fin n))) → Bool) → ℝ)
    (B : ↥P) (b : ↥(S ∩ (B : Finset (Fin n))) → Bool) : ℝ :=
  if h : B = a₀ then
    v (fun q => b ⟨(q : Fin n), Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp q.2).1,
      by rw [Subtype.ext_iff.mp h]; exact (Finset.mem_inter.mp q.2).2⟩⟩)
  else 1

lemma blockWeight_self {n : ℕ} {P : Finset (Finset (Fin n))} {S : Finset (Fin n)}
    {a₀ : ↥P} (v : (↥(S ∩ (a₀ : Finset (Fin n))) → Bool) → ℝ)
    (b : ↥(S ∩ (a₀ : Finset (Fin n))) → Bool) : blockWeight S a₀ v a₀ b = v b := by
  unfold blockWeight
  rw [dite_eq_left rfl]

lemma blockWeight_other {n : ℕ} {P : Finset (Finset (Fin n))} {S : Finset (Fin n)}
    {a₀ B : ↥P} (hB : B ≠ a₀) (v : (↥(S ∩ (a₀ : Finset (Fin n))) → Bool) → ℝ)
    (b : ↥(S ∩ (B : Finset (Fin n))) → Bool) : blockWeight S a₀ v B b = 1 := by
  unfold blockWeight
  rw [dite_eq_right hB]

/-- **Fubini over the blocks with one weighted block.** -/
lemma sum_prod_cutPieceAssign_weighted {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ) (S : Finset (Fin n))
    (m : (A : ↥P) → (↥(S ∩ (A : Finset (Fin n))) → Bool) → ℝ)
    (a₀ : ↥P) (v : (↥(S ∩ (a₀ : Finset (Fin n))) → Bool) → ℝ) :
    ∑ a : ↥S → Bool, (∏ B : ↥P, m B (cutPieceAssign S B a)) * v (cutPieceAssign S a₀ a)
      = (∑ b, m a₀ b * v b) * ∏ B ∈ Finset.univ.erase a₀, (∑ b, m B b) := by
  classical
  have hwother : ∀ B ∈ Finset.univ.erase a₀, ∀ b, blockWeight S a₀ v B b = 1 := by
    intro B hB b
    exact blockWeight_other (Finset.ne_of_mem_erase hB) v b
  have hpoint : ∀ a : ↥S → Bool,
      (∏ B : ↥P, m B (cutPieceAssign S B a)) * v (cutPieceAssign S a₀ a)
        = ∏ B : ↥P, (m B (cutPieceAssign S B a) * blockWeight S a₀ v B (cutPieceAssign S B a)) := by
    intro a
    rw [Finset.prod_mul_distrib]
    have hw : ∏ B : ↥P, blockWeight S a₀ v B (cutPieceAssign S B a)
        = v (cutPieceAssign S a₀ a) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀), blockWeight_self]
      rw [Finset.prod_eq_one (fun B hB => hwother B hB _), mul_one]
    rw [hw]
  have hprod : ∏ B : ↥P, (∑ b, m B b * blockWeight S a₀ v B b)
      = (∑ b, m a₀ b * v b) * ∏ B ∈ Finset.univ.erase a₀, (∑ b, m B b) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀)]
    congr 1
    · exact Finset.sum_congr rfl (fun b _ => by rw [blockWeight_self])
    · apply Finset.prod_congr rfl
      intro B hB
      exact Finset.sum_congr rfl (fun b _ => by rw [hwother B hB b, mul_one])
  calc ∑ a : ↥S → Bool, (∏ B : ↥P, m B (cutPieceAssign S B a)) * v (cutPieceAssign S a₀ a)
      = ∑ a : ↥S → Bool,
          ∏ B : ↥P, (m B (cutPieceAssign S B a) * blockWeight S a₀ v B (cutPieceAssign S B a)) :=
        Finset.sum_congr rfl (fun a _ => hpoint a)
    _ = ∏ B : ↥P, ∑ b, m B b * blockWeight S a₀ v B b :=
        sum_prod_cutPieceAssign hdisj hcover S (fun B b => m B b * blockWeight S a₀ v B b)
    _ = (∑ b, m a₀ b * v b) * ∏ B ∈ Finset.univ.erase a₀, (∑ b, m B b) := hprod

/-! ### 3. Entropy additivity over the blocks -/

/-- Entropy of the local marginal of a local factor on a subset `T ⊆ A` of its
block, written as the negative of a sum. -/
def localEntropy {n : ℕ} (A : Finset (Fin n)) (σ : (↥A → Bool) → ℂ) (T : Finset (Fin n))
    (h : T ⊆ A) : ℝ :=
  -∑ b, marginalMassOn A σ T h b * Real.log (marginalMassOn A σ T h b)

/-- It is the Shannon entropy of the local marginal. -/
lemma localEntropy_eq {n : ℕ} (A : Finset (Fin n)) (σ : (↥A → Bool) → ℂ) (T : Finset (Fin n))
    (h : T ⊆ A) : localEntropy A σ T h = shannonEntropy (marginalMassOn A σ T h) := rfl

/-- **Fubini over the blocks, weighted by the logarithm of one block's mass.** This
is the per-block identity behind entropy additivity. -/
lemma sum_prod_cutPieceAssign_log {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ) (S : Finset (Fin n))
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ) (A : ↥P) :
    (∑ a : ↥S → Bool,
        (∏ B : ↥P, marginalMassOn (B : Finset (Fin n)) (φ B) (S ∩ (B : Finset (Fin n)))
          Finset.inter_subset_right (cutPieceAssign S (B : Finset (Fin n)) a)) *
        Real.log (marginalMassOn (A : Finset (Fin n)) (φ A) (S ∩ (A : Finset (Fin n)))
          Finset.inter_subset_right (cutPieceAssign S (A : Finset (Fin n)) a)))
      = (∑ b, marginalMassOn (A : Finset (Fin n)) (φ A) (S ∩ (A : Finset (Fin n)))
          Finset.inter_subset_right b *
          Real.log (marginalMassOn (A : Finset (Fin n)) (φ A) (S ∩ (A : Finset (Fin n)))
          Finset.inter_subset_right b)) *
        ∏ B ∈ Finset.univ.erase A, ∑ y : ↥((B : Finset (Fin n))) → Bool, genProb (φ B) y := by
  have hw := sum_prod_cutPieceAssign_weighted hdisj hcover S
    (fun B b => marginalMassOn (B : Finset (Fin n)) (φ B) (S ∩ (B : Finset (Fin n)))
      Finset.inter_subset_right b) A
    (fun b => Real.log (marginalMassOn (A : Finset (Fin n)) (φ A) (S ∩ (A : Finset (Fin n)))
      Finset.inter_subset_right b))
  have h2 : (∏ B ∈ Finset.univ.erase A, ∑ b, marginalMassOn (B : Finset (Fin n)) (φ B)
          (S ∩ (B : Finset (Fin n))) Finset.inter_subset_right b)
      = ∏ B ∈ Finset.univ.erase A, ∑ y : ↥((B : Finset (Fin n))) → Bool, genProb (φ B) y :=
    Finset.prod_congr rfl (fun B _ => sum_marginalMassOn _ _ _)
  exact hw.trans (congrArg₂ (fun (x y : ℝ) => x * y) rfl h2)

/-- The block function whose sum over the blocks is the region entropy of a block
product state. -/
def blockEntropyFun {n : ℕ} (P : Finset (Finset (Fin n)))
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (b : Finset (Fin n)) (T : Finset (Fin n)) : ℝ :=
  if hb : b ∈ P then
    (∏ B ∈ Finset.univ.erase (⟨b, hb⟩ : ↥P),
        ∑ y : ↥((B : Finset (Fin n))) → Bool, genProb (φ B) y) *
      (if hT : T ⊆ b then localEntropy b (φ ⟨b, hb⟩) T hT else 0)
  else 0

/-- **Entropy additivity for block product states.** The region entropy of the Born
distribution of a block product state is additive over the blocks:
`H(S) = ∑_A c_A · H_A(S ∩ A)`, where `H_A` is the entropy of the local marginal of
the factor `φ_A` and the weight `c_A` (the product of the total masses of the other
factors) does not depend on `S`. -/
theorem regionEntropy_blockProduct {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (S : Finset (Fin n)) :
    regionEntropy (genProb (blockProduct P φ)) S
      = ∑ A : ↥P, (∏ B ∈ Finset.univ.erase A,
          ∑ y : ↥((B : Finset (Fin n))) → Bool, genProb (φ B) y) *
        localEntropy (A : Finset (Fin n)) (φ A) (S ∩ (A : Finset (Fin n)))
          Finset.inter_subset_right := by
  classical
  have hmarg : ∀ a : ↥S → Bool,
      marginal (genProb (blockProduct P φ)) S a =
        ∏ A : ↥P, marginalMassOn (A : Finset (Fin n)) (φ A) (S ∩ (A : Finset (Fin n)))
          Finset.inter_subset_right (cutPieceAssign S (A : Finset (Fin n)) a) :=
    fun a => marginal_blockProduct hdisj hcover φ a
  have hlog : ∀ a : ↥S → Bool,
      marginal (genProb (blockProduct P φ)) S a *
          Real.log (marginal (genProb (blockProduct P φ)) S a)
        = ∑ A : ↥P, (∏ B : ↥P, marginalMassOn (B : Finset (Fin n)) (φ B)
              (S ∩ (B : Finset (Fin n))) Finset.inter_subset_right
              (cutPieceAssign S (B : Finset (Fin n)) a)) *
            Real.log (marginalMassOn (A : Finset (Fin n)) (φ A) (S ∩ (A : Finset (Fin n)))
              Finset.inter_subset_right (cutPieceAssign S (A : Finset (Fin n)) a)) := by
    intro a
    rw [hmarg a, mul_log_prod, Finset.mul_sum]
  have hneg : ∀ a : ↥S → Bool,
      -(marginal (genProb (blockProduct P φ)) S a *
          Real.log (marginal (genProb (blockProduct P φ)) S a))
        = -∑ A : ↥P, (∏ B : ↥P, marginalMassOn (B : Finset (Fin n)) (φ B)
              (S ∩ (B : Finset (Fin n))) Finset.inter_subset_right
              (cutPieceAssign S (B : Finset (Fin n)) a)) *
            Real.log (marginalMassOn (A : Finset (Fin n)) (φ A) (S ∩ (A : Finset (Fin n)))
              Finset.inter_subset_right (cutPieceAssign S (A : Finset (Fin n)) a)) := by
    intro a
    rw [hlog a]
  unfold regionEntropy shannonEntropy
  refine Eq.trans (Finset.sum_neg_distrib (fun a => marginal (genProb (blockProduct P φ)) S a *
    Real.log (marginal (genProb (blockProduct P φ)) S a))).symm ?_
  refine Eq.trans (Finset.sum_congr rfl (fun a _ => hneg a)) ?_
  refine Eq.trans (Finset.sum_congr rfl (fun a _ => (Finset.sum_neg_distrib _).symm)) ?_
  refine Eq.trans Finset.sum_comm ?_
  refine Eq.trans (Finset.sum_congr rfl (fun A _ => Finset.sum_neg_distrib _)) ?_
  exact Finset.sum_congr rfl (fun A _ => by
    rw [sum_prod_cutPieceAssign_log hdisj hcover S φ A]
    unfold localEntropy
    ring)

/-- **Entropy additivity, block-additive form**: the hypothesis
`regionEntropy p S = ∑ b ∈ P, g b (S ∩ b)` of `classicalCMI_eq_zero_of_block_additive`. -/
theorem regionEntropy_blockProduct' {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    (S : Finset (Fin n)) :
    regionEntropy (genProb (blockProduct P φ)) S = ∑ b ∈ P, blockEntropyFun P φ b (S ∩ b) := by
  classical
  rw [regionEntropy_blockProduct hdisj hcover φ S]
  rw [← Finset.sum_attach P (fun b => blockEntropyFun P φ b (S ∩ b)), Finset.attach_eq_univ]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  unfold blockEntropyFun
  rw [dite_eq_left A.2, dite_eq_left Finset.inter_subset_right]

/-- **The classical conditional mutual information vanishes across blocks that
separate `A` from `C`**, for the Born distribution of a block product state. No
condition is imposed on `B`. -/
theorem classicalCMI_eq_zero_of_blockProduct {n : ℕ} {P : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hcover : P.biUnion id = Finset.univ)
    (φ : (A : ↥P) → (↥(A : Finset (Fin n)) → Bool) → ℂ)
    {A B C : Finset (Fin n)} (hsep : ∀ b ∈ P, (A ∩ b).Nonempty → C ∩ b = ∅) :
    classicalCMI (genProb (blockProduct P φ)) A B C = 0 :=
  classicalCMI_eq_zero_of_block_additive _ P (blockEntropyFun P φ)
    (fun S => regionEntropy_blockProduct' hdisj hcover φ S) hsep

end

end QuantumComplexityTheory.Shallow2DBoundary
