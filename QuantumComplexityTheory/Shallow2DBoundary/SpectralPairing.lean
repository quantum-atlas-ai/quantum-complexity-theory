/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ReducedStateFactor
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# P39-3, spectral pairing

Source: `RANK1-COVER-P39.md`, §2.3, lemma P39-3 in its strict form, the identities (2.3) and (2.4)
(inventory: P39-3); summary in `PAPER-STRUCTURED-v20.md` §9.47.3.

**Minimal model.** A pure state is a state `σ` on a block `C` (the repository's `(↥C → Bool) → ℂ`); a
region `T ⊆ C` splits `C` into `T` and `C \ T`; the reduced density matrices are the repository's
`rhoOn C σ T` and `rhoOn C σ (relCompl C T)`.

**What is proved.**

*The pairing law (2.3).* `spectral_pairing_charpoly`: the characteristic polynomials of the two reduced
states agree up to a power of `X`,
`X ^ |C \ T| * charpoly ρ_T = X ^ |T| * charpoly ρ_{C∖T}` (the exponents count the configurations of the
regions). `spectral_pairing`: the roots other than `0` of the two characteristic polynomials coincide as
multisets — the nonzero eigenvalues, with multiplicities, are the same ("the smaller one is padded with
zeros"). The proof is not the Schmidt decomposition of the source: `ρ_T = M Mᴴ` for the cut matrix `M`,
`ρ_{C∖T}` is the transpose of `Mᴴ M`, and Mathlib's `Matrix.charpoly_mul_comm'` for rectangular matrices
gives the identity.

*Purity pairing.* `purity_pairing`: `Tr ρ_T² = Tr ρ_{C∖T}²`. The impurity test gives the same number on
either side of the cut.

*The spectral certificate and its soundness.* `RhoOn ρ T` is the marginal of a density matrix `ρ` on
`C` (the partial trace over `C \ T`), `IsPureState ρ` says that `ρ` is `|σ⟩⟨σ|`. `spectral_certificate_sound`:
if the nonzero spectra of the two marginals `RhoOn ρ T` and `RhoOn ρ (C \ T)` of a bipartition differ, `ρ`
is not pure — a pure state satisfies the pairing law. This is the "spectral impurity certificate" of the
source: a comparison of the two sides of a bipartition of `S`.

*The budget claims (2.4).* In the source a device gets the marginal on a set `X` only when `|X| + 1 ≤ k`
(the set is paired with one qubit outside `S`). `two_sided_budget`: the certificate compares the two sides
of the bipartition `T`, `C \ T`, so it needs both marginals, and forces `|C| ≤ 2k - 2`, the identity (2.4)
of the source. `balanced_budget`: on a balanced cut `k ≥ |C| / 2 + 1`, the `Ω(n)` of the source.

**What the budget does and does not rest on.** That the certificate needs both marginals is its format
(a comparison), not a consequence of the pairing law: `purity_pairing` shows that the single number
`Tr ρ²` is the same on both sides, so a device content with that number would learn nothing from the
second side; the comparison of the full nonzero spectra needs both. `one_side_budget` records the
one-sided cost for completeness. The rule `|X| + 1 ≤ k` is a hypothesis of `two_sided_budget`, the
device family `F_k` of the source is not modelled.

**Not formalised.** The device family `F_k`; the completeness of the spectral certificate (which mixed
states have a bipartition with mismatching spectra); the identification of the block reduced state
`rhoOn` with the full-state reduced state `Density.rho` beyond the block `C = univ`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.SpectralPairing

open scoped BigOperators
open Polynomial
open QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### The complement of the complement -/

/-- Taking the complement inside `C` twice returns the block. -/
lemma relCompl_relCompl {n : ℕ} {C T : Finset (Fin n)} (hT : T ⊆ C) :
    relCompl C (relCompl C T) = T := by
  ext q
  simp only [mem_relCompl]
  constructor
  · rintro ⟨hC, h⟩
    by_cases hq : q ∈ T
    · exact hq
    · exact absurd ⟨hC, hq⟩ h
  · intro hq
    exact ⟨hT hq, fun hc => hc.2 hq⟩

/-- The identification of the positions of `C \ (C \ T)` with those of `T`. -/
def complEquiv {n : ℕ} {C T : Finset (Fin n)} (hT : T ⊆ C) :
    (↥(relCompl C (relCompl C T))) ≃ (↥T) :=
  Equiv.subtypeEquivRight (fun q => by rw [relCompl_relCompl hT])

/-- The same identification on assignments. -/
def complFunEquiv {n : ℕ} {C T : Finset (Fin n)} (hT : T ⊆ C) :
    ((↥(relCompl C (relCompl C T)) → Bool)) ≃ (↥T → Bool) :=
  (complEquiv hT).arrowCongr (Equiv.refl Bool)

/-- Joining the assignment `b` of `C \ T` with the assignment `a` of `T` in the other order is the same
assignment on `C`. -/
lemma joinAssign_compl {n : ℕ} {C T : Finset (Fin n)} (hT : T ⊆ C) (a : ↥T → Bool)
    (b : ↥(relCompl C T) → Bool) :
    joinAssign C (relCompl C T) b ((complFunEquiv hT).symm a) = joinAssign C T a b := by
  funext q
  show (if h : (q : Fin n) ∈ relCompl C T then b ⟨q.1, h⟩
      else (complFunEquiv hT).symm a ⟨q.1, mem_relCompl.mpr ⟨q.2, h⟩⟩)
    = if h : (q : Fin n) ∈ T then a ⟨q.1, h⟩ else b ⟨q.1, mem_relCompl.mpr ⟨q.2, h⟩⟩
  by_cases hq : (q : Fin n) ∈ T
  · have hqU : (q : Fin n) ∉ relCompl C T := fun hc => (mem_relCompl.mp hc).2 hq
    rw [dite_eq_right hqU, dite_eq_left hq]
    rfl
  · have hqU : (q : Fin n) ∈ relCompl C T := mem_relCompl.mpr ⟨q.2, hq⟩
    rw [dite_eq_left hqU, dite_eq_right hq]

/-- Entries of the cut matrix. -/
lemma cutMatrixOn_entry {n : ℕ} (C : Finset (Fin n)) (σ : (↥C → Bool) → ℂ) (T : Finset (Fin n))
    (a : ↥T → Bool) (b : ↥(relCompl C T) → Bool) :
    cutMatrixOn C σ T a b = σ (joinAssign C T a b) := rfl

/-! ### Sums over two index sets -/

/-- A double sum re-indexed by an equivalence. -/
lemma sum_sum_equiv {γ δ M : Type*} [AddCommMonoid M] [Fintype γ] [Fintype δ]
    [DecidableEq γ] [DecidableEq δ] (e : γ ≃ δ) (f : δ → δ → M) :
    ∑ c : γ, ∑ c' : γ, f (e c) (e c') = ∑ a : δ, ∑ a' : δ, f a a' :=
  Fintype.sum_equiv e _ _ (fun c => Fintype.sum_equiv e _ _ (fun c' => rfl))

/-- Two pairs of nested sums can exchange places. -/
lemma sum_sum_swap {α β M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α → α → β → β → M) :
    (∑ x : α, ∑ x' : α, ∑ y : β, ∑ y' : β, f x x' y y')
      = ∑ y : β, ∑ y' : β, ∑ x : α, ∑ x' : α, f x x' y y' := by
  calc (∑ x : α, ∑ x' : α, ∑ y : β, ∑ y' : β, f x x' y y')
      = ∑ x : α, ∑ y : β, ∑ x' : α, ∑ y' : β, f x x' y y' := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ y : β, ∑ x : α, ∑ x' : α, ∑ y' : β, f x x' y y' := Finset.sum_comm
    _ = ∑ y : β, ∑ x : α, ∑ y' : β, ∑ x' : α, f x x' y y' := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ y : β, ∑ y' : β, ∑ x : α, ∑ x' : α, f x x' y y' := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]

/-! ### The pairing law (2.3) -/

/-- The reduced state on the complement is the transpose of `Mᴴ M`, where `M` is the cut matrix of `T`. -/
lemma rhoOn_compl_eq_transpose {n : ℕ} {C T : Finset (Fin n)} (hT : T ⊆ C)
    (σ : (↥C → Bool) → ℂ) :
    rhoOn C σ (relCompl C T) =
      Matrix.transpose (Matrix.conjTranspose (cutMatrixOn C σ T) * cutMatrixOn C σ T) := by
  rw [rhoOn_eq_mul_conjTranspose]
  funext b b'
  show (∑ c, cutMatrixOn C σ (relCompl C T) b c * star (cutMatrixOn C σ (relCompl C T) b' c))
      = ∑ a, star (cutMatrixOn C σ T a b') * cutMatrixOn C σ T a b
  simp only [cutMatrixOn_entry]
  have hsum : (∑ c : ↥(relCompl C (relCompl C T)) → Bool,
        σ (joinAssign C (relCompl C T) b c) * star (σ (joinAssign C (relCompl C T) b' c)))
      = ∑ a : ↥T → Bool,
        σ (joinAssign C (relCompl C T) b ((complFunEquiv hT).symm a))
          * star (σ (joinAssign C (relCompl C T) b' ((complFunEquiv hT).symm a))) := by
    rw [Equiv.sum_comp (complFunEquiv hT).symm
      (fun c => σ (joinAssign C (relCompl C T) b c)
        * star (σ (joinAssign C (relCompl C T) b' c)))]
  rw [hsum]
  simp only [joinAssign_compl hT]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- **The pairing law (2.3), as an identity of characteristic polynomials.** The exponents count the
assignments of the two regions. -/
theorem spectral_pairing_charpoly {n : ℕ} {C T : Finset (Fin n)} (hT : T ⊆ C)
    (σ : (↥C → Bool) → ℂ) :
    X ^ Fintype.card (↥(relCompl C T) → Bool) * (rhoOn C σ T).charpoly
      = X ^ Fintype.card (↥T → Bool) * (rhoOn C σ (relCompl C T)).charpoly := by
  rw [rhoOn_eq_mul_conjTranspose, rhoOn_compl_eq_transpose hT, Matrix.charpoly_transpose]
  exact Matrix.charpoly_mul_comm' (cutMatrixOn C σ T) (Matrix.conjTranspose (cutMatrixOn C σ T))

/-- **The pairing law (2.3).** The eigenvalues other than `0` of the two reduced states coincide, with
multiplicities. -/
theorem spectral_pairing {n : ℕ} {C T : Finset (Fin n)} (hT : T ⊆ C)
    (σ : (↥C → Bool) → ℂ) :
    ((rhoOn C σ T).charpoly.roots).filter (fun x : ℂ => x ≠ 0)
      = ((rhoOn C σ (relCompl C T)).charpoly.roots).filter (fun x : ℂ => x ≠ 0) := by
  have hp : (rhoOn C σ T).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hq : (rhoOn C σ (relCompl C T)).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have h := congrArg Polynomial.roots (spectral_pairing_charpoly hT σ)
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hp),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hq),
    Polynomial.roots_X_pow, Polynomial.roots_X_pow] at h
  refine (Multiset.ext).2 (fun x => ?_)
  have hcount := congrArg
    (fun s : Multiset ℂ => Multiset.count x (Multiset.filter (fun y => y ≠ 0) s)) h
  simpa using hcount

/-! ### Purity pairing -/

/-- **Purity pairing.** The impurity `Tr ρ²` of the reduced state is the same on both sides of the cut. -/
theorem purity_pairing {n : ℕ} {C T : Finset (Fin n)} (hT : T ⊆ C) (σ : (↥C → Bool) → ℂ) :
    Matrix.trace (rhoOn C σ T * rhoOn C σ T)
      = Matrix.trace (rhoOn C σ (relCompl C T) * rhoOn C σ (relCompl C T)) := by
  -- the summands of the two traces
  have hL : (∑ a : ↥T → Bool, (rhoOn C σ T * rhoOn C σ T) a a)
      = ∑ a : ↥T → Bool, ∑ a' : ↥T → Bool, ∑ b : ↥(relCompl C T) → Bool,
        ∑ b' : ↥(relCompl C T) → Bool,
        σ (joinAssign C T a b) * star (σ (joinAssign C T a' b))
          * (σ (joinAssign C T a' b') * star (σ (joinAssign C T a b'))) := by
    simp only [Matrix.mul_apply, rhoOn_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
  have hR : (∑ b : ↥(relCompl C T) → Bool,
        (rhoOn C σ (relCompl C T) * rhoOn C σ (relCompl C T)) b b)
      = ∑ b : ↥(relCompl C T) → Bool, ∑ b' : ↥(relCompl C T) → Bool,
        ∑ c : ↥(relCompl C (relCompl C T)) → Bool,
        ∑ c' : ↥(relCompl C (relCompl C T)) → Bool,
        σ (joinAssign C (relCompl C T) b c) * star (σ (joinAssign C (relCompl C T) b' c))
          * (σ (joinAssign C (relCompl C T) b' c') * star (σ (joinAssign C (relCompl C T) b c'))) := by
    simp only [Matrix.mul_apply, rhoOn_apply]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _
  show (∑ a : ↥T → Bool, (rhoOn C σ T * rhoOn C σ T) a a)
      = ∑ b : ↥(relCompl C T) → Bool,
        (rhoOn C σ (relCompl C T) * rhoOn C σ (relCompl C T)) b b
  rw [hL, hR]
  -- the two region indices of the left side go outmost
  rw [sum_sum_swap (fun (a a' : ↥T → Bool) (b b' : ↥(relCompl C T) → Bool) =>
    σ (joinAssign C T a b) * star (σ (joinAssign C T a' b))
      * (σ (joinAssign C T a' b') * star (σ (joinAssign C T a b'))))]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  -- the complement indices of the right side become indices of `T`
  rw [← sum_sum_equiv (complFunEquiv hT).symm (fun (c c' : ↥(relCompl C (relCompl C T)) → Bool) =>
    σ (joinAssign C (relCompl C T) b c) * star (σ (joinAssign C (relCompl C T) b' c))
      * (σ (joinAssign C (relCompl C T) b' c') * star (σ (joinAssign C (relCompl C T) b c'))))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [joinAssign_compl hT, joinAssign_compl hT, joinAssign_compl hT, joinAssign_compl hT]
  ring

/-! ### The budget claims (2.4) -/

/-- The two regions together are the whole block. -/
lemma card_relCompl_add {n : ℕ} {C T : Finset (Fin n)} (hT : T ⊆ C) :
    (relCompl C T).card + T.card = C.card := by
  have hdisj : Disjoint T (relCompl C T) := by
    rw [Finset.disjoint_left]
    intro q hqT hqC
    exact (mem_relCompl.mp hqC).2 hqT
  have hunion : T ∪ relCompl C T = C := by
    ext q
    simp only [Finset.mem_union, mem_relCompl]
    constructor
    · rintro (hq | ⟨hC, hq⟩)
      · exact hT hq
      · exact hC
    · intro hqC
      by_cases hq : q ∈ T
      · exact Or.inl hq
      · exact Or.inr ⟨hqC, hq⟩
  calc (relCompl C T).card + T.card = (T ∪ relCompl C T).card := by
        rw [Finset.card_union_of_disjoint hdisj]
        exact Nat.add_comm _ _
    _ = C.card := by rw [hunion]

/-- **The budget identity (2.4), for a certificate that needs both marginals.** A device that obtains a
marginal on a set `X` only when `|X| + 1 ≤ k` (the set is paired with one qubit outside), and that needs
the marginals of both `T` and `C \ T`, forces `|C| ≤ 2k - 2`. -/
theorem two_sided_budget {n : ℕ} {C T : Finset (Fin n)} (hT : T ⊆ C) {k : ℕ}
    (hT' : T.card + 1 ≤ k) (hU : (relCompl C T).card + 1 ≤ k) :
    C.card + 2 ≤ 2 * k := by
  have := card_relCompl_add hT
  omega

/-- **The budget of the impurity test is the smaller side.** By `purity_pairing` the test gives the same
number on either side, so one marginal is enough, and the smaller region is the cheaper one. -/
theorem one_side_budget {n : ℕ} {C T : Finset (Fin n)} (hT : T ⊆ C) {k : ℕ} :
    min T.card (relCompl C T).card + 1 ≤ k ↔
      (T.card + 1 ≤ k ∨ (relCompl C T).card + 1 ≤ k) := by
  omega

/-- **Balanced cut.** When the two regions have the same size, both readings give `k ≥ |C| / 2 + 1`. -/
theorem balanced_budget {n : ℕ} {C T : Finset (Fin n)} (hT : T ⊆ C) {k : ℕ}
    (hbal : (relCompl C T).card = T.card) (h : C.card + 2 ≤ 2 * k) :
    2 * T.card + 2 ≤ 2 * k := by
  have := card_relCompl_add hT
  omega

/-- On a balanced cut the one-sided budget is the same number: `k ≥ |T| + 1`. -/
theorem balanced_budget' {n : ℕ} {C T : Finset (Fin n)} (hT : T ⊆ C) {k : ℕ}
    (hbal : (relCompl C T).card = T.card) (h : min T.card (relCompl C T).card + 1 ≤ k) :
    2 * T.card + 2 ≤ 2 * k := by
  omega

/-! ### The spectral certificate -/

/-- The marginal of a density matrix `ρ` on `C`: the partial trace over `C \ T`. -/
def RhoOn {n : ℕ} {C : Finset (Fin n)} (ρ : Matrix (↥C → Bool) (↥C → Bool) ℂ) (T : Finset (Fin n)) :
    Matrix (↥T → Bool) (↥T → Bool) ℂ :=
  fun a a' => ∑ c : ↥(relCompl C T) → Bool, ρ (joinAssign C T a c) (joinAssign C T a' c)

/-- `ρ` is the density matrix `|σ⟩⟨σ|` of a pure state. -/
def IsPureState {n : ℕ} {C : Finset (Fin n)} (ρ : Matrix (↥C → Bool) (↥C → Bool) ℂ) : Prop :=
  ∃ σ : (↥C → Bool) → ℂ, ρ = Matrix.vecMulVec σ (fun x => star (σ x))

/-- The marginal of a pure density matrix is the reduced state `rhoOn`. -/
lemma RhoOn_pure {n : ℕ} {C T : Finset (Fin n)} (σ : (↥C → Bool) → ℂ) :
    RhoOn (Matrix.vecMulVec σ (fun x => star (σ x))) T = rhoOn C σ T := by
  funext a a'
  simp only [RhoOn, Matrix.vecMulVec_apply, rhoOn_apply]

/-- **Soundness of the spectral certificate.** If the nonzero spectra of the two marginals of the
bipartition `T`, `C \ T` differ, the density matrix on `C` is not pure: a pure state satisfies the
pairing law. -/
theorem spectral_certificate_sound {n : ℕ} {C T : Finset (Fin n)} (hT : T ⊆ C)
    (ρ : Matrix (↥C → Bool) (↥C → Bool) ℂ)
    (h : ((RhoOn ρ T).charpoly.roots).filter (fun x : ℂ => x ≠ 0)
        ≠ ((RhoOn ρ (relCompl C T)).charpoly.roots).filter (fun x : ℂ => x ≠ 0)) :
    ¬ IsPureState ρ := by
  rintro ⟨σ, rfl⟩
  rw [RhoOn_pure, RhoOn_pure] at h
  exact h (spectral_pairing hT σ)

end

end QuantumComplexityTheory.Shallow2DBoundary.SpectralPairing
