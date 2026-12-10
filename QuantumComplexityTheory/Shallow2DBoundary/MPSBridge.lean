import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic

/-!

# shallow-2d formalization: product states as bond-`χ` matrix product states

`Basic.lean` defines the open-boundary matrix product state carrier `MPS n χ`, its
amplitude `MPS.amplitude` (a sum over all bond-index assignments
`Fin (n + 1) → Fin χ`), and the predicate `HasBond ψ χ` ("`ψ` has an MPS
representation of bond dimension `χ`").

This file bridges the two carriers used in the shallow-2d line: a state that is
a sum of `χ` product states has bond dimension at most `χ`. The main result is

`hasBond_of_sum_productVec : HasBond (fun x => ∑ k, ∏ i, φ k i (x i)) χ`.

The witness MPS uses trivial boundary vectors `left ≡ 1`, `right ≡ 1` and the
diagonal tensors `tensor i b k k' = if k = k' then φ k i b else 0`. The diagonal
tensors force every bond assignment `Fin (n + 1) → Fin χ` to be constant, so the
`Fin (n + 1)` index sum collapses to the `χ`-term sum over the constant value
(lemma `sum_prod_diag_eq_sum`); no reordering of the bond sum is needed beyond
that collapse.

Note on the boundary vectors. A single product state is the `χ = 1` case, where
`Fin 1` has one element and the "sum" is a single term. For `χ ≥ 2` the boundary
vectors must be **all ones**: with `left = δ_0` only the `k = 0` summand
survives, so the amplitude would be the single product state `k = 0` rather than
the sum over all `k`. The all-ones choice is the standard "bond index = branch
label" contraction.

Both boundary vectors contribute the constant `1`, hence the amplitude is
exactly the `χ`-term sum. The construction is *not* claimed to be minimal: this
file proves `HasBond ψ χ` for a `χ`-term sum, and says nothing about smaller bond
dimensions, about the converse direction `HasBond ψ χ → (ψ is a sum of χ product
states)`, or about the relation between `HasBond` and `cutRank`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### Product states -/

/-- **The product state** with one local amplitude function `φ i : Bool → ℂ` per
site: the amplitude of a bit string is the product of the local amplitudes at
the corresponding bits. -/
def productVec {n : ℕ} (φ : Fin n → Bool → ℂ) : State n := fun x => ∏ i, φ i (x i)

/-! ### The combinatorial collapse

The MPS of the next section has diagonal site tensors. A bond assignment whose
consecutive indices disagree anywhere then has at least one zero factor, so the
amplitude sum is supported on the constant assignments. The following lemma is
that statement, isolated from the MPS carrier. -/

/-- A function `b : Fin (n + 1) → χ` with no adjacent disagreement is constant. -/
lemma eq_const_of_forall_succ_eq {n χ : ℕ} (b : Fin (n + 1) → Fin χ)
    (h : ∀ i : Fin n, b i.castSucc = b i.succ) : b = fun _ => b 0 := by
  funext j
  exact Fin.induction rfl (fun i ih => (h i).symm.trans ih) j

/-- **The `Fin (n + 1)` bond sum collapses onto constant assignments.** Summing a
product of diagonal-tensor entries over all bond assignments is the same as
summing over the value of a constant assignment. -/
lemma sum_prod_diag_eq_sum {n χ : ℕ} (F : Fin χ → Fin n → ℂ) :
    (∑ b : Fin (n + 1) → Fin χ,
        ∏ i : Fin n, (if b i.castSucc = b i.succ then F (b i.castSucc) i else 0)) =
      ∑ k : Fin χ, ∏ i : Fin n, F k i := by
  classical
  -- Constant assignments are exactly those with no adjacent disagreement.
  have hiff : ∀ b : Fin (n + 1) → Fin χ,
      (b ∈ Finset.univ.image (fun k : Fin χ => (fun _ : Fin (n + 1) => k))) ↔
        ∀ i : Fin n, b i.castSucc = b i.succ := by
    intro b
    constructor
    · intro hb i
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hb
      rw [← hk]
    · intro h
      exact Finset.mem_image.mpr
        ⟨b 0, Finset.mem_univ _, (eq_const_of_forall_succ_eq b h).symm⟩
  -- Off the constant assignments the product has a zero factor.
  have hzero : ∀ b : Fin (n + 1) → Fin χ,
      b ∉ Finset.univ.image (fun k : Fin χ => (fun _ : Fin (n + 1) => k)) →
        (∏ i : Fin n, (if b i.castSucc = b i.succ then F (b i.castSucc) i else 0)) = 0 := by
    intro b hb
    by_contra hne
    apply hb
    exact (hiff b).mpr (fun i => by
      by_contra hi
      exact hne (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])))
  calc (∑ b : Fin (n + 1) → Fin χ,
        ∏ i : Fin n, (if b i.castSucc = b i.succ then F (b i.castSucc) i else 0))
      = ∑ b ∈ Finset.univ.image (fun k : Fin χ => (fun _ : Fin (n + 1) => k)),
          ∏ i : Fin n, (if b i.castSucc = b i.succ then F (b i.castSucc) i else 0) :=
        (Finset.sum_subset (Finset.subset_univ _) (fun b _ hb => hzero b hb)).symm
    _ = ∑ k : Fin χ, ∏ i : Fin n,
          (if (fun _ : Fin (n + 1) => k) i.castSucc = (fun _ : Fin (n + 1) => k) i.succ
            then F ((fun _ : Fin (n + 1) => k) i.castSucc) i else 0) :=
        Finset.sum_image (fun a _ b _ hab => by
          have h := congrFun hab 0
          simpa using h)
    _ = ∑ k : Fin χ, ∏ i : Fin n, F k i := by simp

/-! ### The MPS of a sum of product states -/

/-- The MPS with trivial boundary vectors and diagonal site tensors
`diag (fun k => φ k i b)` at site `i` and bit `b`.

Its amplitude is the `χ`-term sum `∑ k, ∏ i, φ k i (x i)`; see
`amplitude_productVecMPS`. -/
def productVecMPS {n χ : ℕ} (φ : Fin χ → Fin n → Bool → ℂ) : MPS n χ where
  left := fun _ => 1
  right := fun _ => 1
  tensor := fun i b k k' => if k = k' then φ k i b else 0

/-- **The amplitude of `productVecMPS` is the sum of the product states.** The
`Fin (n + 1)` bond assignment of `MPS.amplitude` collapses to the `χ`-term sum
because every site tensor is diagonal. -/
theorem amplitude_productVecMPS {n χ : ℕ} (φ : Fin χ → Fin n → Bool → ℂ)
    (x : BitString n) :
    (productVecMPS φ).amplitude x = ∑ k, ∏ i, φ k i (x i) := by
  classical
  have hterm : (productVecMPS φ).amplitude x =
      ∑ b : Fin (n + 1) → Fin χ,
        ∏ i : Fin n,
          (if b i.castSucc = b i.succ then φ (b i.castSucc) i (x i) else 0) := by
    unfold MPS.amplitude productVecMPS
    simp only [one_mul, mul_one]
  rw [hterm]
  exact sum_prod_diag_eq_sum (fun k i => φ k i (x i))

/-- **A sum of `χ` product states has bond dimension `χ`.** If `ψ x = ∑ k, ∏ i, φ k i
(x i)`, then `ψ` admits an `MPS n χ` representation, namely `productVecMPS φ`. -/
theorem hasBond_of_sum_productVec {n χ : ℕ} (φ : Fin χ → Fin n → Bool → ℂ) :
    HasBond (fun x => ∑ k, ∏ i, φ k i (x i)) χ :=
  ⟨productVecMPS φ, funext (fun x => (amplitude_productVecMPS φ x).symm)⟩

/-- **A single product state has bond dimension one** (`χ = 1`). This is the `χ = 1`
case of `hasBond_of_sum_productVec`, where the bond index has a single value. -/
theorem hasBond_productVec {n : ℕ} (φ : Fin n → Bool → ℂ) : HasBond (productVec φ) 1 := by
  have h : HasBond
      (fun x => ∑ k : Fin 1, ∏ i, (fun (_ : Fin 1) i b => φ i b) k i (x i)) 1 :=
    hasBond_of_sum_productVec (χ := 1) (fun (_ : Fin 1) i b => φ i b)
  have hfun : (fun x => ∑ k : Fin 1, ∏ i, (fun (_ : Fin 1) i b => φ i b) k i (x i)) =
      productVec φ := by
    funext x
    simp [productVec]
  rw [hfun] at h
  exact h

/-- **A sum of two product states has bond dimension two** (`χ = 2`), spelled out. -/
theorem hasBond_of_add_productVec {n : ℕ} (φ ψ : Fin n → Bool → ℂ) :
    HasBond (fun x => productVec φ x + productVec ψ x) 2 := by
  have h : HasBond
      (fun x => ∑ k : Fin 2,
        ∏ i, (fun k i b => if (k : Fin 2) = 0 then φ i b else ψ i b) k i (x i)) 2 :=
    hasBond_of_sum_productVec (χ := 2)
      (fun k i b => if (k : Fin 2) = 0 then φ i b else ψ i b)
  have hfun : (fun x => ∑ k : Fin 2,
      ∏ i, (fun k i b => if (k : Fin 2) = 0 then φ i b else ψ i b) k i (x i)) =
      (fun x => productVec φ x + productVec ψ x) := by
    funext x
    simp [productVec, Fin.sum_univ_two]
  rw [hfun] at h
  exact h

end

end QuantumComplexityTheory.Shallow2DBoundary
