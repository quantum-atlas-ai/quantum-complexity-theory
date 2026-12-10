import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.Basic

/-!

# shallow-2d formalization: monotonicity of the MPS bond dimension

`Basic.lean` defines the open-boundary matrix product state carrier `MPS n χ`, its
amplitude `MPS.amplitude` (a sum over all bond-index assignments
`Fin (n + 1) → Fin χ`), and the predicate `HasBond ψ χ` ("`ψ` has an MPS
representation of bond dimension `χ`").

This file proves that `HasBond` is monotone in the bond dimension,

`HasBond.mono : HasBond ψ χ → χ ≤ χ' → HasBond ψ χ'`,

by zero-padding a bond-`χ` MPS to bond dimension `χ'`: the padded boundary
vectors and site tensors are the originals on the image of the embedding
`Fin.castLE hχ : Fin χ → Fin χ'` and zero elsewhere. Every bond assignment
`Fin (n + 1) → Fin χ'` that leaves that image has at least one zero factor (a zero
boundary vector at site `0`, or a zero site tensor on the first step that
escapes), so the amplitude sum over `Fin (n + 1) → Fin χ'` collapses onto the
assignments that stay inside the image. Those are in bijection with the
assignments `Fin (n + 1) → Fin χ` of the original MPS, and the amplitude is
unchanged (`MPS.amplitude_pad`).

The construction is *not* claimed to be tight: this file says nothing about the
smallest bond dimension of a state, about the converse direction
`HasBond ψ χ → (ψ is a sum of χ product states)`, or about the relation between
`HasBond` and `cutRank`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped BigOperators

/-! ### Zero padding of a bond index -/

/-- Membership in the image of `Fin.castLE hχ` implies the index bound. -/
lemma exists_castLE_eq {χ χ' : ℕ} (hχ : χ ≤ χ') (j : Fin χ') (h : (j : ℕ) < χ) :
    ∃ k : Fin χ, Fin.castLE hχ k = j :=
  ⟨⟨(j : ℕ), h⟩, Fin.ext rfl⟩

/-- The preimage witness of `exists_castLE_eq` is the expected element. -/
lemma choose_castLE_eq {χ χ' : ℕ} (hχ : χ ≤ χ') (j : Fin χ') (h : (j : ℕ) < χ)
    (hex : ∃ k : Fin χ, Fin.castLE hχ k = j) : hex.choose = ⟨(j : ℕ), h⟩ :=
  Fin.ext (by
    have hval := congrArg Fin.val (Classical.choose_spec hex)
    simpa using hval)

/-- Zero padding of a vector on the bond indices: keep the entries in the image
of `Fin.castLE hχ : Fin χ → Fin χ'` and set the others to zero. -/
def padVec {χ χ' : ℕ} (hχ : χ ≤ χ') (v : Fin χ → ℂ) : Fin χ' → ℂ :=
  fun j => if h : ∃ k : Fin χ, Fin.castLE hχ k = j then v h.choose else 0

/-- Inside the image of the embedding the padded vector agrees with the
original. -/
lemma padVec_of_lt {χ χ' : ℕ} (hχ : χ ≤ χ') (v : Fin χ → ℂ) (j : Fin χ')
    (h : (j : ℕ) < χ) : padVec hχ v j = v ⟨(j : ℕ), h⟩ := by
  unfold padVec
  rw [dite_eq_left (exists_castLE_eq hχ j h)]
  exact congrArg v (choose_castLE_eq hχ j h _)

/-- Outside the image of the embedding the padded vector vanishes. -/
lemma padVec_eq_zero {χ χ' : ℕ} (hχ : χ ≤ χ') (v : Fin χ → ℂ) (j : Fin χ')
    (h : χ ≤ (j : ℕ)) : padVec hχ v j = 0 := by
  unfold padVec
  rw [dite_eq_right]
  rintro ⟨k, hk⟩
  have hval : (j : ℕ) = (k : ℕ) := by rw [← hk]; rfl
  omega

/-- Zero padding of a site tensor: keep the `χ × χ` block indexed by the image of
`Fin.castLE hχ` and set the rest of the `χ' × χ'` matrix to zero. -/
def padTensor {χ χ' : ℕ} (hχ : χ ≤ χ') (T : Matrix (Fin χ) (Fin χ) ℂ) :
    Matrix (Fin χ') (Fin χ') ℂ :=
  fun j j' =>
    if hj : ∃ k : Fin χ, Fin.castLE hχ k = j then
      if hj' : ∃ k' : Fin χ, Fin.castLE hχ k' = j' then
        T hj.choose hj'.choose
      else 0
    else 0

/-- Inside the image of the embedding the padded tensor agrees with the
original. -/
lemma padTensor_of_lt {χ χ' : ℕ} (hχ : χ ≤ χ') (T : Matrix (Fin χ) (Fin χ) ℂ)
    (j j' : Fin χ') (hj : (j : ℕ) < χ) (hj' : (j' : ℕ) < χ) :
    padTensor hχ T j j' = T ⟨(j : ℕ), hj⟩ ⟨(j' : ℕ), hj'⟩ := by
  unfold padTensor
  rw [dite_eq_left (exists_castLE_eq hχ j hj),
    dite_eq_left (exists_castLE_eq hχ j' hj')]
  congr 2
  · exact choose_castLE_eq hχ j hj _
  · exact choose_castLE_eq hχ j' hj' _

/-- A padded tensor with first index outside the image vanishes. -/
lemma padTensor_eq_zero_of_left {χ χ' : ℕ} (hχ : χ ≤ χ')
    (T : Matrix (Fin χ) (Fin χ) ℂ) (j j' : Fin χ') (h : χ ≤ (j : ℕ)) :
    padTensor hχ T j j' = 0 := by
  unfold padTensor
  rw [dite_eq_right]
  rintro ⟨k, hk⟩
  have hval : (j : ℕ) = (k : ℕ) := by rw [← hk]; rfl
  omega

/-- A padded tensor with second index outside the image vanishes. -/
lemma padTensor_eq_zero_of_right {χ χ' : ℕ} (hχ : χ ≤ χ')
    (T : Matrix (Fin χ) (Fin χ) ℂ) (j j' : Fin χ') (h : χ ≤ (j' : ℕ)) :
    padTensor hχ T j j' = 0 := by
  unfold padTensor
  by_cases hj : ∃ k : Fin χ, Fin.castLE hχ k = j
  · rw [dite_eq_left hj, dite_eq_right]
    rintro ⟨k', hk'⟩
    have hval : (j' : ℕ) = (k' : ℕ) := by rw [← hk']; rfl
    omega
  · rw [dite_eq_right hj]

/-! ### The padded MPS -/

/-- **Zero padding of an MPS.** The bond-`χ` MPS `m` is embedded into bond
dimension `χ'` by padding every boundary vector and every site tensor with
zeros outside the image of `Fin.castLE hχ`; the amplitude is unchanged
(`MPS.amplitude_pad`). -/
def MPS.pad {n χ χ' : ℕ} (hχ : χ ≤ χ') (m : MPS n χ) : MPS n χ' where
  left := padVec hχ m.left
  right := padVec hχ m.right
  tensor i b := padTensor hχ (m.tensor i b)

@[simp] lemma MPS.pad_left {n χ χ' : ℕ} (hχ : χ ≤ χ') (m : MPS n χ) (j : Fin χ') :
    (m.pad hχ).left j = padVec hχ m.left j := rfl

@[simp] lemma MPS.pad_right {n χ χ' : ℕ} (hχ : χ ≤ χ') (m : MPS n χ) (j : Fin χ') :
    (m.pad hχ).right j = padVec hχ m.right j := rfl

@[simp] lemma MPS.pad_tensor {n χ χ' : ℕ} (hχ : χ ≤ χ') (m : MPS n χ)
    (i : Fin n) (b : Bool) (j j' : Fin χ') :
    (m.pad hχ).tensor i b j j' = padTensor hχ (m.tensor i b) j j' := rfl

/-! ### The amplitude is unchanged -/

/-- Restrict a bond assignment in `Fin χ'` that stays inside the image of the
embedding to a bond assignment in `Fin χ`. -/
def restrictFun {n χ χ' : ℕ} (b : Fin (n + 1) → Fin χ')
    (h : ∀ k, (b k : ℕ) < χ) : Fin (n + 1) → Fin χ :=
  fun k => ⟨(b k : ℕ), h k⟩

/-- **The padded amplitude summand agrees with the original summand** on the
bond assignments that stay inside the image. -/
lemma padSummand_eq {n χ χ' : ℕ} (hχ : χ ≤ χ') (m : MPS n χ) (x : BitString n)
    (b : Fin (n + 1) → Fin χ') (h : ∀ k, (b k : ℕ) < χ) :
    (m.pad hχ).left (b 0) * (m.pad hχ).right (b ⟨n, Nat.lt_succ_self n⟩) *
        ∏ i : Fin n, (m.pad hχ).tensor i (x i) (b i.castSucc) (b i.succ) =
      m.left (restrictFun b h 0) * m.right (restrictFun b h ⟨n, Nat.lt_succ_self n⟩) *
        ∏ i : Fin n, m.tensor i (x i) (restrictFun b h i.castSucc)
          (restrictFun b h i.succ) := by
  rw [MPS.pad_left, MPS.pad_right,
    padVec_of_lt hχ m.left (b 0) (h 0),
    padVec_of_lt hχ m.right (b ⟨n, Nat.lt_succ_self n⟩) (h ⟨n, Nat.lt_succ_self n⟩)]
  have hprod : ∀ i : Fin n,
      (m.pad hχ).tensor i (x i) (b i.castSucc) (b i.succ) =
        m.tensor i (x i) (restrictFun b h i.castSucc) (restrictFun b h i.succ) := by
    intro i
    rw [MPS.pad_tensor, padTensor_of_lt hχ (m.tensor i (x i)) _ _ (h i.castSucc) (h i.succ)]
    simp only [restrictFun]
  simp only [hprod, restrictFun]

/-- **The padded amplitude summand vanishes** on the bond assignments that leave
the image. -/
lemma padSummand_eq_zero {n χ χ' : ℕ} (hχ : χ ≤ χ') (m : MPS n χ) (x : BitString n)
    (b : Fin (n + 1) → Fin χ') (hb : ¬ ∀ k, (b k : ℕ) < χ) :
    (m.pad hχ).left (b 0) * (m.pad hχ).right (b ⟨n, Nat.lt_succ_self n⟩) *
        ∏ i : Fin n, (m.pad hχ).tensor i (x i) (b i.castSucc) (b i.succ) = 0 := by
  classical
  push Not at hb
  obtain ⟨k, hk⟩ := hb
  obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ k
  · rw [show (m.pad hχ).left (b 0) = 0 from padVec_eq_zero hχ m.left (b 0) hk,
      zero_mul, zero_mul]
  · rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (padTensor_eq_zero_of_right hχ (m.tensor i (x i)) (b i.castSucc) (b i.succ) hk),
      mul_zero]

/-- **Padding the bond dimension does not change the amplitude.** -/
theorem MPS.amplitude_pad {n χ χ' : ℕ} (hχ : χ ≤ χ') (m : MPS n χ) (x : BitString n) :
    (m.pad hχ).amplitude x = m.amplitude x := by
  classical
  unfold MPS.amplitude
  set S : Finset (Fin (n + 1) → Fin χ') :=
    Finset.univ.filter (fun b => ∀ k, (b k : ℕ) < χ) with hS
  have h₁ : (∑ b : Fin (n + 1) → Fin χ',
        (m.pad hχ).left (b 0) * (m.pad hχ).right (b ⟨n, Nat.lt_succ_self n⟩) *
          ∏ i : Fin n, (m.pad hχ).tensor i (x i) (b i.castSucc) (b i.succ)) =
      ∑ b ∈ S,
        (m.pad hχ).left (b 0) * (m.pad hχ).right (b ⟨n, Nat.lt_succ_self n⟩) *
          ∏ i : Fin n, (m.pad hχ).tensor i (x i) (b i.castSucc) (b i.succ) := by
    refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
    intro b _ hb
    exact padSummand_eq_zero hχ m x b (by simpa [hS] using hb)
  have h₂ : (∑ b ∈ S,
        (m.pad hχ).left (b 0) * (m.pad hχ).right (b ⟨n, Nat.lt_succ_self n⟩) *
          ∏ i : Fin n, (m.pad hχ).tensor i (x i) (b i.castSucc) (b i.succ)) =
      ∑ f : Fin (n + 1) → Fin χ,
        m.left (f 0) * m.right (f ⟨n, Nat.lt_succ_self n⟩) *
          ∏ i : Fin n, m.tensor i (x i) (f i.castSucc) (f i.succ) := by
    refine Finset.sum_bij'
      (s := S) (t := Finset.univ)
      (i := fun b hb => restrictFun b (by simpa [hS] using hb))
      (j := fun (f : Fin (n + 1) → Fin χ) _ => fun k =>
        ⟨(f k : ℕ), Nat.lt_of_lt_of_le (f k).isLt hχ⟩)
      (hi := fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
    · intro f _
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun k => (f k).isLt
    · intro b _
      funext k
      exact Fin.ext rfl
    · intro f _
      funext k
      exact Fin.ext rfl
    · intro b hb
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simpa [restrictFun] using padSummand_eq hχ m x b hb
  rw [h₁, h₂]

/-- **`HasBond` is monotone in the bond dimension.** A state with bond dimension
`χ` also has bond dimension `χ'` for every `χ' ≥ χ`. -/
theorem HasBond.mono {n : ℕ} {ψ : State n} {χ χ' : ℕ} (h : HasBond ψ χ) (hχ : χ ≤ χ') :
    HasBond ψ χ' := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m.pad hχ, ?_⟩
  rw [hm]
  funext x
  exact (MPS.amplitude_pad hχ m x).symm

end

end QuantumComplexityTheory.Shallow2DBoundary
