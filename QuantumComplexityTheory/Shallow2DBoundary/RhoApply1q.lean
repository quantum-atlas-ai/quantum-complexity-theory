/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.I4FamilyCrossPairs

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# Reduced states under one-qubit gates, and `P38-4` with the last one-qubit layer

## Reduced states under one-qubit gates

`rho_eq_mul_conjTranspose` writes the reduced state on `S` as `B * Bᴴ` with `B` the cut matrix.

* `rho_apply1q_of_mem`: a one-qubit gate at a site `i ∈ S` conjugates the reduced state,
  `ρ' = R * ρ * Rᴴ`, where `R = rowOp S ⟨i, _⟩ U` applies `U` at the site `i` and is the identity elsewhere.
* `rho_apply1q_of_not_mem`: a unitary gate at a site `i ∉ S` does not change the reduced state on `S`.
  The cut matrix is multiplied on the right by the transpose of `R` (now `R` acts on the complement),
  and `Rᴴ * R = 1`.
* `rowOp_mul_conjTranspose`: `R` is unitary when `U` is. The entry `(Rᴴ * R) a a'` is a sum over all
  assignments `c` of a product with one factor per site, which `Fintype.prod_sum` turns into a product
  of single-site sums.
* `rho_apply1qList_smul_one`: a maximally mixed reduced state `c • 1` is unchanged by any one-qubit
  layer of unitaries.

## `P38-4` with the last one-qubit layer

* `rho_i4Family_single_apply1qList`, `rho_i4Family_crossingPair_all_apply1qList`: with an arbitrary
  last one-qubit layer `L₃` of unitaries, every single-site marginal is still `I / 2` and every crossing
  pair still has marginal `I / 4`.
* `peelTop_i4Family`: the peeling procedure, with `L₃` applied above all `CZ` layers, answers `unknown`.
* `p38_4_i4Family`: the five parts of `P38-4` in one statement.

Here "unitary" means `IsUnitary2`: `Uᴴ * U = 1` and `U * Uᴴ = 1`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped Matrix BigOperators

noncomputable section

section Generic

variable {n : ℕ}

/-- A two-by-two unitary matrix. -/
def IsUnitary2 (U : Matrix2) : Prop := Uᴴ * U = 1 ∧ U * Uᴴ = 1

/-- A unitary matrix has a unit determinant. -/
lemma IsUnitary2.isUnit_det {U : Matrix2} (hU : IsUnitary2 U) : IsUnit U.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  have h : (Uᴴ).det * U.det = 1 := by
    rw [← Matrix.det_mul, hU.1, Matrix.det_one]
  rw [h0, mul_zero] at h
  exact zero_ne_one h
/-- Changing the `i`-th coordinate of the complement assignment and gluing gives the same bit string
as changing the `i`-th coordinate after gluing (`i ∉ S`). -/
lemma glueBits_update_compl {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (a : ↥S → Bool) (d : ComplAssign S) (x : Bool) :
    Function.update (glueBits S a d) i x =
      glueBits S a (Function.update d ⟨i, mem_complFilter.mpr hi⟩ x) := by
  funext q
  by_cases hq : q = i
  · subst hq
    simp [glueBits, hi]
  · by_cases hqS : q ∈ S
    · simp [glueBits, hq, hqS]
    · have hne : (⟨q, mem_complFilter.mpr hqS⟩ : ComplIndex S) ≠ ⟨i, mem_complFilter.mpr hi⟩ :=
        fun h => hq (congrArg Subtype.val h)
      simp [glueBits, hq, hqS, hne]

/-- The row operator, entry by entry, as a product with one factor per site. -/
lemma rowOp_eq_prod {n : ℕ} (S : Finset (Fin n)) (i : ↥S) (U : Matrix2) (a c : ↥S → Bool) :
    rowOp S i U a c = ∏ j : ↥S,
      (if j = i then U (bitIdx (a i)) (bitIdx (c i))
       else if a j = c j then (1 : ℂ) else 0) := by
  unfold rowOp
  by_cases h : ∀ j : ↥S, j ≠ i → c j = a j
  · rw [ite_eq_left h, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Finset.prod_eq_one, mul_one]
    · simp
    · intro b hb
      have hne : b ≠ i := (Finset.mem_erase.mp hb).1
      rw [ite_eq_right hne, ← h b hne]
      simp
  · obtain ⟨j, hj, hne⟩ : ∃ j : ↥S, j ≠ i ∧ c j ≠ a j := by
      by_contra hcon
      apply h
      intro j hj
      by_contra hne
      exact hcon ⟨j, hj, hne⟩
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ j)]
    rw [ite_eq_right hj, ite_eq_right (fun hc => hne hc.symm)]

/-- The adjoint of the row operator is the row operator of the adjoint. -/
lemma rowOp_conjTranspose {n : ℕ} (S : Finset (Fin n)) (i : ↥S) (U : Matrix2) :
    (rowOp S i U)ᴴ = rowOp S i Uᴴ := by
  ext a c
  rw [Matrix.conjTranspose_apply]
  unfold rowOp
  by_cases h : ∀ j : ↥S, j ≠ i → c j = a j
  · rw [ite_eq_left h, ite_eq_left (fun j hj => (h j hj).symm), Matrix.conjTranspose_apply]
  · rw [ite_eq_right h, ite_eq_right (fun hall => h fun j hj => (hall j hj).symm), star_zero]

/-- One term of the entry `(Rᴴ * R) a a'`, as a product with one factor per site. -/
lemma rowOp_star_mul_self_sum {n : ℕ} (S : Finset (Fin n)) (i : ↥S) (U : Matrix2)
    (a a' c : ↥S → Bool) :
    star (rowOp S i U c a) * rowOp S i U c a' =
      ∏ j : ↥S, (if j = i
        then star (U (bitIdx (c j)) (bitIdx (a i))) * U (bitIdx (c j)) (bitIdx (a' i))
        else if a j = c j ∧ a' j = c j then (1 : ℂ) else 0) := by
  rw [rowOp_eq_prod, rowOp_eq_prod, star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    simp
  · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hj]
    by_cases h1 : a j = c j <;> by_cases h2 : a' j = c j <;> simp [h1, h2, ne_comm]

/-- **The row operator of a unitary matrix is unitary:** `Rᴴ * R = 1`. -/
lemma rowOp_mul_conjTranspose {n : ℕ} (S : Finset (Fin n)) (i : ↥S) (U : Matrix2)
    (hU : Uᴴ * U = 1) : (rowOp S i U)ᴴ * rowOp S i U = 1 := by
  ext a a'
  rw [Matrix.mul_apply]
  show (∑ j : ↥S → Bool, star (rowOp S i U j a) * rowOp S i U j a') =
    (1 : Matrix (↥S → Bool) (↥S → Bool) ℂ) a a'
  have hUsum : ∀ p q : Fin 2,
      ∑ y : Bool, star (U (bitIdx y) p) * U (bitIdx y) q = (Uᴴ * U) p q := by
    intro p q
    rw [Matrix.mul_apply]
    show (∑ y : Bool, star (U (bitIdx y) p) * U (bitIdx y) q) =
      ∑ j : Fin 2, star (U j p) * U j q
    rw [Fin.sum_univ_two, sum_Bool]
    simp [bitIdx]
  rw [Finset.sum_congr rfl (fun c _ => rowOp_star_mul_self_sum S i U a a' c)]
  have hstep : (∑ c : ↥S → Bool, ∏ j : ↥S, (if j = i
        then star (U (bitIdx (c j)) (bitIdx (a i))) * U (bitIdx (c j)) (bitIdx (a' i))
        else if a j = c j ∧ a' j = c j then (1 : ℂ) else 0)) =
      ∏ j : ↥S, ∑ y : Bool, (if j = i
        then star (U (bitIdx y) (bitIdx (a i))) * U (bitIdx y) (bitIdx (a' i))
        else if a j = y ∧ a' j = y then (1 : ℂ) else 0) := by
    rw [Fintype.prod_sum]
  rw [hstep]
  show (∏ j : ↥S, ∑ y : Bool, (if j = i
      then star (U (bitIdx y) (bitIdx (a i))) * U (bitIdx y) (bitIdx (a' i))
      else if a j = y ∧ a' j = y then (1 : ℂ) else 0)) =
    ((1 : Matrix (↥S → Bool) (↥S → Bool) ℂ) a a')
  rw [Matrix.one_apply]
  have hbij : ∀ x y : Bool, (bitIdx x = bitIdx y) = (x = y) := by decide
  have hoff : ∀ j : ↥S, j ≠ i → (∑ y : Bool, (if j = i
        then star (U (bitIdx y) (bitIdx (a i))) * U (bitIdx y) (bitIdx (a' i))
        else if a j = y ∧ a' j = y then (1 : ℂ) else 0)) = if a j = a' j then (1 : ℂ) else 0 := by
    intro j hj
    simp only [ite_eq_right hj, sum_Bool]
    by_cases h1 : a j <;> by_cases h2 : a' j <;> simp [h1, h2]
  have hi : (∑ y : Bool, (if (i : ↥S) = i
        then star (U (bitIdx y) (bitIdx (a i))) * U (bitIdx y) (bitIdx (a' i))
        else if a i = y ∧ a' i = y then (1 : ℂ) else 0)) = (Uᴴ * U) (bitIdx (a i)) (bitIdx (a' i)) := by
    rw [← hUsum]
    exact Finset.sum_congr rfl fun y _ => by simp
  by_cases hoffall : ∀ j : ↥S, j ≠ i → a j = a' j
  · rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)
        (fun b _ hne => by rw [hoff b hne, hoffall b hne]; simp)]
    have h1 : (Uᴴ * U) (bitIdx (a i)) (bitIdx (a' i)) = if a i = a' i then (1 : ℂ) else 0 := by
      simp only [hU, Matrix.one_apply, hbij]
    rw [hi, h1]
    by_cases haa : a = a'
    · rw [ite_eq_left haa, ite_eq_left (congrFun haa i)]
    · have hia : a i ≠ a' i := by
        intro h
        exact haa (funext fun j => if hj : j = i then by rw [hj]; exact h else hoffall j hj)
      rw [ite_eq_right hia, ite_eq_right haa]
  · obtain ⟨j, hj, hne⟩ : ∃ j : ↥S, j ≠ i ∧ a j ≠ a' j := by
      by_contra hcon
      apply hoffall
      intro j hj
      by_contra hne
      exact hcon ⟨j, hj, hne⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hoff j hj, ite_eq_right hne]),
      ite_eq_right (fun hc => hne (congrFun hc j))]
/-- **The row operator of a unitary matrix is unitary:** `R * Rᴴ = 1`. -/
lemma rowOp_mul_conjTranspose' {n : ℕ} (S : Finset (Fin n)) (i : ↥S) (U : Matrix2)
    (hU : U * Uᴴ = 1) : rowOp S i U * (rowOp S i U)ᴴ = 1 := by
  have h := rowOp_mul_conjTranspose S i Uᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact hU)
  rw [← rowOp_conjTranspose S i U, Matrix.conjTranspose_conjTranspose] at h
  exact h

/-- **Right action of a single-qubit gate outside the cut on the cut matrix.** -/
lemma cutMatrix_apply1q_of_not_mem {n : ℕ} {ψ : State n} {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ S) (U : Matrix2) :
    cutMatrix (apply1q U i ψ) S =
      cutMatrix ψ S *
        (rowOp (Finset.univ.filter (fun q : Fin n => q ∉ S)) ⟨i, mem_complFilter.mpr hi⟩ U)ᵀ := by
  classical
  funext a d
  have hLHS : cutMatrix (apply1q U i ψ) S a d =
      ∑ x : Bool, cutMatrix ψ S a (Function.update d ⟨i, mem_complFilter.mpr hi⟩ x) *
        U (bitIdx (d ⟨i, mem_complFilter.mpr hi⟩)) (bitIdx x) := by
    rw [cutMatrix_apply_eq]
    unfold apply1q
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [glueBits_of_not_mem hi, cutMatrix_apply_eq, glueBits_update_compl hi]
    ring
  have hRHS : (cutMatrix ψ S *
      (rowOp (Finset.univ.filter (fun q : Fin n => q ∉ S)) ⟨i, mem_complFilter.mpr hi⟩ U)ᵀ) a d =
      ∑ x : Bool, cutMatrix ψ S a (Function.update d ⟨i, mem_complFilter.mpr hi⟩ x) *
        U (bitIdx (d ⟨i, mem_complFilter.mpr hi⟩)) (bitIdx x) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    have hsub : (Finset.univ.image (fun x : Bool =>
        Function.update d ⟨i, mem_complFilter.mpr hi⟩ x)) ⊆
        (Finset.univ : Finset (ComplAssign S)) := Finset.subset_univ _
    have hzero : ∀ c ∈ (Finset.univ : Finset (ComplAssign S)),
        c ∉ Finset.univ.image (fun x : Bool =>
          Function.update d ⟨i, mem_complFilter.mpr hi⟩ x) →
        cutMatrix ψ S a c *
            rowOp (Finset.univ.filter (fun q : Fin n => q ∉ S)) ⟨i, mem_complFilter.mpr hi⟩ U d c = 0 := by
      intro c _ hc
      have hcond : ¬ (∀ j : ComplIndex S, j ≠ ⟨i, mem_complFilter.mpr hi⟩ → c j = d j) := by
        intro h
        refine hc (Finset.mem_image.mpr ⟨c ⟨i, mem_complFilter.mpr hi⟩, Finset.mem_univ _, ?_⟩)
        funext j
        by_cases hj : j = ⟨i, mem_complFilter.mpr hi⟩
        · subst hj; simp
        · rw [Function.update_apply, ite_eq_right hj]
          exact (h j hj).symm
      simp only [rowOp, ite_eq_right hcond, mul_zero]
    have hinj : Set.InjOn (fun x : Bool => Function.update d ⟨i, mem_complFilter.mpr hi⟩ x)
        ↑(Finset.univ : Finset Bool) := by
      intro x _ y _ h
      have := congrFun h ⟨i, mem_complFilter.mpr hi⟩
      simpa using this
    calc ∑ c : ComplAssign S,
          cutMatrix ψ S a c *
            rowOp (Finset.univ.filter (fun q : Fin n => q ∉ S)) ⟨i, mem_complFilter.mpr hi⟩ U d c
        = ∑ c ∈ Finset.univ.image (fun x : Bool =>
              Function.update d ⟨i, mem_complFilter.mpr hi⟩ x),
            cutMatrix ψ S a c *
              rowOp (Finset.univ.filter (fun q : Fin n => q ∉ S)) ⟨i, mem_complFilter.mpr hi⟩ U d c :=
          (Finset.sum_subset hsub hzero).symm
      _ = ∑ x : Bool, cutMatrix ψ S a (Function.update d ⟨i, mem_complFilter.mpr hi⟩ x) *
            rowOp (Finset.univ.filter (fun q : Fin n => q ∉ S)) ⟨i, mem_complFilter.mpr hi⟩ U d
              (Function.update d ⟨i, mem_complFilter.mpr hi⟩ x) := Finset.sum_image hinj
      _ = ∑ x : Bool, cutMatrix ψ S a (Function.update d ⟨i, mem_complFilter.mpr hi⟩ x) *
            U (bitIdx (d ⟨i, mem_complFilter.mpr hi⟩)) (bitIdx x) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          have hcond : ∀ j : ComplIndex S, j ≠ ⟨i, mem_complFilter.mpr hi⟩ →
              (Function.update d ⟨i, mem_complFilter.mpr hi⟩ x) j = d j := by
            intro j hj; rw [Function.update_apply, ite_eq_right hj]
          have hxi : Function.update d ⟨i, mem_complFilter.mpr hi⟩ x ⟨i, mem_complFilter.mpr hi⟩ = x := by
            simp
          rw [rowOp, ite_eq_left hcond, hxi]
  exact hLHS.trans hRHS.symm

/-- **A single-qubit gate at a site of the cut conjugates the reduced state.** -/
theorem rho_apply1q_of_mem {n : ℕ} (U : Matrix2) (i : Fin n) (ψ : State n) (S : Finset (Fin n))
    (hi : i ∈ S) :
    rho (apply1q U i ψ) S = rowOp S ⟨i, hi⟩ U * rho ψ S * (rowOp S ⟨i, hi⟩ U)ᴴ := by
  rw [rho_eq_mul_conjTranspose, rho_eq_mul_conjTranspose, cutMatrix_apply1q_of_mem hi,
    Matrix.conjTranspose_mul,
    Matrix.mul_assoc (rowOp S ⟨i, hi⟩ U) (cutMatrix ψ S)
      ((cutMatrix ψ S)ᴴ * (rowOp S ⟨i, hi⟩ U)ᴴ),
    Matrix.mul_assoc (rowOp S ⟨i, hi⟩ U) (cutMatrix ψ S * (cutMatrix ψ S)ᴴ)
      (rowOp S ⟨i, hi⟩ U)ᴴ,
    ← Matrix.mul_assoc (cutMatrix ψ S) (cutMatrix ψ S)ᴴ (rowOp S ⟨i, hi⟩ U)ᴴ]

/-- **A unitary gate at a site outside the cut does not change the reduced state.** -/
theorem rho_apply1q_of_not_mem {n : ℕ} (U : Matrix2) (i : Fin n) (ψ : State n) (S : Finset (Fin n))
    (hi : i ∉ S) (hU : Uᴴ * U = 1) : rho (apply1q U i ψ) S = rho ψ S := by
  rw [rho_eq_mul_conjTranspose, rho_eq_mul_conjTranspose, cutMatrix_apply1q_of_not_mem hi,
    Matrix.conjTranspose_mul]
  set R := rowOp (Finset.univ.filter (fun q : Fin n => q ∉ S)) ⟨i, mem_complFilter.mpr hi⟩ U with hRdef
  set B := cutMatrix ψ S with hBdef
  have hR : Rᴴ * R = 1 := rowOp_mul_conjTranspose _ _ _ hU
  have hC : Rᵀ * (Rᵀ)ᴴ = 1 := by
    rw [Matrix.transpose_conjTranspose, ← Matrix.conjTranspose_transpose, ← Matrix.transpose_mul, hR,
      Matrix.transpose_one]
  rw [Matrix.mul_assoc B Rᵀ ((Rᵀ)ᴴ * Bᴴ), ← Matrix.mul_assoc Rᵀ (Rᵀ)ᴴ Bᴴ, hC, Matrix.one_mul]
/-- **A maximally mixed reduced state is unchanged by a unitary one-qubit gate.** -/
theorem rho_apply1q_smul_one {n : ℕ} (U : Matrix2) (hU : IsUnitary2 U) (i : Fin n) (ψ : State n)
    (S : Finset (Fin n)) (c : ℂ) (h : rho ψ S = c • 1) : rho (apply1q U i ψ) S = c • 1 := by
  by_cases hi : i ∈ S
  · rw [rho_apply1q_of_mem U i ψ S hi, h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      rowOp_mul_conjTranspose' _ _ _ hU.2]
  · rw [rho_apply1q_of_not_mem U i ψ S hi hU.1, h]

/-- **A maximally mixed reduced state is unchanged by any one-qubit layer of unitaries.** -/
theorem rho_apply1qList_smul_one {n : ℕ} (L : List (Fin n × Matrix2)) (ψ : State n)
    (S : Finset (Fin n)) (hL : ∀ p ∈ L, IsUnitary2 p.2) (c : ℂ) (h : rho ψ S = c • 1) :
    rho (apply1qList L ψ) S = c • 1 := by
  induction L with
  | nil => exact h
  | cons p t ih =>
      show rho (apply1q p.2 p.1 (apply1qList t ψ)) S = c • 1
      apply rho_apply1q_smul_one
      · exact hL p (by simp)
      · apply ih
        intro q hq
        exact hL q (by simp [hq])

end Generic

/-! ### The family with the last one-qubit layer -/

/-- The matrix form of `rho_i4Family_single`. -/
theorem rho_i4Family_single_eq_smul_one {H : ℕ} (q : Fin (4 * H)) :
    rho (graphState (i4Edges H)) {q} = ((1 / 2 : ℝ) : ℂ) • 1 := by
  ext a b
  rw [rho_i4Family_single]
  split
  · rename_i hab
    subst hab
    simp [Matrix.smul_apply]
  · rename_i hab
    simp [Matrix.smul_apply, hab]

/-- **`P38-4` (4), single sites, with an arbitrary last one-qubit layer: every single-site marginal
is still `I / 2`.** -/
theorem rho_i4Family_single_apply1qList {H : ℕ} (L : List (Fin (4 * H) × Matrix2))
    (hL : ∀ p ∈ L, IsUnitary2 p.2) (q : Fin (4 * H)) :
    rho (apply1qList L (graphState (i4Edges H))) {q} = ((1 / 2 : ℝ) : ℂ) • 1 :=
  rho_apply1qList_smul_one L _ _ hL _ (rho_i4Family_single_eq_smul_one q)

/-- **`P38-4` (4), with an arbitrary last one-qubit layer: every crossing pair still has marginal
`I / 4`.** -/
theorem rho_i4Family_crossingPair_all_apply1qList {H : ℕ} (L : List (Fin (4 * H) × Matrix2))
    (hL : ∀ p ∈ L, IsUnitary2 p.2) {u v : Fin (4 * H)} (hu : u ∈ i4Cut H) (hv : v ∉ i4Cut H) :
    rho (apply1qList L (graphState (i4Edges H))) {u, v} = ((1 / 4 : ℝ) : ℂ) • 1 :=
  rho_apply1qList_smul_one L _ _ hL _ (rho_i4Family_crossingPair_all_eq_smul_one hu hv)

/-- Every crossing pair factorises, with an arbitrary last one-qubit layer. -/
theorem pairFactorizes_i4Family_apply1qList {H : ℕ} (L : List (Fin (4 * H) × Matrix2))
    (hL : ∀ p ∈ L, IsUnitary2 p.2) {u v : Fin (4 * H)} (hu : u ∈ i4Cut H) (hv : v ∉ i4Cut H) :
    PairFactorizes (apply1qList L (graphState (i4Edges H))) u v := by
  have huv : u ≠ v := fun hc => hv (by rw [← hc]; exact hu)
  intro au av bu bv
  rw [rho_i4Family_crossingPair_all_apply1qList L hL hu hv, rho_i4Family_single_apply1qList L hL,
    rho_i4Family_single_apply1qList L hL]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, funext_iff, pairAssign_eq_iff huv]
  by_cases h1 : au = bu <;> by_cases h2 : av = bv <;> norm_num [h1, h2]

open Classical in
/-- The peeling procedure with a one-qubit layer `top` applied above all `CZ` layers. The rules for the
`CZ` layers are unchanged (the state entering a `CZ` layer does not depend on `top`); the crossing-pair
test reads the final state. -/
def peelTop {n : ℕ} (init : State n) (Ms : List (Finset (Fin n × Fin n))) (S : Finset (Fin n))
    (top : State n → State n) : PeelAnswer :=
  if ∀ k : ℕ, (hk : k < Ms.length) →
      LayerPeelable (Ms.get ⟨k, hk⟩) S (applyCZLayers (Ms.take k) init)
  then PeelAnswer.yes
  else crossingPairTest (top (applyCZLayers Ms init)) S

/-- **`P38-4` (5), with an arbitrary last one-qubit layer: the peeling procedure answers `unknown`.** -/
theorem peelTop_i4Family {H : ℕ} (hH : 1 ≤ H) (L : List (Fin (4 * H) × Matrix2))
    (hL : ∀ p ∈ L, IsUnitary2 p.2) :
    peelTop (plusState (4 * H)) (i4Layers H) (i4Cut H) (fun ψ => apply1qList L ψ) =
      PeelAnswer.unknown := by
  have hlen : 2 < (i4Layers H).length := by simp [i4Layers]
  have ht : (i4Layers H).take 2 = [i4H0 H, i4Valt H] := rfl
  have hχ : applyCZLayers ((i4Layers H).take 2) (plusState (4 * H)) =
      graphState (i4BeforeEdges H) := ht ▸ applyCZLayers_i4_before H
  have hψ : applyCZLayers (i4Layers H) (plusState (4 * H)) = graphState (i4Edges H) := by
    show applyCZLayer (i4CrossingEdges H)
      (applyCZLayers [i4H0 H, i4Valt H] (plusState (4 * H))) = _
    rw [applyCZLayers_i4_before, graphState_i4_eq_applyCZLayer]
  have htop : ¬ LayerPeelable ((i4Layers H).get ⟨2, hlen⟩) (i4Cut H)
      (applyCZLayers ((i4Layers H).take 2) (plusState (4 * H))) := by
    show ¬ LayerPeelable (i4CrossingEdges H) (i4Cut H) _
    rw [hχ]
    exact i4CrossingLayer_not_peelable H hH
  rw [peelTop, hψ]
  split
  · rename_i hall
    exact absurd (hall 2 hlen) htop
  · unfold crossingPairTest
    split
    · rename_i hex
      rcases hex with ⟨u, hu, v, hv, hnf⟩
      exact (hnf (pairFactorizes_i4Family_apply1qList L hL hu hv)).elim
    · rfl

/-- **`P38-4`: the five parts for the instance with an arbitrary last one-qubit layer of unitaries.**
(1) the cut rank on every cut is `2 ^ ρ(T)`; (2) every cut with a crossing edge has rank at least 2;
(3) the instance is outside `Z`; (4) on the cut itself the rank is `2 ^ H`; every crossing pair has
marginal `I / 4`; (5) the peeling procedure answers `unknown`. -/
theorem p38_4_i4Family {H : ℕ} (hH : 1 ≤ H) (L : List (Fin (4 * H) × Matrix2))
    (hL : ∀ p ∈ L, IsUnitary2 p.2) :
    (∀ T : Finset (Fin (4 * H)),
        cutRank (apply1qList L (graphState (i4Edges H))) T = 2 ^ graphCutRank (i4Edges H) T) ∧
    (∀ T : Finset (Fin (4 * H)), ¬ NoCrossing (i4Edges H) T →
        2 ≤ cutRank (apply1qList L (graphState (i4Edges H))) T) ∧
    ¬ InZ (i4Edges H) (apply1qList L (graphState (i4Edges H))) ∧
    cutRank (apply1qList L (graphState (i4Edges H))) (i4Cut H) = 2 ^ H ∧
    (∀ u ∈ i4Cut H, ∀ v, v ∉ i4Cut H →
        rho (apply1qList L (graphState (i4Edges H))) {u, v} = ((1 / 4 : ℝ) : ℂ) • 1) ∧
    peelTop (plusState (4 * H)) (i4Layers H) (i4Cut H) (fun ψ => apply1qList L ψ) =
      PeelAnswer.unknown :=
  ⟨fun T => cutRank_apply1qList_i4Family_anyCut H L (fun p hp => (hL p hp).isUnit_det) T,
   fun T hT => two_le_cutRank_apply1qList_i4Family_of_notNoCrossing H L
     (fun p hp => (hL p hp).isUnit_det) T hT,
   i4Family_not_inZ H L (fun p hp => (hL p hp).isUnit_det),
   cutRank_apply1qList_i4Family H L (fun p hp => (hL p hp).isUnit_det),
   fun _u hu _v hv => rho_i4Family_crossingPair_all_apply1qList L hL hu hv,
   peelTop_i4Family hH L hL⟩

end

end QuantumComplexityTheory.Shallow2DBoundary
