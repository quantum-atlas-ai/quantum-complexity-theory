import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.MPSBridge

/-!

# shallow-2d formalization: a single `CZ` on a product state is a sum of product states

`MPSBridge.lean` proves the linear-algebra bridge "a sum of `χ` product states has
bond dimension `χ`" (`hasBond_of_sum_productVec`). This file feeds that bridge with
an actual gate: a single `CZ` acting on a product state is the difference of **two**
product states, so `HasBond (applyCZ i j (productVec φ)) 2`; applying a second `CZ`
gives a sum of **four** product states, so bond dimension `4`.

## The `zeroTwo` convention

`CZ` on the edge `(i,j)` is `1 - 2 P`, where `P` projects the two sites onto
`|11⟩` (`applyCZ i j ψ x = if x i ∧ x j then -ψ x else ψ x`). For a product state,
`P |φ⟩` is again a product state: at the two sites the local factor keeps only the
`true` amplitude, so it **zeros the local `false` amplitudes**

`zeroTwo φ i j k b = if k = i ∨ k = j then (if b then φ k b else 0) else φ k b`.

With this convention `productVec (zeroTwo φ i j) x` is `productVec φ x` when
`x i ∧ x j` and `0` otherwise (`productVec_zeroTwo`), and the gate identity

`applyCZ i j (productVec φ) = productVec φ - 2 • productVec (zeroTwo φ i j)`

holds pointwise (`applyCZ_productVec_eq_sub`).

Zeroing the `true` amplitudes at `i` and `j` instead (`zeroTwoTrue`) does **not**
give that identity: on the all-`false` string the two-term combination equals
`-1` where `CZ` leaves the amplitude at `1`, because the projector argument needs
the `|11⟩` component, not its complement. `zeroTwoTrue_counterexample` records the
machine-checked counterexample; the README records the correction.

## Scope

Everything here is about a *fixed* product input `productVec φ` and a *fixed* pair
of edges. Nothing is claimed about `cutRank`, about lower bounds (no claim that
bond `2` or `4` is attained, i.e. minimal), about arbitrary circuits, or about the
inventory item `P9.55`, which stays *partial*.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### Zeroing local amplitudes -/

/-- **Zero the local `false` amplitude at site `i`** (equivalently: keep only the
`|1⟩` component of the local factor at `i`). The other sites are untouched. -/
def zeroAt {n : ℕ} (φ : Fin n → Bool → ℂ) (i : Fin n) : Fin n → Bool → ℂ :=
  fun k b => if k = i then (if b then φ k b else 0) else φ k b

/-- **Zero the local `false` amplitudes at the two sites `i` and `j`**; the other
sites are untouched. For `i ≠ j` this is `zeroAt (zeroAt φ i) j`; for `i = j` it
coincides with `zeroAt φ i`. -/
def zeroTwo {n : ℕ} (φ : Fin n → Bool → ℂ) (i j : Fin n) : Fin n → Bool → ℂ :=
  fun k b => if k = i ∨ k = j then (if b then φ k b else 0) else φ k b

/-- The other convention: zero the local `true` amplitudes at `i` and `j`. This is
**not** the projector used by `CZ`; it appears only in the counterexample
`zeroTwoTrue_counterexample`. -/
def zeroTwoTrue {n : ℕ} (φ : Fin n → Bool → ℂ) (i j : Fin n) : Fin n → Bool → ℂ :=
  fun k b => if k = i ∨ k = j then (if b then 0 else φ k b) else φ k b

lemma zeroAt_eq_self {n : ℕ} (φ : Fin n → Bool → ℂ) {i k : Fin n} (h : k ≠ i) :
    zeroAt φ i k = φ k := by
  funext b
  simp [zeroAt, h]

lemma zeroTwo_eq_self {n : ℕ} (φ : Fin n → Bool → ℂ) {i j k : Fin n}
    (hi : k ≠ i) (hj : k ≠ j) : zeroTwo φ i j k = φ k := by
  funext b
  simp [zeroTwo, hi, hj]

/-! ### Pointwise values of the zeroed product states -/

/-- The single-site zeroing keeps the whole product exactly on the strings with
`x i = true`, and kills it otherwise. -/
lemma productVec_zeroAt {n : ℕ} (φ : Fin n → Bool → ℂ) (i : Fin n) (x : BitString n) :
    productVec (zeroAt φ i) x = if x i = true then productVec φ x else 0 := by
  classical
  by_cases h : x i = true
  · rw [ite_eq_left h]
    simp only [productVec]
    refine Finset.prod_congr rfl ?_
    intro k _
    by_cases hk : k = i
    · subst hk
      simp [zeroAt, h]
    · simp [zeroAt, hk]
  · rw [ite_eq_right h]
    have hx : x i = false := by cases hb : x i <;> simp_all
    simp only [productVec]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zeroAt, hx])

/-- **The two-site zeroing keeps the product exactly when `x i ∧ x j`, and kills it
otherwise.** This is the projector identity behind `CZ`. -/
lemma productVec_zeroTwo {n : ℕ} (φ : Fin n → Bool → ℂ) (i j : Fin n) (x : BitString n) :
    productVec (zeroTwo φ i j) x =
      if x i = true ∧ x j = true then productVec φ x else 0 := by
  classical
  by_cases h : x i = true ∧ x j = true
  · rw [ite_eq_left h]
    simp only [productVec]
    refine Finset.prod_congr rfl ?_
    intro k _
    by_cases hk : k = i ∨ k = j
    · rcases hk with hk | hk
      · subst hk; simp [zeroTwo, h.1]
      · subst hk; simp [zeroTwo, h.2]
    · simp [zeroTwo, hk]
  · rw [ite_eq_right h]
    simp only [productVec]
    by_cases hi : x i = true
    · have hj : x j = false := by
        by_contra hj
        exact h ⟨hi, by simpa using hj⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [zeroTwo, hj]
    · have hx : x i = false := by cases hb : x i <;> simp_all
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [zeroTwo, hx]

/-- **The two-site zeroing is the single-site zeroing applied twice** (for distinct
sites `i ≠ j`). -/
lemma productVec_zeroTwo_zeroAt {n : ℕ} (φ : Fin n → Bool → ℂ) {i j : Fin n}
    (hij : i ≠ j) : zeroTwo φ i j = zeroAt (zeroAt φ i) j := by
  funext k b
  by_cases hki : k = i
  · subst hki
    simp [zeroTwo, zeroAt, hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [zeroTwo, zeroAt, hki]
    · simp [zeroTwo, zeroAt, hki, hkj]

/-! ### The gate identity -/

/-- **A single `CZ` on a product state is the difference of two product states.**

`CZ = 1 - 2 P` with `P` the projector onto `|11⟩` at the two sites, and `P` acts
on a product state by zeroing the local `false` amplitudes at those sites.

The hypothesis `i ≠ j` of the task statement is *not* needed for this identity; for
`i = j` the gate `applyCZ i i` is the single-qubit `Z` gate acting at `i`, and the
identity expresses it as a difference of two product states. The statement below is
therefore unconditional. -/
theorem applyCZ_productVec_eq_sub {n : ℕ} (i j : Fin n) (φ : Fin n → Bool → ℂ) :
    applyCZ i j (productVec φ) =
      productVec φ - (2 : ℂ) • productVec (zeroTwo φ i j) := by
  funext x
  simp only [applyCZ, Pi.sub_apply, Pi.smul_apply]
  rw [productVec_zeroTwo φ i j x]
  by_cases h : x i = true ∧ x j = true
  · rw [ite_eq_left h, ite_eq_left h, smul_eq_mul]
    ring
  · rw [ite_eq_right h, ite_eq_right h, smul_eq_mul]
    ring

/-- The `true`-zeroing convention does **not** satisfy the gate identity: on the
`n = 2` all-`false` string the two-term combination equals `-1` while `CZ` leaves
the amplitude at `1`. -/
theorem zeroTwoTrue_counterexample :
    (productVec (fun (_ : Fin 2) (_ : Bool) => (1 : ℂ))
        - (2 : ℂ) • productVec (zeroTwoTrue (fun (_ : Fin 2) (_ : Bool) => (1 : ℂ)) 0 1))
        (fun _ => false) ≠
      applyCZ (0 : Fin 2) 1 (productVec (fun (_ : Fin 2) (_ : Bool) => (1 : ℂ)))
        (fun _ => false) := by
  simp [applyCZ, productVec, zeroTwoTrue, smul_eq_mul]

/-! ### Branch-weighted sums of product states

`MPSBridge.productVecMPS` writes a sum `∑ k, ∏ i, φ k i (x i)` as an MPS whose
*left boundary* is constantly `1`. To absorb the scalar coefficients that the
`CZ` identity produces (`-2` for the second branch), the left boundary is allowed
to carry the branch weight `c k`. -/

/-- An MPS whose left boundary carries branch weights `c` and whose site tensors are
the diagonal tensors of `φ`. Its amplitude is `∑ k, c k * ∏ i, φ k i (x i)`. -/
def weightedProductVecMPS {n χ : ℕ} (c : Fin χ → ℂ) (φ : Fin χ → Fin n → Bool → ℂ) :
    MPS n χ where
  left := c
  right := fun _ => 1
  tensor := fun i b k k' => if k = k' then φ k i b else 0

/-- **The bond sum collapses onto the constant assignments, with the branch weight.**
This is `MPSBridge.sum_prod_diag_eq_sum` with the left-boundary factor `c (b 0)`
carried along. -/
lemma sum_prod_diag_weighted_eq_sum {n χ : ℕ} (c : Fin χ → ℂ) (F : Fin χ → Fin n → ℂ) :
    (∑ b : Fin (n + 1) → Fin χ,
        c (b 0) * ∏ i : Fin n,
          (if b i.castSucc = b i.succ then F (b i.castSucc) i else 0)) =
      ∑ k : Fin χ, c k * ∏ i : Fin n, F k i := by
  classical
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
  have hzero : ∀ b : Fin (n + 1) → Fin χ,
      b ∉ Finset.univ.image (fun k : Fin χ => (fun _ : Fin (n + 1) => k)) →
        (∏ i : Fin n,
          (if b i.castSucc = b i.succ then F (b i.castSucc) i else 0)) = 0 := by
    intro b hb
    by_contra hne
    apply hb
    exact (hiff b).mpr (fun i => by
      by_contra hi
      exact hne (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])))
  calc (∑ b : Fin (n + 1) → Fin χ,
        c (b 0) * ∏ i : Fin n,
          (if b i.castSucc = b i.succ then F (b i.castSucc) i else 0))
      = ∑ b ∈ Finset.univ.image (fun k : Fin χ => (fun _ : Fin (n + 1) => k)),
          c (b 0) * ∏ i : Fin n,
            (if b i.castSucc = b i.succ then F (b i.castSucc) i else 0) :=
        (Finset.sum_subset (Finset.subset_univ _) (fun b _ hb => by
          rw [hzero b hb, mul_zero])).symm
    _ = ∑ k : Fin χ, c k * ∏ i : Fin n, F k i := by
        rw [Finset.sum_image (fun a _ b _ hab => by
          have h := congrFun hab 0
          simpa using h)]
        simp

/-- The amplitude of the branch-weighted MPS. -/
theorem amplitude_weightedProductVecMPS {n χ : ℕ} (c : Fin χ → ℂ)
    (φ : Fin χ → Fin n → Bool → ℂ) (x : BitString n) :
    (weightedProductVecMPS c φ).amplitude x = ∑ k, c k * ∏ i, φ k i (x i) := by
  classical
  have hterm : (weightedProductVecMPS c φ).amplitude x =
      ∑ b : Fin (n + 1) → Fin χ,
        c (b 0) * ∏ i : Fin n,
          (if b i.castSucc = b i.succ then φ (b i.castSucc) i (x i) else 0) := by
    unfold MPS.amplitude weightedProductVecMPS
    simp only [mul_one]
  rw [hterm]
  exact sum_prod_diag_weighted_eq_sum c (fun k i => φ k i (x i))

/-- **A `ℂ`-linear combination of `χ` product states has bond dimension `χ`.** The
coefficient `c k` is carried by the left boundary of the MPS, which is why no power
of `c k` appears. -/
theorem hasBond_of_linear_combo {n χ : ℕ} (c : Fin χ → ℂ)
    (φ : Fin χ → Fin n → Bool → ℂ) :
    HasBond (fun x => ∑ k, c k * ∏ i, φ k i (x i)) χ :=
  ⟨weightedProductVecMPS c φ, funext (fun x => (amplitude_weightedProductVecMPS c φ x).symm)⟩

/-! ### Consequences for `CZ` -/

/-- **One `CZ` on a product state has bond dimension two.** The two branches are
`φ` (weight `1`) and `zeroTwo φ i j` (weight `-2`). -/
theorem hasBond_applyCZ_productVec {n : ℕ} (i j : Fin n) (φ : Fin n → Bool → ℂ) :
    HasBond (applyCZ i j (productVec φ)) 2 := by
  have h := hasBond_of_linear_combo (n := n) (χ := 2)
    ![(1 : ℂ), -2]
    ![φ, zeroTwo φ i j]
  have hfun : (fun x => ∑ t : Fin 2, ![(1 : ℂ), -2] t *
        ∏ i', ![φ, zeroTwo φ i j] t i' (x i')) = applyCZ i j (productVec φ) := by
    funext x
    rw [applyCZ_productVec_eq_sub]
    rw [Fin.sum_univ_two]
    simp [productVec, smul_eq_mul]
    ring
  rwa [hfun] at h

/-- `CZ` is diagonal, hence additive and homogeneous: it commutes with linear
combinations of states. -/
lemma applyCZ_sub_smul {n : ℕ} (i j : Fin n) (c : ℂ) (u v : State n) :
    applyCZ i j (u - c • v) = applyCZ i j u - c • applyCZ i j v := by
  funext x
  simp only [applyCZ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : x i = true ∧ x j = true
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]

/-- **Two `CZ` gates on a product state give four product states.** The four
branches are `φ`, `zeroTwo φ k l`, `zeroTwo φ i j` and
`zeroTwo (zeroTwo φ i j) k l`, with weights `1`, `-2`, `-2`, `4`. -/
theorem applyCZ_applyCZ_productVec_eq {n : ℕ} (i j k l : Fin n) (φ : Fin n → Bool → ℂ) :
    applyCZ k l (applyCZ i j (productVec φ)) =
      productVec φ
        - (2 : ℂ) • productVec (zeroTwo φ k l)
        - (2 : ℂ) • productVec (zeroTwo φ i j)
        + (4 : ℂ) • productVec (zeroTwo (zeroTwo φ i j) k l) := by
  rw [applyCZ_productVec_eq_sub i j φ, applyCZ_sub_smul,
    applyCZ_productVec_eq_sub k l φ, applyCZ_productVec_eq_sub k l (zeroTwo φ i j)]
  funext x
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **A `CZ` on a `χ`-term weighted sum of product states is a `2χ`-term weighted sum.**
The new branch index is `Fin (χ + χ)`: the first `χ` branches are the old ones with
weight `c k`, the last `χ` are their two-site zeroings with weight `-2 * c k`. -/
theorem applyCZ_linear_combo_eq {n χ : ℕ} (c : Fin χ → ℂ)
    (φ : Fin χ → Fin n → Bool → ℂ) (i j : Fin n) :
    applyCZ i j (fun x => ∑ k, c k * ∏ i', φ k i' (x i')) =
      fun x => ∑ t : Fin (χ + χ),
        Fin.append c (fun k => -2 * c k) t *
          ∏ i', Fin.append φ (fun k => zeroTwo (φ k) i j) t i' (x i') := by
  classical
  funext x
  symm
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have hQ : ∀ k : Fin χ, (∏ i', zeroTwo (φ k) i j i' (x i'))
        = if x i = true ∧ x j = true then ∏ i', φ k i' (x i') else 0 := by
      intro k
      simpa only [productVec] using productVec_zeroTwo (φ k) i j x
    have hsum1 : (∑ k : Fin χ, (-2 * c k) * ∏ i', zeroTwo (φ k) i j i' (x i'))
        = -2 * ∑ k : Fin χ, c k * ∏ i', zeroTwo (φ k) i j i' (x i') := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have hsum2 : (∑ k : Fin χ, c k * ∏ i', zeroTwo (φ k) i j i' (x i'))
        = if x i = true ∧ x j = true then ∑ k : Fin χ, c k * ∏ i', φ k i' (x i')
          else 0 := by
      by_cases hx : x i = true ∧ x j = true
      · rw [ite_eq_left hx]
        exact Finset.sum_congr rfl (fun k _ => by rw [hQ k, ite_eq_left hx])
      · rw [ite_eq_right hx]
        exact Finset.sum_eq_zero (fun k _ => by rw [hQ k, ite_eq_right hx, mul_zero])
    rw [hsum1, hsum2]
    simp only [applyCZ]
    by_cases hx : x i = true ∧ x j = true
    · rw [ite_eq_left hx, ite_eq_left hx]
      ring
    · rw [ite_eq_right hx, ite_eq_right hx]
      ring

/-- **A `CZ` on a `χ`-term weighted sum of product states gives `2χ` terms**
(`χ + χ` written as an explicit term count). -/
theorem hasBond_applyCZ_linear_combo {n χ : ℕ} (c : Fin χ → ℂ)
    (φ : Fin χ → Fin n → Bool → ℂ) (i j : Fin n) :
    HasBond (applyCZ i j (fun x => ∑ k, c k * ∏ i', φ k i' (x i'))) (χ + χ) := by
  have h := hasBond_of_linear_combo (n := n) (χ := χ + χ)
    (Fin.append c (fun k => -2 * c k))
    (Fin.append φ (fun k => zeroTwo (φ k) i j))
  rw [applyCZ_linear_combo_eq c φ i j]
  exact h

/-- **Two `CZ` gates on a product state have bond dimension four.** -/
theorem hasBond_applyCZ_applyCZ_productVec {n : ℕ} (i j k l : Fin n)
    (φ : Fin n → Bool → ℂ) :
    HasBond (applyCZ k l (applyCZ i j (productVec φ))) 4 := by
  have h := hasBond_of_linear_combo (n := n) (χ := 4)
    ![(1 : ℂ), -2, -2, 4]
    ![φ, zeroTwo φ k l, zeroTwo φ i j, zeroTwo (zeroTwo φ i j) k l]
  have hfun : (fun x => ∑ t : Fin 4, ![(1 : ℂ), -2, -2, 4] t *
        ∏ i', ![φ, zeroTwo φ k l, zeroTwo φ i j, zeroTwo (zeroTwo φ i j) k l] t i' (x i'))
      = applyCZ k l (applyCZ i j (productVec φ)) := by
    funext x
    rw [applyCZ_applyCZ_productVec_eq]
    rw [Fin.sum_univ_four]
    simp [productVec, smul_eq_mul]
    ring
  rwa [hfun] at h

/-! ### A list of `CZ` gates -/

/-- **Folding `t` `CZ` gates keeps the weighted-sum form.** If `ψ` is a `χ`-term
weighted sum of product states, then after the `CZ` gates listed in `edges` the state
is still a weighted sum of product states, now with `χ * 2 ^ edges.length` terms. -/
theorem exists_linear_combo_applyCZ_list {n : ℕ} (edges : List (Fin n × Fin n)) :
    ∀ {χ : ℕ} (c : Fin χ → ℂ) (φ : Fin χ → Fin n → Bool → ℂ),
      ∃ (χ' : ℕ) (_ : χ' = χ * 2 ^ edges.length)
        (c' : Fin χ' → ℂ) (φ' : Fin χ' → Fin n → Bool → ℂ),
        edges.foldl (fun ψ e => applyCZ e.1 e.2 ψ)
            (fun x => ∑ k, c k * ∏ i, φ k i (x i))
          = fun x => ∑ k, c' k * ∏ i, φ' k i (x i) := by
  induction edges with
  | nil =>
      intro χ c φ
      exact ⟨χ, by simp, c, φ, rfl⟩
  | cons e es ih =>
      intro χ c φ
      obtain ⟨χ₁, hχ₁, c₁, φ₁, h₁⟩ := ih
        (c := Fin.append c (fun k => -2 * c k))
        (φ := Fin.append φ (fun k => zeroTwo (φ k) e.1 e.2))
      refine ⟨χ₁, ?_, c₁, φ₁, ?_⟩
      · rw [hχ₁, List.length_cons, pow_succ]
        ring
      · show es.foldl (fun ψ e' => applyCZ e'.1 e'.2 ψ)
            (applyCZ e.1 e.2 (fun x => ∑ k, c k * ∏ i, φ k i (x i)))
          = fun x => ∑ k, c₁ k * ∏ i, φ₁ k i (x i)
        rw [applyCZ_linear_combo_eq c φ e.1 e.2]
        exact h₁

/-- **`t` `CZ` gates on a product state give bond dimension `2 ^ t`**, where `t` is the
number of listed gates (each listed gate counts once, in order). -/
theorem hasBond_applyCZ_list_productVec {n : ℕ} (edges : List (Fin n × Fin n))
    (φ : Fin n → Bool → ℂ) :
    HasBond (edges.foldl (fun ψ e => applyCZ e.1 e.2 ψ) (productVec φ))
      (2 ^ edges.length) := by
  classical
  have hinit : (fun x => ∑ k : Fin 1, (1 : ℂ) *
      ∏ i, (fun (_ : Fin 1) i b => φ i b) k i (x i)) = productVec φ := by
    funext x
    simp [productVec]
  obtain ⟨χ', hχ', c', φ', hstate⟩ := exists_linear_combo_applyCZ_list (n := n)
    edges (χ := 1) (fun _ => (1 : ℂ)) (fun (_ : Fin 1) i b => φ i b)
  rw [← hinit, hstate]
  have hb := hasBond_of_linear_combo c' φ'
  subst hχ'
  simpa using hb

/-- **Cross-check: the list version reproduces the explicit two-`CZ` result.** -/
theorem hasBond_applyCZ_pair_productVec {n : ℕ} (i j k l : Fin n) (φ : Fin n → Bool → ℂ) :
    HasBond (applyCZ k l (applyCZ i j (productVec φ))) 4 := by
  have h := hasBond_applyCZ_list_productVec [(i, j), (k, l)] φ
  simpa using h

end

end QuantumComplexityTheory.Shallow2DBoundary
