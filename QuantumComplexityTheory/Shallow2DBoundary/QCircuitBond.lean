import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.ProductSum

/-!

# shallow-2d formalization: one-qubit layers plus `CZ` gates

`ProductSum.lean` feeds the MPS bridge of `MPSBridge.lean` with gates: `t` listed
`CZ` gates on a product state give `HasBond _ (2 ^ t)`
(`hasBond_applyCZ_list_productVec`). Its branch bookkeeping only knows `CZ`; the
missing step for the shallow-2d simulation boundary is that a **one-qubit layer**
changes a product state into a product state, hence does not increase the number
of branches.

This file supplies that step and assembles the circuit theorem. The syntax is

```
inductive QStep (n : ℕ) where
  | oneq (L : List (Fin n × Matrix2))   -- a layer of one-qubit gates
  | cz (i j : Fin n)                    -- a single CZ
```

with `QCircuit n := List (QStep n)`, applied in list order
(`applyQCircuit`), and `countCZ C` the number of `QStep.cz` steps (a one-qubit
layer counts `0`). The main result is

`hasBond_applyQCircuit_productVec :
  HasBond (applyQCircuit C (productVec φ)) (2 ^ countCZ C)`,

so **any** circuit of one-qubit layers and `CZ` gates applied to a product state
has a matrix-product-state representation of bond dimension `2 ^ (#CZ)`.

## Proof outline

The invariant is "a `χ`-term weighted sum of product states",
`ψ x = ∑ k, c k * ∏ i, φ k i (x i)`; the bridge `hasBond_of_linear_combo` reads
this as `HasBond ψ χ`.

* A one-qubit gate `U` at site `i` sends the product state `productVec φ` to the
  product state `productVec φ'` whose **only** changed local factor is
  `φ' i b = ∑ b', U (bitIdx b) (bitIdx b') * φ i b'`
  (`apply1q_productVec`, with `local1q` as the local update). Linearity in the
  state (`apply1q_linear_combo`) keeps the branch count `χ` and the weights `c`
  unchanged, so a whole layer of one-qubit gates keeps `χ`
  (`exists_productSum_applyOneqLayer`).
* A `CZ` step doubles the branch count (`exists_productSum_applyCZ`), which is
  `hasBond_applyCZ_linear_combo` of `ProductSum.lean` in term-count form.

Feeding `χ = 1` (a single product state) into the circuit induction gives
`1 * 2 ^ countCZ C = 2 ^ countCZ C`.

## Scope

The exponent is the **total** number of `CZ` steps, not the number of `CZ` gates
that straddle a fixed cut (`crossingCZ` of `BondByCrossing.lean`). So this is the
`B1` half of the next-phase plan, not the `2 ^ w` form of `P9.55`: the `P9.55`
inventory row stays *partial*. Nothing here proves a lower bound, minimality of
the bond dimension, or `HasBond → cutRank ≤ χ`; the bond dimension computed here
is an upper bound only. `CPhase` and other two-qubit diagonal gates are outside
the `QStep` syntax on purpose (see the README).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ### Circuit syntax: one-qubit layers and `CZ` steps -/

/-- A step of a shallow-2d circuit: either a **layer of one-qubit gates**
(given as a list of `(site, matrix)` pairs and applied right-to-left in list
order), or a single `CZ` on an edge. -/
inductive QStep (n : ℕ) where
  | oneq (L : List (Fin n × Matrix2))
  | cz (i j : Fin n)

/-- Apply a one-qubit layer, right-to-left in the list order (the head of the
list is applied last). -/
def applyOneqLayer {n : ℕ} (L : List (Fin n × Matrix2)) (ψ : State n) : State n :=
  L.foldr (fun pU acc => apply1q pU.2 pU.1 acc) ψ

/-- Apply a single step. -/
def applyQStep {n : ℕ} : QStep n → State n → State n
  | QStep.oneq L, ψ => applyOneqLayer L ψ
  | QStep.cz i j, ψ => applyCZ i j ψ

/-- A circuit is a finite list of steps, applied **in list order** (first step
first). -/
abbrev QCircuit (n : ℕ) := List (QStep n)

/-- Apply a circuit to a state. -/
def applyQCircuit {n : ℕ} (C : QCircuit n) : State n → State n :=
  fun ψ => C.foldl (fun acc s => applyQStep s acc) ψ

/-- The number of `CZ` steps of a circuit; a one-qubit layer counts `0`. -/
def countCZ {n : ℕ} : QCircuit n → ℕ
  | [] => 0
  | QStep.oneq _ :: rest => countCZ rest
  | QStep.cz _ _ :: rest => countCZ rest + 1

@[simp] lemma applyQCircuit_nil {n : ℕ} (ψ : State n) : applyQCircuit [] ψ = ψ := rfl

@[simp] lemma applyQCircuit_cons {n : ℕ} (s : QStep n) (rest : QCircuit n) (ψ : State n) :
    applyQCircuit (s :: rest) ψ = applyQCircuit rest (applyQStep s ψ) := rfl

@[simp] lemma countCZ_nil {n : ℕ} : countCZ ([] : QCircuit n) = 0 := rfl

@[simp] lemma countCZ_cons_oneq {n : ℕ} (L : List (Fin n × Matrix2)) (rest : QCircuit n) :
    countCZ (QStep.oneq L :: rest) = countCZ rest := rfl

@[simp] lemma countCZ_cons_cz {n : ℕ} (i j : Fin n) (rest : QCircuit n) :
    countCZ (QStep.cz i j :: rest) = countCZ rest + 1 := rfl

/-- The `CZ` count of a concatenation is the sum of the counts. -/
lemma countCZ_append {n : ℕ} (C D : QCircuit n) :
    countCZ (C ++ D) = countCZ C + countCZ D := by
  induction C with
  | nil => simp
  | cons s rest ih =>
      cases s with
      | oneq L =>
          show countCZ (QStep.oneq L :: (rest ++ D)) = countCZ (QStep.oneq L :: rest) + countCZ D
          rw [countCZ_cons_oneq, ih, countCZ_cons_oneq]
      | cz i j =>
          show countCZ (QStep.cz i j :: (rest ++ D)) = countCZ (QStep.cz i j :: rest) + countCZ D
          rw [countCZ_cons_cz, ih, countCZ_cons_cz]
          omega

/-! ### A one-qubit gate keeps a product state a product state -/

/-- The new local factors after the one-qubit gate `U` at site `i`: the factor at
`i` is replaced by `b ↦ ∑ b', U (bitIdx b) (bitIdx b') * φ i b'`, every other
factor is untouched. -/
def local1q {n : ℕ} (U : Matrix2) (i : Fin n) (φ : Fin n → Bool → ℂ) : Fin n → Bool → ℂ :=
  Function.update φ i (fun b => ∑ b' : Bool, U (bitIdx b) (bitIdx b') * φ i b')

/-- **Product states with only the `i`-th local factor changed.** The amplitude
factors into the changed factor at `i` and the product of the untouched factors. -/
lemma productVec_single_diff {n : ℕ} (φ : Fin n → Bool → ℂ) (i : Fin n) (Ψ : Bool → ℂ)
    (x : BitString n) :
    productVec (Function.update φ i Ψ) x =
      Ψ (x i) * ∏ k ∈ Finset.univ.erase i, φ k (x k) := by
  classical
  simp only [productVec]
  conv_lhs =>
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k => (Function.update φ i Ψ) k (x k)) (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl (fun k hk => ?_)
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    simp [hk]

/-- **A one-qubit gate on a product state is a product state.** Only the local
factor at the gate site changes. -/
theorem apply1q_productVec {n : ℕ} (U : Matrix2) (i : Fin n) (φ : Fin n → Bool → ℂ) :
    apply1q U i (productVec φ) = productVec (local1q U i φ) := by
  classical
  funext x
  have hL : apply1q U i (productVec φ) x =
      (∑ b : Bool, U (bitIdx (x i)) (bitIdx b) * φ i b) *
        ∏ k ∈ Finset.univ.erase i, φ k (x k) := by
    have hterm : ∀ b : Bool,
        (∏ k, φ k ((Function.update x i b) k)) =
          φ i b * ∏ k ∈ Finset.univ.erase i, φ k (x k) := by
      intro b
      conv_lhs =>
        rw [← Finset.mul_prod_erase Finset.univ
          (fun k => φ k ((Function.update x i b) k)) (Finset.mem_univ i)]
      congr 1
      · simp
      · refine Finset.prod_congr rfl (fun k hk => ?_)
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        simp [hk]
    simp only [apply1q, productVec]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun b _ => by rw [hterm b]; ring)
  have hR : productVec (local1q U i φ) x =
      (∑ b : Bool, U (bitIdx (x i)) (bitIdx b) * φ i b) *
        ∏ k ∈ Finset.univ.erase i, φ k (x k) :=
    productVec_single_diff φ i (fun b => ∑ b' : Bool, U (bitIdx b) (bitIdx b') * φ i b') x
  rw [hL, hR]

/-- The local factors after a whole one-qubit layer. -/
def local1qLayer {n : ℕ} (L : List (Fin n × Matrix2)) (φ : Fin n → Bool → ℂ) :
    Fin n → Bool → ℂ :=
  L.foldr (fun pU acc => local1q pU.2 pU.1 acc) φ

/-- **A whole one-qubit layer keeps a product state a product state.** -/
theorem applyOneqLayer_productVec {n : ℕ} (L : List (Fin n × Matrix2))
    (φ : Fin n → Bool → ℂ) :
    applyOneqLayer L (productVec φ) = productVec (local1qLayer L φ) := by
  induction L with
  | nil => rfl
  | cons pU rest ih =>
      show apply1q pU.2 pU.1 (applyOneqLayer rest (productVec φ)) =
        productVec (local1q pU.2 pU.1 (local1qLayer rest φ))
      rw [ih, apply1q_productVec]

/-- **A one-qubit gate is linear on the state.** -/
theorem apply1q_linear_combo {n : ℕ} (U : Matrix2) (i : Fin n) {χ : ℕ} (c : Fin χ → ℂ)
    (φ : Fin χ → Fin n → Bool → ℂ) :
    apply1q U i (fun x => ∑ k, c k * ∏ i', φ k i' (x i')) =
      fun x => ∑ k, c k * ∏ i', local1q U i (φ k) i' (x i') := by
  classical
  funext x
  have hinner : ∀ k : Fin χ,
      (∑ b : Bool, U (bitIdx (x i)) (bitIdx b) *
        ∏ i', φ k i' (Function.update x i b i')) =
        ∏ i', local1q U i (φ k) i' (x i') := by
    intro k
    have h := congrFun (apply1q_productVec U i (φ k)) x
    simpa [apply1q, productVec] using h
  simp only [apply1q]
  calc (∑ b : Bool, U (bitIdx (x i)) (bitIdx b) *
        ∑ k : Fin χ, c k * ∏ i', φ k i' (Function.update x i b i'))
      = ∑ b : Bool, ∑ k : Fin χ,
          c k * (U (bitIdx (x i)) (bitIdx b) *
            ∏ i', φ k i' (Function.update x i b i')) := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by ring)
    _ = ∑ k : Fin χ, ∑ b : Bool,
          c k * (U (bitIdx (x i)) (bitIdx b) *
            ∏ i', φ k i' (Function.update x i b i')) := Finset.sum_comm
    _ = ∑ k : Fin χ, c k * ∑ b : Bool, U (bitIdx (x i)) (bitIdx b) *
          ∏ i', φ k i' (Function.update x i b i') := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
    _ = ∑ k : Fin χ, c k * ∏ i', local1q U i (φ k) i' (x i') := by
        refine Finset.sum_congr rfl (fun k _ => by rw [hinner k])

/-- **A one-qubit layer does not change the branch count or the weights.** A
`χ`-term weighted sum of product states stays a `χ`-term weighted sum with the
**same** coefficients `c`; only the local factors move. -/
theorem exists_productSum_applyOneqLayer {n : ℕ} (L : List (Fin n × Matrix2))
    {χ : ℕ} (c : Fin χ → ℂ) (φ : Fin χ → Fin n → Bool → ℂ) :
    ∃ (φ' : Fin χ → Fin n → Bool → ℂ),
      applyOneqLayer L (fun x => ∑ k, c k * ∏ i, φ k i (x i)) =
        fun x => ∑ k, c k * ∏ i, φ' k i (x i) := by
  induction L with
  | nil => exact ⟨φ, rfl⟩
  | cons pU rest ih =>
      obtain ⟨φ₁, h₁⟩ := ih
      refine ⟨fun k => local1q pU.2 pU.1 (φ₁ k), ?_⟩
      show apply1q pU.2 pU.1
          (applyOneqLayer rest (fun x => ∑ k, c k * ∏ i, φ k i (x i))) = _
      rw [h₁, apply1q_linear_combo]

/-! ### A `CZ` step doubles the branch count -/

/-- **A `CZ` step on a `χ`-term weighted sum gives a `2χ`-term weighted sum.** The
witness is `hasBond_applyCZ_linear_combo`'s branch split, restated with the term
count `χ + χ` written as `χ * 2`. -/
theorem exists_productSum_applyCZ {n χ : ℕ} (c : Fin χ → ℂ)
    (φ : Fin χ → Fin n → Bool → ℂ) (i j : Fin n) :
    ∃ (χ' : ℕ) (_ : χ' = χ * 2) (c' : Fin χ' → ℂ) (φ' : Fin χ' → Fin n → Bool → ℂ),
      applyCZ i j (fun x => ∑ k, c k * ∏ i', φ k i' (x i')) =
        fun x => ∑ k, c' k * ∏ i', φ' k i' (x i') :=
  ⟨χ + χ, by omega, Fin.append c (fun k => -2 * c k),
    Fin.append φ (fun k => zeroTwo (φ k) i j), applyCZ_linear_combo_eq c φ i j⟩

/-! ### The circuit induction -/

/-- **A circuit of one-qubit layers and `CZ` steps keeps the weighted-sum form.**
If `ψ` is a `χ`-term weighted sum of product states, then after the circuit `C`
it is a `χ * 2 ^ countCZ C`-term weighted sum of product states. -/
theorem exists_productSum_applyQCircuit {n : ℕ} (C : QCircuit n) :
    ∀ {χ : ℕ} (c : Fin χ → ℂ) (φ : Fin χ → Fin n → Bool → ℂ),
      ∃ (χ' : ℕ) (_ : χ' = χ * 2 ^ countCZ C) (c' : Fin χ' → ℂ)
        (φ' : Fin χ' → Fin n → Bool → ℂ),
        applyQCircuit C (fun x => ∑ k, c k * ∏ i, φ k i (x i)) =
          fun x => ∑ k, c' k * ∏ i, φ' k i (x i) := by
  induction C with
  | nil =>
      intro χ c φ
      exact ⟨χ, by simp, c, φ, rfl⟩
  | cons s rest ih =>
      intro χ c φ
      cases s with
      | oneq L =>
          obtain ⟨φ₁, h₁⟩ := exists_productSum_applyOneqLayer L c φ
          obtain ⟨χ₂, hχ₂, c₂, φ₂, h₂⟩ := ih c φ₁
          refine ⟨χ₂, ?_, c₂, φ₂, ?_⟩
          · rw [hχ₂, countCZ_cons_oneq]
          · rw [applyQCircuit_cons,
              show applyQStep (QStep.oneq L) (fun x => ∑ k, c k * ∏ i, φ k i (x i)) =
                fun x => ∑ k, c k * ∏ i, φ₁ k i (x i) from h₁]
            exact h₂
      | cz i j =>
          obtain ⟨χ₁, hχ₁, c₁, φ₁, h₁⟩ := exists_productSum_applyCZ c φ i j
          obtain ⟨χ₂, hχ₂, c₂, φ₂, h₂⟩ := ih c₁ φ₁
          refine ⟨χ₂, ?_, c₂, φ₂, ?_⟩
          · rw [hχ₂, hχ₁, countCZ_cons_cz, pow_succ]
            ring
          · rw [applyQCircuit_cons,
              show applyQStep (QStep.cz i j) (fun x => ∑ k, c k * ∏ i, φ k i (x i)) =
                fun x => ∑ k, c₁ k * ∏ i, φ₁ k i (x i) from h₁]
            exact h₂

/-- **Any one-qubit layer plus `CZ` circuit on a product state has bond dimension
`2 ^ (#CZ)`.**

This is the main theorem of the file: with `t = countCZ C` the number of `CZ`
steps of `C`, the state `applyQCircuit C (productVec φ)` is a `2 ^ t`-term sum of
product states, so it admits an `MPS n (2 ^ t)` representation
(`hasBond_of_linear_combo`). -/
theorem hasBond_applyQCircuit_productVec {n : ℕ} (C : QCircuit n)
    (φ : Fin n → Bool → ℂ) :
    HasBond (applyQCircuit C (productVec φ)) (2 ^ countCZ C) := by
  classical
  have hinit : (fun x => ∑ k : Fin 1, (1 : ℂ) *
      ∏ i, (fun (_ : Fin 1) i b => φ i b) k i (x i)) = productVec φ := by
    funext x
    simp [productVec]
  obtain ⟨χ', hχ', c', φ', hstate⟩ :=
    exists_productSum_applyQCircuit (n := n) C (χ := 1) (fun _ => (1 : ℂ))
      (fun (_ : Fin 1) i b => φ i b)
  have hb : HasBond (fun x => ∑ k, c' k * ∏ i, φ' k i (x i)) χ' :=
    hasBond_of_linear_combo c' φ'
  have hχ'' : χ' = 2 ^ countCZ C := by
    rw [hχ', Nat.one_mul]
  rw [← hinit, hstate]
  subst hχ''
  exact hb

/-! ### Consequences -/

/-- **A circuit with no `CZ` step keeps bond dimension one.** A product state
acted on by one-qubit layers only remains a product state. -/
theorem hasBond_applyQCircuit_productVec_of_countCZ_eq_zero {n : ℕ} (C : QCircuit n)
    (φ : Fin n → Bool → ℂ) (h : countCZ C = 0) :
    HasBond (applyQCircuit C (productVec φ)) 1 := by
  have hb := hasBond_applyQCircuit_productVec C φ
  rwa [h, pow_zero] at hb

/-! ### Cross-check against the pure-`CZ` list of `ProductSum.lean` -/

/-- The circuit made of the `CZ` steps `edges`, in list order. -/
def czOnlyCircuit {n : ℕ} (edges : List (Fin n × Fin n)) : QCircuit n :=
  edges.map (fun e => QStep.cz e.1 e.2)

lemma countCZ_czOnlyCircuit {n : ℕ} (edges : List (Fin n × Fin n)) :
    countCZ (czOnlyCircuit edges) = edges.length := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
      show countCZ (QStep.cz e.1 e.2 :: czOnlyCircuit es) = (e :: es).length
      rw [countCZ_cons_cz, ih, List.length_cons]

lemma applyQCircuit_czOnlyCircuit {n : ℕ} (edges : List (Fin n × Fin n)) (ψ : State n) :
    applyQCircuit (czOnlyCircuit edges) ψ =
      edges.foldl (fun ψ e => applyCZ e.1 e.2 ψ) ψ := by
  induction edges generalizing ψ with
  | nil => rfl
  | cons e es ih =>
      show applyQCircuit (czOnlyCircuit es) (applyCZ e.1 e.2 ψ) = _
      rw [ih, List.foldl_cons]

/-- **Cross-check: on pure-`CZ` circuits the new syntax reproduces
`hasBond_applyCZ_list_productVec`.** Both sides are the same state and the same
bound `2 ^ (#edges)`. -/
theorem hasBond_applyCZ_list_via_circuit {n : ℕ} (edges : List (Fin n × Fin n))
    (φ : Fin n → Bool → ℂ) :
    HasBond (applyQCircuit (czOnlyCircuit edges) (productVec φ)) (2 ^ edges.length) := by
  rw [applyQCircuit_czOnlyCircuit]
  exact hasBond_applyCZ_list_productVec edges φ

/-! ### The `H -- CZ -- H` brickwork shape -/

/-- The one-qubit layer of Hadamards on every qubit, as a single step. -/
def hadamardQStep (n : ℕ) : QStep n :=
  QStep.oneq ((List.finRange n).map (fun i => (i, hadamard)))

/-- The depth-3 `H -- CZ(pairs) -- H` circuit shape of the shallow-2d model,
written in the `QStep` syntax: one Hadamard layer, then the `CZ` steps of
`pairs` in list order, then another Hadamard layer. -/
def brickworkQCircuit {n : ℕ} (pairs : List (Fin n × Fin n)) : QCircuit n :=
  hadamardQStep n :: (czOnlyCircuit pairs ++ [hadamardQStep n])

lemma countCZ_brickworkQCircuit {n : ℕ} (pairs : List (Fin n × Fin n)) :
    countCZ (brickworkQCircuit pairs) = pairs.length := by
  show countCZ (czOnlyCircuit pairs ++ [hadamardQStep n]) = pairs.length
  rw [countCZ_append, countCZ_czOnlyCircuit]
  simp [hadamardQStep]

/-- **The `H -- CZ -- H` brickwork circuit on a product state has bond dimension
`2 ^ (#pairs)`.** The Hadamard layers contribute nothing to the exponent. -/
theorem hasBond_brickworkQCircuit_productVec {n : ℕ} (pairs : List (Fin n × Fin n))
    (φ : Fin n → Bool → ℂ) :
    HasBond (applyQCircuit (brickworkQCircuit pairs) (productVec φ))
      (2 ^ pairs.length) := by
  have hb := hasBond_applyQCircuit_productVec (brickworkQCircuit pairs) φ
  rwa [countCZ_brickworkQCircuit] at hb

/-- A concrete instance: on two qubits, `H ⊗ H`, one `CZ`, `H ⊗ H` gives bond
dimension two. -/
theorem hasBond_brickwork_two_qubits (φ : Fin 2 → Bool → ℂ) :
    HasBond (applyQCircuit (brickworkQCircuit (n := 2) [(0, 1)]) (productVec φ)) 2 := by
  simpa using hasBond_brickworkQCircuit_productVec (n := 2) [(0, 1)] φ

end

end QuantumComplexityTheory.Shallow2DBoundary
