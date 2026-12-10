/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.DiagonalCPhase
import QuantumComplexityTheory.Shallow2DBoundary.DiagonalSupport

set_option autoImplicit false

/-!

# shallow-2d formalization: `Z` diagonal one-qubit layers in P9.107

Source: the research draft,
proposition P9.107 (inventory line `P9.107`, source doc P30-3):

> **Proposition P9.107 (diagonal / Ising subfamily; arbitrary `CPhase`).** ... For
> arbitrary `CPhase`, `rank1` holds iff **every crossing edge carries a cumulative
> phase `≡ 0 (mod 2π)`**.

`DiagonalCPhase.lean` proves this for lists of `CPhase` layers.  P9.107 also allows
**arbitrary diagonal one-qubit gates** in every layer.  A layer of diagonal
one-qubit gates acts on the computational basis by the product of its per-site
diagonal entries, i.e. by a *product diagonal* `x ↦ ∏ i, f i (x i)`.  This file
adds exactly that layer type.

* §1 the product diagonal `productDiagonal f`, its nonvanishing
  (`productDiagonal_ne_zero`) and its multiplicativity
  (`productDiagonal_mul`);
* §2 **side-factoring diagonal layers**: if `d (glueBits S a b) = u a * v b`, then
  the cut matrix of `applyDiagonalLayer d ψ` is `diagonal u * cutMatrix ψ S *
  diagonal v`, and if `u` and `v` are everywhere nonzero the cut rank is
  unchanged;
* §3 **the product diagonal does not change the cut rank**
  (`cutMatrix_applyProductDiagonal`, `cutRank_applyProductDiagonal`), with
  `rowFun a = ∏ i : ↥S, f i (a i)` and `colFun b = ∏ i : ↥Sᶜ, f i (b i)` supplied
  by `rowAmplitude` / `colAmplitude` of `FieldPhaseInvariance.lean`;
* §4 **interleaved circuits**: `DiagLayer` is a layer type that is either a
  `CPhase` layer or a product diagonal, `applyDiagonalCircuit` applies such a list,
  and `applyDiagonalCircuit_eq` shows that a mixed circuit is a `CPhase` circuit
  preceded by a single product diagonal (the `Z` layers commute past the diagonal
  `CPhase` layers).  Consequently
  `cutRank_applyDiagonalCircuit_eq_one_iff`: the cut rank of a mixed circuit on a
  fully supported product input is one exactly when every crossing edge carries a
  trivial cumulative `CPhase` angle; the `Z` layers do not enter the criterion.

**Boundary.**  The `Z` layers are *product* diagonals, i.e. layers of diagonal
one-qubit gates; e.g. `RZ` on every qubit is such a layer.  They must be fully
supported (`hz`): a product diagonal with a zero entry can kill rows or columns
and then it does change the cut rank.  The `CPhase` part keeps the hypotheses of
`DiagonalCPhase.lean`: fully supported product input, and layer edges stored with
a single orientation `e.1 ∈ S`, `e.2 ∉ S`.  The exact rank formula is only proved
for the product diagonal itself (`cutRank_applyProductDiagonal`); for mixed
circuits this file proves the `rank = 1` criterion, not the exact rank as a
function of the crossing data.  No existing module is modified; the README of
`DiagonalCPhase.lean` records the new boundary.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped Matrix BigOperators

variable {n : ℕ}

/-! ## 1. The product diagonal -/

/-- **The product diagonal layer** `x ↦ ∏ i, f i (x i)`: the action on the
computational basis of a layer whose qubit `i` carries the diagonal gate
`diag (f i 0) (f i 1)`. -/
def productDiagonal (f : Fin n → Bool → ℂ) : DiagonalLayer n :=
  fun x => ∏ i, f i (x i)

@[simp] lemma productDiagonal_apply (f : Fin n → Bool → ℂ) (x : BitString n) :
    productDiagonal f x = ∏ i, f i (x i) := rfl

/-- The product diagonal is the product amplitude of `FieldPhaseInvariance.lean`,
read as a diagonal layer. -/
lemma productDiagonal_eq_productAmplitude (f : Fin n → Bool → ℂ) :
    productDiagonal f = productAmplitude f := rfl

/-- A product diagonal with nonzero per-site entries never vanishes. -/
lemma productDiagonal_ne_zero {f : Fin n → Bool → ℂ} (hf : ∀ i b, f i b ≠ 0)
    (x : BitString n) : productDiagonal f x ≠ 0 := by
  unfold productDiagonal
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hf i (x i))

/-- The product of two product diagonals is the product diagonal of the pointwise
product of the per-site amplitudes. -/
lemma productDiagonal_mul (g₁ g₂ : Fin n → Bool → ℂ) :
    productDiagonal (fun i b => g₁ i b * g₂ i b) =
      (fun x => productDiagonal g₁ x * productDiagonal g₂ x) := by
  funext x
  simp only [productDiagonal]
  rw [Finset.prod_mul_distrib]

/-! ## 2. Side-factoring diagonal layers -/

/-- The everywhere-one product diagonal is the identity layer. -/
@[simp] lemma productDiagonal_one :
    productDiagonal (fun _ _ => (1 : ℂ)) = (1 : DiagonalLayer n) := by
  funext x
  simp [productDiagonal]

/-- The everywhere-one diagonal layer is the identity. -/
lemma applyDiagonalLayer_one (ψ : State n) :
    applyDiagonalLayer (1 : DiagonalLayer n) ψ = ψ := by
  funext x
  simp [applyDiagonalLayer]

/-- Composing two diagonal layers multiplies their factors pointwise. -/
lemma applyDiagonalLayer_applyDiagonalLayer (d₁ d₂ : DiagonalLayer n) (ψ : State n) :
    applyDiagonalLayer d₂ (applyDiagonalLayer d₁ ψ) =
      applyDiagonalLayer (fun x => d₁ x * d₂ x) ψ := by
  funext x
  unfold applyDiagonalLayer
  ring

/-- A diagonal layer commutes with a `CPhase` layer (both are diagonal; only the
pointwise product matters). -/
lemma applyDiagonalLayer_applyCPhaseLayer (d : DiagonalLayer n)
    (M : Finset (Fin n × Fin n)) (θ : ℝ) (ψ : State n) :
    applyDiagonalLayer d (applyCPhaseLayer M θ ψ) =
      applyCPhaseLayer M θ (applyDiagonalLayer d ψ) := by
  funext x
  simp only [applyCPhaseLayer, applyDiagonalLayer]
  ring

/-- **A diagonal layer that factors across the cut** multiplies the cut matrix by
the row and column diagonals `u` and `v`. -/
lemma cutMatrix_applyDiagonalLayer_eq_of_factors (d : DiagonalLayer n) (ψ : State n)
    (S : Finset (Fin n)) (u : (↥S → Bool) → ℂ) (v : (ComplIndex S → Bool) → ℂ)
    (hfac : ∀ a b, d (glueBits S a b) = u a * v b) :
    cutMatrix (applyDiagonalLayer d ψ) S =
      Matrix.diagonal u * cutMatrix ψ S * Matrix.diagonal v := by
  ext a b
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [cutMatrix_apply_eq, cutMatrix_apply_eq]
  unfold applyDiagonalLayer
  rw [hfac]
  ring

/-- **A side-factoring nonzero diagonal layer does not change the cut rank.**  The
two side diagonals are invertible, so they can be removed. -/
theorem cutRank_applyDiagonalLayer_eq_of_factors (d : DiagonalLayer n) (ψ : State n)
    (S : Finset (Fin n)) (u : (↥S → Bool) → ℂ) (v : (ComplIndex S → Bool) → ℂ)
    (hfac : ∀ a b, d (glueBits S a b) = u a * v b) (hu : ∀ a, u a ≠ 0)
    (hv : ∀ b, v b ≠ 0) :
    cutRank (applyDiagonalLayer d ψ) S = cutRank ψ S := by
  unfold cutRank
  rw [cutMatrix_applyDiagonalLayer_eq_of_factors d ψ S u v hfac]
  have hEq : (Matrix.diagonal u * cutMatrix ψ S * Matrix.diagonal v) =
      ((fun a b => u a * cutMatrix ψ S a b * v b) :
        Matrix (↥S → Bool) (ComplIndex S → Bool) ℂ) := by
    ext a b
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hEq]
  exact rank_diag_scale (cutMatrix ψ S) u v hu hv

/-! ## 3. The product diagonal does not change the cut rank

Here `u` is `rowFun a = ∏ i : ↥S, f i (a i)` and `v` is
`colFun b = ∏ i : ↥Sᶜ, f i (b i)`; in the library these are `rowAmplitude S f`
and `colAmplitude S f`. -/

/-- **P9.107, product diagonal decomposition of the cut matrix**: a row diagonal,
the old cut matrix, and a column diagonal (both nonzero under `hf`). -/
theorem cutMatrix_applyProductDiagonal (f : Fin n → Bool → ℂ) (ψ : State n)
    (S : Finset (Fin n)) :
    cutMatrix (applyDiagonalLayer (productDiagonal f) ψ) S =
      Matrix.diagonal (rowAmplitude S f) * cutMatrix ψ S *
        Matrix.diagonal (colAmplitude S f) := by
  refine cutMatrix_applyDiagonalLayer_eq_of_factors _ ψ S
    (rowAmplitude S f) (colAmplitude S f) ?_
  intro a b
  rw [productDiagonal_eq_productAmplitude]
  exact productAmplitude_glue S f a b

/-- **P9.107, a product `Z` layer does not change the cut rank.** -/
theorem cutRank_applyProductDiagonal (f : Fin n → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0)
    (ψ : State n) (S : Finset (Fin n)) :
    cutRank (applyDiagonalLayer (productDiagonal f) ψ) S = cutRank ψ S := by
  refine cutRank_applyDiagonalLayer_eq_of_factors _ ψ S
    (rowAmplitude S f) (colAmplitude S f) ?_
    (fun a => rowAmplitude_ne_zero S f hf a)
    (fun b => colAmplitude_ne_zero S f hf b)
  intro a b
  rw [productDiagonal_eq_productAmplitude]
  exact productAmplitude_glue S f a b

/-! ## 4. Interleaved `CPhase` and product `Z` layers -/

/-- A layer of a mixed diagonal circuit: a `CPhase` layer (`cphase M θ`) or a
product `Z` layer (`z f`), i.e. a layer of diagonal one-qubit gates. -/
inductive DiagLayer (n : ℕ) where
  | cphase (M : Finset (Fin n × Fin n)) (θ : ℝ) : DiagLayer n
  | z (f : Fin n → Bool → ℂ) : DiagLayer n

/-- Apply a mixed diagonal circuit, head layer first (the same convention as
`applyCPhaseCircuit`). -/
def applyDiagonalCircuit : List (DiagLayer n) → State n → State n
  | [], ψ => ψ
  | DiagLayer.cphase M θ :: rest, ψ => applyDiagonalCircuit rest (applyCPhaseLayer M θ ψ)
  | DiagLayer.z f :: rest, ψ =>
      applyDiagonalCircuit rest (applyDiagonalLayer (productDiagonal f) ψ)

/-- The `CPhase` layers of a mixed circuit, in order. -/
def phaseLayers : List (DiagLayer n) → List (Finset (Fin n × Fin n) × ℝ)
  | [] => []
  | DiagLayer.cphase M θ :: rest => (M, θ) :: phaseLayers rest
  | DiagLayer.z _ :: rest => phaseLayers rest

/-- The accumulated product diagonal of the `Z` layers of a mixed circuit: the
pointwise product of their per-site amplitudes (`1` when there is none). -/
def zProduct : List (DiagLayer n) → Fin n → Bool → ℂ
  | [] => fun _ _ => 1
  | DiagLayer.cphase _ _ :: rest => zProduct rest
  | DiagLayer.z f :: rest => fun i b => f i b * zProduct rest i b

/-- If every `Z` layer of the list is fully supported, so is their accumulated
product. -/
lemma zProduct_ne_zero {Ls : List (DiagLayer n)}
    (hz : ∀ f : Fin n → Bool → ℂ, DiagLayer.z f ∈ Ls → ∀ i b, f i b ≠ 0)
    (i : Fin n) (b : Bool) : zProduct Ls i b ≠ 0 := by
  induction Ls with
  | nil => simp [zProduct]
  | cons l rest ih =>
      cases l with
      | cphase M θ =>
          simp only [zProduct]
          exact ih (fun f hf => hz f (List.mem_cons_of_mem _ hf))
      | z f =>
          simp only [zProduct]
          exact mul_ne_zero (hz f (List.mem_cons_self ..) i b)
            (ih (fun f' hf' => hz f' (List.mem_cons_of_mem _ hf')))

/-- **A mixed diagonal circuit is a `CPhase` circuit preceded by one product
diagonal.**  The product `Z` layers commute past the diagonal `CPhase` layers and
accumulate into a single product diagonal. -/
theorem applyDiagonalCircuit_eq (Ls : List (DiagLayer n)) (ψ : State n) :
    applyDiagonalCircuit Ls ψ =
      applyCPhaseCircuit (phaseLayers Ls)
        (applyDiagonalLayer (productDiagonal (zProduct Ls)) ψ) := by
  induction Ls generalizing ψ with
  | nil =>
      simp [applyDiagonalCircuit, phaseLayers, zProduct, applyCPhaseCircuit,
        productDiagonal_one, applyDiagonalLayer_one]
  | cons l rest ih =>
      cases l with
      | cphase M θ =>
          show applyDiagonalCircuit rest (applyCPhaseLayer M θ ψ) =
            applyCPhaseCircuit (phaseLayers rest)
              (applyCPhaseLayer M θ
                (applyDiagonalLayer (productDiagonal (zProduct rest)) ψ))
          rw [ih (applyCPhaseLayer M θ ψ), applyDiagonalLayer_applyCPhaseLayer]
      | z f =>
          show applyDiagonalCircuit rest (applyDiagonalLayer (productDiagonal f) ψ) =
            applyCPhaseCircuit (phaseLayers rest)
              (applyDiagonalLayer
                (productDiagonal (fun i b => f i b * zProduct rest i b)) ψ)
          rw [ih (applyDiagonalLayer (productDiagonal f) ψ),
            applyDiagonalLayer_applyDiagonalLayer, ← productDiagonal_mul]

/-- A product diagonal in front of a product amplitude is again a product
amplitude, with per-site amplitudes multiplied pointwise. -/
lemma applyProductDiagonal_productAmplitude (g f : Fin n → Bool → ℂ) :
    applyDiagonalLayer (productDiagonal g) (productAmplitude f) =
      productAmplitude (fun i b => g i b * f i b) := by
  funext x
  simp only [applyDiagonalLayer, productDiagonal_apply, productAmplitude_apply]
  rw [← Finset.prod_mul_distrib]

/-- **P9.107 with interleaved `Z` layers.**  For a mixed circuit of `CPhase` layers
and fully supported product diagonal (`Z`) layers applied to a fully supported
product state, the cut rank is one exactly when every crossing edge carries a
trivial cumulative `CPhase` angle `≡ 0 (mod 2π)`.  The `Z` layers drop out of the
criterion. -/
theorem cutRank_applyDiagonalCircuit_eq_one_iff (E : Finset (Fin n × Fin n))
    (Ls : List (DiagLayer n)) (hsub : ∀ p ∈ phaseLayers Ls, p.1 ⊆ E)
    (f : Fin n → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0)
    (hz : ∀ g : Fin n → Bool → ℂ, DiagLayer.z g ∈ Ls → ∀ i b, g i b ≠ 0)
    (S : Finset (Fin n)) (hcross : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∉ S) :
    cutRank (applyDiagonalCircuit Ls (productAmplitude f)) S = 1 ↔
      ∀ e ∈ E, IsTrivialCPhaseAngle (totalPhase (phaseLayers Ls) e) := by
  rw [applyDiagonalCircuit_eq, applyProductDiagonal_productAmplitude]
  exact cutRank_applyCPhaseCircuit_eq_one_iff E (phaseLayers Ls) hsub
    (fun i b => zProduct Ls i b * f i b)
    (fun i b => mul_ne_zero (zProduct_ne_zero hz i b) (hf i b)) S hcross

/-- **P9.107, a product `Z` layer in front of a `CPhase` circuit.**  This is the
"prepend one `Z` layer" form of the same statement, spelled out without the
`DiagLayer` bookkeeping. -/
theorem cutRank_applyCPhaseCircuit_applyProductDiagonal_eq_one_iff
    (E : Finset (Fin n × Fin n)) (Ls : List (Finset (Fin n × Fin n) × ℝ))
    (hsub : ∀ p ∈ Ls, p.1 ⊆ E) (g : Fin n → Bool → ℂ) (hg : ∀ i b, g i b ≠ 0)
    (f : Fin n → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0) (S : Finset (Fin n))
    (hcross : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∉ S) :
    cutRank (applyCPhaseCircuit Ls
      (applyDiagonalLayer (productDiagonal g) (productAmplitude f))) S = 1 ↔
      ∀ e ∈ E, IsTrivialCPhaseAngle (totalPhase Ls e) := by
  rw [applyProductDiagonal_productAmplitude]
  exact cutRank_applyCPhaseCircuit_eq_one_iff E Ls hsub
    (fun i b => g i b * f i b) (fun i b => mul_ne_zero (hg i b) (hf i b)) S hcross

/-! ## 5. Consistency checks -/

/-- The Pauli `Z` product layer (`amplitude ±1`) does not change the cut rank. -/
example (ψ : State 2) (S : Finset (Fin 2)) :
    cutRank (applyDiagonalLayer
      (productDiagonal (fun _ b => if b then (-1 : ℂ) else 1)) ψ) S =
      cutRank ψ S :=
  cutRank_applyProductDiagonal _ (fun _ b => by by_cases h : b <;> simp [h]) ψ S

/-- A product `Z` layer does not repair a nontrivial crossing `CPhase π`: the
mixed circuit still has cut rank `≠ 1`. -/
example (f : Fin 2 → Bool → ℂ) (hf : ∀ i b, f i b ≠ 0)
    (g : Fin 2 → Bool → ℂ) (hg : ∀ i b, g i b ≠ 0) :
    cutRank (applyDiagonalCircuit
      [DiagLayer.z g, DiagLayer.cphase {((0 : Fin 2), 1)} Real.pi]
      (productAmplitude f)) ({0} : Finset (Fin 2)) ≠ 1 := by
  have hstate : applyDiagonalCircuit
      [DiagLayer.z g, DiagLayer.cphase {((0 : Fin 2), 1)} Real.pi]
      (productAmplitude f) =
      applyCPhaseCircuit [(({((0 : Fin 2), 1)} : Finset (Fin 2 × Fin 2)), Real.pi)]
        (applyDiagonalLayer (productDiagonal g) (productAmplitude f)) := rfl
  rw [hstate]
  intro h
  have hcross : ∀ e ∈ ({((0 : Fin 2), 1)} : Finset (Fin 2 × Fin 2)),
      e.1 ∈ ({0} : Finset (Fin 2)) ∧ e.2 ∉ ({0} : Finset (Fin 2)) := by
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    exact ⟨by decide, by decide⟩
  have htriv := (cutRank_applyCPhaseCircuit_applyProductDiagonal_eq_one_iff
    ({((0 : Fin 2), 1)} : Finset (Fin 2 × Fin 2))
    [(({((0 : Fin 2), 1)} : Finset (Fin 2 × Fin 2)), Real.pi)]
    (by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact Finset.Subset.refl _)
    g hg f hf ({0} : Finset (Fin 2)) hcross).mp h
  have hpi : IsTrivialCPhaseAngle Real.pi := by
    simpa [totalPhase] using htriv ((0 : Fin 2), 1) (by simp)
  exact not_isTrivialCPhaseAngle_pi hpi

end

end QuantumComplexityTheory.Shallow2DBoundary
