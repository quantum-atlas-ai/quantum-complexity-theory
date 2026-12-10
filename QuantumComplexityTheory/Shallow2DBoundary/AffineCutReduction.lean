/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic

set_option autoImplicit false

/-!

# shallow-2d formalization: affine cut reductions have power-of-two yes-sets (P9.106b)

Source: the research draft,
corollary P9.106b (inventory line `P9.106b`, source doc P30-1b), which refines
the structure theorem P9.105 (paper section 9.36.2):

> **Corollary P9.106b.** Any reduction that acts **affinely** on the cut and
> keeps the circuit fixed, `S(x) = S₀ ⊕ A x`, has a yes-set that can only be an
> affine subspace of `𝔽₂ⁿ`, and its size can only be a power of two.

The formal model here is deliberately finite and purely linear-algebraic.

* `Cut n = Fin n → ZMod 2` is the `0/1` indicator vector of a cut, with
  coordinatewise addition over `𝔽₂` (i.e. symmetric difference of cuts).
* `blockSubmodule b` is the submodule of cut vectors that are constant on each
  member of the finite family `b` of blocks. A state whose rank-one cut family
  is the union family of a block decomposition `b` has exactly these cut
  indicators as its yes-set, so `blockSubmodule b` is the linear model of the
  paper's `F`; it is a submodule rather than an arbitrary set because the union
  of blocks corresponds to the `𝔽₂`-sum of their indicators.
* `cutOf S₀ A x = S₀ + A *ᵥ x` is the affine cut reduction: `x` indexes the
  parameter, `A` is the fixed `𝔽₂` linear part acting on the cut.
* `yesSet S₀ A b = {x | cutOf S₀ A x ∈ blockSubmodule b}` is the parameter
  set for which the reduced cut is a union of blocks.
* `yesCutSet S₀ A b = cutOf S₀ A '' yesSet S₀ A b` is the set of cuts actually
  reached: the subset of `𝔽₂ⁿ` called the yes-set in P9.106b.

The file proves:

* `blockSubmodule` is closed under addition, zero and scalar multiplication
  (it is a `Submodule`), and membership is exactly "constant on each block";
* the essential structural statement `yesSet_eq_translate`: if the yes-set is
  nonempty, it is a translate `x₀ + V` of the *direction space*
  `cutPreimage A b = A⁻¹(blockSubmodule b)`, a genuine submodule of the
  parameter space;
* `yesSet_sub_mem_cutPreimage`: differences of two feasible parameters lie in
  that direction space (the affine-space direction);
* `yesSet_finite`, `yesSet_ncard_eq_pow_finrank`: the yes-set is finite and its
  cardinality is `2 ^ finrank`, hence `yesSet_ncard_eq_pow_two`: if nonempty,
  its `ncard` is a power of two; and `yesSet_ncard_le_two_pow`: it is at most
  `2 ^ m` (the size of the whole parameter space);
* `yesCutSet_eq_translate`: the set of reached cuts is an affine subspace of
  `𝔽₂ⁿ` (a translate of the image `A(V)` of the direction space), and
  `yesCutSet_subset_blockSubmodule`: every reached cut is a union of blocks;
* `affine_yes_set_card_pow_two` / `yesSet_empty_or_card_pow_two` and
  `affine_cut_yes_set_card_pow_two` / `yesCutSet_eq_empty_or_translate`: the
  packaged P9.106b statements on the parameter side and on the cut side, with
  the empty case separated.

Not claimed here: anything about complexity, general polynomial-time
reductions, or the unencodability of SAT solution sets by *non-affine*
reductions. P9.106b is a structural restriction on affine cut maps only; the
paper explicitly does not cover arbitrary `x ↦ S(x)`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

/-- A cut of an `n`-site register, written as its `0/1` indicator vector over
`𝔽₂`. Addition in `Cut n` is the symmetric difference of cuts (the `𝔽₂`-sum). -/
abbrev Cut (n : ℕ) := Fin n → ZMod 2

/-- The cut vectors that are constant on every block of the finite family `b`.

This is the linear model of the paper's cut family `F`: when `b` is the block
decomposition of a state, the unions of blocks are exactly the `𝔽₂`-sums of
block indicators, so they form the submodule `blockSubmodule b` rather than an
arbitrary subset of `𝔽₂ⁿ`. -/
def blockSubmodule {n : ℕ} (b : Finset (Finset (Fin n))) : Submodule (ZMod 2) (Cut n) where
  carrier := {v | ∀ B ∈ b, ∀ i ∈ B, ∀ j ∈ B, v i = v j}
  add_mem' := by
    intro x y hx hy B hB i hi j hj
    simp only [Pi.add_apply]
    rw [hx B hB i hi j hj, hy B hB i hi j hj]
  zero_mem' := by
    intro B _ i _ j _
    rfl
  smul_mem' := by
    intro c x hx B hB i hi j hj
    simp only [Pi.smul_apply]
    rw [hx B hB i hi j hj]

@[simp]
theorem mem_blockSubmodule {n : ℕ} {b : Finset (Finset (Fin n))} {v : Cut n} :
    v ∈ blockSubmodule b ↔ ∀ B ∈ b, ∀ i ∈ B, ∀ j ∈ B, v i = v j :=
  Iff.rfl

/-- The affine cut reduction `S(x) = S₀ + A *ᵥ x`: the cut `S(x)` is the fixed
base cut `S₀` shifted by the fixed linear map `A` applied to the parameter `x`.

Working with indicator vectors over `𝔽₂`, the paper's `S₀ ⊕ A x` is the
coordinatewise sum `S₀ + A *ᵥ x`. -/
def cutOf {n m : ℕ} (S₀ : Cut n) (A : Matrix (Fin n) (Fin m) (ZMod 2))
    (x : Fin m → ZMod 2) : Cut n :=
  S₀ + A.mulVec x

/-- The linear part `x ↦ A *ᵥ x` of the cut reduction, as a linear map. -/
abbrev cutLinMap {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2)) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] Cut n :=
  A.mulVecLin

@[simp]
theorem cutOf_eq_add {n m : ℕ} (S₀ : Cut n) (A : Matrix (Fin n) (Fin m) (ZMod 2))
    (x : Fin m → ZMod 2) : cutOf S₀ A x = S₀ + cutLinMap A x :=
  rfl

/-- The direction space `A⁻¹(blockSubmodule b)`: parameters whose cut shift
keeps the cut inside the block submodule. -/
def cutPreimage {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2)) (b : Finset (Finset (Fin n))) :
    Submodule (ZMod 2) (Fin m → ZMod 2) :=
  (blockSubmodule b).comap (cutLinMap A)

@[simp]
theorem mem_cutPreimage {n m : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod 2)}
    {b : Finset (Finset (Fin n))} {x : Fin m → ZMod 2} :
    x ∈ (cutPreimage A b : Set (Fin m → ZMod 2)) ↔ cutLinMap A x ∈ blockSubmodule b :=
  Iff.rfl

/-- The yes-set of a reduction: the parameters `x` for which the reduced cut
`S(x)` is a union of blocks. -/
def yesSet {n m : ℕ} (S₀ : Cut n) (A : Matrix (Fin n) (Fin m) (ZMod 2))
    (b : Finset (Finset (Fin n))) : Set (Fin m → ZMod 2) :=
  {x | cutOf S₀ A x ∈ blockSubmodule b}

@[simp]
theorem mem_yesSet {n m : ℕ} {S₀ : Cut n} {A : Matrix (Fin n) (Fin m) (ZMod 2)}
    {b : Finset (Finset (Fin n))} {x : Fin m → ZMod 2} :
    x ∈ yesSet S₀ A b ↔ cutOf S₀ A x ∈ blockSubmodule b :=
  Iff.rfl

/-- The cut-side yes-set: the set of cuts actually reached by a feasible
parameter. This is the subset of `𝔽₂ⁿ` that P9.106b calls the yes-set. -/
def yesCutSet {n m : ℕ} (S₀ : Cut n) (A : Matrix (Fin n) (Fin m) (ZMod 2))
    (b : Finset (Finset (Fin n))) : Set (Cut n) :=
  cutOf S₀ A '' yesSet S₀ A b

/-- **Affine structure of the yes-set.** If some parameter `x₀` is feasible,
then the whole yes-set is the translate `x₀ + V` of the direction space
`V = A⁻¹(blockSubmodule b)`. This is the "yes-set is an affine subspace"
content of P9.106b. -/
theorem yesSet_eq_translate {n m : ℕ} (S₀ : Cut n)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (b : Finset (Finset (Fin n)))
    {x₀ : Fin m → ZMod 2} (hx₀ : x₀ ∈ yesSet S₀ A b) :
    yesSet S₀ A b = (fun v => x₀ + v) '' (cutPreimage A b : Set (Fin m → ZMod 2)) := by
  ext x
  constructor
  · intro hx
    have hxdecomp : x₀ + (x - x₀) = x := by abel
    rw [← hxdecomp]
    refine Set.mem_image_of_mem (fun v => x₀ + v) ?_
    rw [mem_cutPreimage]
    have hsplit : cutLinMap A x = cutLinMap A x₀ + cutLinMap A (x - x₀) := by
      rw [← map_add]
      congr 1
      abel
    have hx' : S₀ + (cutLinMap A x₀ + cutLinMap A (x - x₀)) ∈ blockSubmodule b := by
      rw [← hsplit]
      exact mem_yesSet.mp hx
    rw [← add_assoc] at hx'
    exact ((blockSubmodule b).add_mem_iff_right
      (by simpa only [cutOf_eq_add] using mem_yesSet.mp hx₀)).mp hx'
  · rintro ⟨v, hv, rfl⟩
    rw [mem_yesSet]
    have hmem := (blockSubmodule b).add_mem (mem_yesSet.mp hx₀) (mem_cutPreimage.mp hv)
    simpa only [cutOf_eq_add, map_add, add_assoc] using hmem

/-- **Direction of the yes-set.** The difference of two feasible parameters
lies in the direction space `A⁻¹(blockSubmodule b)`. -/
theorem yesSet_sub_mem_cutPreimage {n m : ℕ} {S₀ : Cut n}
    {A : Matrix (Fin n) (Fin m) (ZMod 2)} {b : Finset (Finset (Fin n))}
    {x y : Fin m → ZMod 2} (hx : x ∈ yesSet S₀ A b) (hy : y ∈ yesSet S₀ A b) :
    x - y ∈ (cutPreimage A b : Set (Fin m → ZMod 2)) := by
  rw [mem_cutPreimage]
  have hdiff : cutLinMap A (x - y) = cutOf S₀ A x - cutOf S₀ A y := by
    rw [cutOf_eq_add, cutOf_eq_add, map_sub]
    abel
  rw [hdiff]
  exact (blockSubmodule b).sub_mem (mem_yesSet.mp hx) (mem_yesSet.mp hy)

/-- The yes-set is finite: it is either empty or a translate of a submodule of
a finite type. -/
theorem yesSet_finite {n m : ℕ} (S₀ : Cut n) (A : Matrix (Fin n) (Fin m) (ZMod 2))
    (b : Finset (Finset (Fin n))) : (yesSet S₀ A b).Finite := by
  by_cases h : (yesSet S₀ A b).Nonempty
  · obtain ⟨x₀, hx₀⟩ := h
    rw [yesSet_eq_translate S₀ A b hx₀]
    exact ((Set.finite_univ.subset (Set.subset_univ _)).image _)
  · exact Set.not_nonempty_iff_eq_empty.mp h ▸ Set.finite_empty

/-- The direction space is a finite-dimensional `𝔽₂`-vector space, so its
cardinality is `2 ^ finrank`. -/
theorem ncard_submodule_eq_pow_finrank {m : ℕ} (W : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    (W : Set (Fin m → ZMod 2)).ncard = 2 ^ Module.finrank (ZMod 2) W := by
  classical
  have hcard : Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card]
  rw [← Nat.card_coe_set_eq]
  exact hcard

/-- The direction space is a finite-dimensional `𝔽₂`-vector space, so its
cardinality is `2 ^ finrank`. -/
theorem ncard_cutPreimage_eq_pow_finrank {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2))
    (b : Finset (Finset (Fin n))) :
    (cutPreimage A b : Set (Fin m → ZMod 2)).ncard
      = 2 ^ Module.finrank (ZMod 2) (cutPreimage A b) :=
  ncard_submodule_eq_pow_finrank (cutPreimage A b)

/-- Membership of a translate of a feasible parameter, in the yes-set, is
membership of the shift in the direction space. -/
theorem add_mem_yesSet_iff {n m : ℕ} (S₀ : Cut n)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (b : Finset (Finset (Fin n)))
    {x₀ : Fin m → ZMod 2} (hx₀ : x₀ ∈ yesSet S₀ A b) (v : Fin m → ZMod 2) :
    x₀ + v ∈ yesSet S₀ A b ↔ v ∈ (cutPreimage A b : Set (Fin m → ZMod 2)) := by
  rw [yesSet_eq_translate S₀ A b hx₀]
  constructor
  · rintro ⟨w, hw, hwv⟩
    have hwv' : w = v := add_left_cancel hwv
    rwa [hwv'] at hw
  · intro hv
    exact ⟨v, hv, rfl⟩

/-- **Power-of-two cardinality.** A nonempty yes-set has cardinality
`2 ^ finrank`, in particular a power of two. -/
theorem yesSet_ncard_eq_pow_finrank {n m : ℕ} (S₀ : Cut n)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (b : Finset (Finset (Fin n)))
    (h : (yesSet S₀ A b).Nonempty) :
    (yesSet S₀ A b).ncard = 2 ^ Module.finrank (ZMod 2) (cutPreimage A b) := by
  obtain ⟨x₀, hx₀⟩ := h
  rw [yesSet_eq_translate S₀ A b hx₀]
  rw [Set.InjOn.ncard_image (f := fun v => x₀ + v)
    (s := (cutPreimage A b : Set (Fin m → ZMod 2)))
    (by intro a _ c _ h; exact add_left_cancel h)]
  exact ncard_cutPreimage_eq_pow_finrank A b

/-- **P9.106b, cardinal form.** A nonempty yes-set has power-of-two size. -/
theorem yesSet_ncard_eq_pow_two {n m : ℕ} (S₀ : Cut n)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (b : Finset (Finset (Fin n)))
    (h : (yesSet S₀ A b).Nonempty) :
    ∃ k, (yesSet S₀ A b).ncard = 2 ^ k :=
  ⟨_, yesSet_ncard_eq_pow_finrank S₀ A b h⟩

/-- A nonempty yes-set is never larger than the whole parameter space `2 ^ m`. -/
theorem yesSet_ncard_le_two_pow {n m : ℕ} (S₀ : Cut n)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (b : Finset (Finset (Fin n)))
    (h : (yesSet S₀ A b).Nonempty) :
    (yesSet S₀ A b).ncard ≤ 2 ^ m := by
  rw [yesSet_ncard_eq_pow_finrank S₀ A b h]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  calc Module.finrank (ZMod 2) (cutPreimage A b)
      ≤ Module.finrank (ZMod 2) (Fin m → ZMod 2) := Submodule.finrank_le _
    _ = m := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- **P9.106b.** The yes-set of an affine cut reduction is finite and of
power-of-two size, unless it is empty; the empty case is listed separately. -/
theorem affine_yes_set_card_pow_two {n m : ℕ} (S₀ : Cut n)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (b : Finset (Finset (Fin n))) :
    ((yesSet S₀ A b).Finite ∧ ∃ k, (yesSet S₀ A b).ncard = 2 ^ k) ∨
      ∀ x, cutOf S₀ A x ∉ blockSubmodule b := by
  by_cases h : (yesSet S₀ A b).Nonempty
  · exact Or.inl ⟨yesSet_finite S₀ A b, yesSet_ncard_eq_pow_two S₀ A b h⟩
  · exact Or.inr fun x hx => h ⟨x, hx⟩

/-- **P9.106b.** The yes-set of an affine cut reduction is finite, and if it is
nonempty its cardinality is a power of two. -/
theorem yesSet_finite_and_card_pow_two {n m : ℕ} (S₀ : Cut n)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (b : Finset (Finset (Fin n))) :
    (yesSet S₀ A b).Finite ∧
      ((yesSet S₀ A b).Nonempty → ∃ k, (yesSet S₀ A b).ncard = 2 ^ k) :=
  ⟨yesSet_finite S₀ A b, fun h => yesSet_ncard_eq_pow_two S₀ A b h⟩

/-- **P9.106b, empty case.** The yes-set is either empty or a power-of-two
sized set; equivalently its cardinality is a power of two exactly when it is
nonempty. -/
theorem yesSet_empty_or_card_pow_two {n m : ℕ} (S₀ : Cut n)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (b : Finset (Finset (Fin n))) :
    (yesSet S₀ A b).Finite ∧
      ((yesSet S₀ A b).Nonempty ↔ ∃ k, (yesSet S₀ A b).ncard = 2 ^ k) := by
  refine ⟨yesSet_finite S₀ A b, ⟨fun h => yesSet_ncard_eq_pow_two S₀ A b h, ?_⟩⟩
  rintro ⟨k, hk⟩
  have hpos : 0 < (yesSet S₀ A b).ncard := by
    rw [hk]
    positivity
  exact (Set.ncard_pos (yesSet_finite S₀ A b)).mp hpos

/-- **P9.106b, affine-space form.** The yes-set is either empty or is the
translate `x₀ + A⁻¹(blockSubmodule b)` of a genuine submodule of the parameter
space. -/
theorem yesSet_eq_empty_or_translate {n m : ℕ} (S₀ : Cut n)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (b : Finset (Finset (Fin n))) :
    yesSet S₀ A b = ∅ ∨
      ∃ x₀, yesSet S₀ A b = (fun v => x₀ + v) '' (cutPreimage A b : Set (Fin m → ZMod 2)) := by
  by_cases h : (yesSet S₀ A b).Nonempty
  · exact Or.inr ⟨h.choose, yesSet_eq_translate S₀ A b h.choose_spec⟩
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp h)

/-- **The cut-side yes-set is an affine subspace of `𝔽₂ⁿ`.** It is either empty
or a translate of the image `A(V)` of the direction space under the linear part
`A`. -/
theorem yesCutSet_eq_translate {n m : ℕ} (S₀ : Cut n)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (b : Finset (Finset (Fin n)))
    {x₀ : Fin m → ZMod 2} (hx₀ : x₀ ∈ yesSet S₀ A b) :
    yesCutSet S₀ A b = (fun u => cutOf S₀ A x₀ + u) ''
      (Submodule.map (cutLinMap A) (cutPreimage A b) : Set (Cut n)) := by
  ext S
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxsplit : cutOf S₀ A x = cutOf S₀ A x₀ + cutLinMap A (x - x₀) := by
      rw [cutOf_eq_add, cutOf_eq_add, map_sub]
      abel
    refine ⟨cutLinMap A (x - x₀), ?_, hxsplit.symm⟩
    exact Submodule.mem_map.mpr ⟨x - x₀, yesSet_sub_mem_cutPreimage hx hx₀, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
    refine ⟨x₀ + v, (add_mem_yesSet_iff S₀ A b hx₀ v).mpr hv, ?_⟩
    rw [cutOf_eq_add, cutOf_eq_add, map_add]
    abel_nf

/-- The cut-side yes-set is finite. -/
theorem yesCutSet_finite {n m : ℕ} (S₀ : Cut n) (A : Matrix (Fin n) (Fin m) (ZMod 2))
    (b : Finset (Finset (Fin n))) : (yesCutSet S₀ A b).Finite :=
  (yesSet_finite S₀ A b).image _

/-- Every cut reached by a feasible parameter is a union of blocks. -/
theorem yesCutSet_subset_blockSubmodule {n m : ℕ} (S₀ : Cut n)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (b : Finset (Finset (Fin n))) :
    yesCutSet S₀ A b ⊆ (blockSubmodule b : Set (Cut n)) := by
  rintro S ⟨x, hx, rfl⟩
  exact mem_yesSet.mp hx

/-- **P9.106b, cut-side cardinal form.** A nonempty cut-side yes-set has
power-of-two size, in particular at most `2 ^ n`. -/
theorem yesCutSet_ncard_eq_pow_two {n m : ℕ} (S₀ : Cut n)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (b : Finset (Finset (Fin n)))
    (h : (yesCutSet S₀ A b).Nonempty) :
    ∃ k, (yesCutSet S₀ A b).ncard = 2 ^ k := by
  obtain ⟨_, ⟨x, hx, _⟩⟩ := h
  refine ⟨Module.finrank (ZMod 2) (Submodule.map (cutLinMap A) (cutPreimage A b)), ?_⟩
  rw [yesCutSet_eq_translate S₀ A b hx]
  rw [Set.InjOn.ncard_image (f := fun u => cutOf S₀ A x + u)
    (s := (Submodule.map (cutLinMap A) (cutPreimage A b) : Set (Cut n)))
    (by intro a _ c _ h; exact add_left_cancel h)]
  exact ncard_submodule_eq_pow_finrank _

/-- **P9.106b, cut side.** The set of cuts reached by an affine cut reduction
is finite, and either empty or of power-of-two cardinality. -/
theorem affine_cut_yes_set_card_pow_two {n m : ℕ} (S₀ : Cut n)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (b : Finset (Finset (Fin n))) :
    (yesCutSet S₀ A b).Finite ∧
      ((yesCutSet S₀ A b).Nonempty → ∃ k, (yesCutSet S₀ A b).ncard = 2 ^ k) :=
  ⟨yesCutSet_finite S₀ A b, yesCutSet_ncard_eq_pow_two S₀ A b⟩

/-- **P9.106b, cut-side empty case.** The set of cuts reached by an affine cut
reduction is either empty or a translate of a submodule of `𝔽₂ⁿ`. -/
theorem yesCutSet_eq_empty_or_translate {n m : ℕ} (S₀ : Cut n)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (b : Finset (Finset (Fin n))) :
    yesCutSet S₀ A b = ∅ ∨
      ∃ x₀, yesCutSet S₀ A b = (fun u => cutOf S₀ A x₀ + u) ''
        (Submodule.map (cutLinMap A) (cutPreimage A b) : Set (Cut n)) := by
  by_cases h : (yesCutSet S₀ A b).Nonempty
  · obtain ⟨_, ⟨x, hx, _⟩⟩ := h
    exact Or.inr ⟨x, yesCutSet_eq_translate S₀ A b hx⟩
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp h)

end QuantumComplexityTheory.Shallow2DBoundary
