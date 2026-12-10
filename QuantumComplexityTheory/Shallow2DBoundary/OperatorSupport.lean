/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Hermitian
import QuantumComplexityTheory.Shallow2DBoundary.Density
import QuantumComplexityTheory.Shallow2DBoundary.LightconeIndependence

set_option autoImplicit false

/-!

# Operators acting on a set of qubits

This is the first step of the Heisenberg-picture proof of `P9.50` under the hypothesis of
the source (disjoint time-ordered backward light cones).

An `n`-qubit operator is a matrix indexed by bit strings. `IsOp S F` says that `F` acts
only on the qubits in `S`: it vanishes between strings that differ outside `S`, and on
strings that agree outside `S` the entry depends only on the values of the two strings
on `S`. Such operators are closed under products, the support of a product being the
union.

This file contains only the operator structure. Gate matrices, conjugation by gates,
the backward cone and the link with `rho` follow in later sections.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators ComplexConjugate Matrix

noncomputable section

/-- Agreement of two bit strings at every site outside `S`. -/
def AgreeOff {n : ℕ} (S : Finset (Fin n)) (x y : BitString n) : Prop := ∀ q, q ∉ S → x q = y q

/-- Agreement of two bit strings at every site of `S`. -/
def AgreeOn {n : ℕ} (S : Finset (Fin n)) (x y : BitString n) : Prop := ∀ q, q ∈ S → x q = y q

/-- Agreement outside `S` is decidable. -/
instance {n : ℕ} (S : Finset (Fin n)) (x y : BitString n) : Decidable (AgreeOff S x y) := by
  unfold AgreeOff
  infer_instance

/-- Agreement on `S` is decidable. -/
instance {n : ℕ} (S : Finset (Fin n)) (x y : BitString n) : Decidable (AgreeOn S x y) := by
  unfold AgreeOn
  infer_instance

lemma agreeOff_refl {n : ℕ} (S : Finset (Fin n)) (x : BitString n) : AgreeOff S x x :=
  fun _q _ => rfl

lemma agreeOn_refl {n : ℕ} (S : Finset (Fin n)) (x : BitString n) : AgreeOn S x x :=
  fun _q _ => rfl

lemma agreeOff_symm {n : ℕ} {S : Finset (Fin n)} {x y : BitString n} (h : AgreeOff S x y) :
    AgreeOff S y x := fun q hq => (h q hq).symm

lemma agreeOn_symm {n : ℕ} {S : Finset (Fin n)} {x y : BitString n} (h : AgreeOn S x y) :
    AgreeOn S y x := fun q hq => (h q hq).symm

lemma agreeOff_trans {n : ℕ} {S : Finset (Fin n)} {x y z : BitString n}
    (h1 : AgreeOff S x y) (h2 : AgreeOff S y z) : AgreeOff S x z :=
  fun q hq => (h1 q hq).trans (h2 q hq)

lemma agreeOn_trans {n : ℕ} {S : Finset (Fin n)} {x y z : BitString n}
    (h1 : AgreeOn S x y) (h2 : AgreeOn S y z) : AgreeOn S x z :=
  fun q hq => (h1 q hq).trans (h2 q hq)

/-- Agreement outside a larger set implies agreement outside a smaller one. -/
lemma agreeOff_of_subset {n : ℕ} {S T : Finset (Fin n)} (hST : S ⊆ T) {x y : BitString n}
    (h : AgreeOff S x y) : AgreeOff T x y := fun q hq => h q (fun hqS => hq (hST hqS))

/-- Agreement on a smaller set follows from agreement on a larger one. -/
lemma agreeOn_of_subset {n : ℕ} {S T : Finset (Fin n)} (hTS : T ⊆ S) {x y : BitString n}
    (h : AgreeOn S x y) : AgreeOn T x y := fun q hq => h q (hTS hq)

set_option linter.unusedVariables false in
/-- Agreement outside both sets is agreement outside their union. -/
lemma agreeOff_union {n : ℕ} {S T : Finset (Fin n)} {x y : BitString n}
    (h1 : AgreeOff S x y) (h2 : AgreeOff T x y) : AgreeOff (S ∪ T) x y := by
  intro q hq
  by_cases hqS : q ∈ S
  · exact absurd (Finset.mem_union_left T hqS) hq
  · exact h2 q (fun ht => hq (Finset.mem_union_right S ht))

lemma agreeOn_union {n : ℕ} {S T : Finset (Fin n)} {x y : BitString n} :
    AgreeOn (S ∪ T) x y ↔ AgreeOn S x y ∧ AgreeOn T x y := by
  constructor
  · intro h
    exact ⟨agreeOn_of_subset (Finset.subset_union_left (s₁ := S) (s₂ := T)) h,
      agreeOn_of_subset (Finset.subset_union_right (s₁ := S) (s₂ := T)) h⟩
  · rintro ⟨h1, h2⟩ q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact h1 q hq
    · exact h2 q hq

/-- Agreement outside `S` followed by agreement outside `T` is agreement outside `S ∪ T`. -/
lemma agreeOff_union_trans {n : ℕ} {S T : Finset (Fin n)} {x y z : BitString n}
    (h1 : AgreeOff S x y) (h2 : AgreeOff T y z) : AgreeOff (S ∪ T) x z := by
  intro q hq
  have hqS : q ∉ S := fun h => hq (Finset.mem_union_left T h)
  have hqT : q ∉ T := fun h => hq (Finset.mem_union_right S h)
  exact (h1 q hqS).trans (h2 q hqT)

/-- Two strings that agree off `S` both agree off `S` with the same third string, or
neither does. -/
lemma agreeOff_congr_left {n : ℕ} {S : Finset (Fin n)} {x x' y : BitString n}
    (h : AgreeOff S x x') : AgreeOff S x y ↔ AgreeOff S x' y :=
  ⟨fun hy => agreeOff_trans (agreeOff_symm h) hy, fun hy => agreeOff_trans h hy⟩

lemma agreeOff_congr_right {n : ℕ} {S : Finset (Fin n)} {x y y' : BitString n}
    (h : AgreeOff S y y') : AgreeOff S x y ↔ AgreeOff S x y' :=
  ⟨fun hy => agreeOff_trans hy h, fun hy => agreeOff_trans hy (agreeOff_symm h)⟩

/-- **An operator acting only on the qubits of `S`.** `F` vanishes between strings that
differ outside `S`, and between strings that agree outside `S` the entry depends only on
the values of the two strings on `S`. -/
structure IsOp {n : ℕ} (S : Finset (Fin n)) (F : Matrix (BitString n) (BitString n) ℂ) : Prop where
  vanish : ∀ x y, ¬ AgreeOff S x y → F x y = 0
  indep : ∀ x x' y y', AgreeOn S x x' → AgreeOn S y y' →
    AgreeOff S x y → AgreeOff S x' y' → F x y = F x' y'

lemma isOp_zero {n : ℕ} (S : Finset (Fin n)) : IsOp S (0 : Matrix (BitString n) (BitString n) ℂ) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

lemma isOp_one {n : ℕ} (S : Finset (Fin n)) : IsOp S (1 : Matrix (BitString n) (BitString n) ℂ) := by
  refine ⟨?_, ?_⟩
  · intro x y h
    by_cases hxy : x = y
    · subst hxy
      exact absurd (agreeOff_refl S x) h
    · simp [hxy]
  · intro x x' y y' hx hy hxy hx'y'
    have key : x = y ↔ x' = y' := by
      constructor
      · intro h
        subst h
        funext q
        by_cases hq : q ∈ S
        · exact (agreeOn_symm hx q hq).trans (hy q hq)
        · exact hx'y' q hq
      · intro h
        subst h
        funext q
        by_cases hq : q ∈ S
        · exact (hx q hq).trans (agreeOn_symm hy q hq)
        · exact hxy q hq
    simp only [Matrix.one_apply]
    by_cases h : x = y
    · rw [ite_eq_left h, ite_eq_left (key.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hc => h (key.mpr hc))]

/-- The bit string with the values of `y` on `U` and of `x` outside `U`. -/
def glueWith {n : ℕ} (U : Finset (Fin n)) (y x : BitString n) : BitString n :=
  fun q => if q ∈ U then y q else x q

lemma glueWith_mem {n : ℕ} {U : Finset (Fin n)} {y x : BitString n} {q : Fin n}
    (hq : q ∈ U) : glueWith U y x q = y q := ite_eq_left hq

lemma glueWith_not_mem {n : ℕ} {U : Finset (Fin n)} {y x : BitString n} {q : Fin n}
    (hq : q ∉ U) : glueWith U y x q = x q := ite_eq_right hq

lemma agreeOn_glueWith {n : ℕ} (U : Finset (Fin n)) (y x : BitString n) :
    AgreeOn U (glueWith U y x) y := fun _q hq => glueWith_mem hq

lemma glueWith_glueWith {n : ℕ} {U : Finset (Fin n)} {y x x' : BitString n} :
    glueWith U (glueWith U y x) x' = glueWith U y x' := by
  funext q
  by_cases hq : q ∈ U
  · simp only [glueWith_mem hq]
  · simp only [glueWith_not_mem hq]

lemma glueWith_eq_self {n : ℕ} {U : Finset (Fin n)} {y x : BitString n} (h : AgreeOff U y x) :
    glueWith U y x = y := by
  funext q
  by_cases hq : q ∈ U
  · rw [glueWith_mem hq]
  · exact (glueWith_not_mem hq).trans (h q hq).symm

open scoped Classical in
lemma sum_mul_eq_filtered {n : ℕ} {S T : Finset (Fin n)}
    {F G : Matrix (BitString n) (BitString n) ℂ} (hF : IsOp S F) (hG : IsOp T G)
    (x z : BitString n) :
    (F * G) x z =
      ∑ y ∈ Finset.univ.filter (fun y => AgreeOff S x y ∧ AgreeOff T y z), F x y * G y z := by
  rw [Matrix.mul_apply]
  refine (Finset.sum_subset (Finset.filter_subset _ Finset.univ) ?_).symm
  intro y _ hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hy
  rcases hy with hy | hy
  · rw [hF.vanish x y hy, zero_mul]
  · rw [hG.vanish y z hy, mul_zero]

/-- **The support of a product is the union of the supports.** -/
theorem IsOp.mul {n : ℕ} {S T : Finset (Fin n)} {F G : Matrix (BitString n) (BitString n) ℂ}
    (hF : IsOp S F) (hG : IsOp T G) : IsOp (S ∪ T) (F * G) := by
  refine ⟨?_, ?_⟩
  · intro x z hxz
    rw [sum_mul_eq_filtered hF hG]
    apply Finset.sum_eq_zero
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨h1, h2⟩ := hy
    exfalso
    refine hxz fun q hq => ?_
    have e1 : x q = y q := h1 q fun hs => hq (Finset.mem_union_left T hs)
    have e2 : y q = z q := h2 q fun ht => hq (Finset.mem_union_right S ht)
    exact e1.trans e2
  · intro x x' z z' hx hz hxy hx'y'
    have hxS : AgreeOn S x x' := agreeOn_of_subset (Finset.subset_union_left (s₁ := S) (s₂ := T)) hx
    have hzT : AgreeOn T z z' := agreeOn_of_subset (Finset.subset_union_right (s₁ := S) (s₂ := T)) hz
    -- agreement facts for the string glued from `y` (on `S ∪ T`) and `x'` (outside)
    have hglue : ∀ y : BitString n, AgreeOff S x y → AgreeOff T y z →
        AgreeOff S x' (glueWith (S ∪ T) y x') ∧ AgreeOff T (glueWith (S ∪ T) y x') z' := by
      intro y h1 h2
      constructor
      · intro q hq
        by_cases hqU : q ∈ S ∪ T
        · rw [glueWith_mem hqU]
          exact (hx q hqU).symm.trans (h1 q hq)
        · rw [glueWith_not_mem hqU]
      · intro q hq
        by_cases hqU : q ∈ S ∪ T
        · rw [glueWith_mem hqU]
          exact (h2 q hq).trans (hz q hqU)
        · rw [glueWith_not_mem hqU, hx'y' q hqU]
    rw [sum_mul_eq_filtered hF hG, sum_mul_eq_filtered hF hG]
    refine Finset.sum_bij (fun y _ => glueWith (S ∪ T) y x') ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hglue y hy.1 hy.2
    · intro y₁ hy₁ y₂ hy₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      funext q
      by_cases hq : q ∈ S ∪ T
      · have h := congrFun heq q
        rw [glueWith_mem hq, glueWith_mem hq] at h
        exact h
      · have hqS : q ∉ S := fun hs => hq (Finset.mem_union_left T hs)
        exact (hy₁.1 q hqS).symm.trans (hy₂.1 q hqS)
    · intro y' hy'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy'
      obtain ⟨h1', h2'⟩ := hy'
      have hy'x' : AgreeOff (S ∪ T) y' x' := fun q hq =>
        (h1' q fun hs => hq (Finset.mem_union_left T hs)).symm
      refine ⟨glueWith (S ∪ T) y' x, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro q hq
          by_cases hqU : q ∈ S ∪ T
          · rw [glueWith_mem hqU]
            exact (hx q hqU).trans (h1' q hq)
          · rw [glueWith_not_mem hqU]
        · intro q hq
          by_cases hqU : q ∈ S ∪ T
          · rw [glueWith_mem hqU, h2' q hq, hz q hqU]
          · rw [glueWith_not_mem hqU, hxy q hqU]
      · rw [glueWith_glueWith, glueWith_eq_self hy'x']
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨hAS, hAT⟩ := hglue y hy.1 hy.2
      rw [← hF.indep x' x (glueWith (S ∪ T) y x') y (agreeOn_symm hxS)
          (agreeOn_of_subset (Finset.subset_union_left (s₁ := S) (s₂ := T)) (agreeOn_glueWith (S ∪ T) y x'))
          hAS hy.1,
        ← hG.indep (glueWith (S ∪ T) y x') y z' z
          (agreeOn_of_subset (Finset.subset_union_right (s₁ := S) (s₂ := T)) (agreeOn_glueWith (S ∪ T) y x'))
          (agreeOn_symm hzT) hAT hy.2]

/-- The adjoint of an operator on `S` acts on `S`. -/
theorem IsOp.conjTranspose {n : ℕ} {S : Finset (Fin n)} {F : Matrix (BitString n) (BitString n) ℂ}
    (hF : IsOp S F) : IsOp S Fᴴ := by
  refine ⟨?_, ?_⟩
  · intro x y h
    simp only [Matrix.conjTranspose_apply]
    rw [hF.vanish y x (fun hc => h (agreeOff_symm hc))]
    simp
  · intro x x' y y' hx hy hxy hx'y'
    simp only [Matrix.conjTranspose_apply]
    rw [hF.indep y y' x x' hy hx (agreeOff_symm hxy) (agreeOff_symm hx'y')]

/-! ### Sums over the strings agreeing with a fixed string off one site -/

lemma not_mem_singleton {n : ℕ} {i q : Fin n} (h : q ≠ i) : q ∉ ({i} : Finset (Fin n)) :=
  Finset.mem_singleton.not.mpr h

lemma mem_singleton_self {n : ℕ} (i : Fin n) : i ∈ ({i} : Finset (Fin n)) :=
  Finset.mem_singleton.mpr rfl

lemma eq_update_of_agreeOff {n : ℕ} {i : Fin n} {x y : BitString n} (h : AgreeOff {i} x y) :
    y = Function.update x i (y i) := by
  funext q
  by_cases hq : q = i
  · subst hq
    rw [Function.update_self]
  · rw [Function.update_of_ne hq]
    exact (h q (not_mem_singleton hq)).symm

lemma agreeOff_update {n : ℕ} (i : Fin n) (x : BitString n) (b : Bool) :
    AgreeOff {i} x (Function.update x i b) := fun _q hq =>
  (Function.update_of_ne (Finset.mem_singleton.not.mp hq) b x).symm

open scoped Classical in
/-- **The strings agreeing with `x` off `i` are the `update x i b`.** -/
lemma sum_agreeOff_update {n : ℕ} (i : Fin n) (x : BitString n) (f : BitString n → ℂ) :
    ∑ y ∈ Finset.univ.filter (fun y => AgreeOff {i} x y), f y =
      ∑ b : Bool, f (Function.update x i b) := by
  refine Finset.sum_bij (fun y _ => y i) (fun y _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro y₁ hy₁ y₂ hy₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    funext q
    by_cases hq : q = i
    · subst hq
      rw [heq]
    · exact (hy₁ q (not_mem_singleton hq)).symm.trans (hy₂ q (not_mem_singleton hq))
  · intro b _
    exact ⟨Function.update x i b,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, agreeOff_update i x b⟩, Function.update_self i b x⟩
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have h : Function.update x i (y i) = y := (eq_update_of_agreeOff hy).symm
    rw [h]

open scoped Classical in
/-- A sum whose terms vanish off the strings agreeing with `x` off `i`. -/
lemma sum_eq_sum_update_of_vanish {n : ℕ} (i : Fin n) (x : BitString n) (g : BitString n → ℂ)
    (hg : ∀ y, ¬ AgreeOff {i} x y → g y = 0) :
    ∑ y, g y = ∑ b : Bool, g (Function.update x i b) := by
  rw [← sum_agreeOff_update i x g]
  refine (Finset.sum_subset (Finset.filter_subset _ Finset.univ) ?_).symm
  intro y _ hy
  exact hg y fun hc => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)

/-- Two strings that agree on and off `S` are equal. -/
lemma eq_of_agreeOff_of_agreeOn {n : ℕ} {S : Finset (Fin n)} {x y : BitString n}
    (h1 : AgreeOff S x y) (h2 : AgreeOn S x y) : x = y := by
  funext q
  by_cases hq : q ∈ S
  · exact h2 q hq
  · exact h1 q hq

lemma eq_of_agreeOff_singleton {n : ℕ} {i : Fin n} {x y : BitString n} (h : AgreeOff {i} x y)
    (h' : x i = y i) : x = y :=
  eq_of_agreeOff_of_agreeOn h (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact h')

lemma agreeOn_of_eq {n : ℕ} {S : Finset (Fin n)} {x y : BitString n} (h : x = y) :
    AgreeOn S x y := fun q _ => congrFun h q

lemma agreeOff_of_eq {n : ℕ} {S : Finset (Fin n)} {x y : BitString n} (h : x = y) :
    AgreeOff S x y := fun q _ => congrFun h q

/-! ### Gate matrices -/

/-- Matrix of a one-qubit gate `U` at qubit `i`. -/
def gateMatrix1q {n : ℕ} (U : Matrix2) (i : Fin n) : Matrix (BitString n) (BitString n) ℂ :=
  fun x y => if AgreeOff {i} x y then U (bitIdx (x i)) (bitIdx (y i)) else 0

/-- Matrix of a two-qubit diagonal gate with phase `φ`. -/
def gateMatrixDiag {n : ℕ} (i j : Fin n) (φ : Bool → Bool → ℂ) :
    Matrix (BitString n) (BitString n) ℂ :=
  fun x y => if x = y then φ (x i) (x j) else 0

/-- Matrix of a gate. -/
def gateMatrix {n : ℕ} : Gate n → Matrix (BitString n) (BitString n) ℂ
  | Gate.H i => gateMatrix1q hadamard i
  | Gate.RY i θ => gateMatrix1q (ryMatrix θ) i
  | Gate.RZ i φ => gateMatrix1q (rzMatrix φ) i
  | Gate.CZ i j => gateMatrixDiag i j (fun a b => if a = true ∧ b = true then -1 else 1)
  | Gate.CPhase i j θ => gateMatrixDiag i j
      (fun a b => if a = true ∧ b = true then Complex.exp ((θ : ℂ) * Complex.I) else 1)

open scoped Classical in
lemma isOp_gateMatrix1q {n : ℕ} (U : Matrix2) (i : Fin n) : IsOp {i} (gateMatrix1q U i) := by
  classical
  refine ⟨?_, ?_⟩
  · intro x y h
    simp only [gateMatrix1q, ite_eq_right h]
  · intro x x' y y' hx hy h1 h2
    simp only [gateMatrix1q]
    rw [hx i (mem_singleton_self i), hy i (mem_singleton_self i), ite_eq_left h1, ite_eq_left h2]

open scoped Classical in
lemma isOp_gateMatrixDiag {n : ℕ} (i j : Fin n) (φ : Bool → Bool → ℂ) :
    IsOp {i, j} (gateMatrixDiag i j φ) := by
  have hi : i ∈ ({i, j} : Finset (Fin n)) := Finset.mem_insert_self i {j}
  have hj : j ∈ ({i, j} : Finset (Fin n)) := Finset.mem_insert_of_mem (mem_singleton_self j)
  refine ⟨?_, ?_⟩
  · intro x y h
    simp only [gateMatrixDiag]
    exact ite_eq_right (fun hc => h (agreeOff_of_eq hc))
  · intro x x' y y' hx hy hxy hx'y'
    have key : x = y ↔ x' = y' := by
      constructor
      · intro h
        exact eq_of_agreeOff_of_agreeOn hx'y'
          (agreeOn_trans (agreeOn_symm hx) (agreeOn_trans (agreeOn_of_eq h) hy))
      · intro h
        exact eq_of_agreeOff_of_agreeOn hxy
          (agreeOn_trans hx (agreeOn_trans (agreeOn_of_eq h) (agreeOn_symm hy)))
    simp only [gateMatrixDiag]
    by_cases h : x = y
    · rw [ite_eq_left h, ite_eq_left (key.mp h), ← hx i hi, ← hx j hj]
    · rw [ite_eq_right h, ite_eq_right (fun hc => h (key.mpr hc))]

/-- **A gate matrix acts on the support of the gate.** -/
theorem isOp_gateMatrix {n : ℕ} (g : Gate n) : IsOp (gateSupport g) (gateMatrix g) := by
  cases g with
  | H i => exact isOp_gateMatrix1q hadamard i
  | RY i θ => exact isOp_gateMatrix1q (ryMatrix θ) i
  | RZ i φ => exact isOp_gateMatrix1q (rzMatrix φ) i
  | CZ i j =>
      simpa only [gateMatrix, gateSupport] using
        isOp_gateMatrixDiag i j (fun a b => if a = true ∧ b = true then -1 else 1)
  | CPhase i j θ =>
      simpa only [gateMatrix, gateSupport] using isOp_gateMatrixDiag i j
        (fun a b => if a = true ∧ b = true then Complex.exp ((θ : ℂ) * Complex.I) else 1)

open scoped Classical in
lemma gateMatrix1q_mulVec {n : ℕ} (U : Matrix2) (i : Fin n) (ψ : State n) :
    (gateMatrix1q U i).mulVec ψ = apply1q U i ψ := by
  funext x
  simp only [Matrix.mulVec_apply_eq_sum, gateMatrix1q]
  rw [sum_eq_sum_update_of_vanish i x
    (fun y => (if AgreeOff {i} x y then U (bitIdx (x i)) (bitIdx (y i)) else 0) * ψ y)
    (fun y hy => by rw [ite_eq_right hy, zero_mul])]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [ite_eq_left (agreeOff_update i x b), Function.update_self]

lemma gateMatrixDiag_mulVec {n : ℕ} (i j : Fin n) (φ : Bool → Bool → ℂ) (ψ : State n) :
    (gateMatrixDiag i j φ).mulVec ψ = fun x => φ (x i) (x j) * ψ x := by
  funext x
  simp only [Matrix.mulVec_apply_eq_sum, gateMatrixDiag]
  rw [Finset.sum_eq_single x]
  · rw [ite_eq_left rfl]
  · intro b _ hb
    rw [ite_eq_right (Ne.symm hb), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

open scoped Classical in
/-- **Applying a gate is multiplying by its matrix.** -/
theorem gateMatrix_mulVec {n : ℕ} (g : Gate n) (ψ : State n) :
    (gateMatrix g).mulVec ψ = applyGate g ψ := by
  cases g with
  | H i => exact gateMatrix1q_mulVec hadamard i ψ
  | RY i θ => exact gateMatrix1q_mulVec (ryMatrix θ) i ψ
  | RZ i φ => exact gateMatrix1q_mulVec (rzMatrix φ) i ψ
  | CZ i j =>
      have h : gateMatrix (Gate.CZ i j) =
          gateMatrixDiag i j (fun a b => if a = true ∧ b = true then -1 else 1) := rfl
      rw [h, gateMatrixDiag_mulVec, show applyGate (Gate.CZ i j) ψ = applyCZ i j ψ from rfl]
      funext x
      rw [show applyCZ i j ψ x = if x i = true ∧ x j = true then -ψ x else ψ x from rfl]
      by_cases hx : x i = true ∧ x j = true <;> simp [hx]
  | CPhase i j θ =>
      have h : gateMatrix (Gate.CPhase i j θ) = gateMatrixDiag i j
          (fun a b => if a = true ∧ b = true then Complex.exp ((θ : ℂ) * Complex.I) else 1) := rfl
      rw [h, gateMatrixDiag_mulVec, show applyGate (Gate.CPhase i j θ) ψ = applyCPhase i j θ ψ from rfl]
      funext x
      rw [show applyCPhase i j θ ψ x =
        if x i = true ∧ x j = true then Complex.exp ((θ : ℂ) * Complex.I) * ψ x else ψ x from rfl]
      by_cases hx : x i = true ∧ x j = true <;> simp [hx]

/-! ### Unitarity of the gate matrices -/

lemma hadamardScale_star : star (hadamardScale) = hadamardScale := Complex.conj_ofReal _

lemma hadamardScale_sq : hadamardScale * hadamardScale = 1 / 2 := by
  have h1 : (Complex.normSq hadamardScale : ℂ) = star hadamardScale * hadamardScale :=
    Complex.normSq_eq_conj_mul_self
  have h3 : star hadamardScale * hadamardScale = hadamardScale * hadamardScale := by
    rw [hadamardScale_star]
  have h4 : (Complex.normSq hadamardScale : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [normSq_hadamardScale]
  have h5 : hadamardScale * hadamardScale = ((1 / 2 : ℝ) : ℂ) :=
    (h3.symm.trans h1.symm).trans h4
  rw [h5]
  push_cast
  ring

/-- `bitIdx` is a bijection from `Bool` to `Fin 2`. -/
def boolFin2 : Bool ≃ Fin 2 where
  toFun := bitIdx
  invFun k := decide (k = 1)
  left_inv b := by cases b <;> rfl
  right_inv k := by fin_cases k <;> rfl

lemma hadamard_unitary : hadamardᴴ * hadamard = 1 := by
  have e0 : ((0 : Fin 2) = 1) = False := by decide
  have e1 : ((1 : Fin 2) = 1) = True := by decide
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Fin.sum_univ_two, hadamard, e0, false_and, true_and,
    ite_false, Matrix.one_apply]
  by_cases ha : a = 1
  · subst ha
    by_cases hb : b = 1
    · subst hb
      simp only [ite_true, hadamardScale_star, star_neg]
      linear_combination 2 * hadamardScale_sq
    · simp only [ite_true, hb, ite_false, ite_eq_right (Ne.symm hb), hadamardScale_star, star_neg]
      ring
  · by_cases hb : b = 1
    · subst hb
      simp only [ha, ite_false, ite_true, hadamardScale_star]
      ring
    · have ha0 : a = 0 := by
        fin_cases a
        · rfl
        · exact absurd rfl ha
      have hb0 : b = 0 := by
        fin_cases b
        · rfl
        · exact absurd rfl hb
      simp only [ite_false, ha0, hb0, e0, ite_false, ite_true, hadamardScale_star]
      linear_combination 2 * hadamardScale_sq

open scoped Classical in
lemma gateMatrix1q_unitary {n : ℕ} (U : Matrix2) (i : Fin n) (hU : Uᴴ * U = 1) :
    (gateMatrix1q U i)ᴴ * gateMatrix1q U i = 1 := by
  have key : ∀ (x z : BitString n), (Uᴴ * U) (bitIdx (x i)) (bitIdx (z i)) =
      ∑ b : Bool, star (U (bitIdx b) (bitIdx (x i))) * U (bitIdx b) (bitIdx (z i)) := by
    intro x z
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact (Fintype.sum_equiv boolFin2
      (fun b => star (U (bitIdx b) (bitIdx (x i))) * U (bitIdx b) (bitIdx (z i)))
      (fun k => star (U k (bitIdx (x i))) * U k (bitIdx (z i))) (fun b => rfl)).symm
  ext x z
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gateMatrix1q]
  by_cases hxz : AgreeOff {i} x z
  · rw [sum_eq_sum_update_of_vanish i x
      (fun y => star (if AgreeOff {i} y x then U (bitIdx (y i)) (bitIdx (x i)) else 0) *
        (if AgreeOff {i} y z then U (bitIdx (y i)) (bitIdx (z i)) else 0))
      (fun y hy => by rw [ite_eq_right (fun hc => hy (agreeOff_symm hc)), star_zero, zero_mul])]
    have step1 : (∑ b : Bool,
        star (if AgreeOff {i} (Function.update x i b) x then
          U (bitIdx (Function.update x i b i)) (bitIdx (x i)) else 0) *
        (if AgreeOff {i} (Function.update x i b) z then
          U (bitIdx (Function.update x i b i)) (bitIdx (z i)) else 0)) =
        ∑ b : Bool, star (U (bitIdx b) (bitIdx (x i))) * U (bitIdx b) (bitIdx (z i)) := by
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [ite_eq_left (agreeOff_symm (agreeOff_update i x b)),
        ite_eq_left (agreeOff_trans (agreeOff_symm (agreeOff_update i x b)) hxz), Function.update_self]
    rw [step1, ← key, hU]
    simp only [Matrix.one_apply]
    by_cases h : x i = z i
    · have hxz' : x = z := eq_of_agreeOff_singleton hxz h
      rw [h, ite_eq_left rfl, hxz']
      exact (ite_eq_left rfl).symm
    · rw [ite_eq_right (fun hc => h (bitIdx_injective hc)),
        ite_eq_right (fun hc => h (congrFun hc i))]
  · have hall : ∀ y, star (if AgreeOff {i} y x then U (bitIdx (y i)) (bitIdx (x i)) else 0) *
        (if AgreeOff {i} y z then U (bitIdx (y i)) (bitIdx (z i)) else 0) = 0 := by
      intro y
      by_cases h1 : AgreeOff {i} y x
      · by_cases h2 : AgreeOff {i} y z
        · exfalso
          apply hxz
          intro q hq
          exact (h1 q hq).symm.trans (h2 q hq)
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, star_zero, zero_mul]
    simp only [hall, Finset.sum_const_zero, Matrix.one_apply]
    by_cases h : x = z
    · subst h
      exact absurd (agreeOff_refl {i} x) hxz
    · simp [h]

open scoped Classical in
lemma gateMatrixDiag_unitary {n : ℕ} (i j : Fin n) (φ : Bool → Bool → ℂ)
    (hφ : ∀ a b, star (φ a b) * φ a b = 1) :
    (gateMatrixDiag i j φ)ᴴ * gateMatrixDiag i j φ = 1 ∧
      gateMatrixDiag i j φ * (gateMatrixDiag i j φ)ᴴ = 1 := by
  constructor <;> ext x z
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gateMatrixDiag, Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · by_cases h : x = z
      · subst h
        rw [ite_eq_left rfl]
        simpa using hφ (x i) (x j)
      · rw [ite_eq_right h, mul_zero]
        simp [h]
    · intro b _ hb
      rw [ite_eq_right hb, star_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ x) h
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gateMatrixDiag, Matrix.one_apply]
    rw [Finset.sum_eq_single z]
    · by_cases h : x = z
      · subst h
        rw [ite_eq_left rfl]
        simp only [ite_true]
        rw [mul_comm]
        exact hφ (x i) (x j)
      · rw [ite_eq_right h, zero_mul]
        simp [h]
    · intro b _ hb
      rw [ite_eq_right (Ne.symm hb), star_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ z) h

/-- **Every gate matrix is unitary.** -/
theorem gateMatrix_unitary {n : ℕ} (g : Gate n) :
    (gateMatrix g)ᴴ * gateMatrix g = 1 ∧ gateMatrix g * (gateMatrix g)ᴴ = 1 := by
  cases g with
  | H i =>
      have h := gateMatrix1q_unitary hadamard i hadamard_unitary
      exact ⟨h, (Matrix.mul_eq_one_comm_of_card_eq (m := BitString n) (n := BitString n) (R := ℂ) (eq := rfl)).mp h⟩
  | RY i θ =>
      have h := gateMatrix1q_unitary (ryMatrix θ) i (ryMatrix_unitary θ)
      exact ⟨h, (Matrix.mul_eq_one_comm_of_card_eq (m := BitString n) (n := BitString n) (R := ℂ) (eq := rfl)).mp h⟩
  | RZ i φ =>
      have h := gateMatrix1q_unitary (rzMatrix φ) i (rzMatrix_unitary φ)
      exact ⟨h, (Matrix.mul_eq_one_comm_of_card_eq (m := BitString n) (n := BitString n) (R := ℂ) (eq := rfl)).mp h⟩
  | CZ i j =>
      refine gateMatrixDiag_unitary i j _ ?_
      intro a b
      by_cases h : a = true ∧ b = true <;> simp [h]
  | CPhase i j θ =>
      refine gateMatrixDiag_unitary i j _ ?_
      intro a b
      by_cases h : a = true ∧ b = true
      · rw [ite_eq_left h]
        rw [show star (Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) =
          Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I)) from
          Complex.normSq_eq_conj_mul_self.symm, normSq_exp_mul_I θ]
        norm_num
      · simp [h]

/-! ### Conjugation by a gate -/

lemma IsOp.of_support_eq {n : ℕ} {S T : Finset (Fin n)} {F : Matrix (BitString n) (BitString n) ℂ}
    (h : S = T) (hF : IsOp S F) : IsOp T F := by
  subst h
  exact hF

open scoped Classical in
/-- **Operators with disjoint supports commute.** -/
theorem IsOp.comm_of_disjoint {n : ℕ} {S T : Finset (Fin n)}
    {F G : Matrix (BitString n) (BitString n) ℂ}
    (hF : IsOp S F) (hG : IsOp T G) (hd : Disjoint S T) : F * G = G * F := by
  have hST : ∀ q, q ∈ S → q ∉ T := fun q hqS hqT => Finset.disjoint_left.mp hd hqS hqT
  have hTS : ∀ q, q ∈ T → q ∉ S := fun q hqT hqS => Finset.disjoint_right.mp hd hqT hqS
  have hy₀mem : ∀ x z, AgreeOff (S ∪ T) x z →
      AgreeOff S x (glueWith S z x) ∧ AgreeOff T (glueWith S z x) z := by
    intro x z h
    refine ⟨fun q hq => (glueWith_not_mem hq).symm, fun q hq => ?_⟩
    by_cases hqS : q ∈ S
    · exact glueWith_mem hqS
    · have hnot : q ∉ S ∪ T := fun hmem => by
        rcases Finset.mem_union.mp hmem with hm | hm
        · exact hqS hm
        · exact hq hm
      exact (glueWith_not_mem hqS).trans (h q hnot)
  have hy₁mem : ∀ x z, AgreeOff (S ∪ T) x z →
      AgreeOff T x (glueWith T z x) ∧ AgreeOff S (glueWith T z x) z := by
    intro x z h
    refine ⟨fun q hq => (glueWith_not_mem hq).symm, fun q hq => ?_⟩
    by_cases hqT : q ∈ T
    · exact glueWith_mem hqT
    · have hnot : q ∉ S ∪ T := fun hmem => by
        rcases Finset.mem_union.mp hmem with hm | hm
        · exact hq hm
        · exact hqT hm
      exact (glueWith_not_mem hqT).trans (h q hnot)
  have uniq₀ : ∀ x z y, AgreeOff S x y → AgreeOff T y z → y = glueWith S z x := by
    intro x z y h1 h2
    funext q
    by_cases hqS : q ∈ S
    · have hqT : q ∉ T := hST q hqS
      exact (h2 q hqT).trans (glueWith_mem hqS).symm
    · exact (h1 q hqS).symm.trans (glueWith_not_mem hqS).symm
  have uniq₁ : ∀ x z y, AgreeOff T x y → AgreeOff S y z → y = glueWith T z x := by
    intro x z y h1 h2
    funext q
    by_cases hqT : q ∈ T
    · have hqS : q ∉ S := hTS q hqT
      exact (h2 q hqS).trans (glueWith_mem hqT).symm
    · exact (h1 q hqT).symm.trans (glueWith_not_mem hqT).symm
  funext x
  funext z
  rw [sum_mul_eq_filtered hF hG x z, sum_mul_eq_filtered hG hF x z]
  by_cases hxz : AgreeOff (S ∪ T) x z
  · obtain ⟨h₀₁, h₀₂⟩ := hy₀mem x z hxz
    obtain ⟨h₁₁, h₁₂⟩ := hy₁mem x z hxz
    have hASx : AgreeOn S x (glueWith T z x) := fun q hq =>
      (glueWith_not_mem (hST q hq)).symm
    have hASz : AgreeOn S (glueWith S z x) z := fun q hq => glueWith_mem hq
    have hATx : AgreeOn T (glueWith S z x) x := fun q hq =>
      glueWith_not_mem (hTS q hq)
    have hATz : AgreeOn T z (glueWith T z x) := fun q hq => (glueWith_mem hq).symm
    rw [Finset.sum_eq_single_of_mem (glueWith S z x)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀₁, h₀₂⟩) ?_]
    · rw [Finset.sum_eq_single_of_mem (glueWith T z x)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁₁, h₁₂⟩) ?_]
      · rw [hF.indep x (glueWith T z x) (glueWith S z x) z hASx hASz h₀₁ h₁₂,
          hG.indep (glueWith S z x) x z (glueWith T z x) hATx hATz h₀₂ h₁₁, mul_comm]
      · intro y hy hne
        exact absurd (uniq₁ x z y (Finset.mem_filter.mp hy).2.1 (Finset.mem_filter.mp hy).2.2) hne
    · intro y hy hne
      exact absurd (uniq₀ x z y (Finset.mem_filter.mp hy).2.1 (Finset.mem_filter.mp hy).2.2) hne
  · have z0 : ∀ y ∈ Finset.univ.filter (fun y => AgreeOff S x y ∧ AgreeOff T y z),
        F x y * G y z = 0 := by
      intro y hy
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hy
      exact absurd (agreeOff_union_trans h1 h2) hxz
    have z1 : ∀ y ∈ Finset.univ.filter (fun y => AgreeOff T x y ∧ AgreeOff S y z),
        G x y * F y z = 0 := by
      intro y hy
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hy
      refine absurd (fun q hq => ?_) hxz
      exact (h1 q fun h => hq (Finset.mem_union_right S h)).trans
        (h2 q fun h => hq (Finset.mem_union_left T h))
    rw [Finset.sum_eq_zero z0, Finset.sum_eq_zero z1]

/-- **A gate acting on qubits disjoint from the support of `F` does not change `F` when
the operator is pulled back through the gate.** -/
theorem IsOp.conj_of_disjoint {n : ℕ} {S T : Finset (Fin n)}
    {F G : Matrix (BitString n) (BitString n) ℂ}
    (hF : IsOp S F) (hG : IsOp T G) (hd : Disjoint S T) (hu : Gᴴ * G = 1) : Gᴴ * F * G = F := by
  rw [Matrix.mul_assoc, IsOp.comm_of_disjoint hF hG hd, ← Matrix.mul_assoc, hu, Matrix.one_mul]

/-- **Pulling `F` back through a gate on `T` gives an operator on `S ∪ T`.** -/
theorem IsOp.conj {n : ℕ} {S T : Finset (Fin n)} {F G : Matrix (BitString n) (BitString n) ℂ}
    (hF : IsOp S F) (hG : IsOp T G) : IsOp (S ∪ T) (Gᴴ * F * G) := by
  exact IsOp.of_support_eq (S := (T ∪ S) ∪ T) (T := S ∪ T) (by simp)
    ((hG.conjTranspose.mul hF).mul hG)

/-! ### The matrix of a list of gates -/

/-- The gates of a list applied one after the other. As for circuits, the head of the
list is the last gate applied: `applyGates [g₁, g₂] ψ = applyGate g₁ (applyGate g₂ ψ)`. -/
def applyGates {n : ℕ} (gs : List (Gate n)) (ψ : State n) : State n :=
  gs.foldr applyGate ψ

/-- Matrix of a list of gates (last applied first). -/
def circuitMatrix {n : ℕ} : List (Gate n) → Matrix (BitString n) (BitString n) ℂ
  | [] => 1
  | g :: gs => gateMatrix g * circuitMatrix gs

lemma applyGates_cons {n : ℕ} (g : Gate n) (gs : List (Gate n)) (ψ : State n) :
    applyGates (g :: gs) ψ = applyGate g (applyGates gs ψ) := rfl

lemma circuitMatrix_cons {n : ℕ} (g : Gate n) (gs : List (Gate n)) :
    circuitMatrix (g :: gs) = gateMatrix g * circuitMatrix gs := rfl

/-- **Applying the gates is multiplying by the circuit matrix.** -/
theorem applyGates_mulVec {n : ℕ} (gs : List (Gate n)) (ψ : State n) :
    applyGates gs ψ = (circuitMatrix gs).mulVec ψ := by
  induction gs with
  | nil => simp [applyGates, circuitMatrix]
  | cons g gs ih =>
      rw [applyGates_cons, circuitMatrix_cons, ← Matrix.mulVec_mulVec, ← gateMatrix_mulVec, ih]

/-- A layer followed by a list of gates is the concatenated list of gates. -/
lemma applyLayer_applyGates {n : ℕ} (L gs : List (Gate n)) (ψ : State n) :
    applyLayer L (applyGates gs ψ) = applyGates (L ++ gs) ψ := by
  simp only [applyLayer, applyGates, List.foldr_append]

/-- **A circuit is its flattened list of gates.** -/
theorem applyCircuit_eq_applyGates_flatten {n : ℕ} (C : Circuit n) (ψ : State n) :
    applyCircuit C ψ = applyGates C.flatten ψ := by
  induction C with
  | nil => rfl
  | cons L C ih =>
      rw [applyCircuit_cons, ih]
      exact applyLayer_applyGates (show List (Gate n) from L) C.flatten ψ

/-- **The matrix of a list of gates is unitary.** -/
theorem circuitMatrix_unitary {n : ℕ} (gs : List (Gate n)) :
    (circuitMatrix gs)ᴴ * circuitMatrix gs = 1 ∧ circuitMatrix gs * (circuitMatrix gs)ᴴ = 1 := by
  induction gs with
  | nil => simp [circuitMatrix]
  | cons g gs ih =>
      obtain ⟨h1, h2⟩ := ih
      obtain ⟨g1, g2⟩ := gateMatrix_unitary g
      simp only [circuitMatrix]
      constructor
      · rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
          Matrix.mul_assoc (circuitMatrix gs)ᴴ (gateMatrix g)ᴴ (gateMatrix g), g1, Matrix.mul_one, h1]
      · rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
          Matrix.mul_assoc (gateMatrix g) (circuitMatrix gs) (circuitMatrix gs)ᴴ, h2, Matrix.mul_one, g2]

/-! ### The backward cone, gate by gate -/

/-- **Backward light cone of a set of qubits.** The gates are in the order of `applyGates`
(last applied first), and going backwards the head is met first: a gate that touches the
cone enlarges it by its support, and then the remaining gates are processed.
This is the set of input qubits that can influence the qubits of `A` at the end. -/
def bcone {n : ℕ} (A : Finset (Fin n)) : List (Gate n) → Finset (Fin n)
  | [] => A
  | g :: gs => bcone (if (A ∩ gateSupport g).Nonempty then A ∪ gateSupport g else A) gs

lemma bcone_cons {n : ℕ} (A : Finset (Fin n)) (g : Gate n) (gs : List (Gate n)) :
    bcone A (g :: gs) =
      bcone (if (A ∩ gateSupport g).Nonempty then A ∪ gateSupport g else A) gs := rfl

/-- **Pulling an operator on `A` back through the gates gives an operator on the backward
cone of `A`.** -/
theorem heisenberg_support {n : ℕ} (gs : List (Gate n)) (A : Finset (Fin n))
    (F : Matrix (BitString n) (BitString n) ℂ) (hF : IsOp A F) :
    IsOp (bcone A gs) ((circuitMatrix gs)ᴴ * F * circuitMatrix gs) := by
  induction gs generalizing A F with
  | nil => exact IsOp.of_support_eq (S := A) rfl (by simpa [circuitMatrix] using hF)
  | cons g gs ih =>
      have e : ∀ P : Matrix (BitString n) (BitString n) ℂ,
          (circuitMatrix (g :: gs))ᴴ * P * circuitMatrix (g :: gs) =
            (circuitMatrix gs)ᴴ * ((gateMatrix g)ᴴ * P * gateMatrix g) * circuitMatrix gs := by
        intro P
        rw [circuitMatrix_cons, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      by_cases hc : (A ∩ gateSupport g).Nonempty
      · rw [bcone_cons, ite_eq_left hc, e]
        exact ih (A ∪ gateSupport g) _ (IsOp.conj hF (isOp_gateMatrix g))
      · have hd : Disjoint A (gateSupport g) :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hc)
        rw [bcone_cons, ite_eq_right hc, e,
          IsOp.conj_of_disjoint hF (isOp_gateMatrix g) hd (gateMatrix_unitary g).1]
        exact ih A F hF

end

end QuantumComplexityTheory.Shallow2DBoundary
