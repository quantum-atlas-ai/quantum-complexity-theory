/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.OperatorSupport
import QuantumComplexityTheory.Shallow2DBoundary.ColumnPairConstraint

set_option autoImplicit false

/-!

# Light-cone independence under the hypothesis of the source (`P9.50`)

The source statement (DELTA-PROOF-P20, P20-3): if the backward light cones of two regions `A`
and `C` are disjoint, then `ρ_{A ∪ C} = ρ_A ⊗ ρ_C`, hence `p(x_A, x_C) = p(x_A) p(x_C)` and
`I_p(A : C) = 0`.

The backward cone is the time-ordered one, `bcone` of `OperatorSupport.lean`: the gates are
listed last applied first, and going backwards every gate that touches the cone enlarges it by
its support. This hypothesis is weaker than requiring that no two-qubit gate path joins the two
regions (`LightconeIndependence.lean`), so these theorems apply to connected circuits.

The proof is the Heisenberg picture. An entry of `rho ψ S` is the expectation of an operator
`rhoOp S b a` that acts only on `S` (`expect_rhoOp`). The expectation in the output state of a
list of gates is the `(z₀, z₀)` entry of the operator pulled back through the gates
(`expect_applyGates_allZeroState`), and pulling back gives an operator supported on the backward
cone (`heisenberg_support`). Operators with disjoint supports factorise on the diagonal, and the
operator of a pair of entries on `A` and `C` is the product of the two operators.

Everything is stated for a list of gates `gs` in the order of `applyGates` (the head is the last
gate applied) and for the state `applyGates gs (allZeroState n)`; a circuit is its flattened
list of gates (`applyCircuit_eq_applyGates_flatten`).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators ComplexConjugate Matrix

noncomputable section

/-! ### The operator behind an entry of `rho` -/

/-- The operator whose expectation in `ψ` is the `(a, b)` entry of `rho ψ S`: it reads `b` on
the first string and `a` on the second, and acts as the identity outside `S`. -/
def rhoOp {n : ℕ} (S : Finset (Fin n)) (a b : ↥S → Bool) : Matrix (BitString n) (BitString n) ℂ :=
  fun x y => if AgreeOff S x y ∧ restrictBits S x = a ∧ restrictBits S y = b then 1 else 0

/-- The expectation of an operator `O` in the state `ψ`: `⟨ψ| O |ψ⟩`. -/
def expect {n : ℕ} (ψ : State n) (O : Matrix (BitString n) (BitString n) ℂ) : ℂ :=
  ∑ x, star (ψ x) * ∑ y, O x y * ψ y

lemma restrictBits_eq_of_agreeOn {n : ℕ} {S : Finset (Fin n)} {x x' : BitString n}
    (h : AgreeOn S x x') : restrictBits S x = restrictBits S x' :=
  funext fun q => h q q.2

/-- `rhoOp S a b` acts only on `S`. -/
lemma isOp_rhoOp {n : ℕ} (S : Finset (Fin n)) (a b : ↥S → Bool) : IsOp S (rhoOp S a b) := by
  refine ⟨fun x y h => ite_eq_right (fun hc => h hc.1), fun x x' y y' hx hy h1 h2 => ?_⟩
  simp only [rhoOp, restrictBits_eq_of_agreeOn hx, restrictBits_eq_of_agreeOn hy, h1, h2, true_and]

/-- A string is recovered from its values on `S` and from the values, outside `S`, of any
string that agrees with it outside `S`. -/
lemma glueBits_eq_of_agreeOff {n : ℕ} {S : Finset (Fin n)} {x y : BitString n}
    (h : AgreeOff S x y) : glueBits S (restrictBits S y) (fun q => x q.1) = y := by
  funext q
  by_cases hq : q ∈ S
  · rw [glueBits_of_mem hq]
    rfl
  · rw [glueBits_of_not_mem hq]
    exact h q hq

open scoped Classical in
/-- **The expectation of `rhoOp S b a` is the `(a, b)` entry of `rho ψ S`.** -/
theorem expect_rhoOp {n : ℕ} (ψ : State n) (S : Finset (Fin n)) (a b : ↥S → Bool) :
    expect ψ (rhoOp S b a) = rho ψ S a b := by
  have inner : ∀ x : BitString n, (∑ y, rhoOp S b a x y * ψ y) =
      if restrictBits S x = b then ψ (glueBits S a (fun q => x q.1)) else 0 := by
    intro x
    by_cases hb : restrictBits S x = b
    · rw [ite_eq_left hb]
      have h1 : (∑ y ∈ Finset.univ.filter (fun y => AgreeOff S x y ∧ restrictBits S y = a), ψ y) =
          ∑ y, rhoOp S b a x y * ψ y := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        simp only [rhoOp, hb, true_and]
        split_ifs with h
        · exact (one_mul (ψ y)).symm
        · exact (zero_mul (ψ y)).symm
      rw [← h1]
      refine Finset.sum_eq_single_of_mem (glueBits S a (fun q => x q.1))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩) ?_
      · intro q hq
        rw [glueBits_of_not_mem hq]
      · exact restrictBits_glueBits_self S a (fun q => x q.1)
      · intro y hy hne
        obtain ⟨_, hy1, hy2⟩ := Finset.mem_filter.mp hy
        have hg := glueBits_eq_of_agreeOff hy1
        rw [hy2] at hg
        exact absurd hg.symm hne
    · rw [ite_eq_right hb]
      apply Finset.sum_eq_zero
      intro y _
      have : rhoOp S b a x y = 0 := by
        simp only [rhoOp]
        split_ifs with h
        · exact absurd h.2.1 hb
        · rfl
      rw [this, zero_mul]
  rw [expect]
  have step1 : (∑ x, star (ψ x) * ∑ y, rhoOp S b a x y * ψ y) =
      ∑ x, if restrictBits S x = b then star (ψ x) * ψ (glueBits S a (fun q => x q.1)) else 0 := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [inner x]
    by_cases hb : restrictBits S x = b
    · simp only [ite_eq_left hb]
    · simp only [ite_eq_right hb, mul_zero]
  rw [step1, ← Fintype.sum_equiv (cutSplitEquiv S)
    (fun q : (↥S → Bool) × ComplAssign S =>
      if restrictBits S (cutSplitEquiv S q) = b then
        star (ψ (cutSplitEquiv S q)) * ψ (glueBits S a (fun q' => cutSplitEquiv S q q'.1)) else 0)
    _ (fun _ => rfl)]
  have hc : ∀ q : (↥S → Bool) × ComplAssign S, cutSplitEquiv S q = glueBits S q.1 q.2 := fun _ => rfl
  have compl : ∀ q : (↥S → Bool) × ComplAssign S, (fun q' => glueBits S q.1 q.2 q'.1) = q.2 := by
    intro q
    funext q'
    exact glueBits_of_not_mem (Finset.mem_filter.mp q'.2).2
  simp only [hc, restrictBits_glueBits_self, compl]
  rw [rho_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_ite_eq' Finset.univ b
    (fun a' => star (ψ (glueBits S a' c)) * ψ (glueBits S a c)), ite_eq_left (Finset.mem_univ _)]
  exact mul_comm _ _

/-! ### The output state and the circuit matrix -/

/-- The all-zero state is `1` on the all-false string and `0` elsewhere. -/
lemma allZeroState_apply {n : ℕ} (x : BitString n) :
    allZeroState n x = if x = (fun _ : Fin n => false) then 1 else 0 := by
  unfold allZeroState
  by_cases h : x = (fun _ : Fin n => false)
  · have hall : ∀ q : Fin n, x q = false := fun q => congrFun h q
    simp only [ite_eq_left h, ite_eq_left hall]
  · have hnex : ¬ ∀ q : Fin n, x q = false := fun hall => h (funext hall)
    simp only [ite_eq_right h, ite_eq_right hnex]

/-- **The output state is a column of the circuit matrix**: the column of the all-false string. -/
lemma applyGates_allZeroState_apply {n : ℕ} (gs : List (Gate n)) (x : BitString n) :
    applyGates gs (allZeroState n) x = circuitMatrix gs x (fun _ : Fin n => false) := by
  rw [applyGates_mulVec, Matrix.mulVec_apply_eq_sum]
  refine Eq.trans (Finset.sum_eq_single_of_mem (fun _ : Fin n => false) (Finset.mem_univ _)
    (f := fun w => circuitMatrix gs x w * allZeroState n w) ?_) ?_
  · intro w _ hw
    rw [allZeroState_apply, ite_eq_right hw, mul_zero]
  · rw [allZeroState_apply, ite_eq_left rfl, mul_one]

/-- **The expectation in the output state is a matrix entry of the operator pulled back
through the gates.** -/
theorem expect_applyGates_allZeroState {n : ℕ} (gs : List (Gate n))
    (O : Matrix (BitString n) (BitString n) ℂ) :
    expect (applyGates gs (allZeroState n)) O =
      ((circuitMatrix gs)ᴴ * O * circuitMatrix gs) (fun _ : Fin n => false) (fun _ : Fin n => false) := by
  rw [expect]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, applyGates_allZeroState_apply gs,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- An entry of the reduced state is a matrix entry of the operator pulled back through the
gates. -/
lemma rho_eq_pullback {n : ℕ} (gs : List (Gate n)) (S : Finset (Fin n)) (a b : ↥S → Bool) :
    rho (applyGates gs (allZeroState n)) S a b =
      ((circuitMatrix gs)ᴴ * rhoOp S b a * circuitMatrix gs) (fun _ : Fin n => false) (fun _ : Fin n => false) :=
  (expect_rhoOp _ S a b).symm.trans (expect_applyGates_allZeroState gs _)

/-! ### Factorisation -/

/-- **Operators with disjoint supports factorise on the diagonal.** -/
lemma mul_apply_self_of_disjoint {n : ℕ} {K₁ K₂ : Finset (Fin n)}
    {P₁ P₂ : Matrix (BitString n) (BitString n) ℂ}
    (h₁ : IsOp K₁ P₁) (h₂ : IsOp K₂ P₂) (hd : Disjoint K₁ K₂) (z : BitString n) :
    (P₁ * P₂) z z = P₁ z z * P₂ z z := by
  rw [sum_mul_eq_filtered h₁ h₂ z z]
  refine Finset.sum_eq_single_of_mem z
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, agreeOff_refl K₁ z, agreeOff_refl K₂ z⟩) ?_
  intro y hy hne
  exfalso
  apply hne
  funext q
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hy).2
  by_cases hq : q ∈ K₁
  · exact h2 q (fun hk => Finset.disjoint_left.mp hd hq hk)
  · exact (h1 q hq).symm

/-- Pulling a product back through a unitary matrix is the product of the pullbacks. -/
lemma conjTranspose_mul_pullback {m : Type*} [Fintype m] [DecidableEq m] {α : Type*}
    [CommRing α] [StarRing α] (M O₁ O₂ : Matrix m m α) (hu : M * Mᴴ = 1) :
    (Mᴴ * O₁ * M) * (Mᴴ * O₂ * M) = Mᴴ * (O₁ * O₂) * M := by
  rw [Matrix.mul_assoc (Mᴴ * O₁) M (Mᴴ * O₂ * M), Matrix.mul_assoc Mᴴ O₂ M,
    ← Matrix.mul_assoc M Mᴴ (O₂ * M), hu, Matrix.one_mul, Matrix.mul_assoc Mᴴ (O₁ * O₂) M,
    Matrix.mul_assoc O₁ O₂ M, ← Matrix.mul_assoc Mᴴ O₁ (O₂ * M)]

/-- The values of a string on `A ∪ C` are given by its values on `A` and on `C`. No
disjointness hypothesis is needed. -/
lemma restrictBits_union_eq_combine {n : ℕ} {A C : Finset (Fin n)} (x : BitString n) :
    restrictBits (A ∪ C) x = combine A C (restrictBits A x) (restrictBits C x) := by
  funext q
  by_cases h : (q : Fin n) ∈ A
  · simp only [combine, dite_eq_left h, restrictBits]
  · simp only [combine, dite_eq_right h, restrictBits]

/-- The glued string agrees with the second string outside the glued set. -/
lemma agreeOff_glueWith {n : ℕ} (U : Finset (Fin n)) (y x : BitString n) :
    AgreeOff U (glueWith U y x) x := fun _ hq => glueWith_not_mem hq

/-- For disjoint `A` and `C`, a pair of values on `A` and on `C` determines the values on
`A ∪ C`, and conversely. -/
lemma restrictBits_union_eq_combine_iff {n : ℕ} {A C : Finset (Fin n)} (hd : Disjoint A C)
    {x : BitString n} {b : ↥A → Bool} {d : ↥C → Bool} :
    restrictBits (A ∪ C) x = combine A C b d ↔ (restrictBits A x = b ∧ restrictBits C x = d) := by
  rw [restrictBits_union_eq_combine]
  constructor
  · intro h
    have h' := congrArg (fun u : ↥(A ∪ C) → Bool => (restrictT A C u, restrictU A C u)) h
    rw [restrict_combine hd, restrict_combine hd] at h'
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  · rintro ⟨rfl, rfl⟩
    rfl

open scoped Classical in
/-- **The operator of a pair of entries on `A` and `C` is the product of the two operators.** -/
lemma rhoOp_union_eq_mul {n : ℕ} {A C : Finset (Fin n)} (hd : Disjoint A C)
    (a b : ↥A → Bool) (c d : ↥C → Bool) :
    rhoOp (A ∪ C) (combine A C b d) (combine A C a c) = rhoOp A b a * rhoOp C d c := by
  funext x
  funext y
  rw [sum_mul_eq_filtered (isOp_rhoOp A b a) (isOp_rhoOp C d c) x y]
  have hAgreeOnA : AgreeOn A (glueWith A y x) y := agreeOn_glueWith A y x
  have hAgreeOnC : AgreeOn C (glueWith A y x) x := fun q hq =>
    glueWith_not_mem (fun hk => Finset.disjoint_right.mp hd hq hk)
  have hAoff : AgreeOff A x (glueWith A y x) := agreeOff_symm (agreeOff_glueWith A y x)
  have hCoff : AgreeOff (A ∪ C) x y → AgreeOff C (glueWith A y x) y := by
    intro hxy q hq
    by_cases hqA : q ∈ A
    · exact glueWith_mem hqA
    · rw [glueWith_not_mem hqA]
      exact hxy q fun hm => by
        rcases Finset.mem_union.mp hm with h | h
        · exact hqA h
        · exact hq h
  by_cases hxy : AgreeOff (A ∪ C) x y
  · have hmem : glueWith A y x ∈ Finset.univ.filter (fun w => AgreeOff A x w ∧ AgreeOff C w y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAoff, hCoff hxy⟩
    have huniq : ∀ w ∈ Finset.univ.filter (fun w => AgreeOff A x w ∧ AgreeOff C w y),
        w = glueWith A y x := by
      intro w hw
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hw).2
      funext q
      by_cases hqA : q ∈ A
      · exact (h2 q (fun hk => Finset.disjoint_left.mp hd hqA hk)).trans (glueWith_mem hqA).symm
      · exact (h1 q hqA).symm.trans (glueWith_not_mem hqA).symm
    rw [Finset.sum_eq_single_of_mem (glueWith A y x) hmem
      (fun w hw hne => absurd (huniq w hw) hne)]
    simp only [rhoOp, restrictBits_eq_of_agreeOn hAgreeOnA, restrictBits_eq_of_agreeOn hAgreeOnC,
      hAoff, hCoff hxy, hxy, true_and, restrictBits_union_eq_combine_iff hd]
    by_cases h1 : restrictBits A x = b <;>
      by_cases h2 : restrictBits C x = d <;>
      by_cases h3 : restrictBits A y = a <;>
      by_cases h4 : restrictBits C y = c <;> simp [h1, h2, h3, h4]
  · simp only [rhoOp, hxy, false_and, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro w hw
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hw).2
    have : AgreeOff (A ∪ C) x y := by
      intro q hq
      exact (h1 q fun h => hq (Finset.mem_union_left C h)).trans
        (h2 q fun h => hq (Finset.mem_union_right A h))
    exact absurd this hxy

/-! ### The conclusions of `P9.50` under the hypothesis of the source -/

/-- The backward cone of a region contains the region. -/
lemma subset_bcone {n : ℕ} (gs : List (Gate n)) : ∀ A : Finset (Fin n), A ⊆ bcone A gs := by
  induction gs with
  | nil => exact fun A q hq => hq
  | cons g gs ih =>
      intro A q hq
      rw [bcone_cons]
      refine ih _ ?_
      by_cases hc : (A ∩ gateSupport g).Nonempty
      · rw [ite_eq_left hc]
        exact Finset.subset_union_left hq
      · rw [ite_eq_right hc]
        exact hq

/-- Regions with disjoint backward cones are disjoint. -/
lemma disjoint_of_subset_bcone {n : ℕ} {A C : Finset (Fin n)} {gs : List (Gate n)}
    (hb : Disjoint (bcone A gs) (bcone C gs)) : Disjoint A C :=
  Finset.disjoint_left.mpr fun _ hq hqC =>
    Finset.disjoint_left.mp hb (subset_bcone gs A hq) (subset_bcone gs C hqC)

/-- **`P9.50` under the hypothesis of the source, entry form.** If the time-ordered backward
cones of `A` and `C` are disjoint, an entry of the reduced state on `A ∪ C` is the product of
the entries of the reduced states on `A` and on `C`. -/
theorem rho_combine_mul_of_bcone_disjoint {n : ℕ} (gs : List (Gate n)) (A C : Finset (Fin n))
    (hb : Disjoint (bcone A gs) (bcone C gs))
    (a b : ↥A → Bool) (c d : ↥C → Bool) :
    rho (applyGates gs (allZeroState n)) (A ∪ C) (combine A C a c) (combine A C b d)
      = rho (applyGates gs (allZeroState n)) A a b * rho (applyGates gs (allZeroState n)) C c d := by
  have hd : Disjoint A C := disjoint_of_subset_bcone hb
  have hsplit : ((circuitMatrix gs)ᴴ * rhoOp (A ∪ C) (combine A C b d) (combine A C a c) *
      circuitMatrix gs) =
      ((circuitMatrix gs)ᴴ * rhoOp A b a * circuitMatrix gs) *
        ((circuitMatrix gs)ᴴ * rhoOp C d c * circuitMatrix gs) := by
    rw [rhoOp_union_eq_mul hd a b c d, conjTranspose_mul_pullback _ _ _ (circuitMatrix_unitary gs).2]
  rw [rho_eq_pullback gs (A ∪ C) (combine A C a c) (combine A C b d), hsplit,
    mul_apply_self_of_disjoint (heisenberg_support gs A _ (isOp_rhoOp A b a))
      (heisenberg_support gs C _ (isOp_rhoOp C d c)) hb (fun _ : Fin n => false),
    rho_eq_pullback gs A a b, rho_eq_pullback gs C c d]

lemma subset_complFinset_of_disjoint_right {n : ℕ} {A C : Finset (Fin n)} (hd : Disjoint A C) :
    C ⊆ complFinset A := fun _ hq => mem_complFinset.mpr (fun h => Finset.disjoint_right.mp hd hq h)

/-- **`P9.50`, quantum half: `ρ_{A ∪ C} = ρ_A ⊗ ρ_C`** after reindexing the assignments on
`A ∪ C` by pairs of assignments on `A` and on `C`. -/
theorem rho_union_eq_kron_of_bcone_disjoint {n : ℕ} (gs : List (Gate n)) (A C : Finset (Fin n))
    (hb : Disjoint (bcone A gs) (bcone C gs)) :
    kron (rho (applyGates gs (allZeroState n)) A) (rho (applyGates gs (allZeroState n)) C) =
      (rho (applyGates gs (allZeroState n)) (A ∪ C)).submatrix
        (unionRhoRowEquiv (subset_refl A) (subset_complFinset_of_disjoint_right (disjoint_of_subset_bcone hb))
          (disjoint_of_subset_bcone hb)).symm
        (unionRhoRowEquiv (subset_refl A) (subset_complFinset_of_disjoint_right (disjoint_of_subset_bcone hb))
          (disjoint_of_subset_bcone hb)).symm := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [kron_apply, Matrix.submatrix_apply, unionRhoRowEquiv_symm_eq_combine]
  exact (rho_combine_mul_of_bcone_disjoint gs A C hb a b c d).symm

/-- **`P9.50`, distribution half: `p(x_A, x_C) = p(x_A) p(x_C)`.** -/
theorem marginal_mul_of_bcone_disjoint {n : ℕ} (gs : List (Gate n)) (A C : Finset (Fin n))
    (hb : Disjoint (bcone A gs) (bcone C gs))
    (a : ↥A → Bool) (c : ↥C → Bool) :
    marginal (genProb (applyGates gs (allZeroState n))) (A ∪ C) (combine A C a c) =
      marginal (genProb (applyGates gs (allZeroState n))) A a *
        marginal (genProb (applyGates gs (allZeroState n))) C c := by
  have hd : Disjoint A C := disjoint_of_subset_bcone hb
  have h := rho_combine_mul_of_bcone_disjoint gs A C hb a a c c
  rw [rho_apply_self_eq_marginal, rho_apply_self_eq_marginal, rho_apply_self_eq_marginal,
    ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

lemma normSq_applyGates {n : ℕ} (gs : List (Gate n)) (ψ : State n) :
    normSq (applyGates gs ψ) = normSq ψ := by
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [applyGates_cons, normSq_applyGate, ih]

/-- The output distribution of a list of gates applied to the all-zero state is normalised. -/
lemma genProb_applyGates_allZeroState_sum {n : ℕ} (gs : List (Gate n)) :
    ∑ x, genProb (applyGates gs (allZeroState n)) x = 1 := by
  show normSq (applyGates gs (allZeroState n)) = 1
  rw [normSq_applyGates, normSq_allZeroState]

lemma mul_log_mul (x y : ℝ) :
    x * y * Real.log (x * y) = x * y * Real.log x + x * y * Real.log y := by
  by_cases hx : x = 0
  · simp [hx]
  · by_cases hy : y = 0
    · simp [hy]
    · rw [Real.log_mul hx hy]
      ring

/-- **Entropy of a pointwise-product distribution.** If the marginal on `A ∪ C` is the product
of the marginals on `A` and on `C`, its entropy is the sum of the two. -/
theorem regionEntropy_add_of_pointwise {n : ℕ} (p : Prob n) (hp : ∑ x : BitString n, p x = 1)
    (A C : Finset (Fin n)) (hd : Disjoint A C)
    (h : ∀ a : ↥A → Bool, ∀ c : ↥C → Bool,
      marginal p (A ∪ C) (combine A C a c) = marginal p A a * marginal p C c) :
    regionEntropy p (A ∪ C) = regionEntropy p A + regionEntropy p C := by
  have hsumA : ∑ a : ↥A → Bool, marginal p A a = 1 := by rw [sum_marginal]; exact hp
  have hsumC : ∑ c : ↥C → Bool, marginal p C c = 1 := by rw [sum_marginal]; exact hp
  unfold regionEntropy shannonEntropy
  rw [← Fintype.sum_equiv
      ((unionRhoRowEquiv (subset_refl A) (subset_complFinset_of_disjoint_right hd) hd).symm)
      _ (fun u : ↥(A ∪ C) → Bool => marginal p (A ∪ C) u * Real.log (marginal p (A ∪ C) u))
      (fun _ => rfl), Fintype.sum_prod_type]
  simp only [unionRhoRowEquiv_symm_eq_combine, h]
  have part1 : ∀ a : ↥A → Bool,
      (∑ c : ↥C → Bool, marginal p A a * marginal p C c * Real.log (marginal p A a)) =
        marginal p A a * Real.log (marginal p A a) := by
    intro a
    have e : ∀ c : ↥C → Bool, marginal p A a * marginal p C c * Real.log (marginal p A a) =
        (marginal p A a * Real.log (marginal p A a)) * marginal p C c := fun c => by ring
    simp only [e, ← Finset.mul_sum, hsumC, mul_one]
  have part2 : (∑ a : ↥A → Bool, ∑ c : ↥C → Bool,
      marginal p A a * marginal p C c * Real.log (marginal p C c)) =
      ∑ c : ↥C → Bool, marginal p C c * Real.log (marginal p C c) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have e : ∀ a : ↥A → Bool, marginal p A a * marginal p C c * Real.log (marginal p C c) =
        marginal p A a * (marginal p C c * Real.log (marginal p C c)) := fun a => by ring
    simp only [e, ← Finset.sum_mul, hsumA, one_mul]
  have expand : ∀ (a : ↥A → Bool) (c : ↥C → Bool),
      marginal p A a * marginal p C c * Real.log (marginal p A a * marginal p C c) =
        (marginal p A a * marginal p C c * Real.log (marginal p A a)) +
        (marginal p A a * marginal p C c * Real.log (marginal p C c)) := fun a c => mul_log_mul _ _
  simp only [expand, Finset.sum_add_distrib, part1, part2]
  ring

/-- **`P9.50`: `I_p(A : C) = 0`.** The mutual information of two regions is the conditional
mutual information with an empty conditioning region. -/
theorem classicalCMI_zero_of_bcone_disjoint {n : ℕ} (gs : List (Gate n))
    (A C : Finset (Fin n)) (hb : Disjoint (bcone A gs) (bcone C gs)) :
    classicalCMI (genProb (applyGates gs (allZeroState n))) A ∅ C = 0 := by
  have hd : Disjoint A C := disjoint_of_subset_bcone hb
  have hp := genProb_applyGates_allZeroState_sum gs
  rw [classicalCMI_empty_cond, regionEntropy_empty _ hp, classicalMutualInfo,
    regionEntropy_add_of_pointwise _ hp A C hd (marginal_mul_of_bcone_disjoint gs A C hb)]
  ring

/-! ### Circuit form -/

/-- **`P9.50` for a circuit, entry form.** The gates of the circuit, last applied first, are
its flattened list. -/
theorem rho_combine_mul_of_circuit_bcone_disjoint {n : ℕ} (C : Circuit n) (A R : Finset (Fin n))
    (hb : Disjoint (bcone A C.flatten) (bcone R C.flatten))
    (a b : ↥A → Bool) (r s : ↥R → Bool) :
    rho (applyCircuit C (allZeroState n)) (A ∪ R) (combine A R a r) (combine A R b s)
      = rho (applyCircuit C (allZeroState n)) A a b * rho (applyCircuit C (allZeroState n)) R r s := by
  rw [applyCircuit_eq_applyGates_flatten]
  exact rho_combine_mul_of_bcone_disjoint C.flatten A R hb a b r s

/-- **`P9.50` for a circuit, quantum half: `ρ_{A ∪ R} = ρ_A ⊗ ρ_R`.** -/
theorem rho_union_eq_kron_of_circuit_bcone_disjoint {n : ℕ} (C : Circuit n)
    (A R : Finset (Fin n)) (hb : Disjoint (bcone A C.flatten) (bcone R C.flatten)) :
    kron (rho (applyCircuit C (allZeroState n)) A) (rho (applyCircuit C (allZeroState n)) R) =
      (rho (applyCircuit C (allZeroState n)) (A ∪ R)).submatrix
        (unionRhoRowEquiv (subset_refl A)
          (subset_complFinset_of_disjoint_right (disjoint_of_subset_bcone hb))
          (disjoint_of_subset_bcone hb)).symm
        (unionRhoRowEquiv (subset_refl A)
          (subset_complFinset_of_disjoint_right (disjoint_of_subset_bcone hb))
          (disjoint_of_subset_bcone hb)).symm := by
  rw [applyCircuit_eq_applyGates_flatten]
  exact rho_union_eq_kron_of_bcone_disjoint C.flatten A R hb

/-- **`P9.50` for a circuit, distribution half: `p(x_A, x_R) = p(x_A) p(x_R)`.** -/
theorem marginal_mul_of_circuit_bcone_disjoint {n : ℕ} (C : Circuit n) (A R : Finset (Fin n))
    (hb : Disjoint (bcone A C.flatten) (bcone R C.flatten))
    (a : ↥A → Bool) (r : ↥R → Bool) :
    marginal (genProb (applyCircuit C (allZeroState n))) (A ∪ R) (combine A R a r) =
      marginal (genProb (applyCircuit C (allZeroState n))) A a *
        marginal (genProb (applyCircuit C (allZeroState n))) R r := by
  rw [applyCircuit_eq_applyGates_flatten]
  exact marginal_mul_of_bcone_disjoint C.flatten A R hb a r

/-- **`P9.50` for a circuit: `I_p(A : R) = 0`.** -/
theorem classicalCMI_zero_of_circuit_bcone_disjoint {n : ℕ} (C : Circuit n)
    (A R : Finset (Fin n)) (hb : Disjoint (bcone A C.flatten) (bcone R C.flatten)) :
    classicalCMI (genProb (applyCircuit C (allZeroState n))) A ∅ R = 0 := by
  rw [applyCircuit_eq_applyGates_flatten]
  exact classicalCMI_zero_of_bcone_disjoint C.flatten A R hb

end

end QuantumComplexityTheory.Shallow2DBoundary
