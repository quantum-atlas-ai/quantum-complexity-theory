import QuantumComplexityTheory.Shallow2DBoundary.PauliSupport
import QuantumComplexityTheory.Shallow2DBoundary.StripRank

/-!

# shallow-2d formalization: Pauli expectation factorises on a pure product state

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It proves the one statement that the block / strip
machinery of the shallow-2d line keeps using informally: on a **pure product state**
across a cut `S | Sᶜ`, the expectation of a Pauli string is the product of the
expectations of its two sides, provided the two sides are supported on opposite
sides of the cut.

* §1 the cut bookkeeping: the existing `restrictBits`, `glueBits` and `complFinset`
  are packaged into the equivalence `piSplitEquiv` between bit strings and pairs of
  assignments, together with the resulting sum split `sum_bitString_piSplit` (both
  already available in `StripRank.lean` / `Rank.lean`; no new bit-string machinery);
* §2 the one-sided bit flip `flipLeft` / `flipRight` and the one-sided sign
  `signLeft` / `signRight`, with the two lemmas that let the Pauli expectation be
  computed on one side of the cut only;
* §3 the one-sided action lemmas `pauliApply_productState_of_support_left` /
  `pauliApply_productState_of_support_right`: a Pauli string supported on one side
  acts on `productState S u v` by replacing only that side's factor;
* §4 the product action `pauliApply_pauliMul_productState`: `P` on `S` and `Q` on
  `Sᶜ` act **independently**, because their composite phase `pauliPhase P Q` is `1`;
* §5 the expectation factorisation.  The unconditional form is
  `pauliExpectation_productState_mul_unnormalized`:
  `⟨ψ|PQ|ψ⟩ * ⟨ψ|ψ⟩ = ⟨ψ|P|ψ⟩ * ⟨ψ|Q|ψ⟩`; the normalised form
  `pauliExpectation_productState_mul` is the special case `⟨ψ|ψ⟩ = 1`, and
  `pauliExpectation_productState_mul_of_normSq` reads that hypothesis as
  `normSq ψ = 1`.

**Why the normalisation hypothesis is not optional.**  `productState S u v` is *not*
normalised by construction: scaling `u` by `λ` scales `ψ` by `λ` and `⟨ψ|P|ψ⟩` by
`|λ|²`.  For `P` supported on `S` and `Q` on `Sᶜ`,
`⟨ψ|PQ|ψ⟩ = ⟨u|P_S|u⟩ ⟨v|Q_C|v⟩` while
`⟨ψ|P|ψ⟩ ⟨ψ|Q|ψ⟩ = ⟨u|P_S|u⟩ ⟨v|v⟩ ⟨u|u⟩ ⟨v|Q_C|v⟩`, so the two sides differ by
`⟨u|u⟩ ⟨v|v⟩ = ⟨ψ|ψ⟩`.  The task statement without a normalisation hypothesis is
therefore false; the file states both the unconditional identity (which makes the
failure factor explicit) and the normalised corollaries.

**Boundary.**  This is a **pure product state** statement only.  It does **not**
treat mixed states, density matrices, `rho`, CMI, entropies, the minimum weight of a
stabilizer element, `t_×`, or any threshold equality; it does **not** claim any of
`P9.116`, `P9.117`, `P9.118`, `P9.141`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped BigOperators

variable {n : ℕ}

/-! ## 1. Splitting a bit string along the cut `S | Sᶜ` -/

/-- Gluing the two restrictions of a bit string returns that bit string. -/
private lemma glueBits_restrictBits (S : Finset (Fin n)) (x : BitString n) :
    glueBits S (restrictBits S x) (restrictBits (complFinset S) x) = x := by
  funext q
  by_cases h : q ∈ S
  · simp only [glueBits, restrictBits]
    rw [dite_eq_left h]
  · simp only [glueBits, restrictBits]
    rw [dite_eq_right h]

/-- Restricting a glued pair on `S` returns its first component. -/
private lemma restrictBits_glueBits_self (S : Finset (Fin n)) (a : ↥S → Bool)
    (b : ↥(complFinset S) → Bool) : restrictBits S (glueBits S a b) = a := by
  funext q
  have hq : (q : Fin n) ∈ S := q.2
  simp only [restrictBits, glueBits]
  rw [dite_eq_left hq]

/-- Restricting a glued pair on `Sᶜ` returns its second component. -/
lemma restrictBits_compl_glueBits (S : Finset (Fin n)) (a : ↥S → Bool)
    (b : ↥(complFinset S) → Bool) : restrictBits (complFinset S) (glueBits S a b) = b := by
  funext q
  have hq : (q : Fin n) ∉ S := by simpa only [mem_complFinset] using q.2
  simp only [restrictBits, glueBits]
  rw [dite_eq_right hq]
  exact congrArg b (Subtype.ext rfl)

/-- The two side assignments of a bit string, packaged as a pair. -/
def piSplitEquiv (S : Finset (Fin n)) :
    BitString n ≃ (↥S → Bool) × (↥(complFinset S) → Bool) where
  toFun x := (restrictBits S x, restrictBits (complFinset S) x)
  invFun p := glueBits S p.1 p.2
  left_inv x := glueBits_restrictBits S x
  right_inv p := by
    obtain ⟨a, b⟩ := p
    exact Prod.ext (restrictBits_glueBits_self S a b)
      (restrictBits_compl_glueBits S a b)

/-- **Sum factorisation over the cut `S | Sᶜ`.**  A sum over bit strings of a function
of the two side assignments is the double sum over the two sides.  This is
`Equiv.sum_comp` for `piSplitEquiv` followed by `Fintype.sum_prod_type`. -/
theorem sum_bitString_piSplit (S : Finset (Fin n)) {M : Type*} [AddCommMonoid M]
    (f : (↥S → Bool) → (↥(complFinset S) → Bool) → M) :
    (∑ x : BitString n, f (restrictBits S x) (restrictBits (complFinset S) x))
      = ∑ a : ↥S → Bool, ∑ b : ↥(complFinset S) → Bool, f a b := by
  have h := Equiv.sum_comp (piSplitEquiv S)
    (fun p : (↥S → Bool) × (↥(complFinset S) → Bool) => f p.1 p.2)
  exact h.trans (Fintype.sum_prod_type
    (fun p : (↥S → Bool) × (↥(complFinset S) → Bool) => f p.1 p.2))

/-- **The inner product of two product states.**  The inner product of
`productState S u₁ v₁` and `productState S u₂ v₂` is the product of the two one-sided
inner products. -/
theorem sum_star_productState (S : Finset (Fin n))
    (u₁ u₂ : (↥S → Bool) → ℂ) (v₁ v₂ : (↥(complFinset S) → Bool) → ℂ) :
    (∑ x : BitString n, star (productState S u₁ v₁ x) * productState S u₂ v₂ x)
      = (∑ a : ↥S → Bool, star (u₁ a) * u₂ a)
          * ∑ b : ↥(complFinset S) → Bool, star (v₁ b) * v₂ b := by
  rw [show (∑ x : BitString n, star (productState S u₁ v₁ x) * productState S u₂ v₂ x)
      = ∑ x : BitString n,
          star (u₁ (restrictBits S x) * v₁ (restrictBits (complFinset S) x))
            * (u₂ (restrictBits S x) * v₂ (restrictBits (complFinset S) x)) from by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [productState_apply, productState_apply]]
  rw [sum_bitString_piSplit S
    (fun a b => star (u₁ a * v₁ b) * (u₂ a * v₂ b))]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [star_mul]
  ring

/-! ## 2. One-sided bit flips and one-sided signs -/

/-- The `X` part of a Pauli string acting on the assignment on `S`. -/
def flipLeft (S : Finset (Fin n)) (R : PauliString n) (a : ↥S → Bool) : ↥S → Bool :=
  fun i => if (i : Fin n) ∈ R.xset then !(a i) else a i

/-- The `X` part of a Pauli string acting on the assignment on `Sᶜ`. -/
def flipRight (S : Finset (Fin n)) (R : PauliString n) (b : ↥(complFinset S) → Bool) :
    ↥(complFinset S) → Bool :=
  fun i => if (i : Fin n) ∈ R.xset then !(b i) else b i

/-- On the complement, the one-sided flip is the right-hand flip. -/
lemma flipLeft_complFinset (S : Finset (Fin n)) (R : PauliString n)
    (b : ↥(complFinset S) → Bool) :
    flipLeft (complFinset S) R b = flipRight S R b := rfl

/-- The bit flip respects the two sides of the cut: flipping and then restricting is
restricting and then flipping. -/
lemma restrictBits_pauliFlip (S : Finset (Fin n)) (R : PauliString n) (x : BitString n) :
    restrictBits S (pauliFlip R x) = flipLeft S R (restrictBits S x) := rfl

/-- The `X` part of `R` acts trivially on `Sᶜ` as soon as `R` is supported on `S`. -/
lemma restrictBits_compl_pauliFlip (S : Finset (Fin n)) (R : PauliString n)
    (h : R.xset ⊆ S) (x : BitString n) :
    restrictBits (complFinset S) (pauliFlip R x) = restrictBits (complFinset S) x := by
  funext q
  have hq : (q : Fin n) ∉ R.xset := fun hh => (mem_complFinset.mp q.2) (h hh)
  simp [restrictBits, pauliFlip, hq]

/-- The `X` part of `R` acts trivially on `S` as soon as `R` is supported on `Sᶜ`. -/
lemma restrictBits_pauliFlip_of_subset_compl (S : Finset (Fin n)) (R : PauliString n)
    (h : R.xset ⊆ complFinset S) (x : BitString n) :
    restrictBits S (pauliFlip R x) = restrictBits S x := by
  funext q
  have hq : (q : Fin n) ∉ R.xset := fun hh => (mem_complFinset.mp (h hh)) q.2
  simp [restrictBits, pauliFlip, hq]

/-- The assignment on `Sᶜ` that is identically `false`; used only to turn a one-sided
assignment on `S` into a full bit string. -/
def zeroRight (S : Finset (Fin n)) : ↥(complFinset S) → Bool := fun _ => false

/-- The assignment on `S` that is identically `false`; used only to turn a one-sided
assignment on `Sᶜ` into a full bit string. -/
def zeroLeft (S : Finset (Fin n)) : ↥S → Bool := fun _ => false

/-- Extend an assignment on `S` by zeros outside `S`. -/
def extendLeft (S : Finset (Fin n)) (a : ↥S → Bool) : BitString n :=
  glueBits S a (zeroRight S)

/-- Extend an assignment on `Sᶜ` by zeros on `S`. -/
def extendRight (S : Finset (Fin n)) (b : ↥(complFinset S) → Bool) : BitString n :=
  glueBits S (zeroLeft S) b

/-- The `Z` sign of `R` read on the `S` side: the product of `(-1)^b` over the `Z` part
of `R`, with the assignment extended by zeros outside `S`. -/
def signLeft (S : Finset (Fin n)) (R : PauliString n) (a : ↥S → Bool) : ℂ :=
  (-1 : ℂ) ^ (R.zset.filter (fun i => extendLeft S a i = true)).card

/-- The `Z` sign of `R` read on the `Sᶜ` side. -/
def signRight (S : Finset (Fin n)) (R : PauliString n) (b : ↥(complFinset S) → Bool) : ℂ :=
  (-1 : ℂ) ^ (R.zset.filter (fun i => extendRight S b i = true)).card

/-- On the `S` side, `signLeft` is the `Z` sign of `R` whenever the `Z` part of `R`
lies in `S`. -/
lemma signLeft_restrictBits (S : Finset (Fin n)) (R : PauliString n) (h : R.zset ⊆ S)
    (x : BitString n) :
    signLeft S R (restrictBits S x)
      = (-1 : ℂ) ^ (R.zset.filter (fun i => x i = true)).card := by
  unfold signLeft
  have hfilter : R.zset.filter (fun i => extendLeft S (restrictBits S x) i = true)
      = R.zset.filter (fun i => x i = true) := by
    apply Finset.filter_congr
    intro i hi
    have hiS : i ∈ S := h hi
    simp [extendLeft, glueBits, restrictBits, hiS]
  rw [hfilter]

/-- On the `Sᶜ` side, `signRight` is the `Z` sign of `R` whenever the `Z` part of `R`
lies in `Sᶜ`. -/
lemma signRight_restrictBits (S : Finset (Fin n)) (R : PauliString n)
    (h : R.zset ⊆ complFinset S) (x : BitString n) :
    signRight S R (restrictBits (complFinset S) x)
      = (-1 : ℂ) ^ (R.zset.filter (fun i => x i = true)).card := by
  unfold signRight
  have hfilter : R.zset.filter (fun i => extendRight S (restrictBits (complFinset S) x) i = true)
      = R.zset.filter (fun i => x i = true) := by
    apply Finset.filter_congr
    intro i hi
    have hiC : i ∈ complFinset S := h hi
    have hiS : i ∉ S := mem_complFinset.mp hiC
    simp [extendRight, glueBits, restrictBits, hiS]
  rw [hfilter]

/-- The factor replacing `u` when a Pauli string supported on `S` acts on
`productState S u v`. -/
def leftFactor (S : Finset (Fin n)) (P : PauliString n) (u : (↥S → Bool) → ℂ) :
    (↥S → Bool) → ℂ :=
  fun a => signLeft S P a * u (flipLeft S P a)

/-- The factor replacing `v` when a Pauli string supported on `Sᶜ` acts on
`productState S u v`. -/
def rightFactor (S : Finset (Fin n)) (Q : PauliString n)
    (v : (↥(complFinset S) → Bool) → ℂ) : (↥(complFinset S) → Bool) → ℂ :=
  fun b => signRight S Q b * v (flipRight S Q b)

/-! ## 3. A one-sided Pauli string acts on one side of the cut only -/

/-- **A Pauli string supported on `S` only changes the `S` factor.** -/
theorem pauliApply_productState_of_support_left (S : Finset (Fin n)) (R : PauliString n)
    (hx : R.xset ⊆ S) (hz : R.zset ⊆ S)
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ) :
    pauliApply R (productState S u v) = productState S (leftFactor S R u) v := by
  funext y
  rw [pauliApply_apply, productState_apply, productState_apply,
    restrictBits_pauliFlip, restrictBits_compl_pauliFlip S R hx y]
  unfold leftFactor
  rw [signLeft_restrictBits S R hz y]
  ring

/-- **A Pauli string supported on `Sᶜ` only changes the `Sᶜ` factor.** -/
theorem pauliApply_productState_of_support_right (S : Finset (Fin n)) (R : PauliString n)
    (hx : R.xset ⊆ complFinset S) (hz : R.zset ⊆ complFinset S)
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ) :
    pauliApply R (productState S u v) = productState S u (rightFactor S R v) := by
  funext y
  rw [pauliApply_apply, productState_apply, productState_apply,
    restrictBits_pauliFlip_of_subset_compl S R hx y, restrictBits_pauliFlip,
    flipLeft_complFinset]
  unfold rightFactor
  rw [signRight_restrictBits S R hz y]
  ring

/-! ## 4. The product of two opposite-side Pauli strings acts on the two sides separately -/

/-- **`P` on `S` and `Q` on `Sᶜ` commute as operators.**  Their composite phase
`pauliPhase P Q` is `1` because `P.xset ∩ Q.zset = ∅`. -/
lemma pauliPhase_eq_one_of_support_disjoint (S : Finset (Fin n)) (P Q : PauliString n)
    (hP : pauliSupport P ⊆ S) (hQ : pauliSupport Q ⊆ complFinset S) :
    pauliPhase P Q = 1 := by
  have hP' := pauliSupport_subset_iff.mp hP
  have hQ' := pauliSupport_subset_iff.mp hQ
  have hdisj : Disjoint P.xset Q.zset := by
    rw [Finset.disjoint_left]
    intro i hiP hiQ
    exact (mem_complFinset.mp (hQ'.2 hiQ)) (hP'.1 hiP)
  have hinter : P.xset ∩ Q.zset = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
  simp [pauliPhase, hinter]

/-- **The product acts by changing the two factors independently.** -/
theorem pauliApply_pauliMul_productState (S : Finset (Fin n)) (P Q : PauliString n)
    (hP : pauliSupport P ⊆ S) (hQ : pauliSupport Q ⊆ complFinset S)
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ) :
    pauliApply (pauliMul P Q) (productState S u v)
      = productState S (leftFactor S P u) (rightFactor S Q v) := by
  have hP' := pauliSupport_subset_iff.mp hP
  have hQ' := pauliSupport_subset_iff.mp hQ
  have hmul : pauliApply (pauliMul P Q) (productState S u v)
      = pauliApply P (pauliApply Q (productState S u v)) := by
    have h := pauliApply_mul P Q (productState S u v)
    rw [pauliPhase_eq_one_of_support_disjoint S P Q hP hQ, one_smul] at h
    exact h.symm
  rw [hmul, pauliApply_productState_of_support_right S Q hQ'.1 hQ'.2 u v]
  exact pauliApply_productState_of_support_left S P hP'.1 hP'.2 u (rightFactor S Q v)

/-! ## 5. The expectation factorises

In a *normalised* product state `ψ = productState S u v` the expectation of a Pauli
string supported on `S` is `⟨u|P|u⟩ * ⟨v|v⟩`, and symmetrically for `Sᶜ`.  Since
`⟨v|v⟩ = ⟨u|u⟩ = 1` for a normalised `ψ`, the two one-sided expectations multiply to
the expectation of the product.  Without normalisation the product picks up the extra
factor `⟨ψ|ψ⟩ = ⟨u|u⟩ ⟨v|v⟩`, which is exactly
`pauliExpectation_productState_mul_unnormalized` below. -/

/-- **One-sided expectation, `S` side.** -/
theorem pauliExpectation_productState_left (S : Finset (Fin n)) (P : PauliString n)
    (hP : pauliSupport P ⊆ S)
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ) :
    pauliExpectation (productState S u v) P
      = (∑ a : ↥S → Bool, star (u a) * leftFactor S P u a)
          * ∑ b : ↥(complFinset S) → Bool, star (v b) * v b := by
  simp only [pauliExpectation]
  rw [show (∑ y : BitString n,
        star (productState S u v y) * pauliApply P (productState S u v) y)
      = ∑ y : BitString n,
          star (productState S u v y) * productState S (leftFactor S P u) v y from by
        rw [pauliApply_productState_of_support_left S P
          (pauliSupport_subset_iff.mp hP).1 (pauliSupport_subset_iff.mp hP).2 u v]]
  exact sum_star_productState S u (leftFactor S P u) v v

/-- **One-sided expectation, `Sᶜ` side.** -/
theorem pauliExpectation_productState_right (S : Finset (Fin n)) (Q : PauliString n)
    (hQ : pauliSupport Q ⊆ complFinset S)
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ) :
    pauliExpectation (productState S u v) Q
      = (∑ a : ↥S → Bool, star (u a) * u a)
          * ∑ b : ↥(complFinset S) → Bool, star (v b) * rightFactor S Q v b := by
  simp only [pauliExpectation]
  rw [show (∑ y : BitString n,
        star (productState S u v y) * pauliApply Q (productState S u v) y)
      = ∑ y : BitString n,
          star (productState S u v y) * productState S u (rightFactor S Q v) y from by
        rw [pauliApply_productState_of_support_right S Q
          (pauliSupport_subset_iff.mp hQ).1 (pauliSupport_subset_iff.mp hQ).2 u v]]
  exact sum_star_productState S u u v (rightFactor S Q v)

/-- The squared norm of a state is the cast of the sum of its one-point inner products. -/
theorem sum_star_mul_self_eq_normSq (ψ : State n) :
    (∑ x : BitString n, star (ψ x) * ψ x) = ((normSq ψ : ℝ) : ℂ) := by
  have hpt : ∀ x : BitString n, star (ψ x) * ψ x = ((Complex.normSq (ψ x) : ℝ) : ℂ) := by
    intro x
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  calc ∑ x : BitString n, star (ψ x) * ψ x
      = ∑ x : BitString n, ((Complex.normSq (ψ x) : ℝ) : ℂ) :=
        Finset.sum_congr rfl (fun x _ => hpt x)
    _ = ((∑ x : BitString n, Complex.normSq (ψ x) : ℝ) : ℂ) :=
        (Complex.ofReal_sum _ _).symm
    _ = ((normSq ψ : ℝ) : ℂ) := rfl

/-- **Unnormalised factorisation.**  The product of the two one-sided expectations
exceeds the expectation of the product by exactly the squared norm of `ψ`; this is the
missing factor in the statement without normalisation. -/
theorem pauliExpectation_productState_mul_unnormalized (S : Finset (Fin n))
    (P Q : PauliString n)
    (hP : pauliSupport P ⊆ S) (hQ : pauliSupport Q ⊆ complFinset S)
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ) :
    pauliExpectation (productState S u v) (pauliMul P Q)
        * ((∑ a : ↥S → Bool, star (u a) * u a)
            * ∑ b : ↥(complFinset S) → Bool, star (v b) * v b)
      = pauliExpectation (productState S u v) P
          * pauliExpectation (productState S u v) Q := by
  have hpq : pauliExpectation (productState S u v) (pauliMul P Q)
      = (∑ a : ↥S → Bool, star (u a) * leftFactor S P u a)
          * ∑ b : ↥(complFinset S) → Bool, star (v b) * rightFactor S Q v b := by
    simp only [pauliExpectation]
    rw [show (∑ y : BitString n,
          star (productState S u v y) * pauliApply (pauliMul P Q) (productState S u v) y)
        = ∑ y : BitString n,
            star (productState S u v y)
              * productState S (leftFactor S P u) (rightFactor S Q v) y from by
          rw [pauliApply_pauliMul_productState S P Q hP hQ u v]]
    exact sum_star_productState S u (leftFactor S P u) v (rightFactor S Q v)
  rw [hpq, pauliExpectation_productState_left S P hP u v,
    pauliExpectation_productState_right S Q hQ u v]
  ring

/-- **Factorisation of the Pauli expectation on a normalised pure product state.**
With the normalisation hypothesis stated as
`⟨u|u⟩ * ⟨v|v⟩ = 1` (equivalently `normSq ψ = 1`, see
`pauliExpectation_productState_mul_of_normSq`), the expectation of a product of two
opposite-side Pauli strings is the product of the two expectations. -/
theorem pauliExpectation_productState_mul (S : Finset (Fin n)) (P Q : PauliString n)
    (hP : pauliSupport P ⊆ S) (hQ : pauliSupport Q ⊆ complFinset S)
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ)
    (hnorm : (∑ a : ↥S → Bool, star (u a) * u a)
        * ∑ b : ↥(complFinset S) → Bool, star (v b) * v b = 1) :
    pauliExpectation (productState S u v) (pauliMul P Q)
      = pauliExpectation (productState S u v) P
          * pauliExpectation (productState S u v) Q := by
  have h := pauliExpectation_productState_mul_unnormalized S P Q hP hQ u v
  rwa [hnorm, mul_one] at h

/-- **The same statement with normalisation read as `normSq ψ = 1`.** -/
theorem pauliExpectation_productState_mul_of_normSq (S : Finset (Fin n))
    (P Q : PauliString n)
    (hP : pauliSupport P ⊆ S) (hQ : pauliSupport Q ⊆ complFinset S)
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ)
    (hnorm : normSq (productState S u v) = 1) :
    pauliExpectation (productState S u v) (pauliMul P Q)
      = pauliExpectation (productState S u v) P
          * pauliExpectation (productState S u v) Q := by
  refine pauliExpectation_productState_mul S P Q hP hQ u v ?_
  rw [← sum_star_productState S u u v v, sum_star_mul_self_eq_normSq, hnorm]
  norm_num

/-- **The same statement with separately normalised factors.**  This is the shape in
which product states usually arise (`u` and `v` are the normalised amplitudes of the
two sides). -/
theorem pauliExpectation_productState_mul_of_normalized_factors (S : Finset (Fin n))
    (P Q : PauliString n)
    (hP : pauliSupport P ⊆ S) (hQ : pauliSupport Q ⊆ complFinset S)
    (u : (↥S → Bool) → ℂ) (v : (↥(complFinset S) → Bool) → ℂ)
    (hu : (∑ a : ↥S → Bool, star (u a) * u a) = 1)
    (hv : (∑ b : ↥(complFinset S) → Bool, star (v b) * v b) = 1) :
    pauliExpectation (productState S u v) (pauliMul P Q)
      = pauliExpectation (productState S u v) P
          * pauliExpectation (productState S u v) Q := by
  refine pauliExpectation_productState_mul S P Q hP hQ u v ?_
  rw [hu, hv, one_mul]

end

end QuantumComplexityTheory.Shallow2DBoundary
