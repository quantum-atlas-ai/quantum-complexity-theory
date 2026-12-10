import QuantumComplexityTheory.Shallow2DBoundary.MarginalEntropy
import QuantumComplexityTheory.Shallow2DBoundary.MultiplicativeToKL
import QuantumComplexityTheory.Shallow2DBoundary.PiSplit

set_option autoImplicit false

/-!

# Splitting an assignment of a three-region union into `(a, b, c)`

This file supplies the combinatorial half of inventory row `L9.46` (source
`P20-L2`): an assignment on `A ∪ B ∪ C` is the same thing as a triple of
assignments on `A`, on `B` and on `C`, and a sum over the union splits into three
nested sums.  The building blocks are the disjoint-union splits `combine` and
`restrictT`/`restrictU` of `PiSplit.lean`.

* `glue3 a b c` glues a triple of assignments into an assignment on `A ∪ B ∪ C`;
* `projA`, `projB`, `projC`, `projAB`, `projBC` read the pieces off an assignment
  on `A ∪ B ∪ C` (the last two on the unions `A ∪ B` and `B ∪ C`);
* `sum_glue3` is the sum-splitting lemma
  `∑ x, f (projA x) (projB x) (projC x) = ∑ a, ∑ b, ∑ c, f a b c`;
* `combine_projAB` and `combine_projBC` identify the restrictions with the
  `PiSplit` gluing of the projections, and `restrictBits_glueBits_union` relates
  the restriction of a full bit string, glued on `A ∪ B ∪ C`, to `projAB`.

The analytic half — the pointwise logarithm identity and the expansion of the
conditional KL as a triple sum — is the second part of the file, culminating in
`average_klDiv_eq_sum_weight`: the weighted average of the conditional KL
divergences equals a single sum over full bit strings of `p z` times the
logarithm of the product-of-marginals ratio `cmiWeight`.

Scope: the combinatorial splitting and the KL expansion only.  The comparison
with `classicalCMI` itself is in `CMIConditionalKL.lean`; nothing here claims
`L9.47`, `P9.48`, `P9.49`, or any part of the shallow-2d problem.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-! ### 1. Gluing and projecting assignments on the three regions -/

section Combinatorics

variable (A B C : Finset (Fin n))

/-- **Glue a triple of assignments.**  On a site of `A ∪ B ∪ C` in `A` the value
is read from `a`, on a site in `B` from `b`, and otherwise from `c` (the remaining
sites lie in `C`; no disjointness of `A`, `B`, `C` is needed for the definition,
only for the round trips below). -/
def glue3 (a : ↥A → Bool) (b : ↥B → Bool) (c : ↥C → Bool) : ↥(A ∪ B ∪ C) → Bool :=
  fun q =>
    if hA : (q : Fin n) ∈ A then a ⟨q.1, hA⟩
    else if hB : (q : Fin n) ∈ B then b ⟨q.1, hB⟩
    else
      c ⟨q.1, by
        have hq : (q : Fin n) ∈ A ∪ B ∨ (q : Fin n) ∈ C := Finset.mem_union.mp q.2
        refine hq.resolve_left ?_
        intro hAB
        rcases Finset.mem_union.mp hAB with h | h
        · exact hA h
        · exact hB h⟩

/-- **Read the `A`-piece.** -/
def projA (x : ↥(A ∪ B ∪ C) → Bool) : ↥A → Bool :=
  fun q => x ⟨q.1, Finset.mem_union_left C (Finset.mem_union_left B q.2)⟩

/-- **Read the `B`-piece.** -/
def projB (x : ↥(A ∪ B ∪ C) → Bool) : ↥B → Bool :=
  fun q => x ⟨q.1, Finset.mem_union_left C (Finset.mem_union_right A q.2)⟩

/-- **Read the `C`-piece.** -/
def projC (x : ↥(A ∪ B ∪ C) → Bool) : ↥C → Bool :=
  fun q => x ⟨q.1, Finset.mem_union_right (A ∪ B) q.2⟩

/-- **Read the `A ∪ B`-piece.** -/
def projAB (x : ↥(A ∪ B ∪ C) → Bool) : ↥(A ∪ B) → Bool :=
  fun q => x ⟨q.1, Finset.mem_union_left C q.2⟩

/-- **Read the `B ∪ C`-piece.** -/
def projBC (x : ↥(A ∪ B ∪ C) → Bool) : ↥(B ∪ C) → Bool :=
  fun q =>
    if hB : (q : Fin n) ∈ B then
      x ⟨q.1, Finset.mem_union_left C (Finset.mem_union_right A hB)⟩
    else
      x ⟨q.1, Finset.mem_union_right (A ∪ B) ((Finset.mem_union.mp q.2).resolve_left hB)⟩

/-! ### 2. The round trips -/

/-- The `A`-piece of a glued triple is `a`. -/
theorem projA_glue3 (a : ↥A → Bool) (b : ↥B → Bool) (c : ↥C → Bool) :
    projA A B C (glue3 A B C a b c) = a := by
  funext q
  simp only [projA, glue3]
  rw [dite_eq_left q.2]

/-- The `B`-piece of a glued triple is `b` (disjointness of `A` and `B`). -/
theorem projB_glue3 (hAB : Disjoint A B) (a : ↥A → Bool) (b : ↥B → Bool)
    (c : ↥C → Bool) : projB A B C (glue3 A B C a b c) = b := by
  funext q
  simp only [projB, glue3]
  rw [dite_eq_right (fun h => Finset.disjoint_left.mp hAB h q.2), dite_eq_left q.2]

/-- The `C`-piece of a glued triple is `c` (disjointness of `A` and `C` and of `B`
and `C`). -/
theorem projC_glue3 (hAC : Disjoint A C) (hBC : Disjoint B C) (a : ↥A → Bool)
    (b : ↥B → Bool) (c : ↥C → Bool) : projC A B C (glue3 A B C a b c) = c := by
  funext q
  simp only [projC, glue3]
  have hqA : (q : Fin n) ∉ A := fun h => Finset.disjoint_left.mp hAC h q.2
  have hqB : (q : Fin n) ∉ B := fun h => Finset.disjoint_left.mp hBC h q.2
  rw [dite_eq_right hqA, dite_eq_right hqB]

/-- The `A ∪ B`-piece of a glued triple is `combine A B a b`. -/
theorem projAB_glue3 (_hAB : Disjoint A B)
    (a : ↥A → Bool) (b : ↥B → Bool) (c : ↥C → Bool) :
    projAB A B C (glue3 A B C a b c) = combine A B a b := by
  funext q
  simp only [projAB, glue3, combine]
  by_cases hA : (q : Fin n) ∈ A
  · rw [dite_eq_left hA, dite_eq_left hA]
  · rw [dite_eq_right hA, dite_eq_right hA]
    have hB : (q : Fin n) ∈ B := (Finset.mem_union.mp q.2).resolve_left hA
    rw [dite_eq_left hB]

/-- The `B ∪ C`-piece of a glued triple is `combine B C b c`. -/
theorem projBC_glue3 (hAB : Disjoint A B) (hAC : Disjoint A C) (_hBC : Disjoint B C)
    (a : ↥A → Bool) (b : ↥B → Bool) (c : ↥C → Bool) :
    projBC A B C (glue3 A B C a b c) = combine B C b c := by
  funext q
  have hqA : (q : Fin n) ∉ A := by
    intro h
    rcases Finset.mem_union.mp q.2 with hqB | hqC
    · exact Finset.disjoint_left.mp hAB h hqB
    · exact Finset.disjoint_left.mp hAC h hqC
  simp only [projBC, glue3, combine, dite_eq_right hqA]
  split_ifs <;> rfl

/-- **Gluing the three projections recovers the assignment.** -/
theorem glue3_proj (_hAB : Disjoint A B) (_hAC : Disjoint A C) (_hBC : Disjoint B C)
    (x : ↥(A ∪ B ∪ C) → Bool) :
    glue3 A B C (projA A B C x) (projB A B C x) (projC A B C x) = x := by
  funext q
  simp only [glue3, projA, projB, projC]
  by_cases hA : (q : Fin n) ∈ A
  · rw [dite_eq_left hA]
  · rw [dite_eq_right hA]
    by_cases hB : (q : Fin n) ∈ B
    · rw [dite_eq_left hB]
    · rw [dite_eq_right hB]

/-- **The `A ∪ B`-piece of an assignment is the `PiSplit` gluing of the `A`- and
`B`-pieces.** -/
theorem combine_projAB (_hAB : Disjoint A B) (x : ↥(A ∪ B ∪ C) → Bool) :
    combine A B (projA A B C x) (projB A B C x) = projAB A B C x := by
  funext q
  simp only [combine, projA, projB, projAB]
  split_ifs <;> rfl

/-- **The `B ∪ C`-piece of an assignment is the `PiSplit` gluing of the `B`- and
`C`-pieces.** -/
theorem combine_projBC (_hBC : Disjoint B C) (_hAB : Disjoint A B)
    (x : ↥(A ∪ B ∪ C) → Bool) :
    combine B C (projB A B C x) (projC A B C x) = projBC A B C x := by
  funext q
  simp only [combine, projB, projC, projBC]

/-- **The three-region assignment space is a product.** -/
def tripleEquiv (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (↥(A ∪ B ∪ C) → Bool) ≃ ((↥A → Bool) × (↥B → Bool) × (↥C → Bool)) where
  toFun x := (projA A B C x, projB A B C x, projC A B C x)
  invFun p := glue3 A B C p.1 p.2.1 p.2.2
  left_inv x := glue3_proj A B C hAB hAC hBC x
  right_inv p := by
    obtain ⟨a, b, c⟩ := p
    simp only [projA_glue3, projB_glue3 A B C hAB a b c, projC_glue3 A B C hAC hBC a b c]

/-- **Splitting a sum over `A ∪ B ∪ C` into three nested sums.** -/
theorem sum_glue3 {M : Type*} [AddCommMonoid M]
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (f : (↥A → Bool) → (↥B → Bool) → (↥C → Bool) → M) :
    (∑ x : ↥(A ∪ B ∪ C) → Bool, f (projA A B C x) (projB A B C x) (projC A B C x))
      = ∑ a : ↥A → Bool, ∑ b : ↥B → Bool, ∑ c : ↥C → Bool, f a b c := by
  classical
  calc (∑ x : ↥(A ∪ B ∪ C) → Bool,
        f (projA A B C x) (projB A B C x) (projC A B C x))
      = ∑ p : (↥A → Bool) × (↥B → Bool) × (↥C → Bool), f p.1 p.2.1 p.2.2 :=
        Fintype.sum_equiv (tripleEquiv A B C hAB hAC hBC) _ _ (fun x => rfl)
    _ = ∑ a : ↥A → Bool, ∑ q : (↥B → Bool) × (↥C → Bool), f a q.1 q.2 :=
        Fintype.sum_prod_type (f := fun p : (↥A → Bool) × (↥B → Bool) × (↥C → Bool) =>
          f p.1 p.2.1 p.2.2)
    _ = ∑ a : ↥A → Bool, ∑ b : ↥B → Bool, ∑ c : ↥C → Bool, f a b c := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        exact Fintype.sum_prod_type
          (f := fun q : (↥B → Bool) × (↥C → Bool) => f a q.1 q.2)

/-- **The restriction of a string glued on `A ∪ B ∪ C` is `projAB`.** -/
theorem restrictBits_glueBits_union (x : ↥(A ∪ B ∪ C) → Bool)
    (e : ComplAssign (A ∪ B ∪ C)) :
    restrictBits (A ∪ B) (glueBits (A ∪ B ∪ C) x e) = projAB A B C x := by
  funext q
  simp only [restrictBits, glueBits, projAB]
  rw [dite_eq_left (Finset.mem_union_left C q.2)]

/-- The `B`-piece of the restriction of a full string is the restriction to `B`. -/
theorem projB_restrictBits (z : BitString n) :
    projB A B C (restrictBits (A ∪ B ∪ C) z) = restrictBits B z := by
  funext q
  simp only [projB, restrictBits]

/-- The `A ∪ B`-piece of the restriction of a full string is the restriction to
`A ∪ B`. -/
theorem projAB_restrictBits (z : BitString n) :
    projAB A B C (restrictBits (A ∪ B ∪ C) z) = restrictBits (A ∪ B) z := by
  funext q
  simp only [projAB, restrictBits]

/-- The `B ∪ C`-piece of the restriction of a full string is the restriction to
`B ∪ C`. -/
theorem projBC_restrictBits (z : BitString n) :
    projBC A B C (restrictBits (A ∪ B ∪ C) z) = restrictBits (B ∪ C) z := by
  funext q
  simp only [projBC, restrictBits]
  split_ifs <;> rfl

end Combinatorics

/-! ### 3a. The zero case of the marginal of `A ∪ B` -/

/-- **If the `A ∪ B`-marginal vanishes, so does the `A ∪ B ∪ C`-marginal at the
same assignment.**  Each summand of the larger marginal is a mass `p z` that is at
most the `A ∪ B`-marginal at the restriction of `z`, which is the given
`A ∪ B`-assignment, hence zero. -/
theorem marginal_union_eq_zero_of (p : Prob n) (hp : ∀ z, 0 ≤ p z)
    {A B C : Finset (Fin n)} (x : ↥(A ∪ B ∪ C) → Bool)
    (hx : marginal p (A ∪ B) (projAB A B C x) = 0) :
    marginal p (A ∪ B ∪ C) x = 0 := by
  classical
  rw [marginal_apply]
  refine Finset.sum_eq_zero (fun e _ => ?_)
  have h1 := le_marginal_of_nonneg p hp (A ∪ B) (glueBits (A ∪ B ∪ C) x e)
  rw [restrictBits_glueBits_union A B C x e, hx] at h1
  exact le_antisymm h1 (hp _)

/-! ### 4. The pointwise logarithm of the marginal products -/

section Analytic

variable (p : Prob n) (A B C : Finset (Fin n))

/-- **The log-ratio attached to an assignment of the three regions.**

`log (p(ABC) · p(B) / (p(AB) · p(BC)))`, where each `p(·)` is the appropriate
marginal of `p`, evaluated at the projections of `x` onto the region.  Both sides
of the `L9.46` identity are sums of this weight: the entropy side through
`regionEntropy_eq_neg_sum`, the KL side through `average_klDiv_eq_sum_weight`. -/
def cmiWeight (x : ↥(A ∪ B ∪ C) → Bool) : ℝ :=
  Real.log (marginal p (A ∪ B ∪ C) x * marginal p B (projB A B C x) /
    (marginal p (A ∪ B) (projAB A B C x) * marginal p (B ∪ C) (projBC A B C x)))

/-- **One term of the conditional-KL expansion.**  The weight
`marginal p (A ∪ B)` at `(a,b)` times the summand of the KL divergence between the
conditional laws `p(·|a,b)` and `p(·|b)` at `c`. -/
def klTerm (a : ↥A → Bool) (b : ↥B → Bool) (c : ↥C → Bool) : ℝ :=
  marginal p (A ∪ B) (combine A B a b) *
    ((marginal p (A ∪ B ∪ C) (glue3 A B C a b c) / marginal p (A ∪ B) (combine A B a b)) *
      Real.log ((marginal p (A ∪ B ∪ C) (glue3 A B C a b c) /
            marginal p (A ∪ B) (combine A B a b)) /
          (marginal p (B ∪ C) (combine B C b c) / marginal p B b)))

/-- **The totalized-division identity for a ratio of ratios.**
`(a / b) / (c / d) = a * d / (b * c)` for all reals, including zeros: if any of
`b`, `c`, `d` vanishes both sides are `0` by Mathlib's `x / 0 = 0`. -/
theorem div_div_div_eq (a b c d : ℝ) : (a / b) / (c / d) = a * d / (b * c) := by
  by_cases hb : b = 0
  · simp [hb]
  by_cases hc : c = 0
  · simp [hc]
  by_cases hd : d = 0
  · simp [hd]
  field_simp

/-- **Cancelling a factor that vanishes only when the numerator does.**
If `b = 0` forces `s = 0`, then `b * (s / b) = s`. -/
theorem mul_div_self_of_eq_zero {b s : ℝ} (h : b = 0 → s = 0) : b * (s / b) = s := by
  by_cases hb : b = 0
  · rw [hb, h hb]
    simp
  · field_simp

/-- **The expansion of the KL summand.**  The weight `p(a,b)` times the KL
divergence between `p(·|a,b)` and `p(·|b)` is the sum over `c` of the terms
`klTerm`. -/
theorem klDiv_expand (_hp : ∀ z, 0 ≤ p z) (a : ↥A → Bool) (b : ↥B → Bool) :
    marginal p (A ∪ B) (combine A B a b) *
      klDiv
        (fun c : ↥C → Bool =>
          marginal p (A ∪ B ∪ C) (glue3 A B C a b c) / marginal p (A ∪ B) (combine A B a b))
        (fun c : ↥C → Bool => marginal p (B ∪ C) (combine B C b c) / marginal p B b)
      = ∑ c : ↥C → Bool, klTerm p A B C a b c := by
  unfold klDiv klTerm
  rw [Finset.mul_sum]

/-- **The averaged conditional KL is a single sum of the log-weights.**

`∑_{b,a} p(a,b) D(p(·|a,b) ‖ p(·|b)) = ∑_z p z · cmiWeight (z|_{A∪B∪C})`.

The proof expands each KL into the triple sum of `klTerm`, splits the sum over the
three regions with `sum_glue3`, and identifies the pointwise summand with
`p(ABC) · cmiWeight` using `glue3_proj`, `combine_projAB`, `combine_projBC`,
`div_div_div_eq` and the cancellation `mul_div_self_of_eq_zero` (whose hypothesis
is `marginal_union_eq_zero_of`). -/
theorem average_klDiv_eq_sum_weight (hp : ∀ z, 0 ≤ p z)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (∑ b : ↥B → Bool, ∑ a : ↥A → Bool,
        marginal p (A ∪ B) (combine A B a b) *
          klDiv
            (fun c : ↥C → Bool =>
              marginal p (A ∪ B ∪ C) (glue3 A B C a b c) /
                marginal p (A ∪ B) (combine A B a b))
            (fun c : ↥C → Bool => marginal p (B ∪ C) (combine B C b c) / marginal p B b))
      = ∑ z : BitString n, p z * cmiWeight p A B C (restrictBits (A ∪ B ∪ C) z) := by
  classical
  have h1 : (∑ b : ↥B → Bool, ∑ a : ↥A → Bool,
        marginal p (A ∪ B) (combine A B a b) *
          klDiv
            (fun c : ↥C → Bool =>
              marginal p (A ∪ B ∪ C) (glue3 A B C a b c) /
                marginal p (A ∪ B) (combine A B a b))
            (fun c : ↥C → Bool => marginal p (B ∪ C) (combine B C b c) / marginal p B b))
      = ∑ b : ↥B → Bool, ∑ a : ↥A → Bool, ∑ c : ↥C → Bool, klTerm p A B C a b c := by
    refine Finset.sum_congr rfl (fun b _ => ?_)
    refine Finset.sum_congr rfl (fun a _ => ?_)
    exact klDiv_expand p A B C hp a b
  rw [h1]
  conv_lhs => rw [Finset.sum_comm]
  rw [← sum_glue3 A B C hAB hAC hBC (f := klTerm p A B C)]
  rw [← sum_marginal_mul p (A ∪ B ∪ C) (cmiWeight p A B C)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hS : glue3 A B C (projA A B C x) (projB A B C x) (projC A B C x) = x :=
    glue3_proj A B C hAB hAC hBC x
  have hABx : combine A B (projA A B C x) (projB A B C x) = projAB A B C x :=
    combine_projAB A B C hAB x
  have hBCx : combine B C (projB A B C x) (projC A B C x) = projBC A B C x :=
    combine_projBC A B C hBC hAB x
  have hz : marginal p (A ∪ B) (projAB A B C x) = 0 → marginal p (A ∪ B ∪ C) x = 0 :=
    marginal_union_eq_zero_of p hp x
  simp only [klTerm, hS, hABx, hBCx, cmiWeight, div_div_div_eq]
  rw [← mul_assoc, mul_div_self_of_eq_zero hz]

end Analytic


end

end QuantumComplexityTheory.Shallow2DBoundary
