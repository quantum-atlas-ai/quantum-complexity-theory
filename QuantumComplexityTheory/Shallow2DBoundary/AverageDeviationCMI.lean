import QuantumComplexityTheory.Shallow2DBoundary.KLZeroRight
import QuantumComplexityTheory.Shallow2DBoundary.CMIConditionalKL

set_option autoImplicit false

/-!

# `L9.47`: the averaged multiplicative deviation bounds the CMI

This file formalizes inventory row `L9.47` (source document `P20-L3`, quoted in
`PAPER-STRUCTURED-v20.md` §9.26.2):

> **Lemma L9.47.** With `dev(a,b) = max_c |p(c|a,b)/p(c|b) - 1|`,
> `I(A : C | B) ≤ ∑_{a,b} p(a,b) · dev(a,b)`.

Both sides are the ones already set up for `L9.46`:

* `I(A : C | B)` is `classicalCMI p A B C` (`DeltaStar.lean`), which by
  `classicalCMI_eq_average_klDiv` of `CMIConditionalKL.lean` is the weighted sum
  `∑_{b,a} p(a,b) · D(p(·|a,b) ‖ p(·|b))` of conditional KL divergences;
* `dev(a,b)` is `deviation p A B C a b`, the supremum over `c` of
  `|condRatio a b c - 1|`, where `condRatio a b c` is the ratio
  `(p(abc)/p(ab)) / (p(bc)/p(b))` of the two conditional laws.

## The route

The proof is the one of the source: apply `L9.45` term by term to the conditional
KL divergences and note `log (1 + dev) ≤ dev`.

1. **Pointwise multiplicative bound** (`condRatio_le_one_add_deviation`).  If
   `p(b,c) > 0` then `p(b) > 0` (`marginal_pos_of_marginal_bc_pos`, because each
   mass of the `B ∪ C`-marginal is at most the `B`-marginal), so the second
   conditional law is positive and the ratio `condRatio` is the literal quotient
   `q c / q' c`.  Since `dev ≥ |condRatio - 1| ≥ condRatio - 1`, the ratio is at
   most `1 + dev`, hence `q c ≤ (1 + dev) · q' c` by `div_le_iff₀`.  If
   `p(b,c) = 0` then `p(a,b,c) = 0` as well
   (`marginal_union_eq_zero_of_bc`), so both sides are zero.
2. **Conditional KL bound** (`weighted_klDiv_le`).  For each `(a,b)` the
   conditional law `c ↦ p(abc)/p(ab)` is nonnegative and sums to `1`
   (`sum_marginal_glue3`: the `C`-fibre of the `A ∪ B ∪ C`-marginal sums to the
   `A ∪ B`-marginal at `(a,b)`), so
   `klDiv_le_delta_nonneg` gives `D(p(·|a,b) ‖ p(·|b)) ≤ dev(a,b)`; multiplying by
   the nonnegative weight `p(a,b)` gives
   `p(a,b) · D ≤ p(a,b) · dev(a,b)`.
3. **Summation** (`classicalCMI_le_sum_marginal_mul_deviation`).  Rewrite
   `classicalCMI` by `classicalCMI_eq_average_klDiv` and sum the previous step
   over `b` and `a`.

## Hypotheses and scope

The only hypothesis on `p` is pointwise nonnegativity `∀ z, 0 ≤ p z`; no
normalization is needed, because the conditional laws are expressed through
unnormalized marginals and the normalization cancels in the quotient
(`div_self` at a positive `(a,b)`-marginal).  The regions `A`, `B`, `C` must be
pairwise disjoint so that an assignment on `A ∪ B ∪ C` splits into `(a,b,c)`;
they need not cover all sites.

The "`+∞`" convention of the source — `p(c|b) = 0` while `p(c|ab) > 0` gives
`dev = +∞` — has no counterpart in `ℝ`.  Instead the file proves that the
situation cannot arise for a nonnegative `p`: the implication
`p(b,c) = 0 → p(a,b,c) = 0` is derived, not assumed
(`marginal_union_eq_zero_of_bc`).  Consequently `deviation` is always a finite
real and the bound holds verbatim.

Scope: only the bound `L9.47`.  Nothing here proves the conditional exponential
bound `P9.48`, the Birkhoff condition `P9.49`, or any decay statement about
`δ_*`; there is no claim of an independent evaluation.
-/


namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- The conditional ratio `p(c|a,b) / p(c|b)`, with the two conditional laws
written through the marginals as in `L9.46`. -/
def condRatio (p : Prob n) (A B C : Finset (Fin n))
    (a : ↥A → Bool) (b : ↥B → Bool) (c : ↥C → Bool) : ℝ :=
  (marginal p (A ∪ B ∪ C) (glue3 A B C a b c) / marginal p (A ∪ B) (combine A B a b)) /
    (marginal p (B ∪ C) (combine B C b c) / marginal p B b)

/-- Multiplicative deviation of the conditional law `p(·|a,b)` from `p(·|b)`. -/
def deviation (p : Prob n) (A B C : Finset (Fin n))
    (a : ↥A → Bool) (b : ↥B → Bool) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun c : ↥C → Bool => |condRatio p A B C a b c - 1|)

theorem abs_condRatio_sub_one_le_deviation (p : Prob n) (A B C : Finset (Fin n))
    (a : ↥A → Bool) (b : ↥B → Bool) (c : ↥C → Bool) :
    |condRatio p A B C a b c - 1| ≤ deviation p A B C a b := by
  unfold deviation
  exact Finset.le_sup' (f := fun c : ↥C → Bool => |condRatio p A B C a b c - 1|)
    (Finset.mem_univ c)

theorem deviation_nonneg (p : Prob n) (A B C : Finset (Fin n))
    (a : ↥A → Bool) (b : ↥B → Bool) : 0 ≤ deviation p A B C a b := by
  obtain ⟨c₀⟩ : Nonempty (↥C → Bool) := inferInstance
  exact le_trans (abs_nonneg _) (abs_condRatio_sub_one_le_deviation p A B C a b c₀)

/-! ### Combinatorial bookkeeping -/

theorem restrictT_combine {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (a : ↥A → Bool) (b : ↥B → Bool) :
    restrictT A B (combine A B a b) = a :=
  congrArg Prod.fst (restrict_combine hAB a b)

theorem restrictU_combine {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (a : ↥A → Bool) (b : ↥B → Bool) :
    restrictU A B (combine A B a b) = b :=
  congrArg Prod.snd (restrict_combine hAB a b)

theorem combine_inj {A B : Finset (Fin n)} (hAB : Disjoint A B)
    {a a' : ↥A → Bool} {b b' : ↥B → Bool}
    (h : combine A B a b = combine A B a' b') : a = a' ∧ b = b' := by
  constructor
  · rw [← restrictT_combine hAB a b, h, restrictT_combine hAB a' b']
  · rw [← restrictU_combine hAB a b, h, restrictU_combine hAB a' b']

/-- Splitting a sum over `A ∪ B ∪ C` by the `A ∪ B`-projection. -/
theorem sum_ite_projAB (p : Prob n) {A B C : Finset (Fin n)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (a : ↥A → Bool) (b : ↥B → Bool) :
    (∑ x : ↥(A ∪ B ∪ C) → Bool,
        if projAB A B C x = combine A B a b then marginal p (A ∪ B ∪ C) x else 0)
      = ∑ c : ↥C → Bool, marginal p (A ∪ B ∪ C) (glue3 A B C a b c) := by
  classical
  have key : ∀ a' : ↥A → Bool, ∀ b' : ↥B → Bool,
      (∑ c' : ↥C → Bool,
          if combine A B a' b' = combine A B a b then
            marginal p (A ∪ B ∪ C) (glue3 A B C a' b' c') else 0)
        = if a' = a ∧ b' = b then
            ∑ c : ↥C → Bool, marginal p (A ∪ B ∪ C) (glue3 A B C a b c) else 0 := by
    intro a' b'
    by_cases h : a' = a ∧ b' = b
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero (fun c' _ => ?_)
      split_ifs with hc
      · exact absurd ⟨(combine_inj hAB hc).1, (combine_inj hAB hc).2⟩ h
      · rfl
  calc (∑ x : ↥(A ∪ B ∪ C) → Bool,
        if projAB A B C x = combine A B a b then marginal p (A ∪ B ∪ C) x else 0)
      = ∑ a' : ↥A → Bool, ∑ b' : ↥B → Bool, ∑ c' : ↥C → Bool,
          (if combine A B a' b' = combine A B a b then
            marginal p (A ∪ B ∪ C) (glue3 A B C a' b' c') else 0) := by
        rw [← sum_glue3 A B C hAB hAC hBC]
        exact Finset.sum_congr rfl (fun x _ => by
          rw [combine_projAB A B C hAB x, glue3_proj A B C hAB hAC hBC x])
    _ = ∑ a' : ↥A → Bool, ∑ b' : ↥B → Bool,
          (if a' = a ∧ b' = b then
            ∑ c : ↥C → Bool, marginal p (A ∪ B ∪ C) (glue3 A B C a b c) else 0) :=
        Finset.sum_congr rfl (fun a' _ =>
          Finset.sum_congr rfl (fun b' _ => key a' b'))
    _ = ∑ c : ↥C → Bool, marginal p (A ∪ B ∪ C) (glue3 A B C a b c) := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'
            simp [hb']
          · intro hb
            exact absurd (Finset.mem_univ b) hb
        · intro a' _ ha'
          refine Finset.sum_eq_zero (fun b' _ => ?_)
          simp [ha']
        · intro ha
          exact absurd (Finset.mem_univ a) ha

/-- **The `C`-fibre of the `A ∪ B ∪ C`-marginal sums to the `A ∪ B`-marginal.** -/
theorem sum_marginal_glue3 (p : Prob n) {A B C : Finset (Fin n)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (a : ↥A → Bool) (b : ↥B → Bool) :
    ∑ c : ↥C → Bool, marginal p (A ∪ B ∪ C) (glue3 A B C a b c)
      = marginal p (A ∪ B) (combine A B a b) := by
  classical
  rw [← sum_ite_projAB p hAB hAC hBC a b]
  have h1 : (∑ x : ↥(A ∪ B ∪ C) → Bool,
        if projAB A B C x = combine A B a b then marginal p (A ∪ B ∪ C) x else 0)
      = ∑ x : ↥(A ∪ B ∪ C) → Bool,
          marginal p (A ∪ B ∪ C) x *
            (if projAB A B C x = combine A B a b then (1 : ℝ) else 0) := by
    exact Finset.sum_congr rfl (fun x _ => by split_ifs <;> simp)
  rw [h1, sum_marginal_mul p (A ∪ B ∪ C)
    (fun x => if projAB A B C x = combine A B a b then (1 : ℝ) else 0)]
  simp only [projAB_restrictBits]
  rw [← sum_marginal_mul p (A ∪ B)
    (fun y => if y = combine A B a b then (1 : ℝ) else 0)]
  rw [Finset.sum_eq_single (combine A B a b)]
  · simp
  · intro y _ hy
    simp [hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### Marginals of a glued string -/

theorem restrictBits_glueBits_eq (S : Finset (Fin n)) (x : ↥S → Bool)
    (e : ComplAssign S) : restrictBits S (glueBits S x e) = x := by
  funext q
  simp only [restrictBits, glueBits]
  rw [dite_eq_left q.2]

theorem restrictBits_glueBits_union_combine {B C : Finset (Fin n)}
    (b : ↥B → Bool) (c : ↥C → Bool) (e : ComplAssign (B ∪ C)) :
    restrictBits B (glueBits (B ∪ C) (combine B C b c) e) = b := by
  funext q
  simp only [restrictBits, glueBits, combine]
  rw [dite_eq_left (Finset.mem_union_left C q.2), dite_eq_left q.2]

/-- **`p(a,b,c) = 0` whenever `p(b,c) = 0`.**  Each summand of the larger marginal is
at most the `B ∪ C`-marginal of the same string, which is the given `(b,c)`. -/
theorem marginal_union_eq_zero_of_bc (p : Prob n) (hp : ∀ z, 0 ≤ p z)
    {A B C : Finset (Fin n)} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (a : ↥A → Bool) (b : ↥B → Bool) (c : ↥C → Bool)
    (h : marginal p (B ∪ C) (combine B C b c) = 0) :
    marginal p (A ∪ B ∪ C) (glue3 A B C a b c) = 0 := by
  classical
  rw [marginal_apply]
  refine Finset.sum_eq_zero (fun e _ => ?_)
  have hle := le_marginal_of_nonneg p hp (B ∪ C)
    (glueBits (A ∪ B ∪ C) (glue3 A B C a b c) e)
  have hres : restrictBits (B ∪ C) (glueBits (A ∪ B ∪ C) (glue3 A B C a b c) e)
      = combine B C b c := by
    rw [← projBC_restrictBits A B C, restrictBits_glueBits_eq,
      projBC_glue3 A B C hAB hAC hBC]
  rw [hres, h] at hle
  exact le_antisymm hle (hp _)

/-- **A positive `(b,c)`-marginal gives a positive `b`-marginal.** -/
theorem marginal_pos_of_marginal_bc_pos (p : Prob n) (hp : ∀ z, 0 ≤ p z)
    {B C : Finset (Fin n)} {b : ↥B → Bool} {c : ↥C → Bool}
    (h : 0 < marginal p (B ∪ C) (combine B C b c)) : 0 < marginal p B b := by
  classical
  have hex : ∃ e : ComplAssign (B ∪ C), 0 < p (glueBits (B ∪ C) (combine B C b c) e) := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have hle : marginal p (B ∪ C) (combine B C b c) ≤ 0 := by
      rw [marginal_apply]
      exact Finset.sum_nonpos (fun e _ => hcon e)
    linarith
  obtain ⟨e, he⟩ := hex
  have hle := le_marginal_of_nonneg p hp B (glueBits (B ∪ C) (combine B C b c) e)
  rw [restrictBits_glueBits_union_combine] at hle
  linarith

/-! ### The multiplicative deviation bounds the conditional KL -/

/-- **Pointwise multiplicative bound.**  The conditional law `p(·|a,b)` is within
the multiplicative factor `1 + dev(a,b)` of `p(·|b)`, where `dev` is the
deviation.  No positivity of the `(a,b)`-marginal is needed: the two zero cases
`p(b,c) = 0` and `p(a,b) = 0` are absorbed by the conventions `x / 0 = 0`. -/
theorem condRatio_le_one_add_deviation (p : Prob n) (hp : ∀ z, 0 ≤ p z)
    {A B C : Finset (Fin n)} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (a : ↥A → Bool) (b : ↥B → Bool) (c : ↥C → Bool) :
    (marginal p (A ∪ B ∪ C) (glue3 A B C a b c) / marginal p (A ∪ B) (combine A B a b))
      ≤ (1 + deviation p A B C a b) *
          (marginal p (B ∪ C) (combine B C b c) / marginal p B b) := by
  classical
  by_cases hbc : marginal p (B ∪ C) (combine B C b c) = 0
  · rw [marginal_union_eq_zero_of_bc p hp hAB hAC hBC a b c hbc, hbc]
    simp
  · have hbcpos : 0 < marginal p (B ∪ C) (combine B C b c) :=
      lt_of_le_of_ne (marginal_nonneg p hp _ _) (Ne.symm hbc)
    have hmBpos : 0 < marginal p B b := marginal_pos_of_marginal_bc_pos p hp hbcpos
    have hq'pos : 0 < marginal p (B ∪ C) (combine B C b c) / marginal p B b :=
      div_pos hbcpos hmBpos
    have hratio : (marginal p (A ∪ B ∪ C) (glue3 A B C a b c) /
          marginal p (A ∪ B) (combine A B a b)) /
        (marginal p (B ∪ C) (combine B C b c) / marginal p B b)
          ≤ 1 + deviation p A B C a b := by
      have h1 := abs_condRatio_sub_one_le_deviation p A B C a b c
      have h2 : condRatio p A B C a b c - 1 ≤ |condRatio p A B C a b c - 1| := le_abs_self _
      have h3 : condRatio p A B C a b c ≤ 1 + deviation p A B C a b := by linarith
      simpa only [condRatio] using h3
    exact (div_le_iff₀ hq'pos).mp hratio

/-- **The weighted conditional KL is bounded by the deviation.** -/
theorem weighted_klDiv_le (p : Prob n) (hp : ∀ z, 0 ≤ p z)
    {A B C : Finset (Fin n)} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (a : ↥A → Bool) (b : ↥B → Bool) :
    marginal p (A ∪ B) (combine A B a b) *
      klDiv
        (fun c : ↥C → Bool =>
          marginal p (A ∪ B ∪ C) (glue3 A B C a b c) / marginal p (A ∪ B) (combine A B a b))
        (fun c : ↥C → Bool => marginal p (B ∪ C) (combine B C b c) / marginal p B b)
      ≤ marginal p (A ∪ B) (combine A B a b) * deviation p A B C a b := by
  classical
  by_cases hmAB : marginal p (A ∪ B) (combine A B a b) = 0
  · rw [hmAB, zero_mul, zero_mul]
  · have hmABpos : 0 < marginal p (A ∪ B) (combine A B a b) :=
      lt_of_le_of_ne (marginal_nonneg p hp _ _) (Ne.symm hmAB)
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hmABpos)
    have hsum : (∑ c : ↥C → Bool,
        marginal p (A ∪ B ∪ C) (glue3 A B C a b c) / marginal p (A ∪ B) (combine A B a b))
        = 1 := by
      rw [Finset.sum_congr rfl (fun c _ => div_eq_mul_inv _ _), ← Finset.sum_mul,
        sum_marginal_glue3 p hAB hAC hBC a b]
      exact mul_inv_cancel₀ (ne_of_gt hmABpos)
    exact klDiv_le_delta_nonneg (deviation_nonneg p A B C a b)
      (fun c => div_nonneg (marginal_nonneg p hp _ _) (le_of_lt hmABpos))
      (fun c => div_nonneg (marginal_nonneg p hp _ _) (marginal_nonneg p hp _ _))
      (fun c => condRatio_le_one_add_deviation p hp hAB hAC hBC a b c) hsum

/-- **`L9.47`: the averaged deviation bounds the CMI.**

For a nonnegative distribution `p` and pairwise disjoint regions `A`, `B`, `C`,

`I(A : C | B) ≤ ∑_{a,b} p(a,b) · dev(a,b)`,

where `dev(a,b) = sup_c |p(c|a,b)/p(c|b) - 1|` and `p(a,b)` is the `A ∪ B`-marginal
at `(a,b)`.  No normalization of `p` is used. -/
theorem classicalCMI_le_sum_marginal_mul_deviation (p : Prob n) (hp : ∀ z, 0 ≤ p z)
    {A B C : Finset (Fin n)} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) :
    classicalCMI p A B C
      ≤ ∑ b : ↥B → Bool, ∑ a : ↥A → Bool,
          marginal p (A ∪ B) (combine A B a b) * deviation p A B C a b := by
  rw [classicalCMI_eq_average_klDiv p hp hAB hAC hBC]
  exact Finset.sum_le_sum (fun b _ =>
    Finset.sum_le_sum (fun a _ => weighted_klDiv_le p hp hAB hAC hBC a b))

end

end QuantumComplexityTheory.Shallow2DBoundary
