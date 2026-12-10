/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Pi

set_option autoImplicit false

/-!

# shallow-2d formalization: F₂ characters, orthogonality and the rank of the character matrix

This file is **infrastructure** for the graph-state / stabilizer line.  It isolates the
elementary character theory of the elementary abelian group `ι → ZMod 2`, without touching
graph states.  Over `ι → ZMod 2` we

* §1 define the bilinear form `f2Dot c b = ∑ i, c i * b i` and the character
  `f2Char c b = (-1) ^ (f2Dot c b).val`, and record its algebraic properties
  (`f2Dot_add_left`, `f2Dot_add_right`, `f2Char_add_left`, `f2Char_add_right`,
  `f2Char_zero_left`, `f2Char_zero_right`, `f2Char_single_eq_neg_one`);
* §2 prove the orthogonality relation
  `∑ b, f2Char c b * f2Char d b = if c = d then card (ι → ZMod 2) else 0`;
* §3 define the character matrix `charMatrix A b k = f2Char (A k) b` of a family
  `A : κ → (ι → ZMod 2)` and prove
  `(charMatrix A).rank = (Finset.univ.image A).card`, i.e. the rank equals the size of
  the image of `A`.

Every statement that enumerates `ι → ZMod 2` (`∑ b, …`, `Finset.univ.image A`, …) carries
the classical hypothesis `[DecidableEq ι]`, which `Mathlib` needs in order to build the
`Fintype` instance of the function type `ι → ZMod 2`.  This is a Lean-side requirement only:
the underlying mathematics is unchanged, and in a classical context the instance is free.

Boundary: this is pure linear algebra over `ℂ`.  It does **not** connect to graph states,
stabilizer groups, the Pauli basis, `t_×`, or any cut-rank / entropy estimate, and it does
not claim any inventory row.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-! ## 1. The F₂ bilinear form and its characters -/

/-- The `F₂`-valued bilinear form `c · b = ∑ i, c i * b i` on `ι → ZMod 2`. -/
def f2Dot (c b : ι → ZMod 2) : ZMod 2 := ∑ i, c i * b i

/-- The `F₂` character `b ↦ (-1) ^ (c · b)` with values in `ℂ`. -/
def f2Char (c b : ι → ZMod 2) : ℂ := (-1 : ℂ) ^ (f2Dot c b).val

@[simp] lemma f2Dot_zero_left (b : ι → ZMod 2) : f2Dot 0 b = 0 := by
  simp [f2Dot]

@[simp] lemma f2Dot_zero_right (c : ι → ZMod 2) : f2Dot c 0 = 0 := by
  simp [f2Dot]

lemma f2Dot_add_left (c d b : ι → ZMod 2) :
    f2Dot (c + d) b = f2Dot c b + f2Dot d b := by
  simp [f2Dot, add_mul, Finset.sum_add_distrib]

lemma f2Dot_add_right (c b b' : ι → ZMod 2) :
    f2Dot c (b + b') = f2Dot c b + f2Dot c b' := by
  simp [f2Dot, mul_add, Finset.sum_add_distrib]

lemma f2Dot_single [DecidableEq ι] (c : ι → ZMod 2) (j : ι) :
    f2Dot c (Pi.single j (1 : ZMod 2)) = c j := by
  simp [f2Dot, Pi.single_apply]

/-- In `ZMod 2` every element is of order two. -/
lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  have h : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  calc x + x = 2 * x := by ring
    _ = 0 := by rw [h, zero_mul]

/-- In `ZMod 2` every element is its own negative. -/
lemma zmod2_neg_eq_self (x : ZMod 2) : -x = x := by
  rw [neg_eq_iff_add_eq_zero]
  exact zmod2_add_self x

/-- In `ZMod 2`, `x + y = 0` iff `x = y`. -/
lemma zmod2_add_eq_zero_iff {x y : ZMod 2} : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have h' : x = -y := eq_neg_of_add_eq_zero_left h
    rw [h', zmod2_neg_eq_self]
  · intro h
    subst h
    exact zmod2_add_self x

/-- A nonzero element of `ZMod 2` has `val = 1`. -/
lemma zmod2_val_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x.val = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  have hne : x.val ≠ 0 := fun h0 => hx ((ZMod.val_eq_zero x).mp h0)
  omega

/-- `(-1) ^ k` only depends on `k` modulo `2`. -/
lemma neg_one_pow_mod_two (k : ℕ) : (-1 : ℂ) ^ k = (-1 : ℂ) ^ (k % 2) := by
  conv_lhs => rw [← Nat.mod_add_div k 2]
  rw [pow_add, pow_mul]
  norm_num

/-- Multiplicativity of `(-1) ^ (·).val` on `ZMod 2`. -/
lemma neg_one_pow_val_add (x y : ZMod 2) :
    (-1 : ℂ) ^ (x + y).val = (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val := by
  rw [ZMod.val_add, ← neg_one_pow_mod_two (x.val + y.val), ← pow_add]

@[simp] lemma f2Char_zero_left (b : ι → ZMod 2) : f2Char 0 b = 1 := by
  simp [f2Char]

@[simp] lemma f2Char_zero_right (c : ι → ZMod 2) : f2Char c 0 = 1 := by
  simp [f2Char]

/-- Additivity in the first argument is multiplicativity of the character. -/
lemma f2Char_add_left (c d b : ι → ZMod 2) :
    f2Char (c + d) b = f2Char c b * f2Char d b := by
  unfold f2Char
  rw [f2Dot_add_left, neg_one_pow_val_add]

/-- Additivity in the second argument is multiplicativity of the character. -/
lemma f2Char_add_right (c b b' : ι → ZMod 2) :
    f2Char c (b + b') = f2Char c b * f2Char c b' := by
  unfold f2Char
  rw [f2Dot_add_right, neg_one_pow_val_add]

/-- On a coordinate vector, a nontrivial character takes the value `-1`. -/
lemma f2Char_single_eq_neg_one [DecidableEq ι] {c : ι → ZMod 2} {j : ι} (hj : c j ≠ 0) :
    f2Char c (Pi.single j (1 : ZMod 2)) = -1 := by
  unfold f2Char
  rw [f2Dot_single, zmod2_val_eq_one_of_ne_zero hj, pow_one]

/-! ## 2. Orthogonality of the characters -/

/-- A nontrivial character sums to zero. -/
lemma sum_f2Char_eq_zero_of_ne_zero [DecidableEq ι] (c : ι → ZMod 2) (hc : c ≠ 0) :
    ∑ b, f2Char c b = 0 := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
  have hj' : c j ≠ 0 := by simpa using hj
  set e : ι → ZMod 2 := Pi.single j 1 with he
  have hshift : ∀ b, f2Char c (b + e) = -f2Char c b := by
    intro b
    rw [f2Char_add_right, f2Char_single_eq_neg_one hj', mul_neg, mul_one]
  have h1 : ∑ b, f2Char c (b + e) = ∑ b, f2Char c b :=
    Fintype.sum_equiv (Equiv.addRight e) (fun b => f2Char c (b + e))
      (fun b => f2Char c b) (fun b => rfl)
  have h2 : ∑ b, f2Char c (b + e) = -∑ b, f2Char c b := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun b _ => hshift b)
  have h3 : -∑ b, f2Char c b = ∑ b, f2Char c b := by rw [← h2, h1]
  have h4 : (2 : ℂ) * (∑ b, f2Char c b) = 0 := by
    rw [two_mul]
    nth_rewrite 2 [← h3]
    rw [add_neg_cancel]
  exact (mul_eq_zero.mp h4).resolve_left (by norm_num)

/-- Orthogonality of the F₂ characters: the pairing of two characters is the cardinality
of the group when the characters agree and `0` otherwise. -/
theorem sum_f2Char_mul [DecidableEq ι] (c d : ι → ZMod 2) :
    ∑ b, f2Char c b * f2Char d b =
      if c = d then (Fintype.card (ι → ZMod 2) : ℂ) else 0 := by
  classical
  have hterm : ∀ b, f2Char c b * f2Char d b = f2Char (c + d) b :=
    fun b => (f2Char_add_left c d b).symm
  simp_rw [hterm]
  by_cases hcd : c = d
  · subst hcd
    have hcc : c + c = 0 := by
      funext i
      exact zmod2_add_self (c i)
    rw [hcc, ite_eq_left rfl]
    simp only [f2Char_zero_left, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hcd]
    refine sum_f2Char_eq_zero_of_ne_zero (c + d) ?_
    intro h0
    apply hcd
    funext i
    exact zmod2_add_eq_zero_iff.mp (congrFun h0 i)

/-! ## 3. The rank of the character matrix -/

/-- The character matrix of a family `A : κ → (ι → ZMod 2)`, with rows indexed by the
group elements `b` and columns by `κ`. -/
def charMatrix {κ : Type*} (A : κ → (ι → ZMod 2)) :
    Matrix (ι → ZMod 2) κ ℂ :=
  fun b k => f2Char (A k) b

/-- Distinct F₂ characters are linearly independent. -/
lemma linearIndependent_charFamily (s : Finset (ι → ZMod 2)) :
    LinearIndependent ℂ
      (fun (c : ↥(s : Set (ι → ZMod 2))) => fun (b : ι → ZMod 2) =>
        f2Char (c : ι → ZMod 2) b) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg c
  have hb : ∀ b : ι → ZMod 2, ∑ d, g d * f2Char (d : ι → ZMod 2) b = 0 := by
    intro b
    have h := congrFun hg b
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  have h1 : ∑ b, f2Char (c : ι → ZMod 2) b *
      (∑ d, g d * f2Char (d : ι → ZMod 2) b) = 0 := by
    simp only [hb, mul_zero, Finset.sum_const_zero]
  have h2 : ∑ b, f2Char (c : ι → ZMod 2) b *
      (∑ d, g d * f2Char (d : ι → ZMod 2) b) =
      ∑ d, g d * ∑ b, f2Char (c : ι → ZMod 2) b * f2Char (d : ι → ZMod 2) b := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun b _ => ?_))
    ring
  have h3 : ∑ d, g d * ∑ b, f2Char (c : ι → ZMod 2) b * f2Char (d : ι → ZMod 2) b =
      g c * (Fintype.card (ι → ZMod 2) : ℂ) := by
    have hsum : ∀ d : ↥(s : Set (ι → ZMod 2)),
        ∑ b, f2Char (c : ι → ZMod 2) b * f2Char (d : ι → ZMod 2) b =
          if c = d then (Fintype.card (ι → ZMod 2) : ℂ) else 0 :=
      fun d => by simpa using sum_f2Char_mul (c : ι → ZMod 2) (d : ι → ZMod 2)
    simp only [hsum]
    rw [Finset.sum_eq_single c]
    · simp
    · intro d _ hdc
      simp [show c ≠ d from fun h => hdc h.symm]
    · intro hc
      exact absurd (Finset.mem_univ c) hc
  have hN : (Fintype.card (ι → ZMod 2) : ℂ) ≠ 0 := by
    have hpos : 0 < Fintype.card (ι → ZMod 2) :=
      Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
    exact Nat.cast_ne_zero.mpr hpos.ne'
  rw [h2, h3] at h1
  exact (mul_eq_zero.mp h1).resolve_right hN

/-- The rank of the character matrix of `A` is the size of the image of `A`. -/
theorem rank_charMatrix {κ : Type*} [Fintype κ] [DecidableEq ι]
    (A : κ → (ι → ZMod 2)) :
    (charMatrix A).rank = (Finset.univ.image A).card := by
  classical
  set s : Finset (ι → ZMod 2) := Finset.univ.image A with hs
  set v : ↥(s : Set (ι → ZMod 2)) → ((ι → ZMod 2) → ℂ) :=
    fun c b => f2Char (c : ι → ZMod 2) b with hv
  have hrange : Set.range (charMatrix A).col = Set.range v := by
    ext f
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨⟨A k, by simp [hs]⟩, rfl⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp c.2
      refine ⟨k, ?_⟩
      funext b
      rw [Matrix.col_apply]
      simp only [charMatrix, hv]
      rw [hk]
  rw [Matrix.rank_eq_finrank_span_cols, hrange]
  have hli := linearIndependent_charFamily s
  rw [finrank_span_eq_card hli]
  exact Fintype.card_coe s

end

end QuantumComplexityTheory.Shallow2DBoundary
