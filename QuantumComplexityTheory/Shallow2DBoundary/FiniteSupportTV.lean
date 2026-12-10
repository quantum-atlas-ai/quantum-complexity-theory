/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# Finite support under continuous interpolation: a lower bound on the TV distance

Source: `C1ENUMI2-P28.md`, §6.1, proposition P28-1 (inventory: P9.95).

**The setting.** The angles of the random family lie in the cyclic group of order `L` (`L` even; the source has
`L = 8`) in `M` independent coordinates, with the product uniform measure. Angles are measured in turns: the
real line modulo `1`, written `AddCircle (1 : ℝ)`. The family at the interpolation parameter `c` is
`fam L M c h`: the worst-case offsets `h`, plus `c` times the uniform angles (`c = 1` is the family without
interpolation; the source has `c = 1 - θ / m` with `0 < c < 1`).

**The outcome determines the circuit (`hout`).** The source says that the two circuit distributions are uniform
on `h + G ^ M` and on `h + (cG) ^ M`, which treats a circuit as an outcome. Here the outcome lives in a finite
type `Y` through a map `out`, assumed to separate the circuits of the union of the two families. Without such
an assumption the circuits could not be told apart by the outcome and nothing could be said.

**The proposition (`p9_95`, with the exact formula `tvd_fam_eq`).** With `r` the number of group elements `k`
for which `c k` is again one of the `L` uniform angles (`Coin c L`),
`TV = 1 - (r / L) ^ M`, `r ≤ L / 2`, and hence `TV ≥ 1 - (1 / 2) ^ M`, that is `1 - 2 ^ (-M)`. The bound does
not depend on `L`.

**How it is proved.**
* The uniform distributions on two finite sets of the same size `N` have TV distance
  `1 - |intersection| / N` (`tvd_unif_of_card_eq`); for the images of two injective maps from the same finite
  type the intersection is counted on the parameter set (`tvd_unif_image`).
* A parameter of the interpolated family lands in the other family exactly when every coordinate satisfies
  `Coin c L` (`filter_fam_eq`); such parameters are `r ^ M` (`card_filter_forall`).
* One coordinate: `Coin c L k` means that `c k` is an integer. For irrational `c` only `k = 0` qualifies. For
  rational `c`, let `q` be the least positive integer with `c q` integral; then `c k` integral forces `q ∣ k`,
  and the multiples of `q` (`q ≥ 2`) below `L` are at most `L / 2` (`card_coin_le`).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.FiniteSupportTV

open scoped _root_.Matrix BigOperators
open Function

noncomputable section

/-! ### Uniform distributions on finite sets -/

section Uniform

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The uniform distribution on a finite set (zero outside it). -/
def unif (A : Finset Y) : Y → ℝ := fun y => if y ∈ A then ((A.card : ℕ) : ℝ)⁻¹ else 0

/-- **Two finite sets of the same size.** The TV distance of the uniform distributions is `1` minus the
relative size of the intersection. -/
lemma tvd_unif_of_card_eq {A B : Finset Y} (h : A.card = B.card) (hA : A.Nonempty) :
    tvd (unif A) (unif B) = 1 - ((A ∩ B).card : ℕ) / ((A.card : ℕ) : ℝ) := by
  obtain ⟨a, ha⟩ := hA
  have hN : (0 : ℝ) < ((A.card : ℕ) : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, ha⟩)
  have hN0 : ((A.card : ℕ) : ℝ) ≠ 0 := ne_of_gt hN
  have hNinv : (0 : ℝ) < ((A.card : ℕ) : ℝ)⁻¹ := inv_pos.mpr hN
  have hsum : (∑ y, |unif A y - unif B y|) =
      (((A \ B).card : ℕ) : ℝ) * ((A.card : ℕ) : ℝ)⁻¹ + (((B \ A).card : ℕ) : ℝ) * ((A.card : ℕ) : ℝ)⁻¹ := by
    have hpoint : ∀ y : Y, |unif A y - unif B y| =
        (if y ∈ A ∧ y ∉ B then ((A.card : ℕ) : ℝ)⁻¹ else 0) +
          (if y ∈ B ∧ y ∉ A then ((A.card : ℕ) : ℝ)⁻¹ else 0) := by
      intro y
      unfold unif
      by_cases hyA : y ∈ A
      · rw [ite_eq_left hyA]
        by_cases hyB : y ∈ B
        · rw [ite_eq_left hyB, ← h, sub_self, abs_zero]
          simp [hyA, hyB]
        · rw [ite_eq_right hyB, sub_zero, abs_of_pos hNinv]
          simp [hyA, hyB]
      · rw [ite_eq_right hyA]
        by_cases hyB : y ∈ B
        · rw [ite_eq_left hyB, zero_sub, abs_neg, ← h, abs_of_pos hNinv]
          simp [hyA, hyB]
        · rw [ite_eq_right hyB, sub_zero, abs_zero]
          simp [hyA, hyB]
    rw [Finset.sum_congr rfl (fun y _ => hpoint y), Finset.sum_add_distrib]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul]
    have h2 : ∀ (S T : Finset Y), Finset.univ.filter (fun y => y ∈ S ∧ y ∉ T) = S \ T := by
      intro S T
      ext y
      simp
    rw [h2 A B, h2 B A]
  unfold tvd
  rw [hsum]
  have hAB : (A \ B).card + (B \ A).card = 2 * (A.card - (A ∩ B).card) := by
    have h1 := Finset.card_inter_add_card_sdiff A B
    have h2 := Finset.card_inter_add_card_sdiff B A
    rw [Finset.inter_comm B A] at h2
    omega
  have hAB' : ((((A \ B).card + (B \ A).card : ℕ) : ℕ) : ℝ) =
      ((2 * (A.card - (A ∩ B).card) : ℕ) : ℝ) := by exact_mod_cast hAB
  have hcombine : (((A \ B).card : ℕ) : ℝ) * ((A.card : ℕ) : ℝ)⁻¹ +
      (((B \ A).card : ℕ) : ℝ) * ((A.card : ℕ) : ℝ)⁻¹ =
      ((((A \ B).card + (B \ A).card : ℕ) : ℕ) : ℝ) * ((A.card : ℕ) : ℝ)⁻¹ := by
    push_cast
    ring
  rw [hcombine, hAB']
  have hle : (A ∩ B).card ≤ A.card := Finset.card_le_card (Finset.inter_subset_left)
  push_cast
  rw [Nat.cast_sub hle]
  field_simp

/-- Two injective maps from the same finite type: the intersection of the images is counted on the source. -/
lemma tvd_unif_image {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {f g : X → Y}
    (hf : Injective f) (hg : Injective g) :
    tvd (unif (Finset.univ.image f)) (unif (Finset.univ.image g)) =
      1 - (((Finset.univ.filter fun x => f x ∈ Finset.univ.image g).card : ℕ) : ℝ) /
        ((Fintype.card X : ℕ) : ℝ) := by
  have himg : (Finset.univ.filter fun x => f x ∈ Finset.univ.image g).image f =
      (Finset.univ.image f) ∩ (Finset.univ.image g) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_inter.mpr ⟨hxy ▸ Finset.mem_image_of_mem f hx1, hxy ▸ hx2⟩
    · intro hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
      obtain ⟨x, hx1, hxy⟩ := Finset.mem_image.mp hy1
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx1, hxy.symm ▸ hy2⟩, hxy⟩
  rw [tvd_unif_of_card_eq
    (by simp [Finset.card_image_of_injective _ hf, Finset.card_image_of_injective _ hg])
    (Finset.image_nonempty.mpr Finset.univ_nonempty)]
  rw [← himg]
  simp only [Finset.card_image_of_injective _ hf]
  rw [Finset.card_univ]

end Uniform

/-! ### The circle -/

/-- Two reals give the same point of the circle of circumference `1` when their difference is an integer. -/
lemma coe_eq_iff (x y : ℝ) :
    ((x : ℝ) : AddCircle (1 : ℝ)) = ((y : ℝ) : AddCircle (1 : ℝ)) ↔ ∃ n : ℤ, x - y = (n : ℝ) := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, hn⟩
    rw [zsmul_one] at hn
    exact ⟨n, hn.symm⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [zsmul_one]
    exact hn.symm

/-- Angles divided by `L`: equality in the circle means that the difference is an integer multiple of `L`. -/
lemma coe_div_eq_iff {L : ℕ} (hL0 : (L : ℝ) ≠ 0) {x y : ℝ} :
    (((x / (L : ℝ) : ℝ) : AddCircle (1 : ℝ)) = ((y / (L : ℝ) : ℝ) : AddCircle (1 : ℝ))) ↔
      ∃ m : ℤ, x - y = (L : ℝ) * (m : ℝ) := by
  rw [coe_eq_iff, ← sub_div]
  constructor
  · rintro ⟨n, hn⟩
    have h := (div_eq_iff hL0).mp hn
    rw [mul_comm] at h
    exact ⟨n, h⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [div_eq_iff hL0, mul_comm]
    exact hm

/-! ### The family -/

section Family

open Classical

variable (L M : ℕ)

/-- The family at the interpolation parameter `c`: the offsets `h` plus `c` times the uniform angles of the
cyclic group of order `L` (in turns), in `M` coordinates. -/
def fam (c : ℝ) (h : Fin M → AddCircle (1 : ℝ)) (ω : Fin M → Fin L) : Fin M → AddCircle (1 : ℝ) :=
  fun i => h i + (((c * ((ω i : ℕ) : ℝ)) / (L : ℝ) : ℝ) : AddCircle (1 : ℝ))

/-- `c k` is again one of the `L` uniform angles. -/
def Coin (c : ℝ) (L : ℕ) (k : Fin L) : Prop :=
  ∃ j : Fin L, (((c * ((k : ℕ) : ℝ)) / (L : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
    ((((j : ℕ) : ℝ) / (L : ℝ) : ℝ) : AddCircle (1 : ℝ))

variable {L M}

/-- The family is injective on the parameter set when `0 < c ≤ 1`. -/
lemma fam_injective (hL : 0 < L) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (h : Fin M → AddCircle (1 : ℝ)) :
    Injective (fam L M c h) := by
  intro ω ω' hω
  funext i
  have hi := congrFun hω i
  unfold fam at hi
  rw [add_left_cancel_iff] at hi
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hL)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  obtain ⟨m, hm⟩ := (coe_div_eq_iff hL0).mp hi
  have ha : ((ω i : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast (ω i).isLt
  have hb : ((ω' i : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast (ω' i).isLt
  have ha0 : (0 : ℝ) ≤ ((ω i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ ((ω' i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hab : |((ω i : ℕ) : ℝ) - ((ω' i : ℕ) : ℝ)| < (L : ℝ) := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hprod : (L : ℝ) * (m : ℝ) = c * (((ω i : ℕ) : ℝ) - ((ω' i : ℕ) : ℝ)) := by
    calc (L : ℝ) * (m : ℝ) = c * ((ω i : ℕ) : ℝ) - c * ((ω' i : ℕ) : ℝ) := hm.symm
      _ = c * (((ω i : ℕ) : ℝ) - ((ω' i : ℕ) : ℝ)) := by ring
  have habs : |(L : ℝ) * (m : ℝ)| < (L : ℝ) := by
    rw [hprod, abs_mul, abs_of_pos hc0]
    calc ((c : ℝ)) * |((ω i : ℕ) : ℝ) - ((ω' i : ℕ) : ℝ)| ≤
          1 * |((ω i : ℕ) : ℝ) - ((ω' i : ℕ) : ℝ)| := mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
      _ < (L : ℝ) := by rw [one_mul]; exact hab
  have hm0 : m = 0 := by
    by_contra hm
    have h1 : (1 : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs hm
    have h2 : (L : ℝ) ≤ (L : ℝ) * ((|m| : ℤ) : ℝ) := by nlinarith
    have h3 : (L : ℝ) * ((|m| : ℤ) : ℝ) = |(L : ℝ) * (m : ℝ)| := by
      rw [abs_mul, abs_of_pos hLpos, Int.cast_abs]
    linarith
  subst hm0
  simp only [Int.cast_zero, mul_zero] at hprod
  have hEq : ((ω i : ℕ) : ℝ) = ((ω' i : ℕ) : ℝ) := by
    by_contra hne
    rcases mul_eq_zero.mp hprod.symm with h1 | h2
    · exact absurd h1 (ne_of_gt hc0)
    · exact hne (sub_eq_zero.mp h2)
  exact Fin.val_inj.mp (by exact_mod_cast hEq)

lemma coin_iff {c : ℝ} (hL : 0 < L) (k : Fin L) :
    Coin c L k ↔ ∃ j : ℕ, j < L ∧ ∃ m : ℤ, c * ((k : ℕ) : ℝ) = (j : ℝ) + (L : ℝ) * (m : ℝ) := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hL)
  unfold Coin
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨m, hm⟩ := (coe_div_eq_iff hL0).mp hj
    exact ⟨(j : ℕ), j.isLt, m, by linarith⟩
  · rintro ⟨j, hj, m, hm⟩
    refine ⟨⟨j, hj⟩, (coe_div_eq_iff hL0).mpr ⟨m, ?_⟩⟩
    push_cast
    linarith

/-- **One coordinate.** The number of `k` with `Coin c L k` is at most `L / 2`. -/
lemma card_coin_le (hL : 0 < L) (hLe : L % 2 = 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (Finset.univ.filter (Coin c L)).card ≤ L / 2 := by
  by_cases hrat : ∃ r : ℚ, (r : ℝ) = c
  · -- rational `c`: the least positive `q` with `c q` integral
    obtain ⟨r, hr⟩ := hrat
    have hex : ∃ n, 0 < n ∧ ∃ t : ℤ, c * ((n : ℕ) : ℝ) = (t : ℝ) := by
      refine ⟨(r.den : ℕ), Rat.pos r, (r.num : ℤ), ?_⟩
      have h2 : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
      have h1 : (r : ℝ) * ((r.den : ℕ) : ℝ) = ((r.num : ℤ) : ℝ) := by exact_mod_cast h2
      rw [← hr]
      exact h1
    obtain ⟨q, hq_def⟩ : ∃ q, q = Nat.find hex := ⟨_, rfl⟩
    have hq_pos : 0 < q := by rw [hq_def]; exact (Nat.find_spec hex).1
    obtain ⟨p, hp⟩ : ∃ t : ℤ, c * ((q : ℕ) : ℝ) = (t : ℝ) := by
      rw [hq_def]
      exact (Nat.find_spec hex).2
    have hmin : ∀ m, m < q → ¬ (0 < m ∧ ∃ t : ℤ, c * ((m : ℕ) : ℝ) = (t : ℝ)) := by
      intro m hm
      rw [hq_def] at hm
      exact Nat.find_min hex hm
    have hq2 : 2 ≤ q := by
      have hpos : (0 : ℝ) < c * ((q : ℕ) : ℝ) := mul_pos hc0 (Nat.cast_pos.mpr hq_pos)
      have hpz : (0 : ℤ) < p := by rw [hp] at hpos; exact_mod_cast hpos
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ p by omega)
      by_contra hcon
      rw [show q = 1 by omega] at hp
      simp only [Nat.cast_one, mul_one] at hp
      linarith
    -- every `k` with `Coin c L k` has `c k` integral
    have hkint : ∀ k ∈ Finset.univ.filter (Coin c L), ∃ t : ℤ, c * ((k : ℕ) : ℝ) = (t : ℝ) := by
      intro k hk
      obtain ⟨j, -, m, hm⟩ := (coin_iff hL k).mp (Finset.mem_filter.mp hk).2
      refine ⟨(j : ℤ) + L * m, ?_⟩
      push_cast
      linarith
    -- the property "c times the number is an integer" is closed under truncated subtraction and
    -- under multiplication by a natural number
    have hsub : ∀ a b : ℕ, b ≤ a → (∃ t : ℤ, c * ((a : ℕ) : ℝ) = (t : ℝ)) →
        (∃ t : ℤ, c * ((b : ℕ) : ℝ) = (t : ℝ)) → ∃ t : ℤ, c * ((a - b : ℕ) : ℝ) = (t : ℝ) := by
      intro a b hle ⟨ta, ha⟩ ⟨tb, hb⟩
      refine ⟨ta - tb, ?_⟩
      have hcast : ((a - b : ℕ) : ℝ) = ((a : ℕ) : ℝ) - ((b : ℕ) : ℝ) := Nat.cast_sub hle
      rw [hcast]
      push_cast
      linarith
    have hmult : ∀ (b s : ℕ), (∃ t : ℤ, c * ((b : ℕ) : ℝ) = (t : ℝ)) →
        ∃ t : ℤ, c * ((b * s : ℕ) : ℝ) = (t : ℝ) := by
      intro b s ⟨t, ht⟩
      refine ⟨t * (s : ℤ), ?_⟩
      push_cast
      rw [← mul_assoc, ht]
    -- hence `q` divides `k`: otherwise the remainder would contradict the minimality of `q`
    have hdvd : ∀ k ∈ Finset.univ.filter (Coin c L), q ∣ (k : ℕ) := by
      intro k hk
      obtain ⟨t, ht⟩ := hkint k hk
      have hqs : ∃ t' : ℤ, c * ((q * ((k : ℕ) / q) : ℕ) : ℝ) = (t' : ℝ) := hmult q ((k : ℕ) / q) ⟨p, hp⟩
      have hdiv_eq : q * ((k : ℕ) / q) + (k : ℕ) % q = (k : ℕ) := Nat.div_add_mod _ q
      have hle : q * ((k : ℕ) / q) ≤ (k : ℕ) := by omega
      obtain ⟨tr, htr⟩ := hsub ((k : ℕ)) (q * ((k : ℕ) / q)) hle ⟨t, ht⟩ hqs
      have hr : ((k : ℕ) - q * ((k : ℕ) / q) : ℕ) = (k : ℕ) % q := by omega
      rw [hr] at htr
      have ht0 : (k : ℕ) % q = 0 := by
        by_contra hne
        exact (hmin ((k : ℕ) % q) (Nat.mod_lt _ hq_pos)) ⟨Nat.pos_iff_ne_zero.mpr hne, tr, htr⟩
      have hkd : (k : ℕ) = q * ((k : ℕ) / q) := by omega
      exact ⟨_, hkd⟩
    -- the multiples of `q` below `L` are at most `L / 2`
    have hrange : ∀ k ∈ Finset.univ.filter (Coin c L), ((k : ℕ) / q) * 2 ≤ (k : ℕ) := by
      intro k _
      have h1 := Nat.div_mul_le_self ((k : ℕ)) q
      have h2 : ((k : ℕ) / q) * 2 ≤ ((k : ℕ) / q) * q := Nat.mul_le_mul_left _ hq2
      omega
    have hmem : ∀ k ∈ Finset.univ.filter (Coin c L), (k : ℕ) / q ∈ Finset.range (L / 2) := by
      intro k hk
      rw [Finset.mem_range]
      have hlt := (k).isLt
      have := hrange k hk
      omega
    have hinj : ∀ k ∈ Finset.univ.filter (Coin c L), ∀ k' ∈ Finset.univ.filter (Coin c L),
        (k : ℕ) / q = (k' : ℕ) / q → k = k' := by
      intro k hk k' hk' h
      refine Fin.val_inj.mp (Nat.eq_of_mul_eq_mul_right hq_pos ?_)
      rw [← Nat.div_mul_cancel (hdvd k hk), ← Nat.div_mul_cancel (hdvd k' hk'), h]
    have hle := Finset.card_le_card_of_injOn (fun k : Fin L => (k : ℕ) / q) hmem hinj
    rwa [Finset.card_range] at hle
  · -- irrational `c`: only `k = 0`
    have hK : ∀ k ∈ Finset.univ.filter (Coin c L), (k : ℕ) = 0 := by
      intro k hk
      obtain ⟨j, hjL, m, hm⟩ := (coin_iff hL k).mp (Finset.mem_filter.mp hk).2
      by_contra hk0
      apply hrat
      refine ⟨(((j : ℤ) + L * m : ℚ) / ((k : ℕ) : ℚ)), ?_⟩
      have hnz : ((k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hk0
      push_cast
      rw [div_eq_iff hnz]
      linarith
    have hsub : Finset.univ.filter (Coin c L) ⊆ ({(⟨0, hL⟩ : Fin L)} : Finset (Fin L)) := by
      intro k hk
      simp only [Finset.mem_singleton]
      exact Fin.val_inj.mp (hK k hk)
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    omega

/-- A parameter of the interpolated family lands in the other family exactly when every coordinate satisfies
`Coin c L`. -/
lemma filter_fam_eq (L : ℕ) {c : ℝ} (M : ℕ) (h : Fin M → AddCircle (1 : ℝ)) :
    (Finset.univ.filter fun ω => fam L M c h ω ∈ Finset.univ.image (fam L M 1 h)) =
      Finset.univ.filter fun ω => ∀ i, Coin c L (ω i) := by
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hω
    obtain ⟨ω', -, hω'⟩ := Finset.mem_image.mp hω
    intro i
    have hi := congrFun hω' i
    unfold fam at hi
    rw [add_left_cancel_iff, one_mul] at hi
    exact ⟨ω' i, hi.symm⟩
  · intro hω
    refine Finset.mem_image.mpr ⟨fun i => (hω i).choose, Finset.mem_univ _, ?_⟩
    funext i
    unfold fam
    rw [one_mul, add_left_cancel_iff]
    exact ((hω i).choose_spec).symm

/-- Parameters whose every coordinate satisfies `P`: there are `r ^ M` of them, with `r` the number of
coordinates that do. -/
lemma card_filter_forall {α : Type*} [Fintype α] (P : α → Prop) (Mm : ℕ) :
    (Finset.univ.filter fun ω : Fin Mm → α => ∀ i, P (ω i)).card =
      ((Finset.univ.filter P).card : ℕ) ^ Mm := by
  have e : (Fin Mm → ↥(Finset.univ.filter P)) ≃
      (Finset.univ.filter fun ω : Fin Mm → α => ∀ i, P (ω i)) :=
    { toFun := fun f => ⟨fun i => (f i).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (Finset.mem_filter.mp (f i).2).2⟩⟩
      invFun := fun ω i => ⟨ω.1 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ω.2).2 i⟩⟩
      left_inv := fun f => funext fun i => rfl
      right_inv := fun ω => Subtype.ext (funext fun i => rfl) }
  have h := Fintype.card_congr e
  rw [Fintype.card_pi] at h
  simp only [Fintype.card_coe] at h
  rw [← h]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The exact distance.** With `r` the number of `k` with `Coin c L k`, `TV = 1 - (r / L) ^ M`. The outcome
map `out` is assumed to separate the circuits of the union of the two families: this is the reading of the
source's "uniform on `h + (cG) ^ M`", where a circuit is an outcome. -/
theorem tvd_fam_eq (hL : 0 < L) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {Y : Type} [Fintype Y] [DecidableEq Y] (h : Fin M → AddCircle (1 : ℝ))
    (out : (Fin M → AddCircle (1 : ℝ)) → Y)
    (hout : ∀ z ∈ (Finset.univ.image (fam L M c h)) ∪ (Finset.univ.image (fam L M 1 h)),
      ∀ z' ∈ (Finset.univ.image (fam L M c h)) ∪ (Finset.univ.image (fam L M 1 h)), out z = out z' → z = z') :
    tvd (unif (Finset.univ.image fun ω => out (fam L M c h ω)))
      (unif (Finset.univ.image fun ω => out (fam L M 1 h ω))) =
      1 - ((((Finset.univ.filter (Coin c L)).card : ℕ) : ℝ) / (L : ℝ)) ^ M := by
  have : NeZero L := ⟨Nat.pos_iff_ne_zero.mp hL⟩
  have hb : ∀ ω, fam L M c h ω ∈ (Finset.univ.image (fam L M c h)) ∪ (Finset.univ.image (fam L M 1 h)) :=
    fun ω => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ ω))
  have hb1 : ∀ ω, fam L M 1 h ω ∈ (Finset.univ.image (fam L M c h)) ∪ (Finset.univ.image (fam L M 1 h)) :=
    fun ω => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ ω))
  have hcross : ∀ ω ω', out (fam L M c h ω) = out (fam L M 1 h ω') → fam L M c h ω = fam L M 1 h ω' :=
    fun ω ω' hh => hout _ (hb ω) _ (hb1 ω') hh
  have hc' : Injective (fun ω => out (fam L M c h ω)) := by
    intro ω ω' hh
    exact fam_injective hL hc0 hc1.le h (hout _ (hb ω) _ (hb ω') hh)
  have h1' : Injective (fun ω => out (fam L M 1 h ω)) := by
    intro ω ω' hh
    exact fam_injective hL zero_lt_one le_rfl h (hout _ (hb1 ω) _ (hb1 ω') hh)
  rw [tvd_unif_image hc' h1']
  have hfilter : (Finset.univ.filter fun ω => out (fam L M c h ω) ∈
      Finset.univ.image fun ω' => out (fam L M 1 h ω')) =
      Finset.univ.filter fun ω => ∀ i, Coin c L (ω i) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hω
      obtain ⟨ω', -, hω'⟩ := Finset.mem_image.mp hω
      intro i
      have hi := congrFun (hcross ω ω' hω'.symm) i
      unfold fam at hi
      rw [add_left_cancel_iff, one_mul] at hi
      exact ⟨ω' i, hi⟩
    · intro hω
      have hmem : ω ∈ Finset.univ.filter fun ω => fam L M c h ω ∈ Finset.univ.image (fam L M 1 h) :=
        (Finset.ext_iff.mp (filter_fam_eq L M h) ω).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩)
      obtain ⟨ω', -, hω'⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hmem).2
      refine Finset.mem_image.mpr ⟨ω', Finset.mem_univ _, ?_⟩
      rw [hω']
  rw [hfilter, card_filter_forall (Coin c L) M]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_pow]

/-- **`P9.95` (P28-1).** Under the same assumptions `TV ≥ 1 - (1 / 2) ^ M`. The bound does not depend on `L`. -/
theorem p9_95 (hL : 0 < L) (hLe : L % 2 = 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {Y : Type} [Fintype Y] [DecidableEq Y] (h : Fin M → AddCircle (1 : ℝ))
    (out : (Fin M → AddCircle (1 : ℝ)) → Y)
    (hout : ∀ z ∈ (Finset.univ.image (fam L M c h)) ∪ (Finset.univ.image (fam L M 1 h)),
      ∀ z' ∈ (Finset.univ.image (fam L M c h)) ∪ (Finset.univ.image (fam L M 1 h)), out z = out z' → z = z') :
    1 - (1 / 2 : ℝ) ^ M ≤
      tvd (unif (Finset.univ.image fun ω => out (fam L M c h ω)))
        (unif (Finset.univ.image fun ω => out (fam L M 1 h ω))) := by
  rw [tvd_fam_eq hL hc0 hc1 h out hout]
  have hK := card_coin_le hL hLe hc0 hc1
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hhalf : (((Finset.univ.filter (Coin c L)).card : ℕ) : ℝ) / (L : ℝ) ≤ (1 : ℝ) / 2 := by
    calc (((Finset.univ.filter (Coin c L)).card : ℕ) : ℝ) / (L : ℝ) ≤
          ((L / 2 : ℕ) : ℝ) / (L : ℝ) := div_le_div_of_nonneg_right (Nat.cast_le.mpr hK) hLpos.le
      _ = ((L : ℝ) / 2) / (L : ℝ) := by rw [Nat.cast_div (by omega : 2 ∣ L) (by norm_num), Nat.cast_ofNat]
      _ = (1 : ℝ) / 2 := by
        have hL0 : (L : ℝ) ≠ 0 := ne_of_gt hLpos
        have h2 : (2 : ℝ) ≠ 0 := by norm_num
        field_simp
  have hpow : ((((Finset.univ.filter (Coin c L)).card : ℕ) : ℝ) / (L : ℝ)) ^ M ≤ ((1 : ℝ) / 2) ^ M :=
    pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hLpos.le) hhalf M
  linarith

/-- The same bound written as `1 - 2 ^ (-M)`. -/
theorem p9_95' (hL : 0 < L) (hLe : L % 2 = 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {Y : Type} [Fintype Y] [DecidableEq Y] (h : Fin M → AddCircle (1 : ℝ))
    (out : (Fin M → AddCircle (1 : ℝ)) → Y)
    (hout : ∀ z ∈ (Finset.univ.image (fam L M c h)) ∪ (Finset.univ.image (fam L M 1 h)),
      ∀ z' ∈ (Finset.univ.image (fam L M c h)) ∪ (Finset.univ.image (fam L M 1 h)), out z = out z' → z = z') :
    1 - (2 : ℝ) ^ (-(M : ℤ)) ≤
      tvd (unif (Finset.univ.image fun ω => out (fam L M c h ω)))
        (unif (Finset.univ.image fun ω => out (fam L M 1 h ω))) := by
  have h2 : (2 : ℝ) ^ (-(M : ℤ)) = ((1 : ℝ) / 2) ^ M := by
    rw [zpow_neg, div_pow]
    simp
  rw [h2]
  exact p9_95 hL hLe hc0 hc1 h out hout

end Family

end

end QuantumComplexityTheory.Shallow2DBoundary.FiniteSupportTV
