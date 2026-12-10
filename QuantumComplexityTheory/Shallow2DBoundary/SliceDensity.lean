/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.BetaReparametrization

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# The `β`-slices are sparse: an exact count

Source: `C1ENUMI4-P37.md`, §4.3 (document proposition P37-2; inventory label P37-3, P9.153).

**The claim of the source.** For a fixed `β` the set of reachable fields is
`M_β = {m : m_i = 4 x_i - k_i, x ∈ {0, 1} ^ n} ⊂ ∏_{i ∈ Y} Z_8 × ∏_{i ∈ B} {0, 4} =: M`. It has `2 ^ (n - n_P)`
elements (the pink sites do not vary), while `|M| = 8 ^ #Y · 2 ^ #B`. Since `n - n_P = #Y + #B`, the density is

`|M_β| / |M| = 2 ^ (#Y + #B) / (8 ^ #Y · 2 ^ #B) = 2 ^ (-2 #Y)`,

and the loss of a transfer to a single slice is `2 ^ (2 #Y)`, exponential.

**What is formalised.** With `y = #Y`, `b = #B` and `p = #P` (`n = y + b + p`):
* `card_M` : `|M| = 8 ^ y · 2 ^ b`.
* `card_slice` : `|M_β| = 2 ^ (y + b)`: the map from the outcomes is injective (`f_inj`, through the bijection
  of the item P9.152 on the yellow sites and the identity on the blue ones).
* `density` : `2 ^ (y + b) · 2 ^ (2 y) = 2 ^ (3 y) · 2 ^ b`, i.e. the density is `2 ^ (- 2 y)`.
* `avoid` : the complement of a slice has mass at least `3 / 4` when `y ≥ 1`, far more than the `1 / 24` a hard
  set needs, so a `1 / 24`-hard set on the uniform field can avoid a whole slice.
* `loss_table` : the loss `2 ^ (2 y)` at `y = 5, 11, 18, 28` is `1024, 4194304, 2 ^ 36, 2 ^ 56`.

**Not formalised.** The table of the source for `m = 2, …, 5` as such (its four rows are reproduced by the
exact check), and the reading about what a `1 / 24`-hard set does or does not imply for the device instances.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.SliceDensity

open scoped BigOperators

/-- The set of all fields: `y` yellow sites with values in `Z_8` and `b` blue sites with values in `{0, 4}`
(encoded as `0, 1`). -/
abbrev Fields (y b : ℕ) := (Fin y → Fin 8) × (Fin b → Fin 2)

/-- **The number of all fields.** -/
lemma card_M (y b : ℕ) : Fintype.card (Fields y b) = 8 ^ y * 2 ^ b := by
  simp [Fields, Fintype.card_prod, Fintype.card_fin]

/-- The fields reachable with a fixed `β` (the `k`'s) from the outcomes `x`. -/
def f (y b : ℕ) (k : Fin y → Fin 4) (x : Fin (y + b) → Fin 2) : Fields y b :=
  (fun i => BetaReparametrization.m (k i) (x (Fin.castAdd b i)), fun j => x (Fin.natAdd y j))

/-- **For a fixed `β` the outcomes give distinct fields.** -/
lemma f_inj (y b : ℕ) (k : Fin y → Fin 4) : Function.Injective (f y b k) := by
  intro x x' h
  funext i
  by_cases hy : (i : ℕ) < y
  · have h1 := congrArg Prod.fst h
    have h2 := congrFun h1 (⟨i, hy⟩ : Fin y)
    have h3 := (BetaReparametrization.m_inj h2).2
    have hi : (Fin.castAdd b (⟨i, hy⟩ : Fin y) : Fin (y + b)) = i := by
      apply Fin.ext
      simp
    rw [hi] at h3
    exact h3
  · have h1 := congrArg Prod.snd h
    have h2 := congrFun h1 (⟨i - y, by omega⟩ : Fin b)
    have hi : (Fin.natAdd y (⟨i - y, by omega⟩ : Fin b) : Fin (y + b)) = i := by
      apply Fin.ext
      simp
      omega
    simp only [f] at h2
    rw [hi] at h2
    exact h2

/-- The slice: the set of fields reachable with the `β` given by `k`. -/
def slice (y b : ℕ) (k : Fin y → Fin 4) : Finset (Fields y b) := Finset.univ.image (f y b k)

/-- **The number of fields of a slice.** -/
theorem card_slice (y b : ℕ) (k : Fin y → Fin 4) : (slice y b k).card = 2 ^ (y + b) := by
  unfold slice
  rw [Finset.card_image_of_injective _ (f_inj y b k), Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-- **The density of a slice is `2 ^ (- 2 y)`.** -/
lemma density (y b : ℕ) : (2 : ℚ) ^ (y + b) * 2 ^ (2 * y) = 2 ^ (3 * y) * 2 ^ b := by
  rw [← pow_add, ← pow_add]
  congr 1
  omega

/-- **A slice can be avoided by a set of mass `1 / 24`**: its complement has mass at least `3 / 4` when
`y ≥ 1`, far more than the `1 / 24` a hard set needs. -/
lemma avoid (y : ℕ) (hy : 1 ≤ y) : (1 : ℚ) / 24 ≤ 1 - (1 / 4) ^ y := by
  have h2 : (1 / 4 : ℚ) ^ (y - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1 : (1 / 4 : ℚ) ^ y = (1 / 4 : ℚ) ^ (y - 1) * (1 / 4) := by
    rw [← pow_succ]
    congr 1
    omega
  rw [h1]
  have h3 : (1 / 4 : ℚ) ^ (y - 1) * (1 / 4) ≤ 1 / 4 := by
    have h5 : (0 : ℚ) ≤ 1 / 4 := by norm_num
    have h6 := mul_le_mul_of_nonneg_right h2 h5
    simpa using h6
  calc (1 : ℚ) / 24 ≤ 1 - (1 / 4) := by norm_num
    _ ≤ 1 - (1 / 4 : ℚ) ^ (y - 1) * (1 / 4) := sub_le_sub_left h3 _

/-- The loss of a transfer to a single slice at the rows of the table of the source. -/
lemma loss_table : (2 : ℕ) ^ (2 * 5) = 1024 ∧ (2 : ℕ) ^ (2 * 11) = 4194304 ∧
    (2 : ℕ) ^ (2 * 18) = 68719476736 ∧ (2 : ℕ) ^ (2 * 28) = 72057594037927936 := by
  decide

end QuantumComplexityTheory.Shallow2DBoundary.SliceDensity
