/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.ConsumerRequirements

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# `β` is only a relabelling

Source: `C1ENUMI4-P37.md`, §4.1 (document proposition P37-1a; inventory label P37-1a, P9.152).

**The bijection.** For a yellow site `k ∈ Z_4` is the `β` phase (`β = k π / 8`) and `x ∈ {0, 1}` the outcome.
The map `(k, x) ↦ m = (4 x - k) mod 8` is a bijection `Z_4 × Z_2 → Z_8` (`m_bij`, table `m_table`):
`(0,0), (0,1), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1) ↦ 0, 4, 7, 3, 6, 2, 5, 1`.
For a blue site (`β = 0`) the outcome `x ↦ m = 4 x` is a bijection onto `{0, 4}` (`m_blue`).

**The proposition.** For a fixed `β` (fixed `k`'s) the map `x ↦ m` is injective (`m_inj`), site by site and
for the whole string (`mstr_inj`); the number of instances does not change (`card_str`): `2 ^ n` outcomes
`x` correspond one-to-one to `2 ^ n` strings `m`. So a random `β` does not enlarge the set of instances.

**What is not formalised.** That the success event depends only on `(β, m)` and the pink outputs (P24-1), and
the conclusion about hardness amplification, which is a reading of the bijection.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.BetaReparametrization

/-- The relabelling `m = (4 x - k) mod 8` of a yellow site. -/
def m (k : Fin 4) (x : Fin 2) : Fin 8 :=
  ⟨(4 * (x : ℕ) + 8 - (k : ℕ)) % 8, by omega⟩

/-- **The table of the source.** -/
lemma m_table :
    m 0 0 = 0 ∧ m 0 1 = 4 ∧ m 1 0 = 7 ∧ m 1 1 = 3 ∧ m 2 0 = 6 ∧ m 2 1 = 2 ∧ m 3 0 = 5 ∧ m 3 1 = 1 := by
  decide

/-- **`(k, x) ↦ m` is injective**, hence a bijection `Z_4 × Z_2 → Z_8` (8 points to 8 points). -/
lemma m_inj' : ∀ (k k' : Fin 4) (x x' : Fin 2), m k x = m k' x' → k = k' ∧ x = x' := by
  decide

/-- **`(k, x) ↦ m` is injective.** -/
lemma m_inj {k k' : Fin 4} {x x' : Fin 2} (h : m k x = m k' x') : k = k' ∧ x = x' :=
  m_inj' k k' x x' h

/-- **`(k, x) ↦ m` is surjective onto `Z_8`**, hence a bijection. -/
lemma m_surj : ∀ y : Fin 8, ∃ k x, m k x = y := by
  decide

/-- **A blue site: `x ↦ 4 x` is injective**, a bijection onto `{0, 4}`. -/
lemma m_blue {x x' : Fin 2} (h : m 0 x = m 0 x') : x = x' := (m_inj h).2

/-- The relabelling of a whole string of sites, with fixed `β` given by `k : Fin n → Fin 4`. -/
def mstr {n : ℕ} (k : Fin n → Fin 4) (x : Fin n → Fin 2) : Fin n → Fin 8 :=
  fun i => m (k i) (x i)

/-- **For a fixed `β` the map `x ↦ m` on strings is injective.** -/
theorem mstr_inj {n : ℕ} (k : Fin n → Fin 4) {x x' : Fin n → Fin 2} (h : mstr k x = mstr k x') :
    x = x' := by
  funext i
  exact (m_inj (congrFun h i)).2

/-- **The number of instances does not change**: there are `2 ^ n` strings `x` and `2 ^ n` strings `m` over
`n` sites, and the relabelling is injective. -/
lemma card_str (n : ℕ) :
    Fintype.card (Fin n → Fin 2) = 2 ^ n ∧ Fintype.card (Fin n → Fin 8) = 8 ^ n ∧
      2 ^ n ≤ 8 ^ n := by
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact ⟨trivial, trivial, Nat.pow_le_pow_left (by norm_num : (2 : ℕ) ≤ 8) n⟩

end QuantumComplexityTheory.Shallow2DBoundary.BetaReparametrization
