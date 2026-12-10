/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.70, the pointwise bijection and the lattice count

Source: `C1ENUMI-P24.md` proposition P24-2. On a single site `(k_i, x_i) ↦ m_i = 4x_i - k_i (mod 8)`
is a bijection `Z₄ × Z₂ → Z₈` (table: `k = 0,1,2,3` with `x = 0,1` give `m = 0,4; 7,3; 6,2; 5,1`).
Hence:

1. for fixed `β`, `x ↦ m` is injective (the pink output bits only change a global sign);
2. over all `β`, the reachable fields are the whole product lattice `∏_Y Z₈ × ∏_B {0,4}`, of size
   `8^{#Y}·2^{#B}` (no support gap);
3. each reachable field has exactly `2^{2n_P}` preimages (`2^{n_P}` boundary conditions times
   `2^{n_P}` free pink output bits).

**What is formalised.** The pointwise bijection `Z₄ × Z₂ ≃ Z₈` (`siteEquiv`), the blue image
`{0,4}` as a two-point `Finset`, the induced product equivalence (so the reachable set is the full
lattice, with cardinality `8^{#Y}·2^{#B}`), and the multiplicity identity
`4^{#Y}·2^{#P}·2^{#Y+#B+#P} = 8^{#Y}·2^{#B}·2^{2#P}` (the number of `(β,x)` pairs is `2^{2n_P}` times
the number of fields).

**Not formalised.** The lattice itself (which sites are yellow/blue/pink in terms of the grid), and
the global sign produced by the pink output bits (quoted from the source, not re-derived).
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.GridBijection

noncomputable section

/-- The pointwise field map `(k, x) ↦ 4x - k` (mod 8). -/
def siteMap (p : Fin 4 × Bool) : ZMod 8 :=
  if p.2 then 4 - (p.1 : ZMod 8) else -(p.1 : ZMod 8)

/-- **The pointwise map is a bijection `Z₄ × Z₂ → Z₈`** (the table of P24-2). -/
theorem siteMap_bijective : Function.Bijective siteMap := by
  decide

/-- The pointwise bijection as an `Equiv`. -/
def siteEquiv : Fin 4 × Bool ≃ ZMod 8 :=
  Equiv.ofBijective siteMap siteMap_bijective

/-- The blue image `{0, 4}` (the `k = 0` column of the table), as a two-point set. -/
def blueImage : Finset (ZMod 8) := {0, 4}

/-- The blue map `x ↦ 4x` is a bijection onto `{0,4}`. -/
def blueEquiv : Bool ≃ ↥blueImage :=
  Equiv.ofBijective
    (fun b => (⟨if b then 4 else 0, by cases b <;> simp [blueImage]⟩ : ↥blueImage))
    (by
      constructor
      · decide
      · intro z
        have hz : z.1 = 0 ∨ z.1 = 4 := by
          simpa [blueImage] using z.2
        rcases hz with hz | hz
        · exact ⟨false, by ext; simp [hz]⟩
        · exact ⟨true, by ext; simp [hz]⟩)

/-- **The yellow block**: the product map `(Fin Y → Z₄ × Z₂) ≃ (Fin Y → Z₈)`. -/
def yellowEquiv (Y : ℕ) : (Fin Y → Fin 4 × Bool) ≃ (Fin Y → ZMod 8) :=
  Equiv.piCongrRight (fun _ => siteEquiv)

/-- **The reachable field set is the full product lattice**: yellow coordinates range over all of
`Z₈`, blue coordinates over `{0,4}`. -/
def fieldEquiv (Y B : ℕ) :
    ((Fin Y → Fin 4 × Bool) × (Fin B → Bool)) ≃ ((Fin Y → ZMod 8) × (Fin B → ↥blueImage)) :=
  Equiv.prodCongr (yellowEquiv Y) (Equiv.piCongrRight (fun _ => blueEquiv))

/-- **The reachable lattice has `8^{#Y}·2^{#B}` points.** -/
theorem reachable_card (Y B : ℕ) :
    Fintype.card ((Fin Y → ZMod 8) × (Fin B → ↥blueImage)) = 8 ^ Y * 2 ^ B := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
  have hblue : Fintype.card ↥blueImage = 2 := by
    rw [Fintype.card_coe]
    decide
  simp [hblue, ZMod.card]

/-- **The multiplicity identity**: the number of `(β, x)` pairs is `2^{2#P}` times the number of
reachable fields, `4^{#Y}·2^{#P}·2^{#Y+#B+#P} = 8^{#Y}·2^{#B}·2^{2#P}`. -/
theorem multiplicity_identity (Y B P : ℕ) :
    4 ^ Y * 2 ^ P * 2 ^ (Y + B + P) = 8 ^ Y * 2 ^ B * 2 ^ (2 * P) := by
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
  rw [h4, h8, ← pow_mul, ← pow_mul]
  rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  congr 1
  ring

/-- **P9.70, the summary**: the pointwise map is a bijection, the reachable fields form the full
lattice (no support gap) with `8^{#Y}·2^{#B}` points, and each field has the constant multiplicity
`2^{2#P}` over all `(β, x)`. -/
theorem grid_bijection_summary (Y B P : ℕ) :
    Function.Bijective siteMap ∧
      Fintype.card ((Fin Y → ZMod 8) × (Fin B → ↥blueImage)) = 8 ^ Y * 2 ^ B ∧
      (4 : ℕ) ^ Y * 2 ^ P * 2 ^ (Y + B + P) = 8 ^ Y * 2 ^ B * 2 ^ (2 * P) :=
  ⟨siteMap_bijective, reachable_card Y B, multiplicity_identity Y B P⟩

end

end QuantumComplexityTheory.Shallow2DBoundary.GridBijection
