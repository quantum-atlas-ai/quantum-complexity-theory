/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.EvenParityCount

set_option autoImplicit false

/-!

# Parity via `Finset.attach`

`Finset`-level parity sums avoid the `Fintype` instance diamond between `↥S`
and `{q // q ∈ S}`. The sum over `S.attach` is definitionally a `Finset` sum,
so `Finset.sum_attach` and `Finset.sum_filter_add_sum_filter_not` split
`parityWeight (glueBits …)` without type-level instance issues.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

/-- Parity of `a` on `S`, as a sum over `S.attach`. -/
def parityOnAttach {n : ℕ} (S : Finset (Fin n)) (a : ↥S → Bool) : ZMod 2 :=
  (S.attach).sum (fun t => if a t then (1 : ZMod 2) else 0)

/-- Parity of `c` on the complement filter, as a sum over its `attach`. -/
def parityOnComplAttach {n : ℕ} (S : Finset (Fin n))
    (c : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) : ZMod 2 :=
  ((Finset.univ.filter (fun q : Fin n => q ∉ S)).attach).sum
    (fun t => if c t then (1 : ZMod 2) else 0)

/-- **Glue parity via attach sums.** -/
theorem parityWeight_glueBits_attach {n : ℕ} (S : Finset (Fin n))
    (a : ↥S → Bool)
    (c : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) :
    parityWeight (glueBits S a c) = parityOnAttach S a + parityOnComplAttach S c := by
  classical
  unfold parityWeight parityOnAttach parityOnComplAttach
  conv_lhs =>
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun q => q ∈ S)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [← Finset.sum_attach S, ← Finset.sum_attach
    (Finset.univ.filter (fun q : Fin n => q ∉ S))]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    rw [glueBits]
    simp
  · apply Finset.sum_congr rfl
    intro t _
    have ht : ¬ ((t : Fin n) ∈ S) := (Finset.mem_filter.mp t.2).2
    simp [glueBits, ht]


/-- The attach sum is the type-level parity weight (definitionally, via the
subtype `Fintype` instance whose `univ` is `attach`). -/
lemma parityOnComplAttach_eq_parityWeight {n : ℕ} (S : Finset (Fin n))
    (c : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool) :
    parityOnComplAttach S c = parityWeight c := by
  rfl


/-- Counting the complement assignments with complement parity `0`. -/
lemma card_parityOnComplAttach_zero {n : ℕ} (S : Finset (Fin n))
    (hT : (Finset.univ.filter (fun q : Fin n => q ∉ S)).Nonempty) :
    (Finset.univ.filter (fun c : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool =>
      parityOnComplAttach S c = 0)).card =
      2 ^ ((Finset.univ.filter (fun q : Fin n => q ∉ S)).card - 1) := by
  classical
  letI : Nonempty ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) :=
    ⟨⟨hT.choose, hT.choose_spec⟩⟩
  have hfilter : (Finset.univ.filter (fun c : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool =>
      parityOnComplAttach S c = 0)) =
      (Finset.univ.filter (fun c : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool =>
        parityWeight c = 0)) := by
    apply Finset.filter_congr
    intro c _
    rw [parityOnComplAttach_eq_parityWeight]
  rw [hfilter, card_parityWeight_zero (α := ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)))]
  have hcard : (Finset.univ.filter (fun q : Fin n => q ∉ S)).card = n - S.card := by
    rw [← Finset.sdiff_eq_filter, Finset.card_sdiff]
    simp
  rw [Fintype.card_coe, hcard]

/-- Counting the complement assignments with complement parity `1`. -/
lemma card_parityOnComplAttach_one {n : ℕ} (S : Finset (Fin n))
    (hT : (Finset.univ.filter (fun q : Fin n => q ∉ S)).Nonempty) :
    (Finset.univ.filter (fun c : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool =>
      parityOnComplAttach S c = 1)).card =
      2 ^ ((Finset.univ.filter (fun q : Fin n => q ∉ S)).card - 1) := by
  classical
  letI : Nonempty ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) :=
    ⟨⟨hT.choose, hT.choose_spec⟩⟩
  have hfilter : (Finset.univ.filter (fun c : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool =>
      parityOnComplAttach S c = 1)) =
      (Finset.univ.filter (fun c : ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)) → Bool =>
        parityWeight c = 1)) := by
    apply Finset.filter_congr
    intro c _
    rw [parityOnComplAttach_eq_parityWeight]
  rw [hfilter, card_parityWeight_one (α := ↥(Finset.univ.filter (fun q : Fin n => q ∉ S)))]
  have hcard : (Finset.univ.filter (fun q : Fin n => q ∉ S)).card = n - S.card := by
    rw [← Finset.sdiff_eq_filter, Finset.card_sdiff]
    simp
  rw [Fintype.card_coe, hcard]

end QuantumComplexityTheory.Shallow2DBoundary
