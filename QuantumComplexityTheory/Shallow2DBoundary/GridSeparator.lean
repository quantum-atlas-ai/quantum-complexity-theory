/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.EffectiveGraph
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-!

# L9.22, cross-column separators of the `s × s` grid are `Θ(s)` (partial)

Source: `P12` lemma 3 (with remark 3.1), inventory L9.22: the `s×s` grid has treewidth `s` and its
minimal balanced separator is `Θ(s)`; separators cannot directly give algorithms because the
graph-state rank across a column separator is `2^s` while the residual pathwidth is `2`.

**What is formalised.** The separator half, in a minimal graph model: grid vertices `GridV W H`, the
grid adjacency `gridAdj` (horizontal/vertical neighbours), paths avoiding a vertex set `S`
(`PathAvoid`), and `SeparatesLR hW S` meaning no row's leftmost-to-rightmost pair is connected
outside `S`. Then:

* `row_path_avoid`: if a row is disjoint from `S`, its whole row is a path outside `S`;
* `separator_card_ge`: every `S` that blocks all these row paths has at least `H` vertices
  (pigeonhole: each row must meet `S`, and choosing one vertex per row is injective into `S`);
* `column_separator`: the middle column is such a separator and has exactly `H` vertices;
* `square_separator_theta`: for the `s×s` grid the minimum size is exactly `s` — both an `s`-vertex
  separator and the lower bound `s` for every separator.

**Not formalised.** Treewidth `= s` and the "balanced" qualifier (the two sides of the middle column
are balanced, but the balanced-separator lower bound is not proved), and the algorithmic remark
(cross-column rank `2^s`, residual pathwidth `2`, which live in other modules). Hence the item is
recorded as **partial**.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.GridSeparator

open QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-- Grid adjacency: two vertices are neighbours when they share a row with adjacent columns, or a
column with adjacent rows. -/
def gridAdj {W H : ℕ} (u v : GridV W H) : Prop :=
  (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) ∨
    (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val))

/-- A path from `u` to `v` that avoids the vertex set `S`, as an inductive predicate. -/
inductive PathAvoid {W H : ℕ} (S : Finset (GridV W H)) : GridV W H → GridV W H → Prop
  | refl {v : GridV W H} (hv : v ∉ S) : PathAvoid S v v
  | step {u v w : GridV W H} (h : PathAvoid S u v) (hv : v ∉ S) (hvw : gridAdj v w)
      (hw : w ∉ S) : PathAvoid S u w

/-- **No row's left-to-right pair is connected outside `S`.** -/
def SeparatesLR {W H : ℕ} (hW : 0 < W) (S : Finset (GridV W H)) : Prop :=
  ∀ r : Fin H,
    ¬ PathAvoid S ((⟨0, hW⟩ : Fin W), r) ((⟨W - 1, Nat.sub_one_lt (by omega)⟩ : Fin W), r)

/-- **A row disjoint from `S` is a path outside `S`.** -/
lemma row_path_avoid {W H : ℕ} (hW : 0 < W) (S : Finset (GridV W H)) (r : Fin H)
    (hfree : ∀ c : Fin W, (c, r) ∉ S) (c : Fin W) :
    PathAvoid S ((⟨0, hW⟩ : Fin W), r) (c, r) := by
  have aux : ∀ k (hk : k < W),
      PathAvoid S ((⟨0, hW⟩ : Fin W), r) ((⟨k, hk⟩ : Fin W), r) := by
    intro k
    induction k with
    | zero =>
        intro hk
        exact PathAvoid.refl (hfree ⟨0, hW⟩)
    | succ k ih =>
        intro hk
        have hkW : k < W := by omega
        have hstep : gridAdj (((⟨k, hkW⟩ : Fin W)), r) ((⟨k + 1, hk⟩ : Fin W), r) := by
          refine Or.inl ⟨rfl, Or.inl ?_⟩
          rfl
        exact PathAvoid.step (ih hkW) (hfree ⟨k, hkW⟩) hstep (hfree ⟨k + 1, hk⟩)
  exact aux c.val c.2

/-- **Pigeonhole step**: blocking every row path forces at least `H` vertices. -/
theorem separator_card_ge {W H : ℕ} (hW : 0 < W) (S : Finset (GridV W H))
    (hsep : SeparatesLR hW S) : H ≤ S.card := by
  classical
  -- each row must meet `S`
  have hhit : ∀ r : Fin H, ∃ c : Fin W, (c, r) ∈ S := by
    intro r
    by_contra h
    push Not at h
    exact hsep r (row_path_avoid hW S r h ⟨W - 1, Nat.sub_one_lt (by omega)⟩)
  choose c hc using hhit
  let F : Fin H → GridV W H := fun r => (c r, r)
  have hF : ∀ r, F r ∈ S := fun r => hc r
  have hinj : Function.Injective F := by
    intro a b hab
    have := congrArg Prod.snd hab
    simpa [F] using this
  have hcard : (Finset.univ.image F).card = H := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hsub : Finset.univ.image F ⊆ S := by
    intro v hv
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hv
    exact hF r
  have := Finset.card_le_card hsub
  omega

/-- The column index can change by at most one along a grid edge. -/
lemma gridAdj_col_le {W H : ℕ} {a b : GridV W H} (h : gridAdj a b) :
    b.1.val ≤ a.1.val + 1 := by
  unfold gridAdj at h
  rcases h with ⟨hsame, hstep⟩ | ⟨hsame, hstep⟩
  · omega
  · omega

/-- **Invariant**: a path avoiding the column `c` cannot end right of `c` if it starts left of it. -/
lemma pathAvoid_col_lt {W H : ℕ} {S : Finset (GridV W H)} {c : ℕ}
    (hS : ∀ v : GridV W H, v ∈ S ↔ v.1.val = c) :
    ∀ {u v : GridV W H}, PathAvoid S u v → u.1.val < c → v.1.val < c := by
  intro u v h
  induction h with
  | refl hv =>
      intro hu
      exact hu
  | step hpath hv hvw hw ih =>
      intro hu
      have hmid : _ < c := ih hu
      have hle := gridAdj_col_le hvw
      have hvne : _ ≠ c := fun hc => hv ((hS _).mpr hc)
      have hwne : _ ≠ c := fun hc => hw ((hS _).mpr hc)
      omega

/-- **The middle column is a separator of size `H`.** -/
theorem column_separator {W H : ℕ} (hW : 3 ≤ W) :
    ∃ S : Finset (GridV W H), S.card = H ∧ SeparatesLR (by omega : 0 < W) S := by
  classical
  set c : ℕ := W / 2 with hc
  have hc0 : 0 < c := by omega
  have hcW : c < W := by omega
  have hcEnd : c < W - 1 := by omega
  let S : Finset (GridV W H) := Finset.univ.filter (fun v => v.1.val = c)
  have hmem : ∀ v : GridV W H, v ∈ S ↔ v.1.val = c := by
    intro v
    rw [show S = Finset.univ.filter (fun v : GridV W H => v.1.val = c) from rfl,
      Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨Finset.mem_univ _, h⟩
  have hScard : S.card = H := by
    have himg : S = Finset.univ.image (fun r : Fin H => ((⟨c, hcW⟩ : Fin W), r)) := by
      ext v
      constructor
      · intro hv
        rw [hmem] at hv
        rw [Finset.mem_image]
        refine ⟨v.2, Finset.mem_univ _, ?_⟩
        exact Prod.ext (Fin.ext hv.symm) rfl
      · intro hv
        rw [Finset.mem_image] at hv
        obtain ⟨r, -, rfl⟩ := hv
        exact (hmem _).mpr rfl
    rw [himg, Finset.card_image_of_injective _ (fun a b hab => by
      have := congrArg Prod.snd hab
      simpa using this)]
    simp
  refine ⟨S, hScard, ?_⟩
  intro r hpath
  have hstart : (((⟨0, by omega⟩ : Fin W)), r).1.val < c := hc0
  have hend := pathAvoid_col_lt hmem hpath hstart
  have hendval : (((⟨W - 1, Nat.sub_one_lt (by omega)⟩ : Fin W)), r).1.val = W - 1 := rfl
  omega

/-- **L9.22 (separator half)**: the `s × s` grid has an `s`-vertex separator and every separator has
at least `s` vertices, so the minimal cross-column separator is exactly `s`. -/
theorem square_separator_theta (s : ℕ) (hs : 3 ≤ s) :
    (∃ S : Finset (GridV s s), S.card = s ∧ SeparatesLR (by omega : 0 < s) S) ∧
      (∀ S : Finset (GridV s s), SeparatesLR (by omega : 0 < s) S → s ≤ S.card) := by
  constructor
  · obtain ⟨S, hcard, hsep⟩ := column_separator (W := s) (H := s) hs
    exact ⟨S, by simpa using hcard, hsep⟩
  · intro S hsep
    have := separator_card_ge (W := s) (H := s) (by omega) S hsep
    simpa using this

end

end QuantumComplexityTheory.Shallow2DBoundary.GridSeparator
