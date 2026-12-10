/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license including the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.OperatorSupport
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!

# P40-1L, cone separation for the depth-3 `H,V,H` two-row strip

Source: `DELTA2D5-P40.md` §2.1, lemma P40-1L. On the `2 × W` strip (sites `Fin (2W)`, site `(w,h)`
coded as `2w+h`), the two-qubit layers of the depth-3 circuit are

* `H₀`: horizontal `CZ` on the boundary `w — w+1` for **even** `w`,
* `V`: vertical `CZ` on `(w,0) — (w,1)` for every `w`,
* `H₁`: horizontal `CZ` on the boundary `w — w+1` for **odd** `w`.

In the `applyGates` order (head = last applied) the two-qubit gates read `H₁ ++ V ++ H₀`. For the left
region `L = {columns ≤ c−1}` and right region `R = {columns ≥ c+3}` the backward cones are disjoint.

**What is formalised.** The gate predicates (`IsHGate`, `IsVGate`, `IsOneQGate`), the column
bookkeeping (`col`, `ColLe`, `ColGe`), the per-layer bound lemmas (each layer preserves a column
bound of the right parity) and the final disjointness (`cone_separation`). Gate lists are described
by predicates, not constructed, so the statement covers arbitrary one-qubit gates.

**Not formalised.** Nothing of the geometric claim is left out; the statement is restricted to the
two-row strip as in the source.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.ConeSeparation

open QuantumComplexityTheory.Shallow2DBoundary

/-- The strip site `(w,h)` as an index in `Fin (W*2)` (row-major: `2w + h`). -/
def site (W : ℕ) (w : Fin W) (h : Fin 2) : Fin (W * 2) :=
  finProdFinEquiv (w, h)

/-- The column of a strip site. -/
def col {W : ℕ} (i : Fin (W * 2)) : ℕ := (finProdFinEquiv.symm i).1.val

@[simp] lemma col_site (W : ℕ) (w : Fin W) (h : Fin 2) : col (site W w h) = w.val := by
  simp [col, site]

/-- All sites of the set lie in columns `≤ m`. -/
def ColLe {W : ℕ} (S : Finset (Fin (W * 2))) (m : ℕ) : Prop := ∀ v ∈ S, col v ≤ m

/-- All sites of the set lie in columns `≥ m`. -/
def ColGe {W : ℕ} (S : Finset (Fin (W * 2))) (m : ℕ) : Prop := ∀ v ∈ S, m ≤ col v

lemma ColLe.mono {W : ℕ} {S : Finset (Fin (W * 2))} {m m' : ℕ} (h : ColLe S m) (hmm : m ≤ m') :
    ColLe S m' := fun v hv => le_trans (h v hv) hmm

lemma ColGe.mono {W : ℕ} {S : Finset (Fin (W * 2))} {m m' : ℕ} (h : ColGe S m) (hmm : m' ≤ m) :
    ColGe S m' := fun v hv => le_trans hmm (h v hv)

/-! ### Gate predicates -/

/-- A one-qubit gate (its support is a single site). -/
def IsOneQGate {n : ℕ} : Gate n → Prop
  | Gate.H _ => True
  | Gate.RY _ _ => True
  | Gate.RZ _ _ => True
  | _ => False

/-- A horizontal gate on the boundary `w — w+1` with `w` of parity `p`. -/
def IsHGate {W : ℕ} (p : ℕ) (g : Gate (W * 2)) : Prop :=
  ∃ (w : ℕ) (hw : w < W) (hw1 : w + 1 < W) (h1 h2 : Fin 2),
    w % 2 = p ∧ g = Gate.CZ (site W ⟨w, hw⟩ h1) (site W ⟨w + 1, hw1⟩ h2)

/-- A vertical gate: both endpoints in the same column. -/
def IsVGate {W : ℕ} (g : Gate (W * 2)) : Prop :=
  ∃ (w : ℕ) (hw : w < W) (h1 h2 : Fin 2), g = Gate.CZ (site W ⟨w, hw⟩ h1) (site W ⟨w, hw⟩ h2)

/-- The list of two-qubit gates of the depth-3 strip: the `H₁` block, then `V`, then `H₀`, with
one-qubit gates allowed anywhere. -/
def IsP40Gates {W : ℕ} (gs : List (Gate (W * 2))) : Prop :=
  ∃ hOdd hV hEven : List (Gate (W * 2)),
    gs = hOdd ++ hV ++ hEven ∧
      (∀ g ∈ hOdd, IsHGate 1 g ∨ IsOneQGate g) ∧
      (∀ g ∈ hV, IsVGate g ∨ IsOneQGate g) ∧
      (∀ g ∈ hEven, IsHGate 0 g ∨ IsOneQGate g)

/-! ### The backward cone -/

/-- Backward cone of a concatenation. -/
lemma bcone_append {n : ℕ} (S : Finset (Fin n)) (a b : List (Gate n)) :
    bcone S (a ++ b) = bcone (bcone S a) b := by
  induction a generalizing S with
  | nil => simp [bcone]
  | cons g gs ih =>
      rw [List.cons_append, bcone_cons, bcone_cons, ih]

/-- The set step of one gate. -/
def stepSet {n : ℕ} (S : Finset (Fin n)) (g : Gate n) : Finset (Fin n) :=
  if (S ∩ gateSupport g).Nonempty then S ∪ gateSupport g else S

lemma bcone_cons_eq {n : ℕ} (S : Finset (Fin n)) (g : Gate n) (gs : List (Gate n)) :
    bcone S (g :: gs) = bcone (stepSet S g) gs := rfl

lemma stepSet_subset {n : ℕ} (S : Finset (Fin n)) (g : Gate n) :
    stepSet S g ⊆ S ∪ gateSupport g := by
  unfold stepSet
  split_ifs with h
  · exact le_rfl
  · exact Finset.subset_union_left

/-- The one-site step leaves the set unchanged. -/
lemma stepSet_singleton {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (if (S ∩ ({i} : Finset (Fin n))).Nonempty then S ∪ {i} else S) = S := by
  by_cases h : i ∈ S
  · have hne : (S ∩ ({i} : Finset (Fin n))).Nonempty := ⟨i, by simp [h]⟩
    rw [ite_eq_left hne, show S ∪ {i} = S from by
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro (hx | hx)
        · exact hx
        · exact hx ▸ h
      · exact Or.inl]
  · have hne : ¬ (S ∩ ({i} : Finset (Fin n))).Nonempty := by
      rintro ⟨x, hx⟩
      rw [Finset.mem_inter, Finset.mem_singleton] at hx
      exact h (hx.2 ▸ hx.1)
    rw [ite_eq_right hne]

/-- One-qubit gates do not change the backward cone. -/
lemma stepSet_oneq {n : ℕ} (S : Finset (Fin n)) {g : Gate n} (hg : IsOneQGate g) :
    stepSet S g = S := by
  cases g with
  | H i => simpa [stepSet, gateSupport] using stepSet_singleton S i
  | RY i θ => simpa [stepSet, gateSupport] using stepSet_singleton S i
  | RZ i φ => simpa [stepSet, gateSupport] using stepSet_singleton S i
  | CZ i j => simp [IsOneQGate] at hg
  | CPhase i j θ => simp [IsOneQGate] at hg

@[simp] lemma gateSupport_cz {n : ℕ} (i j : Fin n) :
    gateSupport (Gate.CZ i j) = ({i, j} : Finset (Fin n)) := rfl

/-! ### One gate preserves a column bound of matching parity -/

/-- For a horizontal gate with odd left column and an **even** upper bound: the two endpoint
columns are `≤ B`. -/
lemma hOdd_endpoints_le {W : ℕ} {S : Finset (Fin (W * 2))} (B w : ℕ) (hB : B % 2 = 0)
    (hp : w % 2 = 1) (hw : w < W) (hw1 : w + 1 < W) (h1 h2 : Fin 2) (hS : ColLe S B)
    (hcond : (S ∩ gateSupport (Gate.CZ (site W ⟨w, hw⟩ h1) (site W ⟨w + 1, hw1⟩ h2))).Nonempty) :
    col (site W ⟨w, hw⟩ h1) ≤ B ∧ col (site W ⟨w + 1, hw1⟩ h2) ≤ B := by
  obtain ⟨u, hu⟩ := hcond
  rw [Finset.mem_inter] at hu
  obtain ⟨huS, husup⟩ := hu
  simp only [gateSupport_cz, Finset.mem_insert, Finset.mem_singleton] at husup
  have hw_le : w ≤ B := by
    rcases husup with rfl | rfl
    · simpa using hS _ huS
    · have := hS _ huS
      simp only [col_site] at this
      omega
  have hw1_le : w + 1 ≤ B := by
    rcases husup with rfl | rfl
    · have hle : w ≤ B := by simpa using hS _ huS
      have hne : w ≠ B := by intro h; omega
      omega
    · simpa using hS _ huS
  exact ⟨by simpa using hw_le, by simpa using hw1_le⟩

/-- For a horizontal gate with even left column and an **odd** upper bound. -/
lemma hEven_endpoints_le {W : ℕ} {S : Finset (Fin (W * 2))} (B w : ℕ) (hB : B % 2 = 1)
    (hp : w % 2 = 0) (hw : w < W) (hw1 : w + 1 < W) (h1 h2 : Fin 2) (hS : ColLe S B)
    (hcond : (S ∩ gateSupport (Gate.CZ (site W ⟨w, hw⟩ h1) (site W ⟨w + 1, hw1⟩ h2))).Nonempty) :
    col (site W ⟨w, hw⟩ h1) ≤ B ∧ col (site W ⟨w + 1, hw1⟩ h2) ≤ B := by
  obtain ⟨u, hu⟩ := hcond
  rw [Finset.mem_inter] at hu
  obtain ⟨huS, husup⟩ := hu
  simp only [gateSupport_cz, Finset.mem_insert, Finset.mem_singleton] at husup
  have hw_le : w ≤ B := by
    rcases husup with rfl | rfl
    · simpa using hS _ huS
    · have := hS _ huS
      simp only [col_site] at this
      omega
  have hw1_le : w + 1 ≤ B := by
    rcases husup with rfl | rfl
    · have hle : w ≤ B := by simpa using hS _ huS
      have hne : w ≠ B := by intro h; omega
      omega
    · simpa using hS _ huS
  exact ⟨by simpa using hw_le, by simpa using hw1_le⟩

/-- For a horizontal gate with odd left column and an **odd** lower bound. -/
lemma hOdd_endpoints_ge {W : ℕ} {S : Finset (Fin (W * 2))} (B w : ℕ) (hB : B % 2 = 1)
    (hp : w % 2 = 1) (hw : w < W) (hw1 : w + 1 < W) (h1 h2 : Fin 2) (hS : ColGe S B)
    (hcond : (S ∩ gateSupport (Gate.CZ (site W ⟨w, hw⟩ h1) (site W ⟨w + 1, hw1⟩ h2))).Nonempty) :
    B ≤ col (site W ⟨w, hw⟩ h1) ∧ B ≤ col (site W ⟨w + 1, hw1⟩ h2) := by
  obtain ⟨u, hu⟩ := hcond
  rw [Finset.mem_inter] at hu
  obtain ⟨huS, husup⟩ := hu
  simp only [gateSupport_cz, Finset.mem_insert, Finset.mem_singleton] at husup
  have hw_ge : B ≤ w := by
    rcases husup with rfl | rfl
    · simpa using hS _ huS
    · have hge : B ≤ w + 1 := by simpa using hS _ huS
      have hne : w + 1 ≠ B := by intro h; omega
      omega
  have hw1_ge : B ≤ w + 1 := by
    rcases husup with rfl | rfl
    · have := hS _ huS
      simp only [col_site] at this
      omega
    · simpa using hS _ huS
  exact ⟨by simpa using hw_ge, by simpa using hw1_ge⟩

/-- For a horizontal gate with even left column and an **even** lower bound. -/
lemma hEven_endpoints_ge {W : ℕ} {S : Finset (Fin (W * 2))} (B w : ℕ) (hB : B % 2 = 0)
    (hp : w % 2 = 0) (hw : w < W) (hw1 : w + 1 < W) (h1 h2 : Fin 2) (hS : ColGe S B)
    (hcond : (S ∩ gateSupport (Gate.CZ (site W ⟨w, hw⟩ h1) (site W ⟨w + 1, hw1⟩ h2))).Nonempty) :
    B ≤ col (site W ⟨w, hw⟩ h1) ∧ B ≤ col (site W ⟨w + 1, hw1⟩ h2) := by
  obtain ⟨u, hu⟩ := hcond
  rw [Finset.mem_inter] at hu
  obtain ⟨huS, husup⟩ := hu
  simp only [gateSupport_cz, Finset.mem_insert, Finset.mem_singleton] at husup
  have hw_ge : B ≤ w := by
    rcases husup with rfl | rfl
    · simpa using hS _ huS
    · have hge : B ≤ w + 1 := by simpa using hS _ huS
      have hne : w + 1 ≠ B := by intro h; omega
      omega
  have hw1_ge : B ≤ w + 1 := by
    rcases husup with rfl | rfl
    · have := hS _ huS
      simp only [col_site] at this
      omega
    · simpa using hS _ huS
  exact ⟨by simpa using hw_ge, by simpa using hw1_ge⟩

/-- A step with an odd-boundary horizontal gate preserves an even upper bound. -/
lemma hStep_colLe_odd {W : ℕ} {S : Finset (Fin (W * 2))} {g : Gate (W * 2)}
    (B : ℕ) (hB : B % 2 = 0) (hS : ColLe S B) (hg : IsHGate 1 g) :
    ColLe (stepSet S g) B := by
  obtain ⟨w, hw, hw1, h1, h2, hp, rfl⟩ := hg
  by_cases hcond : (S ∩ gateSupport (Gate.CZ (site W ⟨w, hw⟩ h1) (site W ⟨w + 1, hw1⟩ h2))).Nonempty
  · rw [stepSet, ite_eq_left hcond]
    obtain ⟨hL, hR⟩ := hOdd_endpoints_le B w hB hp hw hw1 h1 h2 hS hcond
    intro v hv
    rw [Finset.mem_union] at hv
    rcases hv with hvS | hvsup
    · exact hS v hvS
    · simp only [gateSupport_cz, Finset.mem_insert, Finset.mem_singleton] at hvsup
      rcases hvsup with rfl | rfl
      · exact hL
      · exact hR
  · rw [stepSet, ite_eq_right hcond]
    exact hS

/-- A step with an even-boundary horizontal gate preserves an odd upper bound. -/
lemma hStep_colLe_even {W : ℕ} {S : Finset (Fin (W * 2))} {g : Gate (W * 2)}
    (B : ℕ) (hB : B % 2 = 1) (hS : ColLe S B) (hg : IsHGate 0 g) :
    ColLe (stepSet S g) B := by
  obtain ⟨w, hw, hw1, h1, h2, hp, rfl⟩ := hg
  by_cases hcond : (S ∩ gateSupport (Gate.CZ (site W ⟨w, hw⟩ h1) (site W ⟨w + 1, hw1⟩ h2))).Nonempty
  · rw [stepSet, ite_eq_left hcond]
    obtain ⟨hL, hR⟩ := hEven_endpoints_le B w hB hp hw hw1 h1 h2 hS hcond
    intro v hv
    rw [Finset.mem_union] at hv
    rcases hv with hvS | hvsup
    · exact hS v hvS
    · simp only [gateSupport_cz, Finset.mem_insert, Finset.mem_singleton] at hvsup
      rcases hvsup with rfl | rfl
      · exact hL
      · exact hR
  · rw [stepSet, ite_eq_right hcond]
    exact hS

/-- A step with an odd-boundary horizontal gate preserves an odd lower bound. -/
lemma hStep_colGe_odd {W : ℕ} {S : Finset (Fin (W * 2))} {g : Gate (W * 2)}
    (B : ℕ) (hB : B % 2 = 1) (hS : ColGe S B) (hg : IsHGate 1 g) :
    ColGe (stepSet S g) B := by
  obtain ⟨w, hw, hw1, h1, h2, hp, rfl⟩ := hg
  by_cases hcond : (S ∩ gateSupport (Gate.CZ (site W ⟨w, hw⟩ h1) (site W ⟨w + 1, hw1⟩ h2))).Nonempty
  · rw [stepSet, ite_eq_left hcond]
    obtain ⟨hL, hR⟩ := hOdd_endpoints_ge B w hB hp hw hw1 h1 h2 hS hcond
    intro v hv
    rw [Finset.mem_union] at hv
    rcases hv with hvS | hvsup
    · exact hS v hvS
    · simp only [gateSupport_cz, Finset.mem_insert, Finset.mem_singleton] at hvsup
      rcases hvsup with rfl | rfl
      · exact hL
      · exact hR
  · rw [stepSet, ite_eq_right hcond]
    exact hS

/-- A step with an even-boundary horizontal gate preserves an even lower bound. -/
lemma hStep_colGe_even {W : ℕ} {S : Finset (Fin (W * 2))} {g : Gate (W * 2)}
    (B : ℕ) (hB : B % 2 = 0) (hS : ColGe S B) (hg : IsHGate 0 g) :
    ColGe (stepSet S g) B := by
  obtain ⟨w, hw, hw1, h1, h2, hp, rfl⟩ := hg
  by_cases hcond : (S ∩ gateSupport (Gate.CZ (site W ⟨w, hw⟩ h1) (site W ⟨w + 1, hw1⟩ h2))).Nonempty
  · rw [stepSet, ite_eq_left hcond]
    obtain ⟨hL, hR⟩ := hEven_endpoints_ge B w hB hp hw hw1 h1 h2 hS hcond
    intro v hv
    rw [Finset.mem_union] at hv
    rcases hv with hvS | hvsup
    · exact hS v hvS
    · simp only [gateSupport_cz, Finset.mem_insert, Finset.mem_singleton] at hvsup
      rcases hvsup with rfl | rfl
      · exact hL
      · exact hR
  · rw [stepSet, ite_eq_right hcond]
    exact hS

/-- A step with a vertical gate preserves a column upper bound. -/
lemma vStep_colLe {W : ℕ} {S : Finset (Fin (W * 2))} {g : Gate (W * 2)}
    (B : ℕ) (hS : ColLe S B) (hg : IsVGate g) : ColLe (stepSet S g) B := by
  obtain ⟨w, hw, h1, h2, rfl⟩ := hg
  by_cases hcond : (S ∩ gateSupport (Gate.CZ (site W ⟨w, hw⟩ h1) (site W ⟨w, hw⟩ h2))).Nonempty
  · rw [stepSet, ite_eq_left hcond]
    obtain ⟨u, hu⟩ := hcond
    rw [Finset.mem_inter] at hu
    obtain ⟨huS, husup⟩ := hu
    simp only [gateSupport_cz, Finset.mem_insert, Finset.mem_singleton] at husup
    have hu_col : col u = w := by
      rcases husup with rfl | rfl <;> simp
    have hwB : w ≤ B := by
      have := hS _ huS
      rwa [hu_col] at this
    intro v hv
    rw [Finset.mem_union] at hv
    rcases hv with hvS | hvsup
    · exact hS v hvS
    · simp only [gateSupport_cz, Finset.mem_insert, Finset.mem_singleton] at hvsup
      rcases hvsup with rfl | rfl <;> simpa using hwB
  · rw [stepSet, ite_eq_right hcond]
    exact hS

/-- A step with a vertical gate preserves a column lower bound. -/
lemma vStep_colGe {W : ℕ} {S : Finset (Fin (W * 2))} {g : Gate (W * 2)}
    (B : ℕ) (hS : ColGe S B) (hg : IsVGate g) : ColGe (stepSet S g) B := by
  obtain ⟨w, hw, h1, h2, rfl⟩ := hg
  by_cases hcond : (S ∩ gateSupport (Gate.CZ (site W ⟨w, hw⟩ h1) (site W ⟨w, hw⟩ h2))).Nonempty
  · rw [stepSet, ite_eq_left hcond]
    obtain ⟨u, hu⟩ := hcond
    rw [Finset.mem_inter] at hu
    obtain ⟨huS, husup⟩ := hu
    simp only [gateSupport_cz, Finset.mem_insert, Finset.mem_singleton] at husup
    have hu_col : col u = w := by
      rcases husup with rfl | rfl <;> simp
    have hBw : B ≤ w := by
      have := hS _ huS
      rwa [hu_col] at this
    intro v hv
    rw [Finset.mem_union] at hv
    rcases hv with hvS | hvsup
    · exact hS v hvS
    · simp only [gateSupport_cz, Finset.mem_insert, Finset.mem_singleton] at hvsup
      rcases hvsup with rfl | rfl <;> simpa using hBw
  · rw [stepSet, ite_eq_right hcond]
    exact hS

/-! ### Blocks of same-layer gates -/

/-- An odd-boundary horizontal block preserves an even upper bound. -/
lemma hOddBlock_colLe {W : ℕ} (B : ℕ) (hB : B % 2 = 0) (lst : List (Gate (W * 2)))
    (H : ∀ g ∈ lst, IsHGate 1 g ∨ IsOneQGate g) (S : Finset (Fin (W * 2))) (hS : ColLe S B) :
    ColLe (bcone S lst) B := by
  induction lst generalizing S with
  | nil => exact hS
  | cons g gs ih =>
      rw [bcone_cons_eq]
      have hS' : ColLe (stepSet S g) B := by
        rcases H g (by simp) with hg | hg
        · exact hStep_colLe_odd B hB hS hg
        · rw [stepSet_oneq S hg]; exact hS
      have htail : ∀ g' ∈ gs, _ := fun g' hg' => H g' (by simp [hg'])
      exact ih htail (stepSet S g) hS'

/-- An even-boundary horizontal block preserves an odd upper bound. -/
lemma hEvenBlock_colLe {W : ℕ} (B : ℕ) (hB : B % 2 = 1) (lst : List (Gate (W * 2)))
    (H : ∀ g ∈ lst, IsHGate 0 g ∨ IsOneQGate g) (S : Finset (Fin (W * 2))) (hS : ColLe S B) :
    ColLe (bcone S lst) B := by
  induction lst generalizing S with
  | nil => exact hS
  | cons g gs ih =>
      rw [bcone_cons_eq]
      have hS' : ColLe (stepSet S g) B := by
        rcases H g (by simp) with hg | hg
        · exact hStep_colLe_even B hB hS hg
        · rw [stepSet_oneq S hg]; exact hS
      have htail : ∀ g' ∈ gs, _ := fun g' hg' => H g' (by simp [hg'])
      exact ih htail (stepSet S g) hS'

/-- A vertical block preserves a column upper bound. -/
lemma vBlock_colLe {W : ℕ} (B : ℕ) (lst : List (Gate (W * 2)))
    (H : ∀ g ∈ lst, IsVGate g ∨ IsOneQGate g) (S : Finset (Fin (W * 2))) (hS : ColLe S B) :
    ColLe (bcone S lst) B := by
  induction lst generalizing S with
  | nil => exact hS
  | cons g gs ih =>
      rw [bcone_cons_eq]
      have hS' : ColLe (stepSet S g) B := by
        rcases H g (by simp) with hg | hg
        · exact vStep_colLe B hS hg
        · rw [stepSet_oneq S hg]; exact hS
      have htail : ∀ g' ∈ gs, _ := fun g' hg' => H g' (by simp [hg'])
      exact ih htail (stepSet S g) hS'

/-- An odd-boundary horizontal block preserves an odd lower bound. -/
lemma hOddBlock_colGe {W : ℕ} (B : ℕ) (hB : B % 2 = 1) (lst : List (Gate (W * 2)))
    (H : ∀ g ∈ lst, IsHGate 1 g ∨ IsOneQGate g) (S : Finset (Fin (W * 2))) (hS : ColGe S B) :
    ColGe (bcone S lst) B := by
  induction lst generalizing S with
  | nil => exact hS
  | cons g gs ih =>
      rw [bcone_cons_eq]
      have hS' : ColGe (stepSet S g) B := by
        rcases H g (by simp) with hg | hg
        · exact hStep_colGe_odd B hB hS hg
        · rw [stepSet_oneq S hg]; exact hS
      have htail : ∀ g' ∈ gs, _ := fun g' hg' => H g' (by simp [hg'])
      exact ih htail (stepSet S g) hS'

/-- An even-boundary horizontal block preserves an even lower bound. -/
lemma hEvenBlock_colGe {W : ℕ} (B : ℕ) (hB : B % 2 = 0) (lst : List (Gate (W * 2)))
    (H : ∀ g ∈ lst, IsHGate 0 g ∨ IsOneQGate g) (S : Finset (Fin (W * 2))) (hS : ColGe S B) :
    ColGe (bcone S lst) B := by
  induction lst generalizing S with
  | nil => exact hS
  | cons g gs ih =>
      rw [bcone_cons_eq]
      have hS' : ColGe (stepSet S g) B := by
        rcases H g (by simp) with hg | hg
        · exact hStep_colGe_even B hB hS hg
        · rw [stepSet_oneq S hg]; exact hS
      have htail : ∀ g' ∈ gs, _ := fun g' hg' => H g' (by simp [hg'])
      exact ih htail (stepSet S g) hS'

/-- A vertical block preserves a column lower bound. -/
lemma vBlock_colGe {W : ℕ} (B : ℕ) (lst : List (Gate (W * 2)))
    (H : ∀ g ∈ lst, IsVGate g ∨ IsOneQGate g) (S : Finset (Fin (W * 2))) (hS : ColGe S B) :
    ColGe (bcone S lst) B := by
  induction lst generalizing S with
  | nil => exact hS
  | cons g gs ih =>
      rw [bcone_cons_eq]
      have hS' : ColGe (stepSet S g) B := by
        rcases H g (by simp) with hg | hg
        · exact vStep_colGe B hS hg
        · rw [stepSet_oneq S hg]; exact hS
      have htail : ∀ g' ∈ gs, _ := fun g' hg' => H g' (by simp [hg'])
      exact ih htail (stepSet S g) hS'

/-! ### The two regions -/

/-- The left region: all sites in columns `≤ c−1`. -/
def leftRegion (W c : ℕ) : Finset (Fin (W * 2)) :=
  Finset.univ.filter fun v => col v ≤ c - 1

/-- The right region: all sites in columns `≥ c+3`. -/
def rightRegion (W c : ℕ) : Finset (Fin (W * 2)) :=
  Finset.univ.filter fun v => c + 3 ≤ col v

lemma leftRegion_colLe (W c : ℕ) : ColLe (leftRegion W c) (c - 1) := by
  intro v hv
  have := (Finset.mem_filter.mp hv).2
  exact this

lemma rightRegion_colGe (W c : ℕ) : ColGe (rightRegion W c) (c + 3) := by
  intro v hv
  have := (Finset.mem_filter.mp hv).2
  exact this

/-! ### Cone separation (P40-1L) -/

/-- **P40-1L**: for the depth-3 `H,V,H` two-row strip, the backward cones of the left region
`{columns ≤ c−1}` and the right region `{columns ≥ c+3}` are disjoint. -/
theorem cone_separation (W c : ℕ) (gs : List (Gate (W * 2))) (hgs : IsP40Gates gs) :
    Disjoint (bcone (leftRegion W c) gs) (bcone (rightRegion W c) gs) := by
  obtain ⟨hOdd, hV, hEven, rfl, hOddP, hVP, hEvenP⟩ := hgs
  rw [List.append_assoc, bcone_append, bcone_append]
  -- the two parities of `c`
  rcases Nat.even_or_odd c with hc | hc
  · obtain ⟨k, rfl⟩ := hc
    -- `c = k + k`: left bound `k+k+1`, right bound `k+k+2`
    have hL1 : ColLe (bcone (leftRegion W (k + k)) hOdd) (k + k) := by
      apply hOddBlock_colLe _ (by omega) _ hOddP
      exact ColLe.mono (leftRegion_colLe W (k + k)) (by omega)
    have hL2 : ColLe (bcone (bcone (leftRegion W (k + k)) hOdd) hV) (k + k) :=
      vBlock_colLe _ _ hVP _ hL1
    have hL3 : ColLe (bcone (bcone (bcone (leftRegion W (k + k)) hOdd) hV) hEven) (k + k + 1) := by
      apply hEvenBlock_colLe _ (by omega) _ hEvenP
      exact ColLe.mono hL2 (by omega)
    have hR1 : ColGe (bcone (rightRegion W (k + k)) hOdd) (k + k + 3) := by
      apply hOddBlock_colGe _ (by omega) _ hOddP
      exact ColGe.mono (rightRegion_colGe W (k + k)) (by omega)
    have hR2 : ColGe (bcone (bcone (rightRegion W (k + k)) hOdd) hV) (k + k + 3) :=
      vBlock_colGe _ _ hVP _ hR1
    have hR3 : ColGe (bcone (bcone (bcone (rightRegion W (k + k)) hOdd) hV) hEven) (k + k + 2) := by
      apply hEvenBlock_colGe _ (by omega) _ hEvenP
      exact ColGe.mono hR2 (by omega)
    refine Finset.disjoint_left.mpr ?_
    intro v hvL hvR
    simp only [bcone_append] at hvL hvR
    have h1 : col v ≤ k + k + 1 := hL3 v hvL
    have h2 : k + k + 2 ≤ col v := hR3 v hvR
    omega
  · obtain ⟨k, rfl⟩ := hc
    -- `c = 2 * k + 1`: left bound `k+k+1`, right bound `k+k+2`
    have hL1 : ColLe (bcone (leftRegion W (2 * k + 1)) hOdd) (2 * k) := by
      apply hOddBlock_colLe _ (by omega) _ hOddP
      exact ColLe.mono (leftRegion_colLe W (2 * k + 1)) (by omega)
    have hL2 : ColLe (bcone (bcone (leftRegion W (2 * k + 1)) hOdd) hV) (2 * k) :=
      vBlock_colLe _ _ hVP _ hL1
    have hL3 : ColLe (bcone (bcone (bcone (leftRegion W (2 * k + 1)) hOdd) hV) hEven) (2 * k + 1) := by
      apply hEvenBlock_colLe _ (by omega) _ hEvenP
      exact ColLe.mono hL2 (by omega)
    have hR1 : ColGe (bcone (rightRegion W (2 * k + 1)) hOdd) (2 * k + 3) := by
      apply hOddBlock_colGe _ (by omega) _ hOddP
      exact ColGe.mono (rightRegion_colGe W (2 * k + 1)) (by omega)
    have hR2 : ColGe (bcone (bcone (rightRegion W (2 * k + 1)) hOdd) hV) (2 * k + 3) :=
      vBlock_colGe _ _ hVP _ hR1
    have hR3 : ColGe (bcone (bcone (bcone (rightRegion W (2 * k + 1)) hOdd) hV) hEven) (2 * k + 2) := by
      apply hEvenBlock_colGe _ (by omega) _ hEvenP
      exact ColGe.mono hR2 (by omega)
    refine Finset.disjoint_left.mpr ?_
    intro v hvL hvR
    simp only [bcone_append] at hvL hvR
    have h1 : col v ≤ 2 * k + 1 := hL3 v hvL
    have h2 : 2 * k + 2 ≤ col v := hR3 v hvR
    omega

end QuantumComplexityTheory.Shallow2DBoundary.ConeSeparation
