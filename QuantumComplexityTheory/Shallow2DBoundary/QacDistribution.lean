/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.PatchCompilation
import QuantumComplexityTheory.Shallow2DBoundary.QacHamiltonian

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!

# P9.35, the original `Q_ac` instance is in the classes `F_CZ_SU2(Δ_m)` and `F_CP(Δ_m)` (partial)

Source: `HARDCLASS-L7-P16.md`, eq. (10), sections 1.4, 2.1 and proposition P16-2(i) of section 4.1.

**The instance.** `n = m (2m+1)` qubits on an `m × (2m+1)` grid (`QV m`; the vertex `(c, r)` is column `c`, row
`r`, 0-based). Pink vertices: the two boundary columns of the odd rows. The other vertices are blue when
`c + r` is odd and yellow when it is even (`qacPink`, `qacBlue`, `qacYellow`). The interaction sublattice `I`
(`qacI`): all horizontal bonds, and the vertical bonds that the rule of eq. (10) does not drop (`qacKeep`: a
vertical bond is dropped when `c + 1 ≡ 0 [4]` and its top vertex is blue, or `c + 1 ≡ 2 [4]` and its top
vertex is yellow).

**What is proved.**

*Structure of `I`.* The bonds split into four classes: horizontal bonds with an even or an odd left column,
vertical bonds with an even or an odd top row. Each class is a matching (`matching_qacHe`, …), the classes are
pairwise disjoint and cover `I` (`union_qac_layers`). For `m = 2` the class of odd top rows is empty.

*The number of layers.* The maximum degree of `I` is `3` for `m = 2` and `4` for `m ≥ 3` (`maxDegree_qacI`):
the vertex `(2, 1)` carries four bonds when `m ≥ 3`, the vertex `(2, 0)` three when `m ≥ 2`, and the classes
are layers. Hence the least number of pairwise disjoint matchings covering `I` (the edge chromatic number
`χ'(I)` of the source, written `Δ_m`) equals the maximum degree (`qac_layer_number`).

*The instance on the register.* `qacEdges`: every bond of `I` with the angle `π/2` (the coupling `J = π/4`).
`qacField`: the deterministic field, `RZ(+(π/2) deg_I(v))` on the qubit `v`, in the convention of `rzMatrix`.
`qacGate`: the preparation gates, explicit matrices of `SU(2)` given by the random parameter `β = (k, p)`:
`X^p` on a pink vertex, `H` on a blue vertex, the rotation `e^{-ikπZ/8}` after `H` on a yellow vertex;
`qacAmp` is the product state they prepare.

*The two definitions agree.* The field cancels the local corrections of the bonds (`rzAngle_add_qacField`),
so the state of the gate model is exactly `e^{-iH_ac}` applied to the product state (`qac_evolution_eq`, with
the Hamiltonian of `QacHamiltonian.lean`). The output distribution `q_ac(·|β)` defined through the
Hamiltonian and the one defined through the gates coincide (`qacDist_eq_hamiltonian`).

*Membership.* `quench_mem_of_graph`: on any graph whose bonds split into pairwise disjoint matchings, the
quench distribution is in both classes (the generic form of `PatchCompilation.quench_mem`). `p9_35`: for
every `m ≥ 2` and every `β`, `q_ac(·|β)` is in `F_CZ_SU2(Δ_m)` and in `F_CP(Δ_m)` with `Δ_m = 3` for `m = 2`
and `4` for `m ≥ 3`, the maximum degree of `I`.

*The whole family.* The parameters form the finite set `qacS` of cardinality `4^{#Y} 2^{#P}` (`card_qacS`);
the data read from `β` concern at most `n` vertices (`qac_param_le`). `tvd_jointUniform`: the total-variation
distance of the joint distributions is the mean of the conditional distances; `tvd_jointUniform_le_of_le`,
`tvd_qacJoint_le`: a bound that holds for every member of the family holds for the joint distribution.

**Not formalised** (hence "partial"): the running time needed to compute the member from `β`; the repository
has no model of computation. The conditional hardness of section 4.2 (conjectures C1, C1enumi) is not part of
proposition P16-2(i).

*Numerical check.* a probe script: the table of section 1.1, the layers of section 1.4,
the dense exponential of eq. (10) for `m = 2`, the output distributions for `m = 2, 3`, and all `4096`
parameters of the family for `m = 2`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.QacDistribution

open scoped _root_.Matrix BigOperators
open ExactCompilation KonigLayers PatchCompilation QacHamiltonian

noncomputable section

/-! ### The grid of the instance and the interaction sublattice `I` -/

section Grid

variable {m : ℕ}

/-- A vertex of the `m × (2m+1)` grid of the instance: `(c, r)` is column `c`, row `r` (0-based). -/
abbrev QV (m : ℕ) := GridV (2 * m + 1) m

/-- Pink vertex: the leftmost or rightmost column of an odd row. -/
abbrev qacPink (v : QV m) : Prop := v.2.val % 2 = 1 ∧ (v.1.val = 0 ∨ v.1.val = 2 * m)

/-- Blue vertex: not pink, with `c + r` odd. -/
abbrev qacBlue (v : QV m) : Prop := ¬ qacPink v ∧ (v.1.val + v.2.val) % 2 = 1

/-- Yellow vertex: not pink, with `c + r` even. -/
abbrev qacYellow (v : QV m) : Prop := ¬ qacPink v ∧ (v.1.val + v.2.val) % 2 = 0

/-- A horizontal bond `(c, r) — (c+1, r)`, from left to right. -/
abbrev IsQH (e : QV m × QV m) : Prop := e.2.1.val = e.1.1.val + 1 ∧ e.1.2 = e.2.2

/-- A vertical bond `(c, r) — (c, r+1)`, from top to bottom. -/
abbrev IsQD (e : QV m × QV m) : Prop := e.2.2.val = e.1.2.val + 1 ∧ e.1.1 = e.2.1

/-- The rule of eq. (10) for vertical bonds, in 0-based columns: the bond whose top vertex is in
column `c` is dropped when `c + 1 ≡ 0 [4]` and that vertex is blue, or `c + 1 ≡ 2 [4]` and it is yellow.
`qacKeep` says that the bond is not dropped. -/
abbrev qacKeep (e : QV m × QV m) : Prop :=
  ¬ ((e.1.1.val + 1) % 4 = 0 ∧ qacBlue e.1) ∧ ¬ ((e.1.1.val + 1) % 4 = 2 ∧ qacYellow e.1)

/-- The interaction sublattice `I`: all horizontal bonds and the kept vertical bonds. -/
def qacI (m : ℕ) : Finset (QV m × QV m) :=
  Finset.univ.filter fun e => IsQH e ∨ (IsQD e ∧ qacKeep e)

/-- The horizontal bonds with an even left column. -/
def qacHe (m : ℕ) : Finset (QV m × QV m) := (qacI m).filter fun e => IsQH e ∧ e.1.1.val % 2 = 0

/-- The horizontal bonds with an odd left column. -/
def qacHo (m : ℕ) : Finset (QV m × QV m) := (qacI m).filter fun e => IsQH e ∧ e.1.1.val % 2 = 1

/-- The vertical bonds with an even top row. -/
def qacVe (m : ℕ) : Finset (QV m × QV m) := (qacI m).filter fun e => IsQD e ∧ e.1.2.val % 2 = 0

/-- The vertical bonds with an odd top row. -/
def qacVo (m : ℕ) : Finset (QV m × QV m) := (qacI m).filter fun e => IsQD e ∧ e.1.2.val % 2 = 1

lemma mem_qacI {e : QV m × QV m} : e ∈ qacI m ↔ IsQH e ∨ (IsQD e ∧ qacKeep e) := by
  simp [qacI]

lemma mem_qacHe {e : QV m × QV m} : e ∈ qacHe m ↔ (e ∈ qacI m ∧ IsQH e ∧ e.1.1.val % 2 = 0) := by
  simp [qacHe]

lemma mem_qacHo {e : QV m × QV m} : e ∈ qacHo m ↔ (e ∈ qacI m ∧ IsQH e ∧ e.1.1.val % 2 = 1) := by
  simp [qacHo]

lemma mem_qacVe {e : QV m × QV m} : e ∈ qacVe m ↔ (e ∈ qacI m ∧ IsQD e ∧ e.1.2.val % 2 = 0) := by
  simp [qacVe]

lemma mem_qacVo {e : QV m × QV m} : e ∈ qacVo m ↔ (e ∈ qacI m ∧ IsQD e ∧ e.1.2.val % 2 = 1) := by
  simp [qacVo]

/-- A bond cannot be horizontal and vertical at once. -/
lemma not_isQH_and_isQD {e : QV m × QV m} (h : IsQH e) : ¬ IsQD e := by
  rintro ⟨h1, h2⟩
  have : e.1.2 = e.2.2 := h.2
  have : e.2.2.val = e.1.2.val := by rw [h.2]
  omega

/-- A set of downward bonds all of whose top rows have one parity is a matching. -/
lemma matching_of_downward {W H : ℕ} {M : Finset (GridV W H × GridV W H)} {r : ℕ}
    (hM : ∀ e ∈ M, e.2.2.val = e.1.2.val + 1 ∧ e.1.1 = e.2.1 ∧ e.1.2.val % 2 = r) : matching M := by
  intro e he f hf hsh
  obtain ⟨h1, h2, h3⟩ := hM e he
  obtain ⟨h1', h2', h3'⟩ := hM f hf
  have ec : e.1.1.val = e.2.1.val := congrArg Fin.val h2
  have fc : f.1.1.val = f.2.1.val := congrArg Fin.val h2'
  rcases hsh with h | h | h | h
  · have a : e.1.1.val = f.1.1.val := by rw [h]
    have b : e.1.2.val = f.1.2.val := by rw [h]
    exact edge_ext a b (by omega) (by omega)
  · have a : e.1.2.val = f.2.2.val := by rw [h]
    omega
  · have a : e.2.2.val = f.1.2.val := by rw [h]
    omega
  · have a : e.2.2.val = f.2.2.val := by rw [h]
    exact edge_ext (by rw [ec, fc, h]) (by omega) (by rw [h]) (by rw [h])

/-- **Each congruence class is a matching.** -/
lemma matching_qacHe : matching (qacHe m) :=
  matching_of_horizontal (r := 0) fun e he => by
    have h := mem_qacHe.mp he
    exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩

lemma matching_qacHo : matching (qacHo m) :=
  matching_of_horizontal (r := 1) fun e he => by
    have h := mem_qacHo.mp he
    exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩

lemma matching_qacVe : matching (qacVe m) :=
  matching_of_downward (r := 0) fun e he => by
    have h := mem_qacVe.mp he
    exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩

lemma matching_qacVo : matching (qacVo m) :=
  matching_of_downward (r := 1) fun e he => by
    have h := mem_qacVo.mp he
    exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩

/-- **The four classes are pairwise disjoint.** -/
lemma disjoint_qacHe_qacHo : Disjoint (qacHe m) (qacHo m) := by
  rw [Finset.disjoint_left]
  intro e he ho
  exact absurd (mem_qacHe.mp he).2.2 (by have := (mem_qacHo.mp ho).2.2; omega)

lemma disjoint_qacVe_qacVo : Disjoint (qacVe m) (qacVo m) := by
  rw [Finset.disjoint_left]
  intro e he ho
  exact absurd (mem_qacVe.mp he).2.2 (by have := (mem_qacVo.mp ho).2.2; omega)

lemma disjoint_qacH_qacV {A : Finset (QV m × QV m)} {B : Finset (QV m × QV m)}
    (hA : ∀ e ∈ A, IsQH e) (hB : ∀ e ∈ B, IsQD e) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro e heA heB
  exact not_isQH_and_isQD (hA e heA) (hB e heB)

lemma disjoint_qacHe_qacVe : Disjoint (qacHe m) (qacVe m) :=
  disjoint_qacH_qacV (fun _ he => (mem_qacHe.mp he).2.1) (fun _ he => (mem_qacVe.mp he).2.1)

lemma disjoint_qacHe_qacVo : Disjoint (qacHe m) (qacVo m) :=
  disjoint_qacH_qacV (fun _ he => (mem_qacHe.mp he).2.1) (fun _ he => (mem_qacVo.mp he).2.1)

lemma disjoint_qacHo_qacVe : Disjoint (qacHo m) (qacVe m) :=
  disjoint_qacH_qacV (fun _ he => (mem_qacHo.mp he).2.1) (fun _ he => (mem_qacVe.mp he).2.1)

lemma disjoint_qacHo_qacVo : Disjoint (qacHo m) (qacVo m) :=
  disjoint_qacH_qacV (fun _ he => (mem_qacHo.mp he).2.1) (fun _ he => (mem_qacVo.mp he).2.1)

/-- **The four classes cover `I`.** -/
lemma qacHe_subset : qacHe m ⊆ qacI m := Finset.filter_subset _ _
lemma qacHo_subset : qacHo m ⊆ qacI m := Finset.filter_subset _ _
lemma qacVe_subset : qacVe m ⊆ qacI m := Finset.filter_subset _ _
lemma qacVo_subset : qacVo m ⊆ qacI m := Finset.filter_subset _ _

/-- **The four classes cover `I`.** -/
lemma union_qac_layers : qacHe m ∪ qacHo m ∪ qacVe m ∪ qacVo m = qacI m := by
  refine Finset.Subset.antisymm
    (Finset.union_subset (Finset.union_subset (Finset.union_subset qacHe_subset qacHo_subset) qacVe_subset)
      qacVo_subset) ?_
  intro e he
  have hI := mem_qacI.mp he
  rcases hI with hH | hDk
  · rcases Nat.mod_two_eq_zero_or_one e.1.1.val with hc | hc
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_qacHe.mpr ⟨he, hH, hc⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_qacHo.mpr ⟨he, hH, hc⟩)))
  · rcases Nat.mod_two_eq_zero_or_one e.1.2.val with hr | hr
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_qacVe.mpr ⟨he, hDk.1, hr⟩))
    · exact Finset.mem_union_right _ (mem_qacVo.mpr ⟨he, hDk.1, hr⟩)

/-- With one band only (`m = 2`) there is no vertical bond with an odd top row. -/
lemma qacVo_two : qacVo (m := 2) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  have h := mem_qacVo.mp he
  have h1 := h.2.1.1
  have h3 := h.2.2
  have hlt := e.2.2.isLt
  omega

end Grid

/-! ### The number of layers: the maximum degree of `I` -/

section Degree

variable {m : ℕ}

/-- The vertex `(c, r)` of the grid. -/
def qv (m : ℕ) (c r : ℕ) (hc : c < 2 * m + 1) (hr : r < m) : QV m := (⟨c, hc⟩, ⟨r, hr⟩)

/-- The horizontal bond `(c, r) — (c+1, r)`. -/
def mkQH (m : ℕ) (c r : ℕ) (hc : c + 1 < 2 * m + 1) (hr : r < m) : QV m × QV m :=
  (((⟨c, by omega⟩ : Fin (2 * m + 1)), (⟨r, hr⟩ : Fin m)),
    ((⟨c + 1, hc⟩ : Fin (2 * m + 1)), (⟨r, hr⟩ : Fin m)))

/-- The vertical bond `(c, r) — (c, r+1)`. -/
def mkQD (m : ℕ) (c r : ℕ) (hc : c < 2 * m + 1) (hr : r + 1 < m) : QV m × QV m :=
  (((⟨c, hc⟩ : Fin (2 * m + 1)), (⟨r, by omega⟩ : Fin m)),
    ((⟨c, hc⟩ : Fin (2 * m + 1)), (⟨r + 1, hr⟩ : Fin m)))

/-- The coordinates of a bond: column and row of its first vertex, then of its second vertex. -/
def qvals (e : QV m × QV m) : ℕ × ℕ × ℕ × ℕ := (e.1.1.val, e.1.2.val, e.2.1.val, e.2.2.val)

lemma IsQH_mkQH (m : ℕ) (c r : ℕ) (hc : c + 1 < 2 * m + 1) (hr : r < m) : IsQH (mkQH m c r hc hr) := ⟨rfl, rfl⟩

lemma IsQD_mkQD (m : ℕ) (c r : ℕ) (hc : c < 2 * m + 1) (hr : r + 1 < m) : IsQD (mkQD m c r hc hr) := ⟨rfl, rfl⟩

lemma qvals_mkQH (m : ℕ) (c r : ℕ) (hc : c + 1 < 2 * m + 1) (hr : r < m) :
    qvals (mkQH m c r hc hr) = (c, r, c + 1, r) := rfl

lemma qvals_mkQD (m : ℕ) (c r : ℕ) (hc : c < 2 * m + 1) (hr : r + 1 < m) :
    qvals (mkQD m c r hc hr) = (c, r, c, r + 1) := rfl

/-- Two bonds with different coordinates are different. -/
lemma qne {m : ℕ} {e f : QV m × QV m} (h : qvals e ≠ qvals f) : e ≠ f := fun he => h (by rw [he])

omit m

/-- A set of bonds all through `v` has at most the degree of `v` members. -/
lemma degree_le_card_of_subset {V : Type*} [DecidableEq V] {G : Finset (V × V)} {v : V}
    {s : Finset (V × V)} (h : s ⊆ incident G v) : s.card ≤ degree G v := Finset.card_le_card h

/-- Two edge sets with a witness in one and not in the other are different. -/
lemma layers_ne {V : Type*} [DecidableEq V] {A B : Finset (V × V)} (e : V × V) (hA : e ∈ A) (hB : e ∉ B) :
    A ≠ B := fun h => hB (h ▸ hA)

/-- Cardinalities of literal sets of pairwise different elements. -/
lemma card_pair {V : Type*} [DecidableEq V] {a b : V} (h : a ≠ b) : ({a, b} : Finset V).card = 2 := by
  rw [Finset.card_insert_of_notMem (fun hm => h (Finset.mem_singleton.mp hm)), Finset.card_singleton]

lemma card_triple {V : Type*} [DecidableEq V] {a b c : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    ({a, b, c} : Finset V).card = 3 := by
  rw [Finset.card_insert_of_notMem (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact fun h => by rcases h with h | h <;> [exact h1 h; exact h2 h]),
    Finset.card_insert_of_notMem (fun hm => h3 (Finset.mem_singleton.mp hm)), Finset.card_singleton]

lemma card_quad {V : Type*} [DecidableEq V] {a b c d : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d)
    (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) : ({a, b, c, d} : Finset V).card = 4 := by
  rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact fun h => by rcases h with h | h | h <;> [exact h1 h; exact h2 h; exact h3 h]),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact fun h => by rcases h with h | h <;> [exact h4 h; exact h5 h]),
    Finset.card_insert_of_notMem (fun hm => h6 (Finset.mem_singleton.mp hm)), Finset.card_singleton]

lemma card_insert_le_two {V : Type*} [DecidableEq V] (a b : V) : ({a, b} : Finset V).card ≤ 2 := by
  refine le_trans (Finset.card_insert_le _ _) ?_
  rw [Finset.card_singleton]

lemma card_insert_le_three {V : Type*} [DecidableEq V] (a b c : V) : ({a, b, c} : Finset V).card ≤ 3 := by
  refine le_trans (Finset.card_insert_le _ _) ?_
  exact Nat.succ_le_succ (card_insert_le_two b c)

lemma card_insert_le_four {V : Type*} [DecidableEq V] (a b c d : V) : ({a, b, c, d} : Finset V).card ≤ 4 := by
  refine le_trans (Finset.card_insert_le _ _) ?_
  exact Nat.succ_le_succ (card_insert_le_three b c d)

variable {m : ℕ}

/-! #### Membership of the bonds in the classes -/

lemma mkQH_mem_qacHe (m : ℕ) (c r : ℕ) (hc : c + 1 < 2 * m + 1) (hr : r < m) (hc2 : c % 2 = 0) :
    mkQH m c r hc hr ∈ qacHe m :=
  mem_qacHe.mpr ⟨mem_qacI.mpr (Or.inl (IsQH_mkQH m c r hc hr)), IsQH_mkQH m c r hc hr, hc2⟩

lemma mkQH_mem_qacHo (m : ℕ) (c r : ℕ) (hc : c + 1 < 2 * m + 1) (hr : r < m) (hc2 : c % 2 = 1) :
    mkQH m c r hc hr ∈ qacHo m :=
  mem_qacHo.mpr ⟨mem_qacI.mpr (Or.inl (IsQH_mkQH m c r hc hr)), IsQH_mkQH m c r hc hr, hc2⟩

lemma mkQH_mem_qacI (m : ℕ) (c r : ℕ) (hc : c + 1 < 2 * m + 1) (hr : r < m) : mkQH m c r hc hr ∈ qacI m :=
  mem_qacI.mpr (Or.inl (IsQH_mkQH m c r hc hr))

/-- A horizontal bond is in no class of vertical bonds. -/
lemma mkQH_not_mem_of_IsQD {m : ℕ} {c r : ℕ} {hc : c + 1 < 2 * m + 1} {hr : r < m}
    {A : Finset (QV m × QV m)} (hA : ∀ e ∈ A, IsQD e) : mkQH m c r hc hr ∉ A :=
  fun h => not_isQH_and_isQD (IsQH_mkQH m c r hc hr) (hA _ h)

/-- A vertical bond is in no class of horizontal bonds. -/
lemma mkQD_not_mem_of_IsQH {m : ℕ} {c r : ℕ} {hc : c < 2 * m + 1} {hr : r + 1 < m}
    {A : Finset (QV m × QV m)} (hA : ∀ e ∈ A, IsQH e) : mkQD m c r hc hr ∉ A :=
  fun h => not_isQH_and_isQD (hA _ h) (IsQD_mkQD m c r hc hr)

/-- A horizontal bond with an even left column is not in the odd class, and conversely. -/
lemma mkQH_not_mem_qacHo (m : ℕ) (c r : ℕ) (hc : c + 1 < 2 * m + 1) (hr : r < m) (hc2 : c % 2 = 0) :
    mkQH m c r hc hr ∉ qacHo m := by
  intro h
  have h3 := (mem_qacHo.mp h).2.2
  have hval : (mkQH m c r hc hr).1.1.val = c := rfl
  rw [hval] at h3
  omega

lemma mkQH_not_mem_qacHe (m : ℕ) (c r : ℕ) (hc : c + 1 < 2 * m + 1) (hr : r < m) (hc2 : c % 2 = 1) :
    mkQH m c r hc hr ∉ qacHe m := by
  intro h
  have h3 := (mem_qacHe.mp h).2.2
  have hval : (mkQH m c r hc hr).1.1.val = c := rfl
  rw [hval] at h3
  omega

/-- A vertical bond whose top vertex is in column 2 is never dropped (`3 ≢ 0, 2 [4]`). -/
lemma qacKeep_mkQD_two (m : ℕ) (r : ℕ) (hc : 2 < 2 * m + 1) (hr : r + 1 < m) : qacKeep (mkQD m 2 r hc hr) := by
  have h2 : (mkQD m 2 r hc hr).1.1.val = 2 := rfl
  constructor
  · rintro ⟨h, -⟩
    rw [h2] at h
    omega
  · rintro ⟨h, -⟩
    rw [h2] at h
    omega

lemma mkQD_mem_qacVe (m : ℕ) (c r : ℕ) (hc : c < 2 * m + 1) (hr : r + 1 < m) (hk : qacKeep (mkQD m c r hc hr))
    (hr2 : r % 2 = 0) : mkQD m c r hc hr ∈ qacVe m :=
  mem_qacVe.mpr ⟨mem_qacI.mpr (Or.inr ⟨IsQD_mkQD m c r hc hr, hk⟩), IsQD_mkQD m c r hc hr, hr2⟩

lemma mkQD_mem_qacVo (m : ℕ) (c r : ℕ) (hc : c < 2 * m + 1) (hr : r + 1 < m) (hk : qacKeep (mkQD m c r hc hr))
    (hr2 : r % 2 = 1) : mkQD m c r hc hr ∈ qacVo m :=
  mem_qacVo.mpr ⟨mem_qacI.mpr (Or.inr ⟨IsQD_mkQD m c r hc hr, hk⟩), IsQD_mkQD m c r hc hr, hr2⟩

lemma mkQD_mem_qacI (m : ℕ) (c r : ℕ) (hc : c < 2 * m + 1) (hr : r + 1 < m) (hk : qacKeep (mkQD m c r hc hr)) :
    mkQD m c r hc hr ∈ qacI m :=
  mem_qacI.mpr (Or.inr ⟨IsQD_mkQD m c r hc hr, hk⟩)

lemma mkQD_not_mem_qacVo (m : ℕ) (c r : ℕ) (hc : c < 2 * m + 1) (hr : r + 1 < m) (hr2 : r % 2 = 0) :
    mkQD m c r hc hr ∉ qacVo m := by
  intro h
  have h3 := (mem_qacVo.mp h).2.2
  have hval : (mkQD m c r hc hr).1.2.val = r := rfl
  rw [hval] at h3
  omega

lemma mkQD_not_mem_qacVe (m : ℕ) (c r : ℕ) (hc : c < 2 * m + 1) (hr : r + 1 < m) (hr2 : r % 2 = 1) :
    mkQD m c r hc hr ∉ qacVe m := by
  intro h
  have h3 := (mem_qacVe.mp h).2.2
  have hval : (mkQD m c r hc hr).1.2.val = r := rfl
  rw [hval] at h3
  omega

/-! #### The degrees -/

/-- The four bonds through the vertex `(2, 1)`. -/
lemma mem_incident_four (m : ℕ) (hm : 3 ≤ m) :
    {mkQH m 1 1 (by omega) (by omega), mkQH m 2 1 (by omega) (by omega), mkQD m 2 0 (by omega) (by omega),
      mkQD m 2 1 (by omega) (by omega)} ⊆ incident (qacI m) (qv m 2 1 (by omega) (by omega)) := by
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with h | h | h | h
  · rw [h]
    exact mem_incident.mpr ⟨mkQH_mem_qacI m 1 1 (by omega) (by omega), Or.inr rfl⟩
  · rw [h]
    exact mem_incident.mpr ⟨mkQH_mem_qacI m 2 1 (by omega) (by omega), Or.inl rfl⟩
  · rw [h]
    exact mem_incident.mpr ⟨mkQD_mem_qacI m 2 0 (by omega) (by omega) (qacKeep_mkQD_two m 0 (by omega) (by omega)), Or.inr rfl⟩
  · rw [h]
    exact mem_incident.mpr ⟨mkQD_mem_qacI m 2 1 (by omega) (by omega) (qacKeep_mkQD_two m 1 (by omega) (by omega)), Or.inl rfl⟩

/-- **Lower bound for `m ≥ 3`.** The vertex `(2, 1)` carries four bonds: left, right, up, down. -/
lemma four_le_degree (m : ℕ) (hm : 3 ≤ m) : 4 ≤ degree (qacI m) (qv m 2 1 (by omega) (by omega)) := by
  have h1 : mkQH m 1 1 (by omega) (by omega) ≠ mkQH m 2 1 (by omega) (by omega) :=
    qne (by rw [qvals_mkQH, qvals_mkQH]; decide)
  have h2 : mkQH m 1 1 (by omega) (by omega) ≠ mkQD m 2 0 (by omega) (by omega) :=
    qne (by rw [qvals_mkQH, qvals_mkQD]; decide)
  have h3 : mkQH m 1 1 (by omega) (by omega) ≠ mkQD m 2 1 (by omega) (by omega) :=
    qne (by rw [qvals_mkQH, qvals_mkQD]; decide)
  have h4 : mkQH m 2 1 (by omega) (by omega) ≠ mkQD m 2 0 (by omega) (by omega) :=
    qne (by rw [qvals_mkQH, qvals_mkQD]; decide)
  have h5 : mkQH m 2 1 (by omega) (by omega) ≠ mkQD m 2 1 (by omega) (by omega) :=
    qne (by rw [qvals_mkQH, qvals_mkQD]; decide)
  have h6 : mkQD m 2 0 (by omega) (by omega) ≠ mkQD m 2 1 (by omega) (by omega) :=
    qne (by rw [qvals_mkQD, qvals_mkQD]; decide)
  exact le_trans (le_of_eq (card_quad h1 h2 h3 h4 h5 h6).symm) (degree_le_card_of_subset (mem_incident_four m hm))

/-- The three bonds through the vertex `(2, 0)`. -/
lemma mem_incident_three (m : ℕ) (hm : 2 ≤ m) :
    {mkQH m 1 0 (by omega) (by omega), mkQH m 2 0 (by omega) (by omega), mkQD m 2 0 (by omega) (by omega)} ⊆
      incident (qacI m) (qv m 2 0 (by omega) (by omega)) := by
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with h | h | h
  · rw [h]
    exact mem_incident.mpr ⟨mkQH_mem_qacI m 1 0 (by omega) (by omega), Or.inr rfl⟩
  · rw [h]
    exact mem_incident.mpr ⟨mkQH_mem_qacI m 2 0 (by omega) (by omega), Or.inl rfl⟩
  · rw [h]
    exact mem_incident.mpr ⟨mkQD_mem_qacI m 2 0 (by omega) (by omega) (qacKeep_mkQD_two m 0 (by omega) (by omega)), Or.inl rfl⟩

/-- **Lower bound for `m ≥ 2`.** The vertex `(2, 0)` carries three bonds: left, right, down. -/
lemma three_le_degree (m : ℕ) (hm : 2 ≤ m) : 3 ≤ degree (qacI m) (qv m 2 0 (by omega) (by omega)) := by
  have h1 : mkQH m 1 0 (by omega) (by omega) ≠ mkQH m 2 0 (by omega) (by omega) :=
    qne (by rw [qvals_mkQH, qvals_mkQH]; decide)
  have h2 : mkQH m 1 0 (by omega) (by omega) ≠ mkQD m 2 0 (by omega) (by omega) :=
    qne (by rw [qvals_mkQH, qvals_mkQD]; decide)
  have h3 : mkQH m 2 0 (by omega) (by omega) ≠ mkQD m 2 0 (by omega) (by omega) :=
    qne (by rw [qvals_mkQH, qvals_mkQD]; decide)
  exact le_trans (le_of_eq (card_triple h1 h2 h3).symm)
    (degree_le_card_of_subset (mem_incident_three m hm))

/-! #### Upper bounds: the congruence classes are layers -/

/-- Every matching class among the four congruence classes. -/
lemma matching_of_mem_four {m : ℕ} {L : Finset (QV m × QV m)}
    (hL : L ∈ ({qacVe m, qacVo m, qacHe m, qacHo m} : Finset (Finset (QV m × QV m)))) : matching L := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hL
  rcases hL with h | h | h | h
  · rw [h]; exact matching_qacVe
  · rw [h]; exact matching_qacVo
  · rw [h]; exact matching_qacHe
  · rw [h]; exact matching_qacHo

/-- **Upper bound: four layers suffice**, the four congruence classes. -/
lemma maxDegree_le_four (m : ℕ) : maxDegree (qacI m) ≤ 4 := by
  refine le_trans (maxDegree_le_card_of_layers (G := qacI m)
    (layers := {qacVe m, qacVo m, qacHe m, qacHo m}) (fun L hL => matching_of_mem_four hL) ?_)
    (card_insert_le_four _ _ _ _)
  intro e he
  have hmem : e ∈ qacHe m ∪ qacHo m ∪ qacVe m ∪ qacVo m := by rw [union_qac_layers]; exact he
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hmem ⊢
  rcases hmem with ((h | h) | h) | h
  · exact ⟨qacHe m, Or.inr (Or.inr (Or.inl rfl)), h⟩
  · exact ⟨qacHo m, Or.inr (Or.inr (Or.inr rfl)), h⟩
  · exact ⟨qacVe m, Or.inl rfl, h⟩
  · exact ⟨qacVo m, Or.inr (Or.inl rfl), h⟩

/-- **Upper bound for `m = 2`: three layers suffice** (the class of odd top rows is empty). -/
lemma maxDegree_two_le_three : maxDegree (qacI 2) ≤ 3 := by
  refine le_trans (maxDegree_le_card_of_layers (G := qacI 2)
    (layers := {qacVe 2, qacHe 2, qacHo 2}) ?_ ?_) (card_insert_le_three _ _ _)
  · intro L hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with h | h | h
    · rw [h]; exact matching_qacVe
    · rw [h]; exact matching_qacHe
    · rw [h]; exact matching_qacHo
  · intro e he
    have hmem : e ∈ qacHe 2 ∪ qacHo 2 ∪ qacVe 2 ∪ qacVo 2 := by rw [union_qac_layers]; exact he
    rw [qacVo_two, Finset.union_empty] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hmem ⊢
    rcases hmem with (h | h) | h
    · exact ⟨qacHe 2, Or.inr (Or.inl rfl), h⟩
    · exact ⟨qacHo 2, Or.inr (Or.inr rfl), h⟩
    · exact ⟨qacVe 2, Or.inl rfl, h⟩

/-- **The maximum degree of `I` for `m = 2` is `3`.** -/
theorem maxDegree_qacI_two : maxDegree (qacI 2) = 3 :=
  maxDegree_eq_of_le_ge _ 3 maxDegree_two_le_three (qv 2 2 0 (by omega) (by omega)) (three_le_degree 2 (by omega))

/-- **The maximum degree of `I` for `m ≥ 3` is `4`.** -/
theorem maxDegree_qacI_ge_three (m : ℕ) (hm : 3 ≤ m) : maxDegree (qacI m) = 4 :=
  maxDegree_eq_of_le_ge _ 4 (maxDegree_le_four m) (qv m 2 1 (by omega) (by omega)) (four_le_degree m hm)

/-- **The maximum degree of `I`: `3` for `m = 2`, `4` for `m ≥ 3`.** -/
theorem maxDegree_qacI (m : ℕ) (hm : 2 ≤ m) : maxDegree (qacI m) = if m = 2 then 3 else 4 := by
  split
  · rename_i hm2
    subst hm2
    exact maxDegree_qacI_two
  · rename_i hm2
    exact maxDegree_qacI_ge_three m (by omega)

/-! #### The classes are different sets -/

lemma qacVe_ne_qacHe (m : ℕ) (hm : 2 ≤ m) : qacVe m ≠ qacHe m := by
  refine layers_ne (e := mkQD m 2 0 (by omega) (by omega)) ?_ ?_
  · exact mkQD_mem_qacVe m 2 0 (by omega) (by omega) (qacKeep_mkQD_two m 0 (by omega) (by omega)) (by omega)
  · exact mkQD_not_mem_of_IsQH (fun _ he => (mem_qacHe.mp he).2.1)

lemma qacVe_ne_qacHo (m : ℕ) (hm : 2 ≤ m) : qacVe m ≠ qacHo m := by
  refine layers_ne (e := mkQD m 2 0 (by omega) (by omega)) ?_ ?_
  · exact mkQD_mem_qacVe m 2 0 (by omega) (by omega) (qacKeep_mkQD_two m 0 (by omega) (by omega)) (by omega)
  · exact mkQD_not_mem_of_IsQH (fun _ he => (mem_qacHo.mp he).2.1)

lemma qacHe_ne_qacHo (m : ℕ) (hm : 1 ≤ m) : qacHe m ≠ qacHo m := by
  refine layers_ne (e := mkQH m 0 0 (by omega) (by omega)) ?_ ?_
  · exact mkQH_mem_qacHe m 0 0 (by omega) (by omega) (by omega)
  · exact mkQH_not_mem_qacHo m 0 0 (by omega) (by omega) (by omega)

lemma qacVe_ne_qacVo (m : ℕ) (hm : 3 ≤ m) : qacVe m ≠ qacVo m := by
  refine layers_ne (e := mkQD m 2 0 (by omega) (by omega)) ?_ ?_
  · exact mkQD_mem_qacVe m 2 0 (by omega) (by omega) (qacKeep_mkQD_two m 0 (by omega) (by omega)) (by omega)
  · exact mkQD_not_mem_qacVo m 2 0 (by omega) (by omega) (by omega)

lemma qacVo_ne_qacHe (m : ℕ) (hm : 3 ≤ m) : qacVo m ≠ qacHe m := by
  refine layers_ne (e := mkQD m 2 1 (by omega) (by omega)) ?_ ?_
  · exact mkQD_mem_qacVo m 2 1 (by omega) (by omega) (qacKeep_mkQD_two m 1 (by omega) (by omega)) (by omega)
  · exact mkQD_not_mem_of_IsQH (fun _ he => (mem_qacHe.mp he).2.1)

lemma qacVo_ne_qacHo (m : ℕ) (hm : 3 ≤ m) : qacVo m ≠ qacHo m := by
  refine layers_ne (e := mkQD m 2 1 (by omega) (by omega)) ?_ ?_
  · exact mkQD_mem_qacVo m 2 1 (by omega) (by omega) (qacKeep_mkQD_two m 1 (by omega) (by omega)) (by omega)
  · exact mkQD_not_mem_of_IsQH (fun _ he => (mem_qacHo.mp he).2.1)

/-- The three classes that remain for `m = 2` are three different sets. -/
theorem card_layers_two : ({qacVe 2, qacHe 2, qacHo 2} : Finset (Finset (QV 2 × QV 2))).card = 3 :=
  card_triple (qacVe_ne_qacHe 2 (by omega)) (qacVe_ne_qacHo 2 (by omega)) (qacHe_ne_qacHo 2 (by omega))

/-- The four classes are four different sets (any `m ≥ 3`). -/
theorem card_layers_four (m : ℕ) (hm : 3 ≤ m) :
    ({qacVe m, qacVo m, qacHe m, qacHo m} : Finset (Finset (QV m × QV m))).card = 4 :=
  card_quad (qacVe_ne_qacVo m hm) (qacVe_ne_qacHe m (by omega)) (qacVe_ne_qacHo m (by omega))
    (qacVo_ne_qacHe m hm) (qacVo_ne_qacHo m hm) (qacHe_ne_qacHo m (by omega))

/-- **The least number of matching layers covering `I` is the maximum degree of `I`**: `3` for `m = 2` and
`4` for `m ≥ 3`. The source writes this as `Δ_m = χ'(I)`. -/
theorem qac_layer_number (m : ℕ) (hm : 2 ≤ m) :
    (∃ S : Finset (Finset (QV m × QV m)), S.card = maxDegree (qacI m) ∧ (∀ L ∈ S, matching L) ∧
      ∀ e ∈ qacI m, ∃ L ∈ S, e ∈ L) ∧
    (∀ S : Finset (Finset (QV m × QV m)), (∀ L ∈ S, matching L) → (∀ e ∈ qacI m, ∃ L ∈ S, e ∈ L) →
      maxDegree (qacI m) ≤ S.card) := by
  refine ⟨⟨if m = 2 then {qacVe m, qacHe m, qacHo m} else {qacVe m, qacVo m, qacHe m, qacHo m}, ?_, ?_, ?_⟩,
    fun S hmS hcov => maxDegree_le_card_of_layers hmS hcov⟩
  · split
    · rename_i hm2
      subst hm2
      rw [maxDegree_qacI_two]
      exact card_layers_two
    · rename_i hm2
      rw [maxDegree_qacI_ge_three m (by omega)]
      exact card_layers_four m (by omega)
  · intro L hL
    split at hL
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with h | h | h
      · rw [h]; exact matching_qacVe
      · rw [h]; exact matching_qacHe
      · rw [h]; exact matching_qacHo
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with h | h | h | h
      · rw [h]; exact matching_qacVe
      · rw [h]; exact matching_qacVo
      · rw [h]; exact matching_qacHe
      · rw [h]; exact matching_qacHo
  · intro e he
    have hmem : e ∈ qacHe m ∪ qacHo m ∪ qacVe m ∪ qacVo m := by rw [union_qac_layers]; exact he
    split
    · rename_i hm2
      subst hm2
      rw [qacVo_two, Finset.union_empty] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hmem ⊢
      rcases hmem with (h | h) | h
      · exact ⟨qacHe 2, Or.inr (Or.inl rfl), h⟩
      · exact ⟨qacHo 2, Or.inr (Or.inr rfl), h⟩
      · exact ⟨qacVe 2, Or.inl rfl, h⟩
    · rename_i hm2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hmem ⊢
      rcases hmem with ((h | h) | h) | h
      · exact ⟨qacHe m, Or.inr (Or.inr (Or.inl rfl)), h⟩
      · exact ⟨qacHo m, Or.inr (Or.inr (Or.inr rfl)), h⟩
      · exact ⟨qacVe m, Or.inl rfl, h⟩
      · exact ⟨qacVo m, Or.inr (Or.inl rfl), h⟩

end Degree


/-! ### The instance on the register -/

section Register

/-- Number of qubits of the instance, `n = m (2m+1)`. -/
def qacN (m : ℕ) : ℕ := (2 * m + 1) * m

lemma qacN_eq (m : ℕ) : qacN m = m * (2 * m + 1) := Nat.mul_comm _ _

/-- The register: the vertex `(c, r)` is the qubit `qacEnc m ⟨c, r⟩`. -/
def qacEnc (m : ℕ) : QV m ≃ Fin (qacN m) := gridEnc (2 * m + 1) m

/-- The bonds of `I`, on the register. -/
def qacE (m : ℕ) : Finset (Fin (qacN m) × Fin (qacN m)) :=
  (qacI m).image fun e => (qacEnc m e.1, qacEnc m e.2)

/-- Every bond of `I`, with the angle `α`, on the register. -/
def qacEdgesOf (m : ℕ) (α : ℝ) : Finset (Fin (qacN m) × Fin (qacN m) × ℝ) :=
  (qacI m).image fun e => (qacEnc m e.1, qacEnc m e.2, α)

/-- The quench edges of the instance: every bond of `I` with the angle `π/2`, i.e. the coupling `J = π/4`. -/
def qacEdges (m : ℕ) : Finset (Fin (qacN m) × Fin (qacN m) × ℝ) := qacEdgesOf m (Real.pi / 2)

lemma qacEdgesOf_image (m : ℕ) (α : ℝ) : (qacEdgesOf m α).image (fun e => (e.1, e.2.1)) = qacE m := by
  unfold qacEdgesOf qacE
  rw [Finset.image_image]
  rfl

lemma qacEdgesOf_angle (m : ℕ) (α : ℝ) : ∀ e ∈ qacEdgesOf m α, e.2.2 = α := by
  intro e he
  obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
  rfl

lemma card_qacEdgesOf (m : ℕ) (α : ℝ) : (qacEdgesOf m α).card = (qacI m).card :=
  Finset.card_image_of_injective _ fun _ _ h =>
    Prod.ext ((qacEnc m).injective (congrArg (fun e : Fin (qacN m) × Fin (qacN m) × ℝ => e.1) h))
      ((qacEnc m).injective (congrArg (fun e : Fin (qacN m) × Fin (qacN m) × ℝ => e.2.1) h))

lemma card_qacE (m : ℕ) : (qacE m).card = (qacI m).card :=
  Finset.card_image_of_injective _ fun _ _ h =>
    Prod.ext ((qacEnc m).injective (congrArg (fun e : Fin (qacN m) × Fin (qacN m) => e.1) h))
      ((qacEnc m).injective (congrArg (fun e : Fin (qacN m) × Fin (qacN m) => e.2) h))

lemma qacEdges_image (m : ℕ) : (qacEdges m).image (fun e => (e.1, e.2.1)) = qacE m := qacEdgesOf_image m _

lemma card_qacEdges (m : ℕ) : (qacEdges m).card = (qacI m).card := card_qacEdgesOf m _

lemma qacEdgesOf_injOn (m : ℕ) (α : ℝ) :
    Set.InjOn (fun e : Fin (qacN m) × Fin (qacN m) × ℝ => (e.1, e.2.1)) (qacEdgesOf m α) := by
  intro e he f hf h
  obtain ⟨e', he', hEq⟩ := Finset.mem_image.mp he
  obtain ⟨f', hf', hff⟩ := Finset.mem_image.mp hf
  have h' : (qacEnc m e'.1, qacEnc m e'.2) = (qacEnc m f'.1, qacEnc m f'.2) := by
    rw [← hEq, ← hff] at h
    exact h
  have hef : e' = f' :=
    Prod.ext ((qacEnc m).injective (congrArg Prod.fst h')) ((qacEnc m).injective (congrArg Prod.snd h'))
  rw [← hEq, ← hff, hef]

/-- The field of the instance, in the convention of `rzMatrix`: `RZ(+(π/2) deg_I(v))` on the qubit `v`. It
cancels the local corrections of the bonds through `v`. -/
def qacField (m : ℕ) : Fin (qacN m) → ℝ := fun v => (Real.pi / 2) * (degE (qacE m) v : ℝ)

/-- The local corrections of the bonds through `v`: `-(π/2)` for each incident bond. -/
lemma rzAngle_qacEdges (m : ℕ) (v : Fin (qacN m)) :
    rzAngle (qacEdges m) v = -(Real.pi / 2) * (degE (qacE m) v : ℝ) := by
  have hgen : ∀ (E : Finset (Fin (qacN m) × Fin (qacN m))) (α : ℝ) (k : Fin (qacN m)),
      rzAngle (E.image (fun e : Fin (qacN m) × Fin (qacN m) => (e.1, e.2, α))) k = -α * (degE E k : ℝ) := by
    intro E α k
    unfold rzAngle degE
    rw [Finset.sum_image (g := fun e : Fin (qacN m) × Fin (qacN m) => (e.1, e.2, α))
      (fun a _ b _ h => by
        have h' : (a.1, a.2, α) = (b.1, b.2, α) := h
        simp only [Prod.mk.injEq] at h'
        exact Prod.ext h'.1 h'.2.1)]
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h1 : e.1 = k <;> by_cases h2 : e.2 = k <;> (simp only [h1, h2, reduceIte]; ring)
  have h := hgen (qacE m) (Real.pi / 2) v
  have hE : (qacE m).image (fun e : Fin (qacN m) × Fin (qacN m) => (e.1, e.2, Real.pi / 2)) = qacEdges m := by
    unfold qacEdges qacEdgesOf qacE
    rw [Finset.image_image]
    rfl
  rw [hE] at h
  exact h

/-- **The last one-qubit layer of the member is the identity**: the corrections and the field cancel. -/
lemma rzAngle_add_qacField (m : ℕ) (v : Fin (qacN m)) : rzAngle (qacEdges m) v + qacField m v = 0 := by
  rw [rzAngle_qacEdges]
  simp [qacField]

/-- **The gate model and the Hamiltonian definition give the same state.** The product state followed by the
`ZZ` rotations of angle `π/2` on the bonds of `I` and by the field `RZ` gates is `e^{-iH_ac}` applied to the
product state, exactly. -/
theorem qac_evolution_eq (m : ℕ) (ψ : State (qacN m)) :
    applyLayer (rzLayer (qacField m)) (applyZZLayer (qacEdges m) ψ) =
      fun x => (NormedSpace.exp (-(Complex.I : ℂ) • hac (qacE m))).mulVec ψ x := by
  have hE : ∀ e ∈ qacEdges m, Complex.exp ((((2 * e.2.2 : ℝ) : ℂ)) * Complex.I) = -1 := by
    intro e he
    rw [qacEdgesOf_angle m _ e he]
    exact exp_I_two_mul_pi_half
  rw [compile (qacEdges m) (qacEdgesOf_injOn m (Real.pi / 2)) hE (qacField m) ψ, qacEdges_image]
  have hzero : (fun k => rzAngle (qacEdges m) k + qacField m k) = fun _ => 0 := by
    funext k
    exact rzAngle_add_qacField m k
  rw [hzero]
  have h1 : applyLayer (rzLayer (fun _ => 0)) (applyCZLayer (qacE m) ψ) = applyCZLayer (qacE m) ψ := by
    funext x
    rw [applyLayer_rzLayer_mul]
    simp [rzPhase]
  rw [h1]
  have hphase : (∏ e ∈ qacEdges m, Complex.exp ((((e.2.2 / 2 : ℝ) : ℂ)) * Complex.I)) =
      acPhase (qacE m).card := by
    rw [prod_expI_eq]
    have hsum : (∑ e ∈ qacEdges m, e.2.2 / 2 : ℝ) = Real.pi * (qacE m).card / 4 := by
      have hcongr : (∑ e ∈ qacEdges m, e.2.2 / 2 : ℝ) = ∑ _e ∈ qacEdges m, Real.pi / 4 :=
        Finset.sum_congr rfl fun e he => by rw [qacEdgesOf_angle m _ e he]; ring
      rw [hcongr, Finset.sum_const, card_qacEdges m, card_qacE m]
      rw [nsmul_eq_mul]
      ring
    unfold acPhase
    congr 1
    congr 1
    rw [hsum]
  rw [hphase]
  funext x
  rw [mulVec_exp_hac]
  simp [applyCZLayer, Pi.smul_apply, smul_eq_mul, mul_assoc]

end Register

/-! ### Membership of the instance distribution -/

section Member

variable {n : ℕ}

/-- The first column of a unitary matrix has squared norm `1`. -/
lemma normSq_first_column {ν : Type*} [Fintype ν] [DecidableEq ν] (G : Matrix ν ν ℂ) (hU : Gᴴ * G = 1)
    (j : ν) : ∑ i, Complex.normSq (G i j) = 1 := by
  have h := sum_normSq_mulVec_of_unitary G hU (fun b => if b = j then (1 : ℂ) else 0)
  have e1 : (G *ᵥ fun b => if b = j then (1 : ℂ) else 0) = fun i => G i j := by
    funext i
    simp [Matrix.mulVec, dotProduct]
  rw [e1] at h
  simpa using h

/-- The image of a union of layers is the union of the images. -/
lemma image_foldr_union {V W : Type*} [DecidableEq V] [DecidableEq W] (g : V → W) (Ms : List (Finset V)) :
    (Ms.foldr (fun S acc => S ∪ acc) ∅).image g =
      (Ms.map (fun L => L.image g)).foldr (fun S acc => S ∪ acc) ∅ := by
  induction Ms with
  | nil => rfl
  | cons M Ms ih => simp [Finset.image_union, ih]

/-- **Generic membership.** On any graph whose bonds split into the list `Ms` of pairwise disjoint matchings,
the quench distribution with angle `α = ±π/2`, any field and any normalised product state is in both classes
with `Ms.length` layers. -/
theorem quench_mem_of_graph {V : Type*} [DecidableEq V] [Fintype V] (r : V ≃ Fin n) (I : Finset (V × V))
    (Ms : List (Finset (V × V))) (hm : ∀ M ∈ Ms, matching M)
    (hd : List.Pairwise (fun a b => Disjoint a b) Ms) (hU : Ms.foldr (fun S acc => S ∪ acc) ∅ = I)
    {α : ℝ} (hα : α = Real.pi / 2 ∨ α = -(Real.pi / 2)) (h : Fin n → ℝ) (u : Fin n → Bool → ℂ)
    (hu : ∀ i, Complex.normSq (u i false) + Complex.normSq (u i true) = 1) :
    quenchDist (I.image (fun e => (r e.1, r e.2, α))) h u ∈ FCZSU2 Ms.length ∧
      quenchDist (I.image (fun e => (r e.1, r e.2, α))) h u ∈ FCP Ms.length := by
  classical
  have hinj : Set.InjOn (fun e : Fin n × Fin n × ℝ => (e.1, e.2.1)) (I.image (fun e => (r e.1, r e.2, α))) := by
    intro e he f hf h
    obtain ⟨e', he', hEq⟩ := Finset.mem_image.mp he
    obtain ⟨f', hf', hff⟩ := Finset.mem_image.mp hf
    have h' : (r e'.1, r e'.2) = (r f'.1, r f'.2) := by
      rw [← hEq, ← hff] at h
      exact h
    have hef : e' = f' :=
      Prod.ext ((r.injective (congrArg Prod.fst h'))) (r.injective (congrArg Prod.snd h'))
    rw [← hEq, ← hff, hef]
  have himage : (I.image (fun e => (r e.1, r e.2, α))).image (fun e => (e.1, e.2.1)) = I.image (fun e => (r e.1, r e.2)) := by
    rw [Finset.image_image]
    rfl
  have hp : ∀ (Ls : List (Finset (V × V))), List.Pairwise (fun a b => Disjoint a b) Ls →
      List.Pairwise (fun a b => Disjoint a b) (Ls.map (fun L => L.image (fun e => (r e.1, r e.2)))) := by
    intro Ls hpairs
    induction hpairs with
    | nil => exact List.Pairwise.nil
    | @cons L Ls hdL _ ih =>
      refine List.Pairwise.cons (fun N' hN' => ?_) ih
      obtain ⟨N, hN, hEq⟩ := List.mem_map.mp hN'
      subst hEq
      exact disjoint_image (r.injective) (hdL N hN)
  cases Ms with
  | nil =>
    have hI : I = ∅ := by rw [← hU]; rfl
    have hE : I.image (fun e => (r e.1, r e.2, α)) = ∅ := by rw [hI, Finset.image_empty]
    exact quench_mem_zero _ hE h u hu
  | cons M Ms =>
    have hmatch : ∀ T ∈ (M.image (fun e => (r e.1, r e.2))) ::
        (Ms.map (fun L => L.image (fun e => (r e.1, r e.2)))), matching T := by
      intro T hT
      simp only [List.mem_cons] at hT
      rcases hT with rfl | hT
      · exact matching_image (r.injective) (hm M List.mem_cons_self)
      · obtain ⟨L, hL, hEq⟩ := List.mem_map.mp hT
        subst hEq
        exact matching_image (r.injective) (hm L (by simp only [List.mem_cons]; exact Or.inr hL))
    have hpairs : List.Pairwise (fun a b => Disjoint a b)
        ((M.image (fun e => (r e.1, r e.2))) :: (Ms.map (fun L => L.image (fun e => (r e.1, r e.2))))) := by
      have h := hp (M :: Ms) hd
      simpa only [List.map_cons] using h
    have hunion : (I.image (fun e => (r e.1, r e.2, α))).image (fun e => (e.1, e.2.1)) =
        ((M.image (fun e => (r e.1, r e.2))) :: (Ms.map (fun L => L.image (fun e => (r e.1, r e.2))))).foldr
          (fun S acc => S ∪ acc) ∅ := by
      rw [himage, ← hU, List.foldr_cons, Finset.image_union, image_foldr_union, List.foldr_cons]
    have hmem := quench_mem (I.image (fun e => (r e.1, r e.2, α)))
      (fun e he => by obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he; exact hα) hinj h u hu
      (M.image (fun e => (r e.1, r e.2))) (Ms.map (fun L => L.image (fun e => (r e.1, r e.2))))
      hmatch hpairs hunion
    rw [List.length_cons]
    simpa only [List.length_map] using hmem

/-- The one-qubit gate that prepares the state of the vertex `v` from `|0⟩`: for a pink vertex `X^p`, for a
blue vertex `H`, for a yellow vertex the rotation `e^{-ikπZ/8}` after `H` (written as `SU(2)` matrices). -/
def qacGate (m : ℕ) (k : Fin (qacN m) → Fin 4) (p : Fin (qacN m) → Bool) (v : Fin (qacN m)) : Matrix2 :=
  if qacPink ((qacEnc m).symm v) then prepMatrix (if p v then 0 else 1) (if p v then 1 else 0)
  else if qacBlue ((qacEnc m).symm v) then prepMatrix hadamardScale hadamardScale
  else prepMatrix (hadamardScale * Complex.exp (((-(((k v : ℕ) : ℝ)) * Real.pi / 8 : ℝ) : ℂ) * Complex.I))
    (hadamardScale * Complex.exp (((((k v : ℕ) : ℝ) * Real.pi / 8 : ℝ) : ℂ) * Complex.I))

/-- The single-qubit states of the instance: the first columns of the preparation gates. -/
def qacAmp (m : ℕ) (k : Fin (qacN m) → Fin 4) (p : Fin (qacN m) → Bool) : Fin (qacN m) → Bool → ℂ :=
  fun v b => qacGate m k p v (bitIdx b) 0

lemma unitary_qacGate (m : ℕ) (k : Fin (qacN m) → Fin 4) (p : Fin (qacN m) → Bool) (v : Fin (qacN m)) :
    (qacGate m k p v)ᴴ * qacGate m k p v = 1 := by
  unfold qacGate
  split
  · rename_i hp
    split_ifs with hpv
    · exact (isSU2_prepMatrix (by simp)).1
    · exact (isSU2_prepMatrix (by simp)).1
  · rename_i hp
    split
    · exact (isSU2_prepMatrix (by rw [normSq_hadamardScale]; ring)).1
    · exact (isSU2_prepMatrix (by
        rw [Complex.normSq_mul, Complex.normSq_mul, normSq_hadamardScale, normSq_exp_mul_I, normSq_exp_mul_I]
        ring)).1

lemma qacAmp_normSq (m : ℕ) (k : Fin (qacN m) → Fin 4) (p : Fin (qacN m) → Bool) (v : Fin (qacN m)) :
    Complex.normSq (qacAmp m k p v false) + Complex.normSq (qacAmp m k p v true) = 1 := by
  have h := normSq_first_column (qacGate m k p v) (unitary_qacGate m k p v) 0
  simpa [qacAmp, bitIdx_false, bitIdx_true, Fintype.sum_bool] using h

/-- The preparation layer of the instance, from `|0⟩`: the explicit gates give the product state. -/
lemma apply1qLayer_qacGate (m : ℕ) (k : Fin (qacN m) → Fin 4) (p : Fin (qacN m) → Bool) :
    apply1qLayer (qacGate m k p) (zeroState (qacN m)) = localProductState (qacAmp m k p) := by
  rw [zeroState, apply1qLayer_localProductState]
  congr 1
  funext v b
  simp [qacAmp, bitIdx_false]

/-- **The output distribution of the instance** `q_ac(·|β)`: the product state prepared by the gates
`qacGate`, the `ZZ` rotations of the bonds, the field, the readout in the `X` basis. -/
def qacDist (m : ℕ) (k : Fin (qacN m) → Fin 4) (p : Fin (qacN m) → Bool) : BitString (qacN m) → ℝ :=
  quenchDist (qacEdges m) (qacField m) (qacAmp m k p)

/-- The same distribution through the Hamiltonian: the readout in the `X` basis of `e^{-iH_ac}|ψ_β⟩`. -/
def qacDistH (m : ℕ) (k : Fin (qacN m) → Fin 4) (p : Fin (qacN m) → Bool) : BitString (qacN m) → ℝ :=
  fun x => prob (applyLayer (hadamardLayer (qacN m))
    ((NormedSpace.exp (-(Complex.I : ℂ) • hac (qacE m))).mulVec (localProductState (qacAmp m k p)))) x

/-- **The two definitions of the output distribution agree.** -/
theorem qacDist_eq_hamiltonian (m : ℕ) (k : Fin (qacN m) → Fin 4) (p : Fin (qacN m) → Bool) :
    qacDist m k p = qacDistH m k p := by
  unfold qacDist qacDistH quenchDist
  funext x
  rw [qac_evolution_eq]

/-- The layers of the instance: the congruence classes, three for `m = 2` and four otherwise. -/
def qacLayers (m : ℕ) : List (Finset (QV m × QV m)) :=
  if m = 2 then [qacVe m, qacHe m, qacHo m] else [qacVe m, qacVo m, qacHe m, qacHo m]

/-- The number of layers: `3` for `m = 2`, `4` for `m ≥ 3`. -/
def qacDepth (m : ℕ) : ℕ := if m = 2 then 3 else 4

lemma qacLayers_length (m : ℕ) : (qacLayers m).length = qacDepth m := by
  unfold qacLayers qacDepth
  split <;> simp

/-- `Δ_m`, the number of layers, is the maximum degree of `I`. -/
lemma qacDepth_eq (m : ℕ) (hm : 2 ≤ m) : qacDepth m = maxDegree (qacI m) := by
  rw [maxDegree_qacI m hm]
  rfl

lemma matching_qacLayers (m : ℕ) : ∀ M ∈ qacLayers m, matching M := by
  intro M hM
  unfold qacLayers at hM
  split at hM
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl
    · exact matching_qacVe
    · exact matching_qacHe
    · exact matching_qacHo
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl | rfl
    · exact matching_qacVe
    · exact matching_qacVo
    · exact matching_qacHe
    · exact matching_qacHo

lemma pairwise_qacLayers (m : ℕ) : List.Pairwise (fun a b => Disjoint a b) (qacLayers m) := by
  unfold qacLayers
  split
  · rename_i hm2
    subst hm2
    have hnil : List.Pairwise (fun a b => Disjoint a b) [qacHo 2] :=
      List.Pairwise.cons (fun N hN => absurd hN (by simp)) List.Pairwise.nil
    refine List.Pairwise.cons (fun N hN => ?_) (List.Pairwise.cons (fun N hN => ?_) hnil)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
      rcases hN with rfl | rfl
      · exact (disjoint_qacHe_qacVe).symm
      · exact (disjoint_qacHo_qacVe).symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
      rcases hN with rfl
      exact disjoint_qacHe_qacHo
  · rename_i hm2
    have hnil : List.Pairwise (fun a b => Disjoint a b) [qacHo m] :=
      List.Pairwise.cons (fun N hN => absurd hN (by simp)) List.Pairwise.nil
    refine List.Pairwise.cons (fun N hN => ?_) (List.Pairwise.cons (fun N hN => ?_)
      (List.Pairwise.cons (fun N hN => ?_) hnil))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
      rcases hN with rfl | rfl | rfl
      · exact disjoint_qacVe_qacVo
      · exact (disjoint_qacHe_qacVe).symm
      · exact (disjoint_qacHo_qacVe).symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
      rcases hN with rfl | rfl
      · exact (disjoint_qacHe_qacVo).symm
      · exact (disjoint_qacHo_qacVo).symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
      rcases hN with rfl
      exact disjoint_qacHe_qacHo

lemma foldr_qacLayers (m : ℕ) : (qacLayers m).foldr (fun S acc => S ∪ acc) ∅ = qacI m := by
  unfold qacLayers
  split
  · rename_i hm2
    subst hm2
    simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty]
    rw [← union_qac_layers (m := 2), qacVo_two, Finset.union_empty]
    ext e
    simp only [Finset.mem_union]
    tauto
  · rename_i hm2
    simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty]
    rw [← union_qac_layers (m := m)]
    ext e
    simp only [Finset.mem_union]
    tauto

/-- **`P9.35` (proposition P16-2(i)).** For every `m ≥ 2` and every `β = (k, p)`: the output distribution
`q_ac(·|β)` of the instance is a member of `F_CZ_SU2(Δ_m)` and of `F_CP(Δ_m)`, and `Δ_m` is the maximum
degree of the interaction graph (`3` for `m = 2`, `4` for `m ≥ 3`). -/
theorem p9_35 (m : ℕ) (hm : 2 ≤ m) (k : Fin (qacN m) → Fin 4) (p : Fin (qacN m) → Bool) :
    qacDist m k p ∈ FCZSU2 (qacDepth m) ∧ qacDist m k p ∈ FCP (qacDepth m) ∧ qacDepth m = maxDegree (qacI m) := by
  have hmem := quench_mem_of_graph (qacEnc m) (qacI m) (qacLayers m) (matching_qacLayers m) (pairwise_qacLayers m)
    (foldr_qacLayers m) (Or.inl rfl) (qacField m) (qacAmp m k p) (qacAmp_normSq m k p)
  rw [← qacLayers_length m]
  exact ⟨hmem.1, hmem.2, (qacLayers_length m).trans (qacDepth_eq m hm)⟩

end Member


/-! ### The whole family: the joint distribution -/

section Family

variable {S X : Type*} [Fintype S] [Fintype X]

/-- The joint output of a family: draw `s` uniformly, then output `(x, s)` with the probability of `x` under
the distribution `q s`. -/
def jointUniform (q : S → X → ℝ) : X × S → ℝ := fun y => q y.2 y.1 / (Fintype.card S : ℝ)

lemma card_pos_of_nonempty (hS : ¬ IsEmpty S) : (0 : ℝ) < Fintype.card S :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hS))

/-- **The joint distance is the mean of the conditional distances.** -/
theorem tvd_jointUniform (q p : S → X → ℝ) :
    tvd (jointUniform q) (jointUniform p) = (∑ s, tvd (q s) (p s)) / (Fintype.card S : ℝ) := by
  by_cases hS : IsEmpty S
  · have hu : (Finset.univ : Finset S) = ∅ := Finset.univ_eq_empty_iff.mpr hS
    unfold tvd jointUniform
    rw [Fintype.sum_prod_type, Finset.mul_sum, hu, Finset.sum_empty]
    simp
  · have hc := card_pos_of_nonempty hS
    have hR : (∑ s, (1 / 2 : ℝ) * ∑ x, |q s x - p s x|) / (Fintype.card S : ℝ) =
        ∑ s, ∑ x, ((1 / 2 : ℝ) * |q s x - p s x|) / (Fintype.card S : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
    unfold tvd jointUniform
    rw [hR, Fintype.sum_prod_type]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f := fun (x : X) (s : S) =>
      (1 / 2 : ℝ) * |q (x, s).2 (x, s).1 / (Fintype.card S : ℝ) - p (x, s).2 (x, s).1 / (Fintype.card S : ℝ)|)]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← sub_div, abs_div, abs_of_pos hc, mul_div_assoc]

lemma tvd_nonneg (p q : X → ℝ) : 0 ≤ tvd p q := by
  unfold tvd
  positivity

/-- **A uniform error bound for every member of a family gives the same bound for the joint distribution.** -/
theorem tvd_jointUniform_le_of_le [Nonempty S] (q p : S → X → ℝ) {ε : ℝ}
    (h : ∀ s, tvd (q s) (p s) ≤ ε) : tvd (jointUniform q) (jointUniform p) ≤ ε := by
  have s0 : S := Classical.choice (inferInstance : Nonempty S)
  have hε : 0 ≤ ε := le_trans (tvd_nonneg _ _) (h s0)
  have hc : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨s0⟩)
  rw [tvd_jointUniform, div_le_iff₀ hc, ← Finset.card_univ, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun s _ => h s

end Family

section FamilyInstance

/-- The randomness of the instance: a phase label in `Fin 4` for each yellow vertex and a bit for each pink
vertex. Its cardinality is `4^{#Y} 2^{#P}`. -/
def qacS (m : ℕ) : Type := ({v : QV m // qacYellow v} → Fin 4) × ({v : QV m // qacPink v} → Bool)

instance {m : ℕ} : Fintype (qacS m) := by
  unfold qacS
  infer_instance

instance {m : ℕ} : Nonempty (qacS m) := by
  unfold qacS
  infer_instance

lemma card_qacS (m : ℕ) : Fintype.card (qacS m) =
    4 ^ (Finset.univ.filter qacYellow : Finset (QV m)).card *
      2 ^ (Finset.univ.filter qacPink : Finset (QV m)).card := by
  unfold qacS
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_subtype, Fintype.card_subtype]

/-- Yellow and pink vertices are different vertices, so the family has at most `n` parameters. -/
lemma qac_param_le (m : ℕ) :
    (Finset.univ.filter qacYellow : Finset (QV m)).card + (Finset.univ.filter qacPink : Finset (QV m)).card ≤
      qacN m := by
  have hdis : Disjoint (Finset.univ.filter qacYellow : Finset (QV m)) (Finset.univ.filter qacPink) := by
    rw [Finset.disjoint_left]
    intro v hy hp
    exact ((Finset.mem_filter.mp hy).2).1 (Finset.mem_filter.mp hp).2
  rw [← Finset.card_union_of_disjoint hdis]
  refine le_trans (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _))) ?_
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, qacN]

/-- The phase labels of the yellow vertices, read from `β` (the other values are `0`). -/
def qacK (m : ℕ) (β : qacS m) : Fin (qacN m) → Fin 4 := fun v =>
  if h : qacYellow ((qacEnc m).symm v) then β.1 ⟨_, h⟩ else 0

/-- The bits of the pink vertices, read from `β` (the other values are `false`). -/
def qacP (m : ℕ) (β : qacS m) : Fin (qacN m) → Bool := fun v =>
  if h : qacPink ((qacEnc m).symm v) then β.2 ⟨_, h⟩ else false

/-- **The joint output distribution of the family**: draw `β` uniformly in `S_ac`, run the member for `β`,
output `(x, β)`. -/
def qacJoint (m : ℕ) : BitString (qacN m) × qacS m → ℝ :=
  jointUniform (fun β => qacDist m (qacK m β) (qacP m β))

/-- **The whole family inherits a uniform error bound** (proposition P16-2(i), last part). -/
theorem tvd_qacJoint_le (m : ℕ) (P : qacS m → BitString (qacN m) → ℝ) {ε : ℝ}
    (h : ∀ β, tvd (qacDist m (qacK m β) (qacP m β)) (P β) ≤ ε) : tvd (qacJoint m) (jointUniform P) ≤ ε :=
  tvd_jointUniform_le_of_le _ _ h

end FamilyInstance

end

end QuantumComplexityTheory.Shallow2DBoundary.QacDistribution
