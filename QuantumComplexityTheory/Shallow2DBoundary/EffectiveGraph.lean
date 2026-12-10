import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!

# shallow-2d formalization: the effective brickwork graph of `F_HVH(3)` (P9.13)

This file formalizes the **graph-theoretic part** of Proposition P9.13 of
the research draft (§9.13.1): the
three brickwork matchings `M1`, `M2`, `M3` of the depth-3 `H,V,H` gate layout on
a `W × H` open-boundary grid, the effective graph `G_eff = M2 ∪ M3` of the first
CZ layer being trivial on `|0⟩`, the bound `deg ≤ 2`, and the resulting
"path or cycle" structure of every connected component.

It does **not** formalize the state-level or complexity-level assertions of
P9.13: no tensor factorisation over components, no Schmidt-rank bound, no
poly-time simulation statement. See the README for the explicit list of what is
left open.

Modeling choices (matching the diagnostic script and §9.13.1):

* Vertices are `GridV W H = Fin W × Fin H`, coordinates `(w, h)`.
* A horizontal edge `(w, h) — (w+1, h)` is indexed by its left endpoint;
  `M1` is the even-left-column subfamily and `M3` the odd-left-column one, so
  that each of `M1`, `M2`, `M3` is a **matching** (the "brick wall" offset).
* A vertical edge `(w, 2j) — (w, 2j+1)` is indexed by its top endpoint; these
  are exactly the row-pair edges `M2`.
* Adjacency is written directly on coordinates: two vertices are `M2`-adjacent
  when they share a column and a row pair `{2j, 2j+1}` (and differ), and
  `M3`-adjacent when they share a row and a column pair `{2k+1, 2k+2}` (and
  differ). This is the same relation as "endpoints of a common edge".
* `G_eff` adjacency is the disjunction `M2 ∪ M3`; the first layer `M1` is
  recorded (`h1Nbrs`, `h1Nbrs_card_le_one`) only to document that it is a
  matching, since on `|0⟩` it acts as the identity.

Main results:

* `effDeg_le_two` : every vertex of `G_eff` has degree at most `2`
  (`vNbrs_card_le_one`, `hNbrs_card_le_one`, `vNbrs_disjoint_hNbrs`).
* `reach_iff_slot` : connected components of `G_eff` are the fibres of
  `slot v = (⌊(w+1)/2⌋, ⌊h/2⌋)`.
* `comp_card_eq_one_or_two_or_four` : every component has `1`, `2` or `4`
  vertices.
* `component_is_path_or_cycle` : a component is an isolated vertex, a single
  edge (path on two vertices), or a `4`-cycle (every vertex of degree `2`).

The literal task-sheet reading, in which `H2` is *all* horizontal edges on odd
rows, is recorded at the end (`naive_degree_three`): it is not a matching and
already on the `3 × 4` grid has a vertex of degree `3`, which is why the parity
split of the brickwork layers is the definition used here.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

abbrev GridV (W H : ℕ) := Fin W × Fin H

/-! ### The three brickwork matchings -/

/-- A horizontal edge `(w, h) — (w+1, h)`, as the left endpoint plus the bound
`w + 1 < W`. -/
abbrev HEdge (W H : ℕ) := {p : GridV W H // p.1.val + 1 < W}

namespace HEdge

variable {W H : ℕ}

/-- Left endpoint. -/
def left (e : HEdge W H) : GridV W H := e.1

/-- Right endpoint. -/
def right (e : HEdge W H) : GridV W H := (⟨e.1.1.val + 1, e.2⟩, e.1.2)

/-- Column parity of the left endpoint: `M1` (even) versus `M3` (odd). -/
abbrev IsM1 (e : HEdge W H) : Prop := e.1.1.val % 2 = 0

/-- The second horizontal matching. -/
abbrev IsM3 (e : HEdge W H) : Prop := e.1.1.val % 2 = 1

lemma left_fst (e : HEdge W H) : (left e).1.val = e.1.1.val := rfl

lemma right_fst (e : HEdge W H) : (right e).1.val = e.1.1.val + 1 := rfl

lemma left_snd (e : HEdge W H) : (left e).2 = e.1.2 := rfl

lemma right_snd (e : HEdge W H) : (right e).2 = e.1.2 := rfl

end HEdge

/-- A vertical edge `(w, 2j) — (w, 2j+1)` of `M2`, as its top endpoint. -/
abbrev VEdge (W H : ℕ) := {p : GridV W H // p.2.val % 2 = 0 ∧ p.2.val + 1 < H}

namespace VEdge

variable {W H : ℕ}

/-- Top endpoint `(w, 2j)`. -/
def top (e : VEdge W H) : GridV W H := e.1

/-- Bottom endpoint `(w, 2j+1)`. -/
def bot (e : VEdge W H) : GridV W H := (e.1.1, ⟨e.1.2.val + 1, e.2.2⟩)

lemma top_snd (e : VEdge W H) : (top e).2.val = e.1.2.val := rfl

lemma bot_snd (e : VEdge W H) : (bot e).2.val = e.1.2.val + 1 := rfl

lemma top_fst (e : VEdge W H) : (top e).1 = e.1.1 := rfl

lemma bot_fst (e : VEdge W H) : (bot e).1 = e.1.1 := rfl

end VEdge

/-- All horizontal edges. -/
def hEdgeSet (W H : ℕ) : Finset (HEdge W H) := Finset.univ

/-- The first horizontal matching `M1 = H1`: horizontal edges with even left column. -/
def M1 (W H : ℕ) : Finset (HEdge W H) := Finset.univ.filter HEdge.IsM1

/-- The second horizontal matching `M3 = H2`: horizontal edges with odd left column. -/
def M3 (W H : ℕ) : Finset (HEdge W H) := Finset.univ.filter HEdge.IsM3

/-- The vertical (row-pair) matching `M2 = V`. -/
def M2 (W H : ℕ) : Finset (VEdge W H) := Finset.univ

/-- The two horizontal layers `M1` and `M3` partition the horizontal edges. -/
lemma M1_union_M3 (W H : ℕ) : M1 W H ∪ M3 W H = hEdgeSet W H := by
  ext e
  simp only [M1, M3, hEdgeSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, HEdge.IsM1, HEdge.IsM3]
  constructor
  · rintro (h | h) <;> trivial
  · intro _
    have := Nat.mod_lt e.1.1.val (by norm_num : 0 < 2)
    omega

lemma M1_disjoint_M3 (W H : ℕ) : Disjoint (M1 W H) (M3 W H) := by
  rw [Finset.disjoint_left]
  intro e he1 he3
  simp only [M1, M3, Finset.mem_filter, Finset.mem_univ, true_and, HEdge.IsM1,
    HEdge.IsM3] at he1 he3
  omega

/-! ### Adjacency predicates -/

/-- Vertical adjacency: same column, same row pair `{2j, 2j+1}`, different rows. -/
def vAdj {W H : ℕ} (u v : GridV W H) : Prop :=
  u.1 = v.1 ∧ u.2.val / 2 = v.2.val / 2 ∧ u.2 ≠ v.2

/-- `M1` adjacency: same row, same column pair `{2k, 2k+1}`, different columns. -/
def hAdjM1 {W H : ℕ} (u v : GridV W H) : Prop :=
  u.2 = v.2 ∧ u.1.val / 2 = v.1.val / 2 ∧ u.1 ≠ v.1

/-- `M3` adjacency: same row, column pair `{2k+1, 2k+2}`, different columns. -/
def hAdjM3 {W H : ℕ} (u v : GridV W H) : Prop :=
  u.2 = v.2 ∧ (u.1.val + 1) / 2 = (v.1.val + 1) / 2 ∧ u.1 ≠ v.1

/-- Adjacency of the effective graph `G_eff = M2 ∪ M3`. -/
def effAdj {W H : ℕ} (u v : GridV W H) : Prop := vAdj u v ∨ hAdjM3 u v

instance decidableVAdj {W H : ℕ} : DecidableRel (@vAdj W H) := fun u v => by
  unfold vAdj; infer_instance

instance decidableHAdjM1 {W H : ℕ} : DecidableRel (@hAdjM1 W H) := fun u v => by
  unfold hAdjM1; infer_instance

instance decidableHAdjM3 {W H : ℕ} : DecidableRel (@hAdjM3 W H) := fun u v => by
  unfold hAdjM3; infer_instance

instance decidableEffAdj {W H : ℕ} : DecidableRel (@effAdj W H) := fun u v => by
  unfold effAdj; infer_instance

/-! ### Basic symmetry and irreflexivity -/

/-- Two distinct natural numbers with the same half are consecutive. -/
lemma div_two_eq_imp {a b : ℕ} (h : a / 2 = b / 2) (hne : a ≠ b) :
    a = b + 1 ∨ b = a + 1 := by
  have ha : 2 * (a / 2) + a % 2 = a := Nat.div_add_mod a 2
  have hb : 2 * (b / 2) + b % 2 = b := Nat.div_add_mod b 2
  have h1 : a % 2 < 2 := Nat.mod_lt _ (by norm_num : 0 < 2)
  have h2 : b % 2 < 2 := Nat.mod_lt _ (by norm_num : 0 < 2)
  omega

lemma vAdj_symm {W H : ℕ} {u v : GridV W H} (h : vAdj u v) : vAdj v u :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

lemma hAdjM3_symm {W H : ℕ} {u v : GridV W H} (h : hAdjM3 u v) : hAdjM3 v u :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

lemma hAdjM1_symm {W H : ℕ} {u v : GridV W H} (h : hAdjM1 u v) : hAdjM1 v u :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

lemma vAdj_irrefl {W H : ℕ} (v : GridV W H) : ¬ vAdj v v := fun h => h.2.2 rfl

lemma hAdjM3_irrefl {W H : ℕ} (v : GridV W H) : ¬ hAdjM3 v v := fun h => h.2.2 rfl

lemma hAdjM1_irrefl {W H : ℕ} (v : GridV W H) : ¬ hAdjM1 v v := fun h => h.2.2 rfl

/-- A vertex cannot be simultaneously vertically and `M3`-horizontally adjacent
to the same vertex. -/
lemma not_vAdj_and_hAdjM3 {W H : ℕ} {u v : GridV W H} :
    ¬ (vAdj u v ∧ hAdjM3 u v) := by
  rintro ⟨hv, hh⟩
  exact hv.2.2 hh.1

/-- `M1` and `M3` adjacencies are mutually exclusive. -/
lemma not_hAdjM1_and_hAdjM3 {W H : ℕ} {u v : GridV W H} :
    ¬ (hAdjM1 u v ∧ hAdjM3 u v) := by
  rintro ⟨h1, h3⟩
  have a : u.1.val / 2 = v.1.val / 2 := h1.2.1
  have b : (u.1.val + 1) / 2 = (v.1.val + 1) / 2 := h3.2.1
  have hne : u.1 ≠ v.1 := h1.2.2
  have hne' : u.1.val ≠ v.1.val := fun h => hne (Fin.ext h)
  have h2 := div_two_eq_imp b (by omega : u.1.val + 1 ≠ v.1.val + 1)
  have h1' := div_two_eq_imp a hne'
  omega

/-! ### Neighbour sets and degrees -/

/-- Vertices of `M2` adjacent to `v`. -/
def vNbrs {W H : ℕ} (v : GridV W H) : Finset (GridV W H) :=
  Finset.univ.filter (fun u => vAdj u v)

/-- Vertices of `M3` adjacent to `v`. -/
def hNbrs {W H : ℕ} (v : GridV W H) : Finset (GridV W H) :=
  Finset.univ.filter (fun u => hAdjM3 u v)

/-- Vertices of `M1` adjacent to `v` (the layer that acts trivially on `|0⟩`;
recorded here only to document that `M1` is a matching). -/
def h1Nbrs {W H : ℕ} (v : GridV W H) : Finset (GridV W H) :=
  Finset.univ.filter (fun u => hAdjM1 u v)

/-- Neighbours of `v` in the effective graph `G_eff = M2 ∪ M3`. -/
def nbrs {W H : ℕ} (v : GridV W H) : Finset (GridV W H) :=
  Finset.univ.filter (fun u => effAdj u v)

/-- Degree of `v` in the effective graph. -/
def effDeg {W H : ℕ} (v : GridV W H) : ℕ := (nbrs v).card

/-- The endpoints of an `M3` edge are `M3`-adjacent. -/
lemma hAdjM3_left_right {W H : ℕ} (e : HEdge W H) (he : HEdge.IsM3 e) :
    hAdjM3 (HEdge.left e) (HEdge.right e) := by
  refine ⟨rfl, ?_, ?_⟩
  · have hw : (HEdge.left e).1.val = e.1.1.val := rfl
    have hw' : (HEdge.right e).1.val = e.1.1.val + 1 := rfl
    rw [hw, hw']
    omega
  · intro h
    have hh : (HEdge.left e).1.val = (HEdge.right e).1.val := congrArg Fin.val h
    rw [show (HEdge.left e).1.val = e.1.1.val from rfl,
      show (HEdge.right e).1.val = e.1.1.val + 1 from rfl] at hh
    omega

/-- The endpoints of a vertical edge are vertically adjacent. -/
lemma vAdj_top_bot {W H : ℕ} (e : VEdge W H) : vAdj (VEdge.top e) (VEdge.bot e) := by
  refine ⟨rfl, ?_, ?_⟩
  · have ht : (VEdge.top e).2.val = e.1.2.val := rfl
    have hb : (VEdge.bot e).2.val = e.1.2.val + 1 := rfl
    have hev : e.1.2.val % 2 = 0 := e.2.1
    rw [ht, hb]
    omega
  · intro h
    have hh : (VEdge.top e).2.val = (VEdge.bot e).2.val := congrArg Fin.val h
    rw [show (VEdge.top e).2.val = e.1.2.val from rfl,
      show (VEdge.bot e).2.val = e.1.2.val + 1 from rfl] at hh
    omega

lemma mem_nbrs {W H : ℕ} {u v : GridV W H} : u ∈ nbrs v ↔ effAdj u v := by
  simp [nbrs]

lemma effAdj_irrefl {W H : ℕ} (v : GridV W H) : ¬ effAdj v v := by
  rintro (h | h)
  · exact vAdj_irrefl v h
  · exact hAdjM3_irrefl v h

lemma nbrs_eq_union {W H : ℕ} (v : GridV W H) :
    nbrs v = vNbrs v ∪ hNbrs v := by
  simp [nbrs, vNbrs, hNbrs, effAdj, Finset.filter_or]

lemma vNbrs_disjoint_hNbrs {W H : ℕ} (v : GridV W H) :
    Disjoint (vNbrs v) (hNbrs v) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [vNbrs, hNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact not_vAdj_and_hAdjM3 ⟨ha, hb⟩

/-- `M2` is a matching: every vertex has at most one vertical neighbour. -/
lemma vNbrs_card_le_one {W H : ℕ} (v : GridV W H) : (vNbrs v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [vNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have ha2 : a.2.val / 2 = v.2.val / 2 := ha.2.1
  have hb2 : b.2.val / 2 = v.2.val / 2 := hb.2.1
  have hanv : a.2.val ≠ v.2.val := fun h => ha.2.2 (Fin.ext h)
  have hbnv : b.2.val ≠ v.2.val := fun h => hb.2.2 (Fin.ext h)
  have key : a.2 = b.2 := by
    by_contra hne
    have hab : a.2.val ≠ b.2.val := fun h => hne (Fin.ext h)
    have d1 := div_two_eq_imp ha2 hanv
    have d2 := div_two_eq_imp hb2 hbnv
    have d3 := div_two_eq_imp (ha2.trans hb2.symm) hab
    omega
  exact Prod.ext (ha.1.trans hb.1.symm) key

/-- `M3` is a matching: every vertex has at most one `M3` neighbour. -/
lemma hNbrs_card_le_one {W H : ℕ} (v : GridV W H) : (hNbrs v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [hNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have ha2 : (a.1.val + 1) / 2 = (v.1.val + 1) / 2 := ha.2.1
  have hb2 : (b.1.val + 1) / 2 = (v.1.val + 1) / 2 := hb.2.1
  have hanv : a.1.val ≠ v.1.val := fun h => ha.2.2 (Fin.ext h)
  have hbnv : b.1.val ≠ v.1.val := fun h => hb.2.2 (Fin.ext h)
  have key : a.1 = b.1 := by
    by_contra hne
    have hab : a.1.val + 1 ≠ b.1.val + 1 := by omega
    have hv : v.1.val + 1 ≠ a.1.val + 1 := by omega
    have d1 := div_two_eq_imp ha2 (by omega : a.1.val + 1 ≠ v.1.val + 1)
    have d2 := div_two_eq_imp hb2 (by omega : b.1.val + 1 ≠ v.1.val + 1)
    have d3 := div_two_eq_imp (ha2.trans hb2.symm) hab
    omega
  exact Prod.ext key (ha.1.trans hb.1.symm)

/-- `M1` is a matching as well. -/
lemma h1Nbrs_card_le_one {W H : ℕ} (v : GridV W H) : (h1Nbrs v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [h1Nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have ha2 : a.1.val / 2 = v.1.val / 2 := ha.2.1
  have hb2 : b.1.val / 2 = v.1.val / 2 := hb.2.1
  have hanv : a.1.val ≠ v.1.val := fun h => ha.2.2 (Fin.ext h)
  have hbnv : b.1.val ≠ v.1.val := fun h => hb.2.2 (Fin.ext h)
  have key : a.1 = b.1 := by
    by_contra hne
    have hab : a.1.val ≠ b.1.val := fun h => hne (Fin.ext h)
    have d1 := div_two_eq_imp ha2 hanv
    have d2 := div_two_eq_imp hb2 hbnv
    have d3 := div_two_eq_imp (ha2.trans hb2.symm) hab
    omega
  exact Prod.ext key (ha.1.trans hb.1.symm)

/-- **Every vertex of `G_eff` has degree at most `2`** (P9.13, item 2): at most one
vertical neighbour and at most one `M3` neighbour. -/
theorem effDeg_le_two {W H : ℕ} (v : GridV W H) : effDeg v ≤ 2 := by
  unfold effDeg
  rw [nbrs_eq_union, Finset.card_union_of_disjoint (vNbrs_disjoint_hNbrs v)]
  have h1 := vNbrs_card_le_one v
  have h2 := hNbrs_card_le_one v
  omega

/-! ### Connected components: the label `(⌊(w+1)/2⌋, ⌊h/2⌋)` -/

/-- Component label of a vertex: `(⌊(w+1)/2⌋, ⌊h/2⌋)`.

The `M3` edges join columns `2g-1` and `2g`, and the `M2` edges join rows `2j` and
`2j+1`; both labels are therefore invariant along `G_eff`. -/
def slot {W H : ℕ} (v : GridV W H) : ℕ × ℕ := ((v.1.val + 1) / 2, v.2.val / 2)

/-- Reachability in the effective graph `G_eff`. -/
def Reach {W H : ℕ} (u v : GridV W H) : Prop := Relation.ReflTransGen effAdj u v

lemma effAdj_symm {W H : ℕ} {u v : GridV W H} (h : effAdj u v) : effAdj v u :=
  h.elim (fun hv => Or.inl (vAdj_symm hv)) (fun hh => Or.inr (hAdjM3_symm hh))

lemma effAdj_slot {W H : ℕ} {u v : GridV W H} (h : effAdj u v) : slot u = slot v := by
  rcases h with hv | hh
  · refine Prod.ext ?_ ?_
    · show (u.1.val + 1) / 2 = (v.1.val + 1) / 2
      rw [hv.1]
    · show u.2.val / 2 = v.2.val / 2
      exact hv.2.1
  · refine Prod.ext ?_ ?_
    · show (u.1.val + 1) / 2 = (v.1.val + 1) / 2
      exact hh.2.1
    · show u.2.val / 2 = v.2.val / 2
      rw [hh.1]

lemma reach_slot {W H : ℕ} {u v : GridV W H} (h : Reach u v) : slot u = slot v := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (effAdj_slot hbc)

lemma reach_symm {W H : ℕ} {u v : GridV W H} (h : Reach u v) : Reach v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (effAdj_symm hbc) ih

/-- The vertex `(w, 2⌊h/2⌋)` on the same row pair as `v`. -/
def rowCanon {W H : ℕ} (v : GridV W H) : GridV W H :=
  (v.1, ⟨2 * (v.2.val / 2), by
    have := v.2.isLt
    have := Nat.div_mul_le_self v.2.val 2
    omega⟩)

lemma rowCanon_fst {W H : ℕ} (v : GridV W H) : (rowCanon v).1 = v.1 := rfl

lemma rowCanon_snd {W H : ℕ} (v : GridV W H) :
    (rowCanon v).2.val = 2 * (v.2.val / 2) := rfl

/-- Every vertex reaches its row-canonical vertex by one `M2` edge at most. -/
lemma reach_rowCanon {W H : ℕ} (v : GridV W H) : Reach v (rowCanon v) := by
  by_cases h : v.2.val = 2 * (v.2.val / 2)
  · have hrow : (rowCanon v).2 = v.2 := Fin.ext (by rw [rowCanon_snd]; exact h.symm)
    have hv : rowCanon v = v := Prod.ext rfl hrow
    rw [hv]
    exact Relation.ReflTransGen.refl
  · refine Relation.ReflTransGen.single (Or.inl ⟨rfl, ?_, ?_⟩)
    · show v.2.val / 2 = (rowCanon v).2.val / 2
      rw [rowCanon_snd]
      omega
    · intro he
      exact h (by rw [← rowCanon_snd]; exact congrArg Fin.val he)

lemma rowCanon_snd_eq {W H : ℕ} {u v : GridV W H} (h : u.2.val / 2 = v.2.val / 2) :
    (rowCanon u).2 = (rowCanon v).2 := by
  refine Fin.ext ?_
  rw [rowCanon_snd, rowCanon_snd, h]

lemma slot_eq_imp_reach {W H : ℕ} {u v : GridV W H} (h : slot u = slot v) : Reach u v := by
  have h1 : (u.1.val + 1) / 2 = (v.1.val + 1) / 2 := congrArg Prod.fst h
  have h2 : u.2.val / 2 = v.2.val / 2 := congrArg Prod.snd h
  have hstep : Reach (rowCanon u) (rowCanon v) := by
    by_cases hcol : u.1 = v.1
    · have hr : rowCanon u = rowCanon v :=
        Prod.ext (by simpa [rowCanon_fst] using hcol) (rowCanon_snd_eq h2)
      rw [hr]
      exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single (Or.inr ⟨rowCanon_snd_eq h2, h1, ?_⟩)
      intro he
      exact hcol (by simpa [rowCanon_fst] using he)
  exact (reach_rowCanon u).trans (hstep.trans (reach_symm (reach_rowCanon v)))

/-- **Connected components of `G_eff` are the fibres of `slot`.** -/
theorem reach_iff_slot {W H : ℕ} {u v : GridV W H} : Reach u v ↔ slot u = slot v :=
  ⟨reach_slot, slot_eq_imp_reach⟩

/-! ### Components have at most four vertices -/

/-- Columns `w` with `⌊(w+1)/2⌋ = g`, i.e. `{2g-1, 2g} ∩ [0, W)`. -/
def cols (W : ℕ) (g : ℕ) : Finset (Fin W) :=
  Finset.univ.filter (fun w => (w.val + 1) / 2 = g)

/-- Rows `h` with `⌊h/2⌋ = j`, i.e. `{2j, 2j+1} ∩ [0, H)`. -/
def rows (H : ℕ) (j : ℕ) : Finset (Fin H) :=
  Finset.univ.filter (fun h => h.val / 2 = j)

/-- The component with label `(g, j)`. -/
def comp (W H : ℕ) (g j : ℕ) : Finset (GridV W H) :=
  Finset.univ.filter (fun v => slot v = (g, j))

/-- The component with label `(slot v).1, (slot v).2` consists exactly of the
vertices reachable from `v`. -/
lemma mem_comp_iff_reach {W H : ℕ} {u v : GridV W H} :
    u ∈ comp W H (slot v).1 (slot v).2 ↔ Reach u v := by
  rw [reach_iff_slot]
  simp [comp, Prod.ext_iff]

lemma comp_eq_slotFinset {W H : ℕ} (v : GridV W H) :
    comp W H (slot v).1 (slot v).2 = Finset.univ.filter (fun u => slot u = slot v) := by
  ext u
  simp [comp, Prod.ext_iff]

lemma reach_of_effAdj {W H : ℕ} {u v : GridV W H} (h : effAdj u v) : Reach u v :=
  Relation.ReflTransGen.single h

lemma mem_cols_iff {W : ℕ} {g : ℕ} {w : Fin W} :
    w ∈ cols W g ↔ w.val + 1 = 2 * g ∨ w.val + 1 = 2 * g + 1 := by
  simp only [cols, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmod : (w.val + 1) % 2 < 2 := Nat.mod_lt _ (by norm_num : 0 < 2)
  have hdm := Nat.div_add_mod (w.val + 1) 2
  constructor
  · intro h; omega
  · rintro (h | h) <;> omega

lemma mem_rows_iff {H : ℕ} {j : ℕ} {h : Fin H} :
    h ∈ rows H j ↔ h.val = 2 * j ∨ h.val = 2 * j + 1 := by
  simp only [rows, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmod : h.val % 2 < 2 := Nat.mod_lt _ (by norm_num : 0 < 2)
  have hdm := Nat.div_add_mod h.val 2
  constructor
  · intro hj; omega
  · rintro (h | h) <;> omega

lemma cols_card_le_two (W g : ℕ) : (cols W g).card ≤ 2 := by
  have himg : (cols W g).image (fun w : Fin W => w.val + 1) ⊆ ({2 * g, 2 * g + 1} : Finset ℕ) := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨w, hw, rfl⟩ := hn
    rw [mem_cols_iff] at hw
    rcases hw with h | h <;> simp [h]
  have hcard := Finset.card_le_card himg
  have hinj : Set.InjOn (fun w : Fin W => w.val + 1) (↑(cols W g) : Set (Fin W)) := by
    intro a _ b _ hab
    exact Fin.ext (by simpa using hab)
  rw [Finset.card_image_of_injOn hinj] at hcard
  have h2 : ({2 * g, 2 * g + 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  omega

lemma rows_card_le_two (H j : ℕ) : (rows H j).card ≤ 2 := by
  have himg : (rows H j).image (fun h : Fin H => h.val) ⊆ ({2 * j, 2 * j + 1} : Finset ℕ) := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨w, hw, rfl⟩ := hn
    rw [mem_rows_iff] at hw
    rcases hw with h | h <;> simp [h]
  have hcard := Finset.card_le_card himg
  have hinj : Set.InjOn (fun h : Fin H => h.val) (↑(rows H j) : Set (Fin H)) := by
    intro a _ b _ hab
    exact Fin.ext (by simpa using hab)
  rw [Finset.card_image_of_injOn hinj] at hcard
  have h2 : ({2 * j, 2 * j + 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  omega

lemma card_product_le_four (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) : a * b ≤ 4 := by
  have := Nat.mul_le_mul ha hb
  omega

lemma comp_eq_product (W H g j : ℕ) : comp W H g j = cols W g ×ˢ rows H j := by
  ext v
  simp [comp, cols, rows, slot, Prod.ext_iff]

lemma comp_card_le_four (W H g j : ℕ) : (comp W H g j).card ≤ 4 := by
  rw [comp_eq_product, Finset.card_product]
  exact card_product_le_four _ _ (cols_card_le_two W g) (rows_card_le_two H j)

lemma mem_comp_self {W H : ℕ} (v : GridV W H) : v ∈ comp W H (slot v).1 (slot v).2 := by
  simp [comp]

lemma rows_card_pos {W H : ℕ} (v : GridV W H) : 0 < (rows H (v.2.val / 2)).card := by
  rw [Finset.card_pos]
  exact ⟨v.2, by simp only [rows, Finset.mem_filter, Finset.mem_univ, true_and]⟩

lemma cols_card_pos {W H : ℕ} (v : GridV W H) :
    0 < (cols W ((v.1.val + 1) / 2)).card := by
  rw [Finset.card_pos]
  exact ⟨v.1, by simp only [cols, Finset.mem_filter, Finset.mem_univ, true_and]⟩

/-- The `Fin` coercion of a `Fin`-valued "successor" term is the successor. -/
lemma coe_succ_val {H : ℕ} (v : Fin H) (h : v.val + 1 < H) :
    ((⟨v.val + 1, h⟩ : Fin H) : ℕ) = v.val + 1 := rfl

/-- The `Fin` coercion of a `Fin`-valued "predecessor" term is the predecessor. -/
lemma coe_pred_val {H : ℕ} (v : Fin H) (h : v.val - 1 < H) :
    ((⟨v.val - 1, h⟩ : Fin H) : ℕ) = v.val - 1 := rfl

lemma rows_card_eq_two_iff {W H : ℕ} (v : GridV W H) :
    (rows H (v.2.val / 2)).card = 2 ↔
      (v.2.val % 2 = 0 ∧ v.2.val + 1 < H) ∨ v.2.val % 2 = 1 := by
  have hmod : v.2.val % 2 = 0 ∨ v.2.val % 2 = 1 := by
    have := Nat.mod_lt v.2.val (by norm_num : 0 < 2); omega
  constructor
  · intro hcard
    obtain ⟨a, b, ha, hb, hab⟩ :=
      Finset.one_lt_card_iff.mp (show 1 < (rows H (v.2.val / 2)).card by omega)
    have ha' : a.val / 2 = v.2.val / 2 := (Finset.mem_filter.mp ha).2
    have hb' : b.val / 2 = v.2.val / 2 := (Finset.mem_filter.mp hb).2
    have hex : ∃ c : Fin H, c.val / 2 = v.2.val / 2 ∧ c ≠ v.2 := by
      by_cases h1 : a = v.2
      · exact ⟨b, hb', fun h => hab (h1.trans h.symm)⟩
      · exact ⟨a, ha', h1⟩
    obtain ⟨c, hc, hcv⟩ := hex
    have hcv' : c.val ≠ v.2.val := fun h => hcv (Fin.ext h)
    have hdc := div_two_eq_imp hc hcv'
    have hcdm := Nat.div_add_mod c.val 2
    have hcmod : c.val % 2 = 0 ∨ c.val % 2 = 1 := by
      have := Nat.mod_lt c.val (by norm_num : 0 < 2); omega
    have hclt : c.val < H := c.isLt
    have hdm := Nat.div_add_mod v.2.val 2
    rcases hmod with he | ho
    · rcases hdc with hd | hd
      · exact Or.inl ⟨he, by omega⟩
      · omega
    · exact Or.inr ho
  · rintro (⟨he, hlt⟩ | ho)
    · have h1 : 1 < (rows H (v.2.val / 2)).card := by
        rw [Finset.one_lt_card_iff]
        refine ⟨v.2, ⟨v.2.val + 1, hlt⟩, ?_, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [coe_succ_val v.2 hlt]
          omega
        · intro h
          have hh : (v.2 : ℕ) = ((⟨v.2.val + 1, hlt⟩ : Fin H) : ℕ) := congrArg Fin.val h
          rw [coe_succ_val v.2 hlt] at hh
          omega
      have := rows_card_le_two H (v.2.val / 2)
      omega
    · have hlt : v.2.val - 1 < H := by have := v.2.isLt; omega
      have h1 : 1 < (rows H (v.2.val / 2)).card := by
        rw [Finset.one_lt_card_iff]
        refine ⟨⟨v.2.val - 1, hlt⟩, v.2, ?_, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [coe_pred_val v.2 hlt]
          omega
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · intro h
          have hh : ((⟨v.2.val - 1, hlt⟩ : Fin H) : ℕ) = (v.2 : ℕ) := congrArg Fin.val h
          rw [coe_pred_val v.2 hlt] at hh
          omega
      have := rows_card_le_two H (v.2.val / 2)
      omega

lemma cols_card_eq_two_iff {W H : ℕ} (v : GridV W H) :
    (cols W ((v.1.val + 1) / 2)).card = 2 ↔
      (v.1.val % 2 = 1 ∧ v.1.val + 1 < W) ∨ (v.1.val % 2 = 0 ∧ 0 < v.1.val) := by
  have hmod : v.1.val % 2 = 0 ∨ v.1.val % 2 = 1 := by
    have := Nat.mod_lt v.1.val (by norm_num : 0 < 2); omega
  constructor
  · intro hcard
    obtain ⟨a, b, ha, hb, hab⟩ :=
      Finset.one_lt_card_iff.mp (show 1 < (cols W ((v.1.val + 1) / 2)).card by omega)
    have ha' : (a.val + 1) / 2 = (v.1.val + 1) / 2 := (Finset.mem_filter.mp ha).2
    have hb' : (b.val + 1) / 2 = (v.1.val + 1) / 2 := (Finset.mem_filter.mp hb).2
    have hex : ∃ c : Fin W, (c.val + 1) / 2 = (v.1.val + 1) / 2 ∧ c ≠ v.1 := by
      by_cases h1 : a = v.1
      · exact ⟨b, hb', fun h => hab (h1.trans h.symm)⟩
      · exact ⟨a, ha', h1⟩
    obtain ⟨c, hc, hcv⟩ := hex
    have hcv' : c.val + 1 ≠ v.1.val + 1 := fun h => hcv (Fin.ext (by omega))
    have hdc := div_two_eq_imp hc hcv'
    have hcdm := Nat.div_add_mod c.val 2
    have hcmod : c.val % 2 = 0 ∨ c.val % 2 = 1 := by
      have := Nat.mod_lt c.val (by norm_num : 0 < 2); omega
    have hclt : c.val < W := c.isLt
    have hdm := Nat.div_add_mod (v.1.val + 1) 2
    rcases hmod with he | ho
    · rcases hdc with hd | hd
      · omega
      · exact Or.inr ⟨he, by omega⟩
    · rcases hdc with hd | hd
      · exact Or.inl ⟨ho, by omega⟩
      · omega
  · rintro (⟨ho, hlt⟩ | ⟨he, hpos⟩)
    · have h1 : 1 < (cols W ((v.1.val + 1) / 2)).card := by
        rw [Finset.one_lt_card_iff]
        refine ⟨v.1, ⟨v.1.val + 1, hlt⟩, ?_, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [coe_succ_val v.1 hlt]
          omega
        · intro h
          have hh : (v.1 : ℕ) = ((⟨v.1.val + 1, hlt⟩ : Fin W) : ℕ) := congrArg Fin.val h
          rw [coe_succ_val v.1 hlt] at hh
          omega
      have := cols_card_le_two W ((v.1.val + 1) / 2)
      omega
    · have hlt : v.1.val - 1 < W := by have := v.1.isLt; omega
      have h1 : 1 < (cols W ((v.1.val + 1) / 2)).card := by
        rw [Finset.one_lt_card_iff]
        refine ⟨⟨v.1.val - 1, hlt⟩, v.1, ?_, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [coe_pred_val v.1 hlt]
          omega
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · intro h
          have hh : ((⟨v.1.val - 1, hlt⟩ : Fin W) : ℕ) = (v.1 : ℕ) := congrArg Fin.val h
          rw [coe_pred_val v.1 hlt] at hh
          omega
      have := cols_card_le_two W ((v.1.val + 1) / 2)
      omega

lemma vNbrs_nonempty_iff {W H : ℕ} (v : GridV W H) :
    (vNbrs v).Nonempty ↔ (rows H (v.2.val / 2)).card = 2 := by
  constructor
  · rintro ⟨u, hu⟩
    have hu' : vAdj u v := (Finset.mem_filter.mp hu).2
    have hne : u.2 ≠ v.2 := hu'.2.2
    have h1 : 1 < (rows H (v.2.val / 2)).card := by
      rw [Finset.one_lt_card_iff]
      refine ⟨v.2, u.2, ?_, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.2.1⟩
      · intro h; exact hne h.symm
    have := rows_card_le_two H (v.2.val / 2)
    omega
  · intro hcard
    rcases rows_card_eq_two_iff v |>.mp hcard with ⟨he, hlt⟩ | ho
    · refine ⟨(v.1, ⟨v.2.val + 1, hlt⟩), ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_, ?_⟩
      · rw [coe_succ_val v.2 hlt]; omega
      · intro h
        have hh : ((⟨v.2.val + 1, hlt⟩ : Fin H) : ℕ) = (v.2 : ℕ) := congrArg Fin.val h
        rw [coe_succ_val v.2 hlt] at hh
        omega
    · have hlt : v.2.val - 1 < H := by have := v.2.isLt; omega
      refine ⟨(v.1, ⟨v.2.val - 1, hlt⟩), ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_, ?_⟩
      · rw [coe_pred_val v.2 hlt]; omega
      · intro h
        have hh : ((⟨v.2.val - 1, hlt⟩ : Fin H) : ℕ) = (v.2 : ℕ) := congrArg Fin.val h
        rw [coe_pred_val v.2 hlt] at hh
        omega

lemma hNbrs_nonempty_iff {W H : ℕ} (v : GridV W H) :
    (hNbrs v).Nonempty ↔ (cols W ((v.1.val + 1) / 2)).card = 2 := by
  constructor
  · rintro ⟨u, hu⟩
    have hu' : hAdjM3 u v := (Finset.mem_filter.mp hu).2
    have hne : u.1 ≠ v.1 := hu'.2.2
    have h1 : 1 < (cols W ((v.1.val + 1) / 2)).card := by
      rw [Finset.one_lt_card_iff]
      refine ⟨v.1, u.1, ?_, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.2.1⟩
      · intro h; exact hne h.symm
    have := cols_card_le_two W ((v.1.val + 1) / 2)
    omega
  · intro hcard
    rcases cols_card_eq_two_iff v |>.mp hcard with ⟨ho, hlt⟩ | ⟨he, hpos⟩
    · refine ⟨(⟨v.1.val + 1, hlt⟩, v.2), ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_, ?_⟩
      · rw [coe_succ_val v.1 hlt]; omega
      · intro h
        have hh : ((⟨v.1.val + 1, hlt⟩ : Fin W) : ℕ) = (v.1 : ℕ) := congrArg Fin.val h
        rw [coe_succ_val v.1 hlt] at hh
        omega
    · have hlt : v.1.val - 1 < W := by have := v.1.isLt; omega
      refine ⟨(⟨v.1.val - 1, hlt⟩, v.2), ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_, ?_⟩
      · rw [coe_pred_val v.1 hlt]; omega
      · intro h
        have hh : ((⟨v.1.val - 1, hlt⟩ : Fin W) : ℕ) = (v.1 : ℕ) := congrArg Fin.val h
        rw [coe_pred_val v.1 hlt] at hh
        omega

lemma vNbrs_card_eq {W H : ℕ} (v : GridV W H) :
    (vNbrs v).card = (rows H (v.2.val / 2)).card - 1 := by
  have hpos := rows_card_pos v
  have hle := rows_card_le_two H (v.2.val / 2)
  have hcard : (vNbrs v).card ≤ 1 := vNbrs_card_le_one v
  rcases (by omega : (rows H (v.2.val / 2)).card = 1 ∨ (rows H (v.2.val / 2)).card = 2) with hc | hc
  · have hempty : (vNbrs v).card = 0 := by
      rw [Finset.card_eq_zero]
      by_contra hne
      have hnn : (vNbrs v).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      rw [vNbrs_nonempty_iff] at hnn
      omega
    omega
  · have hnn : (vNbrs v).Nonempty := by
      rw [vNbrs_nonempty_iff]; exact hc
    have hpos' : 0 < (vNbrs v).card := Finset.card_pos.mpr hnn
    omega

lemma hNbrs_card_eq {W H : ℕ} (v : GridV W H) :
    (hNbrs v).card = (cols W ((v.1.val + 1) / 2)).card - 1 := by
  have hpos := cols_card_pos v
  have hle := cols_card_le_two W ((v.1.val + 1) / 2)
  have hcard : (hNbrs v).card ≤ 1 := hNbrs_card_le_one v
  rcases (by omega : (cols W ((v.1.val + 1) / 2)).card = 1 ∨
    (cols W ((v.1.val + 1) / 2)).card = 2) with hc | hc
  · have hempty : (hNbrs v).card = 0 := by
      rw [Finset.card_eq_zero]
      by_contra hne
      have hnn : (hNbrs v).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      rw [hNbrs_nonempty_iff] at hnn
      omega
    omega
  · have hnn : (hNbrs v).Nonempty := by
      rw [hNbrs_nonempty_iff]; exact hc
    have hpos' : 0 < (hNbrs v).card := Finset.card_pos.mpr hnn
    omega

lemma effDeg_eq_add {W H : ℕ} (v : GridV W H) :
    effDeg v = (vNbrs v).card + (hNbrs v).card := by
  unfold effDeg
  rw [nbrs_eq_union, Finset.card_union_of_disjoint (vNbrs_disjoint_hNbrs v)]

/-- **Each component of `G_eff` is a path (one or two vertices) or a four-cycle.** -/
theorem component_is_path_or_cycle {W H : ℕ} (v : GridV W H) :
    (effDeg v = 0 ∧ (comp W H (slot v).1 (slot v).2).card = 1) ∨
      (effDeg v = 1 ∧ (comp W H (slot v).1 (slot v).2).card = 2) ∨
      (effDeg v = 2 ∧ (comp W H (slot v).1 (slot v).2).card = 4) := by
  set a := (cols W (slot v).1).card with ha_def
  set b := (rows H (slot v).2).card with hb_def
  have hv : (vNbrs v).card = b - 1 := vNbrs_card_eq v
  have hh : (hNbrs v).card = a - 1 := hNbrs_card_eq v
  have hdeg : effDeg v = (vNbrs v).card + (hNbrs v).card := effDeg_eq_add v
  have hcard : (comp W H (slot v).1 (slot v).2).card = a * b := by
    rw [comp_eq_product, Finset.card_product]
  have ha1 : 1 ≤ a := cols_card_pos v
  have ha2 : a ≤ 2 := cols_card_le_two W _
  have hb1 : 1 ≤ b := rows_card_pos v
  have hb2 : b ≤ 2 := rows_card_le_two H _
  rcases (by omega : a = 1 ∨ a = 2) with ha | ha <;>
    rcases (by omega : b = 1 ∨ b = 2) with hb | hb
  · left
    refine ⟨?_, ?_⟩
    · omega
    · rw [hcard, ha, hb]
  · right; left
    refine ⟨?_, ?_⟩
    · omega
    · rw [hcard, ha, hb]
  · right; left
    refine ⟨?_, ?_⟩
    · omega
    · rw [hcard, ha, hb]
  · right; right
    refine ⟨?_, ?_⟩
    · omega
    · rw [hcard, ha, hb]

/-! ### The literal row-wise reading of `H2` would only give degree `≤ 3`

The task sheet describes `H2` as *all* horizontal edges on odd rows. That edge set
is not a matching: on an interior odd-row vertex both the left and the right
horizontal edges are present. We record the resulting graph and its degree-three
vertex, to document why the parity split `M1`/`M3` of the P9.13 brickwork (and of
the diagnostic script) is the definition that yields degree `≤ 2`. -/

/-- Literal reading of `H2`: every horizontal edge on an odd row. -/
def naiveOddRowAdj {W H : ℕ} (u v : GridV W H) : Prop :=
  u.2 = v.2 ∧ u.2.val % 2 = 1 ∧ u.1 ≠ v.1 ∧
    (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)

/-- The graph `M2 ∪ H2` under the literal row-wise reading of `H2`. -/
def naiveAdj {W H : ℕ} (u v : GridV W H) : Prop := vAdj u v ∨ naiveOddRowAdj u v

instance decidableNaiveOddRowAdj {W H : ℕ} : DecidableRel (@naiveOddRowAdj W H) :=
  fun u v => by unfold naiveOddRowAdj; infer_instance

instance decidableNaiveAdj {W H : ℕ} : DecidableRel (@naiveAdj W H) :=
  fun u v => by unfold naiveAdj; infer_instance

/-- In the literal reading the vertex `(1, 1)` of the `3 × 4` grid has three
neighbours: `(1, 0)` vertically and `(0, 1)`, `(2, 1)` horizontally. -/
theorem naive_degree_three :
    ((Finset.univ : Finset (GridV 3 4)).filter (fun u => naiveAdj u (1, 1))).card = 3 := by
  decide


/-- **Cardinality form** of `component_is_path_or_cycle`: every component has
`1`, `2` or `4` vertices. -/
theorem comp_card_eq_one_or_two_or_four {W H : ℕ} (v : GridV W H) :
    (comp W H (slot v).1 (slot v).2).card = 1 ∨
      (comp W H (slot v).1 (slot v).2).card = 2 ∨
      (comp W H (slot v).1 (slot v).2).card = 4 := by
  rcases component_is_path_or_cycle v with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end QuantumComplexityTheory.Shallow2DBoundary
