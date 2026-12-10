import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Relation
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.EffectiveGraph

/-!

# shallow-2d formalization: the pre-crossing light cone of a straight column cut (P5 lemma 3)

Source: the research draft §3.1,
lemma 3 (inventory row `L9.3`). For the standard column cut `c`
(`L = {w ≤ c}`, `R = {w > c}`) of the depth-3 brickwork `H₀, V, H₁`:

* `c` even: the crossing layer is `H₀`, so strictly before it there is only the
  initial single-qubit layer; the pre-crossing light cone of column `c` is the
  column `c` itself;
* `c` odd: the crossing layer is `H₁`, so the layers `H₀` and `V` act before it.
  The pre-crossing light cone of the left boundary column `c` is contained in
  the columns `{c - 1, c}`, and the pre-crossing light cone of the right boundary
  column `c + 1` is contained in the columns `{c + 1, c + 2}` (truncated to
  `0, …, W - 1`). Hence the joint column set is contained in
  `{c - 1, c, c + 1, c + 2}`.

The grid is `GridV W H = Fin W × Fin H` of `EffectiveGraph.lean`, and the two
layers before an odd crossing are the adjacency relations `hAdjM1` (`H₀`, the
horizontal matching with even left column) and `vAdj` (`V`, the row-pair
matching). The corresponding edge sets are `h0Edges = M1` and `vEdges = M2`.

Objects:

* `h0Edges` / `vEdges` are the `H₀` and `V` edge sets (aliases of `M1` / `M2`);
* `coneColumnVertices W H c` is the set of grid vertices in column `c`;
* `preCrossAdj c` is the two-qubit adjacency acting **strictly before** the
  crossing layer of the cut at `c`: it is empty for even `c`, and `H₀ ∪ V` for
  odd `c`;
* `lightCone r S` is the backward light cone of a vertex set `S` in the graph
  with adjacency `r`, i.e. the vertices from which some vertex of `S` is
  reachable along `r`;
* `coneLeft W H c` / `coneRight W H c` are the pre-crossing light cones of the
  boundary columns `c` and `c + 1`, and `coneStrip` is their union.

Main results:

* `hAdjM1_col_step` / `vAdj_col_eq`: every `H₀` edge joins adjacent columns and
  every `V` edge keeps the column, so a light cone can only grow horizontally
  through `H₀`;
* `coneLeft_even`: for even `c` the pre-crossing light cone of column `c` is
  exactly column `c`;
* `coneLeft_odd_subset`: for odd `c` the left cone is contained in the columns
  `{c - 1, c}`;
* `coneRight_odd_subset`: for odd `c` the right cone is contained in the
  columns `{c + 1, c + 2}`;
* `coneStrip_odd_subset`: for odd `c` the joint cone is contained in
  `{c - 1, c, c + 1, c + 2}`;
* `coneLeft_even_columns`, `coneLeft_odd_columns`, `coneRight_odd_columns` and
  `coneStrip_odd_columns`: the column-set (image) forms of the same bounds;
* `mem_coneLeft_pred` / `mem_coneRight_succ`: for odd `c` the columns `c - 1`
  and `c + 2` are actually reached (`c + 2` when it exists), so the two-sided
  bounds are attained in the horizontal direction; `coneLeft_odd_columns_eq` and
  `coneRight_odd_columns_eq` record the resulting exact column sets
  `{c - 1, c}` and `{c + 1, c + 2}`.

Scope. This file is purely combinatorial and graph-level. It does **not**
formalize the constant-block decomposition (P5 lemma 4), the tensor
factorization of the state on the strip, the rank-one cut-matrix consequence or
the `O(n)` decision procedure. It does not claim inventory rows `L9.4`, `T9.1`,
`C9.2`, `T9.3` or the shallow-2d question as complete. See `README.md`, phase
2ax.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

/-! ### The `H₀` and `V` edge sets -/

/-- The `H₀` layer: the horizontal edges whose left column is even. This is the
matching `M1` of `EffectiveGraph.lean`. -/
def h0Edges (W H : ℕ) : Finset (HEdge W H) := M1 W H

/-- The `V` layer: the row-pair vertical edges. This is the matching `M2` of
`EffectiveGraph.lean`. -/
def vEdges (W H : ℕ) : Finset (VEdge W H) := M2 W H

/-- Both endpoints of an `H₀` edge lie on one row, in adjacent columns. -/
lemma h0Edge_cols {W H : ℕ} (e : HEdge W H) :
    (HEdge.left e).2 = (HEdge.right e).2 ∧
      (HEdge.right e).1.val = (HEdge.left e).1.val + 1 :=
  ⟨(HEdge.left_snd e).trans (HEdge.right_snd e).symm, HEdge.right_fst e⟩

/-- Both endpoints of a `V` edge lie in one column, in adjacent rows. -/
lemma vEdge_cols {W H : ℕ} (e : VEdge W H) :
    (VEdge.top e).1 = (VEdge.bot e).1 ∧
      (VEdge.bot e).2.val = (VEdge.top e).2.val + 1 :=
  ⟨(VEdge.top_fst e).trans (VEdge.bot_fst e).symm, VEdge.bot_snd e⟩

/-! ### Columns and the pre-crossing adjacency -/

/-- The vertices of column `c`. Columns outside `0, …, W - 1` give the empty
set, which is the truncation appearing in the paper's statement. -/
def coneColumnVertices (W H c : ℕ) : Finset (GridV W H) :=
  Finset.univ.filter (fun v => v.1.val = c)

@[simp] lemma mem_coneColumnVertices {W H c : ℕ} {v : GridV W H} :
    v ∈ coneColumnVertices W H c ↔ v.1.val = c := by
  simp [coneColumnVertices]

lemma coneColumnVertices_eq_empty_of_le {W H c : ℕ} (h : W ≤ c) : coneColumnVertices W H c = ∅ := by
  ext v
  rw [mem_coneColumnVertices]
  exact ⟨fun hv => absurd hv (by have := v.1.isLt; omega),
    fun hv => absurd hv (Finset.notMem_empty v)⟩

/-- The two-qubit adjacency acting strictly before the crossing layer of the
column cut at `c`. For even `c` the crossing layer is `H₀` and the initial
single-qubit layer has no two-qubit edge, so the relation is empty. For odd `c`
the crossing layer is `H₁` and the preceding two-qubit layers are `H₀` and
`V`. -/
def preCrossAdj {W H : ℕ} (c : ℕ) (u v : GridV W H) : Prop :=
  c % 2 = 1 ∧ (hAdjM1 u v ∨ vAdj u v)

/-- The pre-crossing adjacency is symmetric. -/
lemma preCrossAdj_symm {W H c : ℕ} {u v : GridV W H}
    (h : preCrossAdj c u v) : preCrossAdj c v u :=
  ⟨h.1, h.2.elim (fun hh => Or.inl (hAdjM1_symm hh))
    (fun hv => Or.inr (vAdj_symm hv))⟩

/-- The pre-crossing adjacency is empty for an even cut position. -/
lemma not_preCrossAdj_of_even {W H c : ℕ} (hc : c % 2 = 0) {u v : GridV W H} :
    ¬ preCrossAdj c u v := by
  intro h
  have h1 : c % 2 = 1 := h.1
  omega

/-- The pre-crossing adjacency only uses the layers `H₀` and `V`, and only for
an odd cut position. -/
lemma preCrossAdj_odd {W H c : ℕ} (hc : c % 2 = 1) {u v : GridV W H} :
    preCrossAdj c u v = (hAdjM1 u v ∨ vAdj u v) := by
  apply propext
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨hc, h⟩

/-! ### Column motion of the two layers -/

/-- An `H₀` edge joins adjacent columns: the columns differ by one. -/
lemma hAdjM1_col_step {W H : ℕ} {u v : GridV W H} (h : hAdjM1 u v) :
    u.1.val = v.1.val + 1 ∨ v.1.val = u.1.val + 1 := by
  refine div_two_eq_imp h.2.1 ?_
  intro he
  exact h.2.2 (Fin.ext he)

/-- A `V` edge keeps the column. -/
lemma vAdj_col_eq {W H : ℕ} {u v : GridV W H} (h : vAdj u v) : u.1 = v.1 := h.1

/-- From an even column, an `H₀` edge moves to the next column. -/
lemma hAdjM1_col_of_even {W H : ℕ} {u v : GridV W H} (h : hAdjM1 u v)
    (he : u.1.val % 2 = 0) : v.1.val = u.1.val + 1 := by
  have hu := Nat.div_add_mod u.1.val 2
  have hv := Nat.div_add_mod v.1.val 2
  have hvmod : v.1.val % 2 < 2 := Nat.mod_lt _ (by norm_num : 0 < 2)
  have hstep := hAdjM1_col_step h
  have hhalf := h.2.1
  omega

/-- From an odd column, an `H₀` edge moves to the previous column. -/
lemma hAdjM1_col_of_odd {W H : ℕ} {u v : GridV W H} (h : hAdjM1 u v)
    (ho : u.1.val % 2 = 1) : u.1.val = v.1.val + 1 := by
  have hu := Nat.div_add_mod u.1.val 2
  have hv := Nat.div_add_mod v.1.val 2
  have hvmod : v.1.val % 2 < 2 := Nat.mod_lt _ (by norm_num : 0 < 2)
  have hstep := hAdjM1_col_step h
  have hhalf := h.2.1
  omega

/-! ### Backward light cones -/

/-- The backward light cone of a vertex set `S` in the graph with adjacency `r`:
the vertices from which some vertex of `S` is reachable along `r`. -/
noncomputable def lightCone {W H : ℕ} (r : GridV W H → GridV W H → Prop)
    (S : Finset (GridV W H)) : Finset (GridV W H) := by
  classical
  exact Finset.univ.filter (fun v => ∃ s ∈ S, Relation.ReflTransGen r v s)

lemma mem_lightCone {W H : ℕ} {r : GridV W H → GridV W H → Prop}
    {S : Finset (GridV W H)} {v : GridV W H} :
    v ∈ lightCone r S ↔ ∃ s ∈ S, Relation.ReflTransGen r v s := by
  classical
  simp [lightCone]

/-- The pre-crossing light cone of the left boundary column `c`. -/
noncomputable def coneLeft (W H c : ℕ) : Finset (GridV W H) :=
  lightCone (preCrossAdj c) (coneColumnVertices W H c)

/-- The pre-crossing light cone of the right boundary column `c + 1`. -/
noncomputable def coneRight (W H c : ℕ) : Finset (GridV W H) :=
  lightCone (preCrossAdj c) (coneColumnVertices W H (c + 1))

/-- The joint pre-crossing light cone of both boundary columns. -/
noncomputable def coneStrip (W H c : ℕ) : Finset (GridV W H) :=
  coneLeft W H c ∪ coneRight W H c

/-! ### Generic reachability utilities -/

/-- Reachability is symmetric for a symmetric relation. -/
lemma reflTransGen_symm {α : Type*} {r : α → α → Prop}
    (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hr _ _ hbc) ih

/-- Along the empty relation only the reflexive step is possible. -/
lemma eq_of_reflTransGen_of_false {α : Type*} {r : α → α → Prop}
    (hr : ∀ a b, ¬ r a b) {a b : α}
    (h : Relation.ReflTransGen r a b) : a = b := by
  induction h with
  | refl => rfl
  | tail _ hbc _ => exact absurd hbc (hr _ _)

/-- Along a path of a symmetric relation, a predicate closed under the relation
is transported from the start to the end. -/
lemma mem_of_reflTransGen_of_closed {α : Type*} {r : α → α → Prop} {P : α → Prop}
    (hclosed : ∀ a b, P a → r a b → P b) {a b : α}
    (h : Relation.ReflTransGen r a b) (ha : P a) : P b := by
  induction h with
  | refl => exact ha
  | tail _ hbc ih => exact hclosed _ _ ih hbc

/-- A set `P` that contains the source set and is closed under the pre-crossing
adjacency contains the whole light cone. -/
lemma lightCone_subset_of_closed {W H c : ℕ} {S P : Finset (GridV W H)}
    (hS : S ⊆ P)
    (hclosed : ∀ u v : GridV W H, u ∈ P → preCrossAdj c u v → v ∈ P) :
    lightCone (preCrossAdj c) S ⊆ P := by
  intro v hv
  rw [mem_lightCone] at hv
  obtain ⟨s, hs, hreach⟩ := hv
  have hrev : Relation.ReflTransGen (preCrossAdj c) s v :=
    reflTransGen_symm (fun a b hab => preCrossAdj_symm hab) hreach
  exact mem_of_reflTransGen_of_closed
    (P := fun w => w ∈ P) (fun a b ha hab => hclosed a b ha hab) hrev (hS hs)

/-! ### Closure of the candidate column strips -/

/-- For odd `c`, the column set `{c - 1, c}` is closed under the pre-crossing
adjacency: `H₀` steps inside the column pair `(c - 1, c)` and `V` steps keep the
column. -/
lemma leftStrip_closed {W H c : ℕ} (hc : c % 2 = 1) {u v : GridV W H}
    (hu : u.1.val = c - 1 ∨ u.1.val = c) (hadj : preCrossAdj c u v) :
    v.1.val = c - 1 ∨ v.1.val = c := by
  rcases hadj.2 with hh | hv
  · rcases hu with hu | hu
    · have he : u.1.val % 2 = 0 := by omega
      have hstep := hAdjM1_col_of_even hh he
      omega
    · have ho : u.1.val % 2 = 1 := by omega
      have hstep := hAdjM1_col_of_odd hh ho
      omega
  · rcases hu with hu | hu
    · left
      have := congrArg Fin.val hv.1
      omega
    · right
      have := congrArg Fin.val hv.1
      omega

/-- For odd `c`, the column set `{c + 1, c + 2}` is closed under the
pre-crossing adjacency. -/
lemma rightStrip_closed {W H c : ℕ} (hc : c % 2 = 1) {u v : GridV W H}
    (hu : u.1.val = c + 1 ∨ u.1.val = c + 2) (hadj : preCrossAdj c u v) :
    v.1.val = c + 1 ∨ v.1.val = c + 2 := by
  rcases hadj.2 with hh | hv
  · rcases hu with hu | hu
    · have he : u.1.val % 2 = 0 := by omega
      have hstep := hAdjM1_col_of_even hh he
      omega
    · have ho : u.1.val % 2 = 1 := by omega
      have hstep := hAdjM1_col_of_odd hh ho
      omega
  · rcases hu with hu | hu
    · left
      have := congrArg Fin.val hv.1
      omega
    · right
      have := congrArg Fin.val hv.1
      omega

/-! ### The light-cone column bounds -/

/-- **Even cut.** Strictly before the crossing layer `H₀` only the initial
single-qubit layer acts, so the pre-crossing light cone of column `c` is
exactly column `c`. -/
theorem coneLeft_even {W H c : ℕ} (hc : c % 2 = 0) :
    coneLeft W H c = coneColumnVertices W H c := by
  apply Finset.Subset.antisymm
  · intro v hv
    rw [coneLeft, mem_lightCone] at hv
    obtain ⟨s, hs, hreach⟩ := hv
    rw [mem_coneColumnVertices] at hs ⊢
    have hempty : ∀ a b : GridV W H, ¬ preCrossAdj c a b := fun a b =>
      not_preCrossAdj_of_even hc
    have heq := eq_of_reflTransGen_of_false hempty hreach
    rw [heq]
    exact hs
  · intro v hv
    rw [mem_coneColumnVertices] at hv
    rw [coneLeft, mem_lightCone]
    exact ⟨v, mem_coneColumnVertices.mpr hv, Relation.ReflTransGen.refl⟩

/-- **Odd cut, left side.** The pre-crossing light cone of the left boundary
column `c` is contained in the columns `{c - 1, c}`. -/
theorem coneLeft_odd_subset {W H c : ℕ} (hc : c % 2 = 1) :
    coneLeft W H c ⊆ coneColumnVertices W H (c - 1) ∪ coneColumnVertices W H c := by
  refine lightCone_subset_of_closed ?_ ?_
  · intro v hv
    rw [mem_coneColumnVertices] at hv
    rw [Finset.mem_union, mem_coneColumnVertices, mem_coneColumnVertices]
    exact Or.inr hv
  · intro u v hu hadj
    rw [Finset.mem_union, mem_coneColumnVertices, mem_coneColumnVertices] at hu ⊢
    exact leftStrip_closed hc hu hadj

/-- **Odd cut, right side.** The pre-crossing light cone of the right boundary
column `c + 1` is contained in the columns `{c + 1, c + 2}`. -/
theorem coneRight_odd_subset {W H c : ℕ} (hc : c % 2 = 1) :
    coneRight W H c ⊆ coneColumnVertices W H (c + 1) ∪ coneColumnVertices W H (c + 2) := by
  refine lightCone_subset_of_closed ?_ ?_
  · intro v hv
    rw [mem_coneColumnVertices] at hv
    rw [Finset.mem_union, mem_coneColumnVertices, mem_coneColumnVertices]
    exact Or.inl hv
  · intro u v hu hadj
    rw [Finset.mem_union, mem_coneColumnVertices, mem_coneColumnVertices] at hu ⊢
    exact rightStrip_closed hc hu hadj

/-- **Odd cut, joint bound.** The union of the two pre-crossing light cones is
contained in the four columns `{c - 1, c, c + 1, c + 2}`. Columns outside
`0, …, W - 1` contribute nothing (`coneColumnVertices_eq_empty_of_le`). -/
theorem coneStrip_odd_subset {W H c : ℕ} (hc : c % 2 = 1) :
    coneStrip W H c ⊆
      coneColumnVertices W H (c - 1) ∪ coneColumnVertices W H c ∪ coneColumnVertices W H (c + 1) ∪
        coneColumnVertices W H (c + 2) := by
  intro v hv
  rw [coneStrip, Finset.mem_union] at hv
  rcases hv with h | h
  · have h' := coneLeft_odd_subset hc h
    simp only [Finset.mem_union] at h' ⊢
    tauto
  · have h' := coneRight_odd_subset hc h
    simp only [Finset.mem_union] at h' ⊢
    tauto

/-! ### Column-set (image) forms -/

/-- Even cut: the set of columns met by the light cone is `{c}`. -/
theorem coneLeft_even_columns {W H c : ℕ} (hc : c % 2 = 0) :
    (coneLeft W H c).image (fun v : GridV W H => v.1.val) ⊆ ({c} : Finset ℕ) := by
  intro k hk
  rw [Finset.mem_image] at hk
  obtain ⟨v, hv, rfl⟩ := hk
  rw [coneLeft_even hc, mem_coneColumnVertices] at hv
  simp [hv]

/-- Odd cut: the columns met by the left light cone are contained in
`{c - 1, c}`. -/
theorem coneLeft_odd_columns {W H c : ℕ} (hc : c % 2 = 1) :
    (coneLeft W H c).image (fun v : GridV W H => v.1.val) ⊆ ({c - 1, c} : Finset ℕ) := by
  intro k hk
  rw [Finset.mem_image] at hk
  obtain ⟨v, hv, rfl⟩ := hk
  have h := coneLeft_odd_subset hc hv
  rw [Finset.mem_union, mem_coneColumnVertices, mem_coneColumnVertices] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  tauto

/-- Odd cut: the columns met by the right light cone are contained in
`{c + 1, c + 2}`. -/
theorem coneRight_odd_columns {W H c : ℕ} (hc : c % 2 = 1) :
    (coneRight W H c).image (fun v : GridV W H => v.1.val) ⊆ ({c + 1, c + 2} : Finset ℕ) := by
  intro k hk
  rw [Finset.mem_image] at hk
  obtain ⟨v, hv, rfl⟩ := hk
  have h := coneRight_odd_subset hc hv
  rw [Finset.mem_union, mem_coneColumnVertices, mem_coneColumnVertices] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  tauto

/-- Odd cut: the columns met by the joint light cone are contained in
`{c - 1, c, c + 1, c + 2}`. -/
theorem coneStrip_odd_columns {W H c : ℕ} (hc : c % 2 = 1) :
    (coneStrip W H c).image (fun v : GridV W H => v.1.val) ⊆
      ({c - 1, c, c + 1, c + 2} : Finset ℕ) := by
  intro k hk
  rw [Finset.mem_image] at hk
  obtain ⟨v, hv, rfl⟩ := hk
  have h := coneStrip_odd_subset hc hv
  simp only [Finset.mem_union, mem_coneColumnVertices] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  tauto

/-! ### The horizontal bound is attained

For an odd cut, the left cone really reaches column `c - 1` through the `H₀`
edge `(c - 1, c)`, and the right cone really reaches column `c + 2` (when that
column exists) through the `H₀` edge `(c + 1, c + 2)`. Hence the left column set
is exactly `{c - 1, c}`. -/

/-- The vertices of an `H₀` edge are `hAdjM1`-adjacent. -/
lemma hAdjM1_left_right {W H : ℕ} (e : HEdge W H) (he : HEdge.IsM1 e) :
    hAdjM1 (HEdge.left e) (HEdge.right e) := by
  refine ⟨(HEdge.left_snd e).trans (HEdge.right_snd e).symm, ?_, ?_⟩
  · have hl : (HEdge.left e).1.val = e.1.1.val := rfl
    have hr : (HEdge.right e).1.val = e.1.1.val + 1 := rfl
    have hdm := Nat.div_add_mod e.1.1.val 2
    have hmod : e.1.1.val % 2 = 0 := he
    have hrdiv : (e.1.1.val + 1) / 2 = e.1.1.val / 2 := by omega
    rw [hl, hr, hrdiv]
  · intro h
    have hh : (HEdge.left e).1.val = (HEdge.right e).1.val := congrArg Fin.val h
    rw [show (HEdge.left e).1.val = e.1.1.val from rfl,
      show (HEdge.right e).1.val = e.1.1.val + 1 from rfl] at hh
    omega

/-- The `H₀` edge from an even column `w` to `w + 1`, as adjacency. -/
lemma hAdjM1_of_even_val {W H : ℕ} (h : Fin H) {w : ℕ} (hw : w + 1 < W)
    (he : w % 2 = 0) :
    hAdjM1 ((⟨w, by omega⟩ : Fin W), h) ((⟨w + 1, hw⟩ : Fin W), h) := by
  have hdm := Nat.div_add_mod w 2
  have hrdiv : (w + 1) / 2 = w / 2 := by omega
  refine ⟨rfl, ?_, ?_⟩
  · show w / 2 = (w + 1) / 2
    omega
  · intro heq
    have hh : w = w + 1 := congrArg Fin.val heq
    omega

/-- **Odd cut, left sharpness.** Every vertex of column `c - 1` lies in the left
light cone. -/
theorem mem_coneLeft_pred {W H c : ℕ} (hc : c % 2 = 1) (hW : c < W) (h : Fin H) :
    ((⟨c - 1, by omega⟩ : Fin W), h) ∈ coneLeft W H c := by
  have hlt : c - 1 + 1 < W := by omega
  have hadj := hAdjM1_of_even_val (W := W) (H := H) h (w := c - 1) hlt (by omega)
  have hidx : (⟨c - 1 + 1, hlt⟩ : Fin W) = ⟨c, hW⟩ := by
    apply Fin.ext
    show c - 1 + 1 = c
    omega
  rw [hidx] at hadj
  rw [coneLeft, mem_lightCone]
  exact ⟨((⟨c, hW⟩ : Fin W), h), mem_coneColumnVertices.mpr rfl,
    Relation.ReflTransGen.single ⟨hc, Or.inl hadj⟩⟩

/-- **Odd cut, right sharpness.** Every vertex of column `c + 2` (when it exists)
lies in the right light cone. -/
theorem mem_coneRight_succ {W H c : ℕ} (hc : c % 2 = 1) (hW : c + 2 < W)
    (h : Fin H) : ((⟨c + 2, hW⟩ : Fin W), h) ∈ coneRight W H c := by
  have hlt : c + 1 + 1 < W := by omega
  have hadj := hAdjM1_of_even_val (W := W) (H := H) h (w := c + 1) hlt (by omega)
  have hidx : (⟨c + 1 + 1, hlt⟩ : Fin W) = ⟨c + 2, hW⟩ := by
    apply Fin.ext
    show c + 1 + 1 = c + 2
    omega
  rw [hidx] at hadj
  rw [coneRight, mem_lightCone]
  exact ⟨((⟨c + 1, by omega⟩ : Fin W), h), mem_coneColumnVertices.mpr rfl,
    Relation.ReflTransGen.single ⟨hc, Or.inl (hAdjM1_symm hadj)⟩⟩

/-- **Odd cut, exact left column set.** The left light cone meets exactly the
columns `{c - 1, c}` (as long as both columns exist and `H > 0`). -/
theorem coneLeft_odd_columns_eq {W H c : ℕ} (hc : c % 2 = 1) (hW : c < W)
    (hH : 0 < H) :
    (coneLeft W H c).image (fun v : GridV W H => v.1.val) = ({c - 1, c} : Finset ℕ) := by
  apply Finset.Subset.antisymm (coneLeft_odd_columns hc)
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  let hrow : Fin H := ⟨0, hH⟩
  rcases hk with hk | hk
  · rw [hk]
    exact Finset.mem_image.mpr ⟨((⟨c - 1, by omega⟩ : Fin W), hrow),
      mem_coneLeft_pred hc hW hrow, rfl⟩
  · rw [hk]
    refine Finset.mem_image.mpr ⟨((⟨c, hW⟩ : Fin W), hrow), ?_, rfl⟩
    rw [coneLeft, mem_lightCone]
    exact ⟨((⟨c, hW⟩ : Fin W), hrow), mem_coneColumnVertices.mpr rfl, Relation.ReflTransGen.refl⟩

/-- **Odd cut, exact right column set.** The right light cone meets exactly the
columns `{c + 1, c + 2}` (as long as both columns exist and `H > 0`). -/
theorem coneRight_odd_columns_eq {W H c : ℕ} (hc : c % 2 = 1) (hW : c + 2 < W)
    (hH : 0 < H) :
    (coneRight W H c).image (fun v : GridV W H => v.1.val) = ({c + 1, c + 2} : Finset ℕ) := by
  apply Finset.Subset.antisymm (coneRight_odd_columns hc)
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  let hrow : Fin H := ⟨0, hH⟩
  rcases hk with hk | hk
  · rw [hk]
    refine Finset.mem_image.mpr ⟨((⟨c + 1, by omega⟩ : Fin W), hrow), ?_, rfl⟩
    rw [coneRight, mem_lightCone]
    exact ⟨((⟨c + 1, by omega⟩ : Fin W), hrow), mem_coneColumnVertices.mpr rfl,
      Relation.ReflTransGen.refl⟩
  · rw [hk]
    exact Finset.mem_image.mpr ⟨((⟨c + 2, hW⟩ : Fin W), hrow),
      mem_coneRight_succ hc hW hrow, rfl⟩

end QuantumComplexityTheory.Shallow2DBoundary
