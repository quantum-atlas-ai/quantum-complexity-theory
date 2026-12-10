/-
Copyright (c) 2026 Quantum Atlas Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumComplexityTheory.Shallow2DBoundary.EffectiveGraph

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!

# The target graph of the three brickwork layers and its number of layers

Source: `HARDCLASS-P14.md`, §0.3 and §0.4, facts F1 and F2 (inventory: P14 facts F1/F2).

**The target graph (`target W H`).** The vertices are the `W × H` grid `(w, h)`. The edges are the union of
three matchings: the horizontal edges `(c, r) — (c+1, r)` with `c` even (`h1`), those with `c` odd (`h2`), and
the downward edges `(c, r) — (c, r+1)` with `c + r` even (`ve`). This is the definition of the source. It is
not the full grid, and the vertical layer is not the standard brickwork one (with the source's definition the
`4 × 4` grid has 18 target edges, as in the source's table).

**Fact F1 (`p9_15`, first two parts).** The target graph is bipartite (the parity of `c + r` changes along
every edge) and every vertex has degree at most three: at most two horizontal edges and at most one vertical
one, since a vertex is the top of a downward edge when `c + r` is even and the bottom of one when `c + r`
is odd.

**Fact F2 (`p9_15`, last two parts).**
* Lower bound. If a set of layers covers the target graph and every layer is a matching, then it has at least
  `Δ(G)` members (`maxDegree_le_card_of_layers`, for any graph): a vertex of degree `Δ` lies on `Δ` edges that
  are pairwise adjacent, so each layer contains at most one of them.
* Upper bound. `Δ(G)` matchings suffice (`konig_layers`). When `Δ = 3` the three layers themselves work.
  When `Δ ≤ 2` the geometry is one of: `W = 1` (one layer, `ve`), `W = 2` (`h1` and `ve`), `H = 1` (`h1` and
  `h2`), or the single geometry `W = 3, H = 2`, where each of the two vertical edges is merged with the
  horizontal layer it does not touch (`splitA`, `splitB`, checked by `decide`). No general edge-colouring
  theorem is used.

As the source says, this bounds the number of layers of circuits that put a gate on every target edge; it is
not a bound at the level of distributions.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary.KonigLayers

open scoped _root_.Matrix BigOperators

noncomputable section

/-! ### Matchings, degrees and layers on any vertex type -/

section Generic

variable {V : Type*} [DecidableEq V]

/-- A set of edges is a matching: distinct edges share no endpoint. -/
@[reducible] def matching (M : Finset (V × V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f

/-- The edges of `G` through the vertex `v`. -/
def incident (G : Finset (V × V)) (v : V) : Finset (V × V) :=
  G.filter fun e => e.1 = v ∨ e.2 = v

/-- The degree of `v` in `G`. -/
def degree (G : Finset (V × V)) (v : V) : ℕ := (incident G v).card

variable [Fintype V]

/-- The largest degree of a vertex of `G`. -/
def maxDegree (G : Finset (V × V)) : ℕ := Finset.sup Finset.univ (degree G)

omit [Fintype V] in
lemma mem_incident {G : Finset (V × V)} {v : V} {e : V × V} :
    e ∈ incident G v ↔ (e ∈ G ∧ (e.1 = v ∨ e.2 = v)) := by
  simp [incident]

lemma degree_le_maxDegree (G : Finset (V × V)) (v : V) : degree G v ≤ maxDegree G := by
  show degree G v ≤ Finset.sup Finset.univ (degree G)
  exact Finset.le_sup (Finset.mem_univ v)

lemma maxDegree_le (G : Finset (V × V)) (k : ℕ) (h : ∀ v, degree G v ≤ k) : maxDegree G ≤ k := by
  show Finset.sup Finset.univ (degree G) ≤ k
  exact Finset.sup_le fun v _ => h v

lemma maxDegree_eq_of_le_ge (G : Finset (V × V)) (k : ℕ) (hle : maxDegree G ≤ k) (v : V)
    (hge : k ≤ degree G v) : maxDegree G = k :=
  le_antisymm hle (le_trans hge (degree_le_maxDegree G v))

lemma maxDegree_empty : maxDegree (∅ : Finset (V × V)) = 0 :=
  Nat.eq_zero_of_le_zero (maxDegree_le _ 0 fun v => by simp [degree, incident])

/-- **A vertex of degree `Δ` carries at most one gate per layer, so `Δ` layers are needed.** -/
theorem maxDegree_le_card_of_layers {G : Finset (V × V)}
    {layers : Finset (Finset (V × V))} (hm : ∀ L ∈ layers, matching L)
    (hcov : ∀ e ∈ G, ∃ L ∈ layers, e ∈ L) : maxDegree G ≤ layers.card := by
  classical
  by_cases hne : (Finset.univ : Finset V).Nonempty
  swap
  · -- no vertex: every degree is zero
    show Finset.sup Finset.univ (degree G) ≤ layers.card
    rw [Finset.eq_empty_iff_forall_notMem.mpr fun x hx => hne ⟨x, hx⟩, Finset.sup_empty]
    exact bot_le
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ (degree G) hne
  rw [maxDegree_eq_of_le_ge G (degree G v) (maxDegree_le G _ fun w => hv w (Finset.mem_univ w)) v (le_refl _)]
  choose pick hpick using hcov
  -- the layer that receives each edge, extended by the empty matching outside `G`
  have pick'mem : ∀ e ∈ incident G v, (if h : e ∈ G then pick e h else ∅) ∈ layers := by
    intro e he
    obtain ⟨hGe, -⟩ := mem_incident.mp he
    rw [dite_eq_left hGe]
    exact (hpick e hGe).1
  have hinj : Set.InjOn (fun e => if h : e ∈ G then pick e h else ∅) (incident G v) := by
    intro e he e' he' hpp
    obtain ⟨hGe, hve⟩ := mem_incident.mp he
    obtain ⟨hGe', hve'⟩ := mem_incident.mp he'
    dsimp only at hpp
    rw [dite_eq_left hGe, dite_eq_left hGe'] at hpp
    by_contra hne'
    have hmem : e' ∈ pick e hGe := by rw [hpp]; exact (hpick e' hGe').2
    refine hne' (hm (pick e hGe) (hpick e hGe).1 e (hpick e hGe).2 e' hmem ?_)
    rcases hve with h | h <;> rcases hve' with h' | h'
    · exact Or.inl (h.trans h'.symm)
    · exact Or.inr (Or.inl (h.trans h'.symm))
    · exact Or.inr (Or.inr (Or.inl (h.trans h'.symm)))
    · exact Or.inr (Or.inr (Or.inr (h.trans h'.symm)))
  have key := Finset.card_le_card_of_injOn (fun e => if h : e ∈ G then pick e h else ∅) pick'mem hinj
  exact key
/-- Two distinct members make a two-element set. -/
lemma card_pair {α : Type*} [DecidableEq α] {a b : α} (h : b ≠ a) : ({a, b} : Finset α).card = 2 := by
  rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr (Ne.symm h)), Finset.card_singleton]

end Generic

/-! ### The three layers of the target graph -/

section Grid

variable {W H : ℕ}

/-- A horizontal target edge with even left column (`H1`): `(c, r) — (c+1, r)`. -/
abbrev IsH1 (e : GridV W H × GridV W H) : Prop :=
  e.2.1.val = e.1.1.val + 1 ∧ e.1.2 = e.2.2 ∧ e.1.1.val % 2 = 0

/-- A horizontal target edge with odd left column (`H2`). -/
abbrev IsH2 (e : GridV W H × GridV W H) : Prop :=
  e.2.1.val = e.1.1.val + 1 ∧ e.1.2 = e.2.2 ∧ e.1.1.val % 2 = 1

/-- A vertical target edge (`V`): the downward edge `(c, r) — (c, r+1)` with `c + r` even. -/
abbrev IsV (e : GridV W H × GridV W H) : Prop :=
  e.2.2.val = e.1.2.val + 1 ∧ e.1.1 = e.2.1 ∧ (e.1.1.val + e.1.2.val) % 2 = 0

/-- The first horizontal layer. -/
def h1 (W H : ℕ) : Finset (GridV W H × GridV W H) := Finset.univ.filter IsH1

/-- The second horizontal layer. -/
def h2 (W H : ℕ) : Finset (GridV W H × GridV W H) := Finset.univ.filter IsH2

/-- The vertical layer. -/
def ve (W H : ℕ) : Finset (GridV W H × GridV W H) := Finset.univ.filter IsV

/-- **The target graph**: the union of the three layers. -/
def target (W H : ℕ) : Finset (GridV W H × GridV W H) :=
  Finset.univ.filter fun e => IsH1 e ∨ IsH2 e ∨ IsV e

lemma mem_h1 {e : GridV W H × GridV W H} : e ∈ h1 W H ↔ IsH1 e := by simp [h1]

lemma mem_h2 {e : GridV W H × GridV W H} : e ∈ h2 W H ↔ IsH2 e := by simp [h2]

lemma mem_ve {e : GridV W H × GridV W H} : e ∈ ve W H ↔ IsV e := by simp [ve]

lemma mem_target {e : GridV W H × GridV W H} : e ∈ target W H ↔ (IsH1 e ∨ IsH2 e ∨ IsV e) := by
  simp [target]

/-- A target edge that is not vertical is horizontal. -/
lemma horizontal_of_mem_target {e : GridV W H × GridV W H} (he : e ∈ target W H) (hv : ¬ IsV e) :
    IsH1 e ∨ IsH2 e := by
  rcases mem_target.mp he with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h hv

/-- Two edges are equal when their four coordinates are. -/
lemma edge_ext {e f : GridV W H × GridV W H} (h11 : e.1.1.val = f.1.1.val) (h12 : e.1.2.val = f.1.2.val)
    (h21 : e.2.1.val = f.2.1.val) (h22 : e.2.2.val = f.2.2.val) : e = f :=
  Prod.ext (Prod.ext (Fin.ext h11) (Fin.ext h12)) (Prod.ext (Fin.ext h21) (Fin.ext h22))

/-- The shape of a horizontal target edge. -/
lemma horizontal_shape {f : GridV W H × GridV W H} (hf : IsH1 f ∨ IsH2 f) :
    f.2.1.val = f.1.1.val + 1 ∧ f.1.2 = f.2.2 := by
  rcases hf with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h1, h2⟩

/-- A set of horizontal edges all of whose left columns have one parity is a matching. -/
lemma matching_of_horizontal {M : Finset (GridV W H × GridV W H)} {r : ℕ}
    (hM : ∀ e ∈ M, e.2.1.val = e.1.1.val + 1 ∧ e.1.2 = e.2.2 ∧ e.1.1.val % 2 = r) : matching M := by
  intro e he f hf hsh
  obtain ⟨h1, h2, h3⟩ := hM e he
  obtain ⟨h1', h2', h3'⟩ := hM f hf
  have e12 : e.1.2.val = e.2.2.val := by rw [h2]
  have f12 : f.1.2.val = f.2.2.val := by rw [h2']
  rcases hsh with h | h | h | h
  · have a : e.1.1.val = f.1.1.val := by rw [h]
    have b : e.1.2.val = f.1.2.val := by rw [h]
    exact edge_ext a b (by omega) (by omega)
  · have a : e.1.1.val = f.2.1.val := by rw [h]
    omega
  · have a : e.2.1.val = f.1.1.val := by rw [h]
    omega
  · have a : e.2.1.val = f.2.1.val := by rw [h]
    have b : e.2.2.val = f.2.2.val := by rw [h]
    exact edge_ext (by omega) (by omega) a b

/-- Two horizontal target edges with the same vertex `v` on the same side are equal. -/
lemma horizontal_eq {v : GridV W H} {f g : GridV W H × GridV W H} (hf : IsH1 f ∨ IsH2 f)
    (hg : IsH1 g ∨ IsH2 g) (h : (f.1 = v ∧ g.1 = v) ∨ (f.2 = v ∧ g.2 = v)) : f = g := by
  obtain ⟨h1, h2⟩ := horizontal_shape hf
  obtain ⟨h1', h2'⟩ := horizontal_shape hg
  have e12 : f.1.2.val = f.2.2.val := by rw [h2]
  have f12 : g.1.2.val = g.2.2.val := by rw [h2']
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · have a : f.1.1.val = g.1.1.val := by rw [h, h']
    have b : f.1.2.val = g.1.2.val := by rw [h, h']
    exact edge_ext a b (by omega) (by omega)
  · have a : f.2.1.val = g.2.1.val := by rw [h, h']
    have b : f.2.2.val = g.2.2.val := by rw [h, h']
    exact edge_ext (by omega) (by omega) a b

/-- Two vertical target edges through the same vertex are equal: a vertex is the top of a downward edge
when `c + r` is even and the bottom of one when `c + r` is odd. -/
lemma vertical_eq {v : GridV W H} {f g : GridV W H × GridV W H} (hf : IsV f) (hg : IsV g)
    (hfv : f.1 = v ∨ f.2 = v) (hgv : g.1 = v ∨ g.2 = v) : f = g := by
  obtain ⟨hf1, hf2, hf3⟩ := hf
  obtain ⟨hg1, hg2, hg3⟩ := hg
  have fc : f.1.1.val = f.2.1.val := by rw [hf2]
  have gc : g.1.1.val = g.2.1.val := by rw [hg2]
  rcases hfv with h | h <;> rcases hgv with h' | h'
  · have a : f.1.1.val = g.1.1.val := by rw [h, h']
    have b : f.1.2.val = g.1.2.val := by rw [h, h']
    exact edge_ext a b (by omega) (by omega)
  · have a : f.1.1.val = g.2.1.val := by rw [h, h']
    have b : f.1.2.val = g.2.2.val := by rw [h, h']
    omega
  · have a : f.2.1.val = g.1.1.val := by rw [h, h']
    have b : f.2.2.val = g.1.2.val := by rw [h, h']
    omega
  · have a : f.2.1.val = g.2.1.val := by rw [h, h']
    have b : f.2.2.val = g.2.2.val := by rw [h, h']
    exact edge_ext (by omega) (by omega) a b

/-- The two horizontal layers are matchings. -/
lemma matching_h1 : matching (h1 W H) := matching_of_horizontal (r := 0) fun _ he => mem_h1.mp he

lemma matching_h2 : matching (h2 W H) := matching_of_horizontal (r := 1) fun _ he => mem_h2.mp he

/-- The vertical layer is a matching. -/
lemma matching_ve : matching (ve W H) := by
  intro e he f hf hsh
  rcases hsh with h | h | h | h
  · exact vertical_eq (mem_ve.mp he) (mem_ve.mp hf) (Or.inl rfl) (Or.inl h.symm)
  · exact vertical_eq (mem_ve.mp he) (mem_ve.mp hf) (Or.inl rfl) (Or.inr h.symm)
  · exact vertical_eq (mem_ve.mp he) (mem_ve.mp hf) (Or.inr rfl) (Or.inl h.symm)
  · exact vertical_eq (mem_ve.mp he) (mem_ve.mp hf) (Or.inr rfl) (Or.inr h.symm)

/-- **Fact F1, bipartite.** The parity of `c + r` changes along every target edge. -/
lemma target_bipartite {e : GridV W H × GridV W H} (he : e ∈ target W H) :
    (e.1.1.val + e.1.2.val) % 2 ≠ (e.2.1.val + e.2.2.val) % 2 := by
  rcases mem_target.mp he with ⟨h, h', -⟩ | ⟨h, h', -⟩ | ⟨hrow, hcol, -⟩
  · have hr : e.1.2.val = e.2.2.val := by rw [h']
    omega
  · have hr : e.1.2.val = e.2.2.val := by rw [h']
    omega
  · have hr : e.2.2.val = e.1.2.val + 1 := hrow
    have hc : e.1.1.val = e.2.1.val := by rw [hcol]
    omega

/-- The target graph is covered by the three layers. -/
lemma target_subset_three : target W H ⊆ h1 W H ∪ h2 W H ∪ ve W H := by
  intro e he
  rw [Finset.mem_union, Finset.mem_union]
  rcases mem_target.mp he with h | h | h
  · exact Or.inl (Or.inl (mem_h1.mpr h))
  · exact Or.inl (Or.inr (mem_h2.mpr h))
  · exact Or.inr (mem_ve.mpr h)

lemma h1_eq_zero_of_W_eq_one (hW : W = 1) : h1 W H = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨h1, -, -⟩ := mem_h1.mp he
  have hlt := e.2.1.isLt
  omega

lemma h2_eq_zero_of_W_eq_one (hW : W = 1) : h2 W H = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨h1, -, -⟩ := mem_h2.mp he
  have hlt := e.2.1.isLt
  omega

/-- For width at most two there is no odd left column with a right neighbour. -/
lemma h2_eq_zero_of_W_le_two (hW : W ≤ 2) : h2 W H = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨h1, -, h3⟩ := mem_h2.mp he
  have hlt := e.2.1.isLt
  omega

lemma ve_eq_zero_of_H_eq_one (hH : H = 1) : ve W H = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨h1, -, -⟩ := mem_ve.mp he
  have hlt := e.2.2.isLt
  omega

lemma target_eq_zero_of_W_eq_zero (hW : W = 0) : target W H = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hc := e.1.1.isLt
  exact absurd hc (by omega)

lemma target_eq_zero_of_H_eq_zero (hH : H = 0) : target W H = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hr := e.1.2.isLt
  exact absurd hr (by omega)

/-! ### Constructing edges -/

/-- The horizontal edge `(c, r) — (c+1, r)`. -/
def mkH (W H r c : ℕ) (hc : c + 1 < W) (hr : r < H) : GridV W H × GridV W H :=
  ((⟨c, Nat.lt_of_le_of_lt (Nat.le_succ c) hc⟩, ⟨r, hr⟩), (⟨c + 1, hc⟩, ⟨r, hr⟩))

/-- The vertical edge `(c, r) — (c, r+1)`. -/
def mkV (W H r c : ℕ) (hr : r + 1 < H) (hc : c < W) : GridV W H × GridV W H :=
  ((⟨c, hc⟩, ⟨r, Nat.lt_of_le_of_lt (Nat.le_succ r) hr⟩), (⟨c, hc⟩, ⟨r + 1, hr⟩))

lemma IsH1_mkH {r c : ℕ} (hc : c + 1 < W) (hr : r < H) (hpar : c % 2 = 0) : IsH1 (mkH W H r c hc hr) :=
  ⟨rfl, rfl, hpar⟩

lemma IsH2_mkH {r c : ℕ} (hc : c + 1 < W) (hr : r < H) (hpar : c % 2 = 1) : IsH2 (mkH W H r c hc hr) :=
  ⟨rfl, rfl, hpar⟩

lemma IsV_mkV {r c : ℕ} (hr : r + 1 < H) (hc : c < W) (hpar : (c + r) % 2 = 0) : IsV (mkV W H r c hr hc) :=
  ⟨rfl, rfl, hpar⟩

lemma mkH_mem_target {r c : ℕ} (hc : c + 1 < W) (hr : r < H) : mkH W H r c hc hr ∈ target W H := by
  rcases Nat.mod_two_eq_zero_or_one c with h | h
  · exact mem_target.mpr (Or.inl (IsH1_mkH hc hr h))
  · exact mem_target.mpr (Or.inr (Or.inl (IsH2_mkH hc hr h)))

lemma mkV_mem_target {r c : ℕ} (hr : r + 1 < H) (hc : c < W) (hpar : (c + r) % 2 = 0) :
    mkV W H r c hr hc ∈ target W H :=
  mem_target.mpr (Or.inr (Or.inr (IsV_mkV hr hc hpar)))

lemma mkH_val (W H r c : ℕ) (hc : c + 1 < W) (hr : r < H) :
    (mkH W H r c hc hr).1.1.val = c ∧ (mkH W H r c hc hr).1.2.val = r ∧
      (mkH W H r c hc hr).2.1.val = c + 1 ∧ (mkH W H r c hc hr).2.2.val = r :=
  ⟨rfl, rfl, rfl, rfl⟩

lemma mkV_val (W H r c : ℕ) (hr : r + 1 < H) (hc : c < W) :
    (mkV W H r c hr hc).1.1.val = c ∧ (mkV W H r c hr hc).1.2.val = r ∧
      (mkV W H r c hr hc).2.1.val = c ∧ (mkV W H r c hr hc).2.2.val = r + 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

lemma mkH_ne_mkH_of_ne {r c c' : ℕ} {hc : c + 1 < W} {hr : r < H} {hc' : c' + 1 < W}
    (h : c ≠ c') : mkH W H r c hc hr ≠ mkH W H r c' hc' hr := by
  intro heq
  obtain ⟨a, -, -, -⟩ := mkH_val W H r c hc hr
  obtain ⟨a', -, -, -⟩ := mkH_val W H r c' hc' hr
  rw [heq] at a
  exact h (a.symm.trans a')

/-- A horizontal edge and a vertical edge of the same row are different: their lower vertices differ. -/
lemma mkH_ne_mkV {r c c' : ℕ} {hc : c + 1 < W} {hr : r < H} {hr' : r + 1 < H} {hc' : c' < W} :
    mkH W H r c hc hr ≠ mkV W H r c' hr' hc' := by
  intro heq
  obtain ⟨-, -, -, d⟩ := mkH_val W H r c hc hr
  obtain ⟨-, -, -, d'⟩ := mkV_val W H r c' hr' hc'
  rw [heq] at d
  omega

/-! ### The layers as sets -/

/-- A vertical edge is never horizontal. -/
lemma not_horizontal_of_IsV {f : GridV W H × GridV W H} (hf : IsV f) : ¬ (IsH1 f ∨ IsH2 f) := by
  intro hc
  rcases hc with ⟨-, h, -⟩ | ⟨-, h, -⟩
  · have hv := congrArg (fun x : Fin H => x.val) h
    have h1 : f.2.2.val = f.1.2.val + 1 := hf.1
    omega
  · have hv := congrArg (fun x : Fin H => x.val) h
    have h1 : f.2.2.val = f.1.2.val + 1 := hf.1
    omega

/-- For width at least three the second horizontal layer is not the first one. -/
lemma h2_ne_h1 (hc1 : 1 + 1 < W) (hr : 0 < H) : h2 W H ≠ h1 W H := by
  intro h
  have hm : mkH W H 0 1 hc1 hr ∈ h2 W H := mem_h2.mpr (IsH2_mkH hc1 hr (by norm_num))
  rw [h] at hm
  have hn : ¬ IsH1 (mkH W H 0 1 hc1 hr) := by rintro ⟨-, -, h⟩; norm_num [mkH] at h
  exact hn (mem_h1.mp hm)

/-- For height at least two the vertical layer is neither horizontal layer. -/
lemma ve_ne_h1 (hr1 : 0 + 1 < H) (hc : 0 < W) : ve W H ≠ h1 W H := by
  intro h
  have hm : mkV W H 0 0 hr1 hc ∈ ve W H := mem_ve.mpr (IsV_mkV hr1 hc (by norm_num))
  rw [h] at hm
  exact not_horizontal_of_IsV (IsV_mkV hr1 hc (by norm_num)) (Or.inl (mem_h1.mp hm))

lemma ve_ne_h2 (hr1 : 0 + 1 < H) (hc : 0 < W) : ve W H ≠ h2 W H := by
  intro h
  have hm : mkV W H 0 0 hr1 hc ∈ ve W H := mem_ve.mpr (IsV_mkV hr1 hc (by norm_num))
  rw [h] at hm
  exact not_horizontal_of_IsV (IsV_mkV hr1 hc (by norm_num)) (Or.inr (mem_h2.mp hm))

lemma card_three_layers (hW : 3 ≤ W) (hH : 2 ≤ H) :
    ({h1 W H, h2 W H, ve W H} : Finset (Finset (GridV W H × GridV W H))).card = 3 := by
  have h21 := h2_ne_h1 (W := W) (H := H) (by omega) (by omega)
  have hv1 := ve_ne_h1 (W := W) (H := H) (by omega) (by omega)
  have hv2 := ve_ne_h2 (W := W) (H := H) (by omega) (by omega)
  rw [Finset.card_insert_of_notMem (fun hmem =>
    (Finset.mem_insert.mp hmem).elim (fun h => h21 h.symm)
      (fun h => (Ne.symm hv1) (Finset.mem_singleton.mp h))),
    Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr (Ne.symm hv2)), Finset.card_singleton]

/-! ### Degrees: upper bounds -/

/-- **Fact F1, degrees.** Every vertex of the target graph has degree at most three. -/
lemma degree_le_three (v : GridV W H) : degree (target W H) v ≤ 3 := by
  classical
  have hinj : Set.InjOn
    (fun e : GridV W H × GridV W H => (if IsV e then 2 else if e.1 = v then 0 else 1 : Fin 3))
      (incident (target W H) v) := by
    intro e he e' he' hcode
    dsimp only at hcode
    obtain ⟨hte, hve⟩ := mem_incident.mp he
    obtain ⟨hte', hve'⟩ := mem_incident.mp he'
    by_cases hv : IsV e
    · rw [ite_eq_left hv] at hcode
      by_cases hv' : IsV e'
      · exact vertical_eq hv hv' hve hve'
      · rw [ite_eq_right hv'] at hcode
        split_ifs at hcode <;> simp at hcode
    · rw [ite_eq_right hv] at hcode
      by_cases hv' : IsV e'
      · rw [ite_eq_left hv'] at hcode
        split_ifs at hcode <;> simp at hcode
      · rw [ite_eq_right hv'] at hcode
        by_cases h1 : e.1 = v
        · rw [ite_eq_left h1] at hcode
          by_cases h1' : e'.1 = v
          · exact horizontal_eq (horizontal_of_mem_target hte hv) (horizontal_of_mem_target hte' hv')
              (Or.inl ⟨h1, h1'⟩)
          · rw [ite_eq_right h1'] at hcode
            simp at hcode
        · rw [ite_eq_right h1] at hcode
          by_cases h1' : e'.1 = v
          · rw [ite_eq_left h1'] at hcode
            simp at hcode
          · rw [ite_eq_right h1'] at hcode
            rcases hve with h | h
            · exact absurd h h1
            · rcases hve' with h' | h'
              · exact absurd h' h1'
              · exact horizontal_eq (horizontal_of_mem_target hte hv) (horizontal_of_mem_target hte' hv')
                  (Or.inr ⟨h, h'⟩)

  exact Finset.card_le_card_of_injOn _ (fun e _ => Finset.mem_univ _) hinj

/-- For width at most two a vertex is the left endpoint of at most one horizontal edge and the right endpoint
of at most one; with at most one vertical edge its degree is at most two. -/
lemma degree_le_two_of_W_le_two (hW : W ≤ 2) (v : GridV W H) : degree (target W H) v ≤ 2 := by
  classical
  have excl : ∀ f g : GridV W H × GridV W H, (IsH1 f ∨ IsH2 f) → (IsH1 g ∨ IsH2 g) →
      f.1 = v → g.2 = v → False := by
    intro f g hf hg hf1 hg2
    obtain ⟨h1, -⟩ := horizontal_shape hf
    obtain ⟨h1', -⟩ := horizontal_shape hg
    have hlt : f.2.1.val < W := f.2.1.isLt
    have hv0 : f.2.1.val = v.1.val + 1 := by rw [← hf1]; exact h1
    have hv1 : v.1.val = g.2.1.val := by rw [hg2]
    omega
  have hinj : Set.InjOn
    (fun e : GridV W H × GridV W H => (if IsV e then 1 else 0 : Fin 2)) (incident (target W H) v) := by
    intro e he e' he' hcode
    dsimp only at hcode
    obtain ⟨hte, hve⟩ := mem_incident.mp he
    obtain ⟨hte', hve'⟩ := mem_incident.mp he'
    by_cases hv : IsV e
    · rw [ite_eq_left hv] at hcode
      by_cases hv' : IsV e'
      · exact vertical_eq hv hv' hve hve'
      · rw [ite_eq_right hv'] at hcode
        simp at hcode
    · rw [ite_eq_right hv] at hcode
      by_cases hv' : IsV e'
      · rw [ite_eq_left hv'] at hcode
        simp at hcode
      · rw [ite_eq_right hv'] at hcode
        have heH : IsH1 e ∨ IsH2 e := horizontal_of_mem_target hte hv
        have heH' : IsH1 e' ∨ IsH2 e' := horizontal_of_mem_target hte' hv'
        rcases hve with h | h <;> rcases hve' with h' | h'
        · exact horizontal_eq heH heH' (Or.inl ⟨h, h'⟩)
        · exact absurd h (fun _ => excl e e' heH heH' h h')
        · exact absurd h (fun _ => excl e' e heH' heH h' h)
        · exact horizontal_eq heH heH' (Or.inr ⟨h, h'⟩)

  exact Finset.card_le_card_of_injOn _ (fun e _ => Finset.mem_univ _) hinj

/-- For height one there is no vertical edge, and a vertex has at most one horizontal edge on each side. -/
lemma degree_le_two_of_H_eq_one (hH : H = 1) (v : GridV W H) : degree (target W H) v ≤ 2 := by
  classical
  have noV : ∀ e : GridV W H × GridV W H, e ∈ target W H → ¬ IsV e := by
    intro e he hv
    have hlt := e.2.2.isLt
    have h1 : e.2.2.val = e.1.2.val + 1 := hv.1
    omega
  have hinj : Set.InjOn
    (fun e : GridV W H × GridV W H => (if e.1 = v then 0 else 1 : Fin 2)) (incident (target W H) v) := by
    intro e he e' he' hcode
    dsimp only at hcode
    obtain ⟨hte, hve⟩ := mem_incident.mp he
    obtain ⟨hte', hve'⟩ := mem_incident.mp he'
    have heH : IsH1 e ∨ IsH2 e := horizontal_of_mem_target hte (noV e hte)
    have heH' : IsH1 e' ∨ IsH2 e' := horizontal_of_mem_target hte' (noV e' hte')
    by_cases h : e.1 = v
    · rw [ite_eq_left h] at hcode
      by_cases h' : e'.1 = v
      · exact horizontal_eq heH heH' (Or.inl ⟨h, h'⟩)
      · rw [ite_eq_right h'] at hcode
        simp at hcode
    · rw [ite_eq_right h] at hcode
      by_cases h' : e'.1 = v
      · rw [ite_eq_left h'] at hcode
        simp at hcode
      · rw [ite_eq_right h'] at hcode
        rcases hve with h1 | h1
        · exact absurd h1 h
        · rcases hve' with h1' | h1'
          · exact absurd h1' h'
          · exact horizontal_eq heH heH' (Or.inr ⟨h1, h1'⟩)
  exact Finset.card_le_card_of_injOn _ (fun e _ => Finset.mem_univ _) hinj

/-- For width one every target edge is vertical. -/
lemma no_horizontal_of_W_eq_one (hW : W = 1) {g : GridV W H × GridV W H} (_hg : g ∈ target W H) :
    ¬ (IsH1 g ∨ IsH2 g) := by
  intro hc
  rcases hc with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
  · have hlt := g.2.1.isLt
    omega

/-- For width one every target edge through `v` is vertical, so there is at most one. -/
lemma degree_le_one_of_W_eq_one (hW : W = 1) (v : GridV W H) : degree (target W H) v ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro e he f hf
  obtain ⟨hte, hve⟩ := mem_incident.mp he
  obtain ⟨htf, hvf⟩ := mem_incident.mp hf
  have heV : IsV e := by
    rcases mem_target.mp hte with h | h | h
    · exact absurd (Or.inl h) (no_horizontal_of_W_eq_one hW hte)
    · exact absurd (Or.inr h) (no_horizontal_of_W_eq_one hW hte)
    · exact h
  have hfV : IsV f := by
    rcases mem_target.mp htf with h | h | h
    · exact absurd (Or.inl h) (no_horizontal_of_W_eq_one hW htf)
    · exact absurd (Or.inr h) (no_horizontal_of_W_eq_one hW htf)
    · exact h
  exact vertical_eq heV hfV hve hvf

/-- For the `2 × 1` strip every vertex lies on at most one target edge. -/
lemma degree_le_one_of_two_one (hW : W = 2) (hH : H = 1) (v : GridV W H) : degree (target W H) v ≤ 1 := by
  have noV : ∀ g : GridV W H × GridV W H, g ∈ target W H → ¬ IsV g := by
    intro g hg hgv
    have hlt := g.2.2.isLt
    have h1 : g.2.2.val = g.1.2.val + 1 := hgv.1
    omega
  have excl : ∀ a b : GridV W H × GridV W H, (IsH1 a ∨ IsH2 a) → (IsH1 b ∨ IsH2 b) →
      a.1 = v → b.2 = v → False := by
    intro a b ha hb ha1 hb2
    obtain ⟨h1, -⟩ := horizontal_shape ha
    obtain ⟨h1', -⟩ := horizontal_shape hb
    have hlt : a.2.1.val < W := a.2.1.isLt
    have hw0 : a.2.1.val = v.1.val + 1 := by rw [← ha1]; exact h1
    have hw1 : v.1.val = b.2.1.val := by rw [hb2]
    omega
  refine Finset.card_le_one.mpr ?_
  intro e he f hf
  obtain ⟨hte, hve⟩ := mem_incident.mp he
  obtain ⟨htf, hvf⟩ := mem_incident.mp hf
  have heH : IsH1 e ∨ IsH2 e := horizontal_of_mem_target hte (noV e hte)
  have hfH : IsH1 f ∨ IsH2 f := horizontal_of_mem_target htf (noV f htf)
  rcases hve with h | h <;> rcases hvf with h' | h'
  · exact horizontal_eq heH hfH (Or.inl ⟨h, h'⟩)
  · exact absurd h (fun _ => excl e f heH hfH h h')
  · exact absurd h (fun _ => excl f e hfH heH h' h)
  · exact horizontal_eq heH hfH (Or.inr ⟨h, h'⟩)

/-! ### Degrees: lower bounds through explicit vertices -/

lemma card_le_degree {v : GridV W H} {s : Finset (GridV W H × GridV W H)}
    (hs : s ⊆ incident (target W H) v) : s.card ≤ degree (target W H) v :=
  Finset.card_le_card hs

/-- The left endpoint of a horizontal edge lies on it. -/
lemma mkH_left_mem {r c : ℕ} (hc : c + 1 < W) (hr : r < H) :
    mkH W H r c hc hr ∈ incident (target W H) (mkH W H r c hc hr).1 :=
  mem_incident.mpr ⟨mkH_mem_target hc hr, Or.inl rfl⟩

/-- The right endpoint of a horizontal edge lies on it. -/
lemma mkH_right_mem {r c : ℕ} (hc : c + 1 < W) (hr : r < H) :
    mkH W H r c hc hr ∈ incident (target W H) (mkH W H r c hc hr).2 :=
  mem_incident.mpr ⟨mkH_mem_target hc hr, Or.inr rfl⟩

/-- The top endpoint of a vertical edge lies on it. -/
lemma mkV_top_mem {r c : ℕ} (hr : r + 1 < H) (hc : c < W) (hpar : (c + r) % 2 = 0) :
    mkV W H r c hr hc ∈ incident (target W H) (mkV W H r c hr hc).1 :=
  mem_incident.mpr ⟨mkV_mem_target hr hc hpar, Or.inl rfl⟩

/-- A vertex on a horizontal edge has degree at least one. -/
lemma one_le_degree_of_H {r c : ℕ} (hc : c + 1 < W) (hr : r < H) :
    1 ≤ degree (target W H) (mkH W H r c hc hr).1 := by
  have hsub : ({mkH W H r c hc hr} : Finset (GridV W H × GridV W H)) ⊆
      incident (target W H) (mkH W H r c hc hr).1 := Finset.singleton_subset_iff.mpr (mkH_left_mem hc hr)
  have h := card_le_degree hsub
  rw [Finset.card_singleton] at h
  exact h

/-- A vertex on a vertical edge has degree at least one. -/
lemma one_le_degree_of_V {r c : ℕ} (hr : r + 1 < H) (hc : c < W) (hpar : (c + r) % 2 = 0) :
    1 ≤ degree (target W H) (mkV W H r c hr hc).1 := by
  have hsub : ({mkV W H r c hr hc} : Finset (GridV W H × GridV W H)) ⊆
      incident (target W H) (mkV W H r c hr hc).1 := Finset.singleton_subset_iff.mpr (mkV_top_mem hr hc hpar)
  have h := card_le_degree hsub
  rw [Finset.card_singleton] at h
  exact h

/-- A vertex on two different target edges has degree at least two. -/
lemma two_le_degree_of_mem {v : GridV W H} {e1 e2 : GridV W H × GridV W H}
    (h1 : e1 ∈ incident (target W H) v) (h2 : e2 ∈ incident (target W H) v) (h12 : e1 ≠ e2) :
    2 ≤ degree (target W H) v := by
  have hsub : ({e1, e2} : Finset (GridV W H × GridV W H)) ⊆ incident (target W H) v :=
    Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩
  have h := card_le_degree hsub
  rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr h12)] at h
  exact h

/-- A vertex on three different target edges has degree at least three. -/
lemma three_le_degree_of_mem {v : GridV W H} {e1 e2 e3 : GridV W H × GridV W H}
    (h1 : e1 ∈ incident (target W H) v) (h2 : e2 ∈ incident (target W H) v) (h3 : e3 ∈ incident (target W H) v)
    (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3) : 3 ≤ degree (target W H) v := by
  have hsub : ({e1, e2, e3} : Finset (GridV W H × GridV W H)) ⊆ incident (target W H) v :=
    Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h2, Finset.singleton_subset_iff.mpr h3⟩⟩
  have hcard : ({e1, e2, e3} : Finset (GridV W H × GridV W H)).card = 3 := by
    rw [Finset.card_insert_of_notMem (fun hc => (Finset.mem_insert.mp hc).elim h12
      (fun h => h13 (Finset.mem_singleton.mp h))), card_pair (Ne.symm h23)]
  have h := card_le_degree hsub
  rw [hcard] at h
  exact h

/-- A vertex `(c, r)` with a horizontal edge to the right and a downward edge has degree at least two. -/
lemma two_le_degree_right_down {r c : ℕ} (hc : c + 1 < W) (hr : r < H) (hr1 : r + 1 < H)
    (hpar : (c + r) % 2 = 0) : 2 ≤ degree (target W H) (mkH W H r c hc hr).1 := by
  refine two_le_degree_of_mem (v := (mkH W H r c hc hr).1) (e1 := mkH W H r c hc hr)
    (e2 := mkV W H r c hr1 (Nat.lt_of_le_of_lt (Nat.le_succ c) hc)) (mkH_left_mem hc hr)
    (mkV_top_mem hr1 (Nat.lt_of_le_of_lt (Nat.le_succ c) hc) hpar) (mkH_ne_mkV)

/-- The left endpoint of the horizontal edge starting at column `c + 1` is also the right endpoint of the
edge ending there: degree at least two. -/
lemma two_le_degree_two_horizontal {r c : ℕ} (hc : c + 1 < W) (hc2 : c + 2 < W) (hr : r < H) :
    2 ≤ degree (target W H) (mkH W H r (c + 1) hc2 hr).1 := by
  refine two_le_degree_of_mem (v := (mkH W H r (c + 1) hc2 hr).1) (e1 := mkH W H r (c + 1) hc2 hr)
    (e2 := mkH W H r c hc hr) (mkH_left_mem hc2 hr) (mkH_right_mem hc hr)
    (mkH_ne_mkH_of_ne (by omega))

/-- The vertex `(c + 1, r)`: right endpoint of one horizontal edge, left endpoint of the next, and top of a
downward edge: degree at least three. -/
lemma three_le_degree_corner {r c : ℕ} (hc : c + 1 < W) (hc2 : c + 2 < W) (hr : r < H) (hr1 : r + 1 < H)
    (hpar : (c + 1 + r) % 2 = 0) : 3 ≤ degree (target W H) (mkH W H r c hc hr).2 := by
  refine three_le_degree_of_mem (v := (mkH W H r c hc hr).2) (e1 := mkH W H r (c + 1) hc2 hr)
    (e2 := mkH W H r c hc hr) (e3 := mkV W H r (c + 1) hr1 hc) (mkH_left_mem hc2 hr)
    (mkH_right_mem hc hr) (mkV_top_mem hr1 hc hpar) (mkH_ne_mkH_of_ne (by omega)) (mkH_ne_mkV)
    (mkH_ne_mkV)

/-! ### The single geometry `W = 3, H = 2` -/

/-- The first horizontal layer together with the vertical edge of column 2. -/
def splitA (W H : ℕ) : Finset (GridV W H × GridV W H) :=
  Finset.univ.filter fun e => IsH1 e ∨ (IsV e ∧ e.1.1.val = 2)

/-- The second horizontal layer together with the vertical edge of column 0. -/
def splitB (W H : ℕ) : Finset (GridV W H × GridV W H) :=
  Finset.univ.filter fun e => IsH2 e ∨ (IsV e ∧ e.1.1.val = 0)

/-- **The `3 × 2` grid**: maximum degree two, and the two displayed sets are different matchings covering the
target graph. -/
theorem split_3_2_facts :
    maxDegree (target 3 2) = 2 ∧ splitA 3 2 ≠ splitB 3 2 ∧ target 3 2 ⊆ splitA 3 2 ∪ splitB 3 2 := by
  decide

theorem splitA_matching : matching (splitA 3 2) := by decide

theorem splitB_matching : matching (splitB 3 2) := by decide

/-- **The `3 × 2` grid**: maximum degree two, and the two displayed sets are different matchings covering the
target graph. -/
theorem split_3_2 :
    maxDegree (target 3 2) = 2 ∧ matching (splitA 3 2) ∧ matching (splitB 3 2) ∧ splitA 3 2 ≠ splitB 3 2 ∧
      target 3 2 ⊆ splitA 3 2 ∪ splitB 3 2 :=
  ⟨split_3_2_facts.1, splitA_matching, splitB_matching, split_3_2_facts.2.1, split_3_2_facts.2.2⟩
/-- **Fact F2, upper bound.** `Δ(G)` matchings cover the target graph. -/
theorem konig_layers (W H : ℕ) :
    ∃ S : Finset (Finset (GridV W H × GridV W H)), S.card = maxDegree (target W H) ∧
      (∀ L ∈ S, matching L) ∧ target W H ⊆ Finset.sup S id := by
  classical
  -- the degenerate cases: no vertex at all
  by_cases hH0 : H = 0
  · exact ⟨∅, by rw [target_eq_zero_of_H_eq_zero hH0, maxDegree_empty]; rfl,
      fun L hL => absurd hL (Finset.notMem_empty L),
      by rw [Finset.sup_empty]; simp [target_eq_zero_of_H_eq_zero hH0]⟩
  by_cases hW0 : W = 0
  · exact ⟨∅, by rw [target_eq_zero_of_W_eq_zero hW0, maxDegree_empty]; rfl,
      fun L hL => absurd hL (Finset.notMem_empty L),
      by rw [Finset.sup_empty]; simp [target_eq_zero_of_W_eq_zero hW0]⟩
  have hH : 0 < H := Nat.pos_of_ne_zero hH0
  have hW : 0 < W := Nat.pos_of_ne_zero hW0
  -- width one: only the vertical layer
  by_cases hW1 : W = 1
  · subst hW1
    have ht : target 1 H ⊆ ve 1 H := by
      refine le_trans target_subset_three ?_
      rw [h1_eq_zero_of_W_eq_one rfl, h2_eq_zero_of_W_eq_one rfl]
      simp
    by_cases hH1 : H = 1
    · subst hH1
      have ht0 : target 1 1 = ∅ :=
        Finset.subset_empty.mp (ht.trans (le_of_eq (ve_eq_zero_of_H_eq_one rfl)))
      exact ⟨∅, by rw [ht0, maxDegree_empty]; rfl, fun L hL => absurd hL (Finset.notMem_empty L),
        by rw [Finset.sup_empty]; simp [ht0]⟩
    · have hH2 : 1 + 1 ≤ H := by omega
      refine ⟨{ve 1 H}, ?_, ?_, ?_⟩
      · rw [Finset.card_singleton]
        exact (maxDegree_eq_of_le_ge _ 1 (maxDegree_le _ 1 fun v => degree_le_one_of_W_eq_one rfl v)
          (mkV 1 H 0 0 (by omega) (by omega)).1
          (one_le_degree_of_V (r := 0) (c := 0) (by omega) (by omega) (by norm_num))).symm
      · intro L hL
        rw [Finset.mem_singleton.mp hL]
        exact matching_ve
      · rw [Finset.sup_singleton]
        exact ht
  -- width two: the first horizontal layer and the vertical layer
  by_cases hW2 : W = 2
  · subst hW2
    have ht : target 2 H ⊆ h1 2 H ∪ ve 2 H := by
      refine le_trans target_subset_three ?_
      rw [h2_eq_zero_of_W_le_two (by norm_num)]
      simp
    by_cases hH1 : H = 1
    · subst hH1
      have ht1 : target 2 1 ⊆ h1 2 1 := by
        rw [ve_eq_zero_of_H_eq_one rfl] at ht
        simpa using ht
      refine ⟨{h1 2 1}, ?_, ?_, ?_⟩
      · rw [Finset.card_singleton]
        exact (maxDegree_eq_of_le_ge _ 1
          (maxDegree_le _ 1 fun v => degree_le_one_of_two_one rfl rfl v)
          (mkH 2 1 0 0 (by norm_num) (by norm_num)).1
          (one_le_degree_of_H (r := 0) (c := 0) (by norm_num) (by norm_num))).symm
      · intro L hL
        rw [Finset.mem_singleton.mp hL]
        exact matching_h1 (W := 2)
      · rw [Finset.sup_singleton]
        exact ht1
    · have hH2 : 1 + 1 ≤ H := by omega
      refine ⟨{h1 2 H, ve 2 H}, ?_, ?_, ?_⟩
      · rw [card_pair (ve_ne_h1 (by omega) (by omega))]
        exact (maxDegree_eq_of_le_ge _ 2
          (maxDegree_le _ 2 fun v => degree_le_two_of_W_le_two (by norm_num) v)
          (mkH 2 H 0 0 (by norm_num) (by omega)).1
          (two_le_degree_right_down (r := 0) (c := 0) (by norm_num) (by omega) (by omega) (by norm_num))).symm
      · intro L hL
        rcases Finset.mem_insert.mp hL with h | h
        · rw [h]; exact matching_h1
        · rw [Finset.mem_singleton.mp h]; exact matching_ve
      · rw [Finset.sup_insert, Finset.sup_singleton]
        simpa using ht
  -- width at least three
  have hW3 : 3 ≤ W := by omega
  by_cases hH1 : H = 1
  · subst hH1
    have ht : target W 1 ⊆ h1 W 1 ∪ h2 W 1 := by
      refine le_trans target_subset_three ?_
      rw [ve_eq_zero_of_H_eq_one rfl]
      simp
    refine ⟨{h1 W 1, h2 W 1}, ?_, ?_, ?_⟩
    · rw [card_pair (h2_ne_h1 (by omega) (by omega))]
      exact (maxDegree_eq_of_le_ge _ 2 (maxDegree_le _ 2 fun v => degree_le_two_of_H_eq_one rfl v)
        (mkH W 1 0 1 (by omega) (by omega)).1
        (two_le_degree_two_horizontal (r := 0) (c := 0) (by omega) (by omega) (by omega))).symm
    · intro L hL
      rcases Finset.mem_insert.mp hL with h | h
      · rw [h]; exact matching_h1 (H := 1)
      · rw [Finset.mem_singleton.mp h]; exact matching_h2 (H := 1)
    · rw [Finset.sup_insert, Finset.sup_singleton]
      simpa using ht
  have hH2 : 2 ≤ H := by omega
  by_cases h32 : W = 3 ∧ H = 2
  · obtain ⟨h3, h2'⟩ := h32
    subst h3
    subst h2'
    obtain ⟨hm, hA, hB, hAB, hcov⟩ := split_3_2
    refine ⟨{splitA 3 2, splitB 3 2}, card_pair (Ne.symm hAB), ?_, ?_⟩
    · intro L hL
      rcases Finset.mem_insert.mp hL with h | h
      · rw [h]; exact hA
      · rw [Finset.mem_singleton.mp h]; exact hB
    · rw [Finset.sup_insert, Finset.sup_singleton]
      simpa using hcov
  -- width at least three and height at least two, except `3 × 2`: the three layers themselves
  refine ⟨{h1 W H, h2 W H, ve W H}, ?_, ?_, ?_⟩
  · rw [card_three_layers hW3 hH2]
    have hle : maxDegree (target W H) ≤ 3 := maxDegree_le _ 3 fun v => degree_le_three v
    refine Eq.symm (le_antisymm hle ?_)
    rcases Nat.lt_or_ge W 4 with hlt | hge
    · have h3 : W = 3 := by omega
      subst h3
      have hH3 : 3 ≤ H := by
        by_contra hc
        exact h32 ⟨rfl, by omega⟩
      exact le_trans (three_le_degree_corner (r := 1) (c := 0) (by norm_num) (by norm_num) (by omega) (by omega)
        (by norm_num)) (degree_le_maxDegree _ _)
    · exact le_trans (three_le_degree_corner (r := 0) (c := 1) (by omega) (by omega) (by omega) (by omega)
        (by norm_num))
        (degree_le_maxDegree _ _)
  · intro L hL
    rcases Finset.mem_insert.mp hL with h | h
    · rw [h]; exact matching_h1
    · rcases Finset.mem_insert.mp h with h' | h'
      · rw [h']; exact matching_h2
      · rw [Finset.mem_singleton.mp h']; exact matching_ve
  · rw [Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton]
    simpa using target_subset_three

/-- The source's table: number of target edges and maximum degree, for geometry `H × W`. -/
theorem target_table :
    ((target 3 2).card = 6 ∧ maxDegree (target 3 2) = 2) ∧
    ((target 2 3).card = 5 ∧ maxDegree (target 2 3) = 2) ∧
    ((target 6 1).card = 5 ∧ maxDegree (target 6 1) = 2) ∧
    ((target 2 4).card = 7 ∧ maxDegree (target 2 4) = 2) ∧
    ((target 3 3).card = 9 ∧ maxDegree (target 3 3) = 3) ∧
    ((target 3 4).card = 13 ∧ maxDegree (target 3 4) = 3) ∧
    ((target 4 4).card = 18 ∧ maxDegree (target 4 4) = 3) := by
  decide

/-- **`P9.15` (P14 facts F1 and F2).** (F1) The target graph is bipartite and has degrees at most three.
(F2) Any set of matching layers that puts a gate on every target edge has at least `Δ(G)` members, and
`Δ(G)` matchings suffice. -/
theorem p9_15 (W H : ℕ) :
    (∀ e ∈ target W H, (e.1.1.val + e.1.2.val) % 2 ≠ (e.2.1.val + e.2.2.val) % 2) ∧
    (∀ v : GridV W H, degree (target W H) v ≤ 3) ∧
    (∀ layers : Finset (Finset (GridV W H × GridV W H)), (∀ L ∈ layers, matching L) →
      (∀ e ∈ target W H, ∃ L ∈ layers, e ∈ L) → maxDegree (target W H) ≤ layers.card) ∧
    (∃ S : Finset (Finset (GridV W H × GridV W H)), S.card = maxDegree (target W H) ∧
      (∀ L ∈ S, matching L) ∧ target W H ⊆ Finset.sup S id) :=
  ⟨fun _ he => target_bipartite he, fun v => degree_le_three v,
    fun _layers hm hcov => maxDegree_le_card_of_layers hm hcov, konig_layers W H⟩

end Grid

end

end QuantumComplexityTheory.Shallow2DBoundary.KonigLayers
