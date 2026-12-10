import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.CrossStripEdges
import QuantumComplexityTheory.Shallow2DBoundary.RowCutProfile
import QuantumComplexityTheory.Shallow2DBoundary.RowPairStrip

/-!

# shallow-2d formalization: connectivity of `G_pair` and `G_alt` (P9.28)

Source: `PAPER-STRUCTURED-v20.md` §9.22.2, proposition P9.28 (inventory row
`P9.28`, "P15 命题 2.1"): fix the depth-three `H,V,H` brickwork on the `W × H`
grid and compare the two vertical layers

* `V_pair : (w,2j) — (w,2j+1)` (the row pairs, `vAdj` of `EffectiveGraph.lean`),
* `V_alt  : (w,h) — (w,h+1)` whenever `w + h` is even (`vAltAdj` of
  `CrossStripEdges.lean`).

Writing `G_pair` for the horizontal layers `M1`, `M3` together with `V_pair`, and
`G_alt` for the horizontal layers together with `V_alt`, the proposition says:

1. `G_pair` has exactly `⌈H/2⌉ = (H+1)/2` connected components, the row-pair
   strips `R_j = {2j, 2j+1} × [W]` (the last strip being the single row `H-1`
   when `H` is odd);
2. `G_alt` is connected for `W, H ≥ 2`.

Objects:

* `pairAdj W H u v = hAdjM1 ∨ vAdj ∨ hAdjM3`: the two-qubit adjacency of
  `G_pair` — definitionally the `twoQubitAdj` of `RowPairStrip.lean`, so
  `pairGraph W H` is the two-qubit gate graph `twoQubitGraph W H`;
* `pairGraph W H`: `G_pair` as a `SimpleGraph`;
* `pairComponentIndex`: the strip index `u.2.val / 2` of a connected component of
  `G_pair`;
* `gAltGraph W H`: `G_alt` as a `SimpleGraph`, built from `gAltAdj` of
  `CrossStripEdges.lean`.

Main results:

* `pairGraph_reachable_iff`: two cells are connected in `G_pair` iff their row
  halves `u.2.val / 2` agree, i.e. iff they lie in one and the same row-pair
  strip;
* `pairGraph_component_eq_strip`: the connected component of a cell `u` is
  exactly the strip `stripCells W H (u.2.val / 2)`;
* `pairGraph_connectedComponent_eq_iff`: two components are equal iff their strip
  indices agree;
* `stripIndices_eq_range` / `stripIndices_card`: the strip indices are
  `{0, …, (H-1)/2}`, so there are `(H+1)/2`;
* **`pairGraph_connectedComponent_card`**: for `0 < W`, `G_pair` has exactly
  `(H+1)/2 = ⌈H/2⌉` connected components (counted as `Fintype.card` of
  `ConnectedComponent`);
* `gAltGraph_reachable_vert_step`: from any row `r` with a row above it, there is
  a column `c ∈ {0, 1}` and a `V_alt` edge `(c,r) — (c,r+1)`;
* `gAltReachable_same_row` / `gAltReachable_zero_column_up`: every row is
  connected by horizontal edges, and walking up from `(0,r)` reaches `(0,s)` for
  any `r ≤ s` (the staggered vertical steps alternate between columns `0` and
  `1`);
* **`gAltGraph_preconnected` / `gAltGraph_connected`**: `G_alt` is connected for
  `W ≥ 2` (preconnected for every `H`, and connected when `2 ≤ H`).

Scope. This file is a pure statement about the two gate graphs. It does not
formalize the state-level consequences of P9.28: the strip-formula counterexample
T9.30, the graph-state identity T9.31, path/tree width P9.32, or any bridge to
circuits, graph states or cut rank. In particular it does not claim the whole
`V_alt` group of P15.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

/-! ### The paired vertical layer and the graph `G_pair` -/

/-- **The two-qubit adjacency of `G_pair`**: the horizontal layers `M1` and `M3`
together with the row-pair vertical layer `V_pair = vAdj`. This is the
`twoQubitAdj` of `RowPairStrip.lean` read under the name used by P9.28. -/
def pairAdj (W H : ℕ) (u v : GridV W H) : Prop :=
  hAdjM1 u v ∨ vAdj u v ∨ hAdjM3 u v

instance decidablePairAdj (W H : ℕ) : DecidableRel (pairAdj W H) :=
  fun u v => by unfold pairAdj; infer_instance

/-- **The graph `G_pair`** of proposition P9.28: horizontal layers plus the
paired vertical layer. -/
def pairGraph (W H : ℕ) : SimpleGraph (GridV W H) :=
  SimpleGraph.fromRel (pairAdj W H)

/-- `pairAdj` is literally the two-qubit adjacency of `RowPairStrip.lean`. -/
lemma pairAdj_eq_twoQubitAdj (W H : ℕ) : pairAdj W H = twoQubitAdj W H := rfl

/-- **`G_pair` is the two-qubit gate graph** of the `H,V,H` brickwork, so all
results of `RowPairStrip.lean` apply to it. -/
lemma pairGraph_eq_twoQubitGraph (W H : ℕ) : pairGraph W H = twoQubitGraph W H := rfl

/-- Every adjacency of `G_pair` keeps the row-pair strip: horizontal edges keep
the row, and `V_pair` joins the two rows of one row pair. -/
lemma pairAdj_strip {W H : ℕ} {u v : GridV W H} (h : pairAdj W H u v) :
    u.2.val / 2 = v.2.val / 2 := by
  rcases h with h1 | h2 | h3
  · exact congrArg (fun r : Fin H => r.val / 2) h1.1
  · exact h2.2.1
  · exact congrArg (fun r : Fin H => r.val / 2) h3.1

/-- Every walk of `G_pair` stays inside one row-pair strip. -/
lemma pairGraph_walk_strip {W H : ℕ} {u v : GridV W H}
    (p : (pairGraph W H).Walk u v) : u.2.val / 2 = v.2.val / 2 := by
  rw [pairGraph_eq_twoQubitGraph] at p
  induction p with
  | nil => rfl
  | cons h p ih => exact (twoQubitGraph_adj_strip h).trans ih

/-- **P9.28(1), reachability form**: two cells of `G_pair` are connected iff they
lie in one and the same row-pair strip. -/
theorem pairGraph_reachable_iff (W H : ℕ) (u v : GridV W H) :
    (pairGraph W H).Reachable u v ↔ u.2.val / 2 = v.2.val / 2 := by
  constructor
  · rintro ⟨p⟩
    exact pairGraph_walk_strip p
  · intro h
    rw [pairGraph_eq_twoQubitGraph]
    exact reachable_of_same_strip W H u v (j := u.2.val / 2) rfl h.symm

/-- **The connected component of a cell is its row-pair strip.** -/
theorem pairGraph_component_eq_strip (W H : ℕ) (u : GridV W H) :
    {v : GridV W H | (pairGraph W H).Reachable u v} =
      (stripCells W H (u.2.val / 2) : Set (GridV W H)) := by
  ext v
  rw [Set.mem_ofPred_eq, pairGraph_reachable_iff, Finset.mem_coe, mem_stripCells]
  exact eq_comm

/-- Two connected components of `G_pair` are equal iff their strip indices agree. -/
theorem pairGraph_connectedComponent_eq_iff (W H : ℕ) (u v : GridV W H) :
    (pairGraph W H).connectedComponentMk u = (pairGraph W H).connectedComponentMk v ↔
      u.2.val / 2 = v.2.val / 2 := by
  rw [SimpleGraph.ConnectedComponent.eq, pairGraph_reachable_iff]

/-! ### Counting the components of `G_pair` -/

/-- **The strip index of a connected component of `G_pair`**: the row half of any
of its vertices (well defined by `pairGraph_reachable_iff`). -/
def pairComponentIndex {W H : ℕ} (c : (pairGraph W H).ConnectedComponent) : ℕ :=
  Quot.lift (fun u : GridV W H => u.2.val / 2)
    (fun u v p => (pairGraph_reachable_iff W H u v).mp p) c

@[simp] lemma pairComponentIndex_mk {W H : ℕ} (u : GridV W H) :
    pairComponentIndex (Quot.mk (pairGraph W H).Reachable u) = u.2.val / 2 := rfl

/-- Distinct components have distinct strip indices. -/
theorem pairComponentIndex_injective (W H : ℕ) :
    Function.Injective (pairComponentIndex (W := W) (H := H)) := by
  intro c d h
  induction c using Quot.ind with
  | _ u =>
    induction d using Quot.ind with
    | _ v =>
      have h' : u.2.val / 2 = v.2.val / 2 := by simpa using h
      exact SimpleGraph.ConnectedComponent.sound ((pairGraph_reachable_iff W H u v).mpr h')

/-- The strip indices realised by the components are exactly the row-pair indices
of `RowPairStrip.lean`. -/
theorem pairComponentIndex_image_univ (W H : ℕ) (hW : 0 < W) :
    (Finset.univ.image (pairComponentIndex (W := W) (H := H))) = stripIndices H := by
  ext j
  constructor
  · intro hj
    obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hj
    induction c using Quot.ind with
    | _ u =>
      rw [pairComponentIndex_mk] at hc
      rw [← hc]
      exact mem_stripIndices.mpr ⟨u.2, rfl⟩
  · intro hj
    obtain ⟨h, hh⟩ := mem_stripIndices.mp hj
    refine Finset.mem_image.mpr
      ⟨Quot.mk (pairGraph W H).Reachable ((⟨0, hW⟩ : Fin W), h),
        Finset.mem_univ _, ?_⟩
    rw [pairComponentIndex_mk, hh]

/-- **The strip indices `0, …, (H-1)/2`**: the row halves `h / 2` of `h < H` form
the range `range ((H+1)/2)`. -/
theorem stripIndices_eq_range (H : ℕ) :
    stripIndices H = Finset.range ((H + 1) / 2) := by
  ext j
  rw [mem_stripIndices, Finset.mem_range]
  constructor
  · rintro ⟨h, rfl⟩
    have := h.isLt
    omega
  · intro hj
    refine ⟨⟨2 * j, by omega⟩, ?_⟩
    show (2 * j) / 2 = j
    omega

/-- **There are `(H+1)/2 = ⌈H/2⌉` row-pair strips.** -/
theorem stripIndices_card (H : ℕ) : (stripIndices H).card = (H + 1) / 2 := by
  rw [stripIndices_eq_range, Finset.card_range]

/-- **P9.28(1), count form**: for `0 < W`, the graph `G_pair` has exactly
`(H+1)/2 = ⌈H/2⌉` connected components. -/
theorem pairGraph_connectedComponent_card (W H : ℕ) (hW : 0 < W) :
    Fintype.card (pairGraph W H).ConnectedComponent = (H + 1) / 2 := by
  have hcard :
      (Finset.univ.image (pairComponentIndex (W := W) (H := H))).card =
        Fintype.card (pairGraph W H).ConnectedComponent := by
    rw [Finset.card_image_of_injective _ (pairComponentIndex_injective W H),
      Finset.card_univ]
  rw [← hcard, pairComponentIndex_image_univ W H hW, stripIndices_card]

/-! ### The staggered vertical layer and the graph `G_alt` -/

/-- **The graph `G_alt`** of proposition P9.28: horizontal layers plus the
staggered vertical layer `V_alt`. -/
def gAltGraph (W H : ℕ) : SimpleGraph (GridV W H) :=
  SimpleGraph.fromRel (gAltAdj W H)

/-- A directed `G_alt` edge gives an undirected one. -/
lemma gAltGraph_adj_of_gAltAdj {W H : ℕ} {u v : GridV W H}
    (h : gAltAdj W H u v) (hne : u ≠ v) : (gAltGraph W H).Adj u v :=
  (SimpleGraph.fromRel_adj (gAltAdj W H) u v).mpr ⟨hne, Or.inl h⟩

/-- **One horizontal step along a row** is a `G_alt` edge. This is the `G_alt`
version of `RowPairStrip.adj_col_succ`: the two horizontal brickwork layers cover
consecutive columns. -/
lemma gAltGraph_adj_col_succ (W H : ℕ) (r : Fin H) {n : ℕ} (h0 : n < W)
    (h1 : n + 1 < W) :
    (gAltGraph W H).Adj ((⟨n, h0⟩ : Fin W), r) ((⟨n + 1, h1⟩ : Fin W), r) := by
  have hneCol : (⟨n, h0⟩ : Fin W) ≠ ⟨n + 1, h1⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp only at hv
    omega
  have hne : (((⟨n, h0⟩ : Fin W)), r) ≠ (((⟨n + 1, h1⟩ : Fin W)), r) := by
    intro h
    exact hneCol (congrArg Prod.fst h)
  refine gAltGraph_adj_of_gAltAdj ?_ hne
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine Or.inl ⟨rfl, ?_, hneCol⟩
    show n / 2 = (n + 1) / 2
    exact (div_two_succ_of_even hp).symm
  · refine Or.inr (Or.inr ⟨rfl, ?_, hneCol⟩)
    show (n + 1) / 2 = (n + 1 + 1) / 2
    have hp' : (n + 1) % 2 = 0 := by rw [Nat.add_mod, hp]
    exact (div_two_succ_of_even hp').symm

/-- **Walking left to column `0` along a fixed row in `G_alt`.** -/
def gAltWalk_to_zero_column (W H : ℕ) (r : Fin H) (hw : 0 < W) :
    ∀ (n : ℕ) (hn : n < W),
      (gAltGraph W H).Walk ((⟨n, hn⟩ : Fin W), r) ((⟨0, hw⟩ : Fin W), r)
  | 0, hn => by
      have hEq : ((⟨0, hn⟩ : Fin W)) = ⟨0, hw⟩ := Fin.ext rfl
      rw [hEq]
  | n + 1, hn => by
      have hn' : n < W := by omega
      exact SimpleGraph.Walk.cons (gAltGraph_adj_col_succ W H r hn' hn).symm
        (gAltWalk_to_zero_column W H r hw n hn')

/-- **Cells of one row are connected in `G_alt`** (using the horizontal layers). -/
lemma gAltReachable_same_row (W H : ℕ) (r : Fin H) (a b : Fin W) :
    (gAltGraph W H).Reachable (a, r) (b, r) := by
  have hw : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  exact (gAltWalk_to_zero_column W H r hw a.val a.isLt).reachable.trans
    (gAltWalk_to_zero_column W H r hw b.val b.isLt).reachable.symm

/-! ### The staggered vertical steps

`V_alt` joins rows `r` and `r+1` in column `c` exactly when `c + r` is even, so a
step from row `r` uses column `0` for even `r` and column `1` for odd `r`. The
hypothesis `2 ≤ W` is exactly what makes the second case available. -/

/-- **One row up in `G_alt`**, in a column chosen by the parity of the lower row. -/
lemma gAltGraph_reachable_vert_step (W H : ℕ) (hW : 2 ≤ W) (r : Fin H)
    (hr : r.val + 1 < H) :
    ∃ c : Fin W,
      (gAltGraph W H).Adj (c, r) (c, (⟨r.val + 1, hr⟩ : Fin H)) := by
  rcases Nat.mod_two_eq_zero_or_one r.val with he | ho
  · refine ⟨⟨0, by omega⟩, ?_⟩
    have hne : (((⟨0, by omega⟩ : Fin W)), r) ≠
        (((⟨0, by omega⟩ : Fin W)), (⟨r.val + 1, hr⟩ : Fin H)) := by
      intro h
      have hv := congrArg (fun p : GridV W H => p.2.val) h
      simp only at hv
      omega
    refine gAltGraph_adj_of_gAltAdj ?_ hne
    refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
    show (0 + r.val) % 2 = 0
    omega
  · refine ⟨⟨1, by omega⟩, ?_⟩
    have hne : (((⟨1, by omega⟩ : Fin W)), r) ≠
        (((⟨1, by omega⟩ : Fin W)), (⟨r.val + 1, hr⟩ : Fin H)) := by
      intro h
      have hv := congrArg (fun p : GridV W H => p.2.val) h
      simp only at hv
      omega
    refine gAltGraph_adj_of_gAltAdj ?_ hne
    refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
    show (1 + r.val) % 2 = 0
    omega

/-- **From `(0,r)` to `(0,r+1)`**: walk along row `r` to the parity column, step
across the row seam, walk back along row `r+1`. -/
lemma gAltReachable_row_succ_zero (W H : ℕ) (hW : 2 ≤ W) (r : Fin H)
    (hr : r.val + 1 < H) :
    (gAltGraph W H).Reachable (((⟨0, by omega⟩ : Fin W)), r)
      (((⟨0, by omega⟩ : Fin W)), (⟨r.val + 1, hr⟩ : Fin H)) := by
  obtain ⟨c, hc⟩ := gAltGraph_reachable_vert_step W H hW r hr
  exact (gAltReachable_same_row W H r (⟨0, by omega⟩ : Fin W) c).trans
    (hc.reachable.trans
      (gAltReachable_same_row W H (⟨r.val + 1, hr⟩ : Fin H) c
        (⟨0, by omega⟩ : Fin W)))

/-- **Walking up from `(0,n)` to `(0,n+m)`** in `G_alt`. -/
theorem gAltReachable_zero_column_up (W H : ℕ) (hW : 2 ≤ W) (n : ℕ) (hn : n < H) :
    ∀ (m : ℕ) (hm : n + m < H),
      (gAltGraph W H).Reachable (((⟨0, by omega⟩ : Fin W)), (⟨n, hn⟩ : Fin H))
        (((⟨0, by omega⟩ : Fin W)), (⟨n + m, hm⟩ : Fin H))
  | 0, hm => by
      simp
  | m + 1, hm => by
      have hm' : n + m < H := by omega
      exact (gAltReachable_zero_column_up W H hW n hn m hm').trans
        (gAltReachable_row_succ_zero W H hW (⟨n + m, hm'⟩ : Fin H) (by omega))

/-- **Reaching `(0,s)` from `(0,r)` for `r ≤ s`.** -/
theorem gAltReachable_zero_of_le (W H : ℕ) (hW : 2 ≤ W) {r s : Fin H}
    (hrs : r.val ≤ s.val) :
    (gAltGraph W H).Reachable (((⟨0, by omega⟩ : Fin W)), r)
      (((⟨0, by omega⟩ : Fin W)), s) := by
  have h := gAltReachable_zero_column_up W H hW r.val r.isLt (s.val - r.val) (by omega)
  have h1 : (⟨r.val, r.isLt⟩ : Fin H) = r := Fin.ext rfl
  have h2 : (⟨r.val + (s.val - r.val), by omega⟩ : Fin H) = s := by
    apply Fin.ext
    show r.val + (s.val - r.val) = s.val
    omega
  rw [h1, h2] at h
  exact h

/-- **P9.28(2), preconnected form**: for `2 ≤ W`, the graph `G_alt` is
preconnected (for every `H`; `H = 0` is vacuous). -/
theorem gAltGraph_preconnected (W H : ℕ) (hW : 2 ≤ W) :
    (gAltGraph W H).Preconnected := by
  intro u v
  by_cases hr : u.2.val = v.2.val
  · have hv : v.2 = u.2 := Fin.ext hr.symm
    show (gAltGraph W H).Reachable (u.1, u.2) (v.1, v.2)
    rw [hv]
    exact gAltReachable_same_row W H u.2 u.1 v.1
  · rcases lt_or_gt_of_ne hr with hlt | hgt
    · have hle : u.2.val ≤ v.2.val := by omega
      exact (gAltReachable_same_row W H u.2 u.1 (⟨0, by omega⟩ : Fin W)).trans
        ((gAltReachable_zero_of_le W H hW hle).trans
          (gAltReachable_same_row W H v.2 (⟨0, by omega⟩ : Fin W) v.1))
    · have hle : v.2.val ≤ u.2.val := by omega
      exact ((gAltReachable_same_row W H v.2 v.1 (⟨0, by omega⟩ : Fin W)).trans
        ((gAltReachable_zero_of_le W H hW hle).trans
          (gAltReachable_same_row W H u.2 (⟨0, by omega⟩ : Fin W) u.1))).symm

/-- **P9.28(2), connected form**: `G_alt` is connected for `W, H ≥ 2`. -/
theorem gAltGraph_connected (W H : ℕ) (hW : 2 ≤ W) (hH : 2 ≤ H) :
    (gAltGraph W H).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨(((⟨0, by omega⟩ : Fin W)), ((⟨0, by omega⟩ : Fin H))), ?_⟩
  intro w
  exact gAltGraph_preconnected W H hW _ w

/-- Every cell reaches the origin `(0,0)` in `G_alt`. -/
theorem gAltGraph_reachable_zero (W H : ℕ) (hW : 2 ≤ W) (hH : 1 ≤ H)
    (u : GridV W H) :
    (gAltGraph W H).Reachable u
      (((⟨0, by omega⟩ : Fin W)), ((⟨0, by omega⟩ : Fin H))) :=
  gAltGraph_preconnected W H hW u _

/-! ### Sanity checks on the smallest grids

On `2 × 2` the staggered layer consists of the two edges `(0,0)—(0,1)` and
`(1,1)—(1,2)` (the latter is absent on a two-row grid), so with the horizontal
edges `(0,h)—(1,h)` the graph is connected. On `2 × 3` the staggered layer adds
`(1,1)—(1,2)`, which joins the second and third rows. `G_pair` on `2 × 4` still
splits into the two row-pair strips, i.e. two components. -/

example : (gAltGraph 2 2).Adj ((0, 0) : GridV 2 2) (0, 1) :=
  gAltGraph_adj_of_gAltAdj (by decide) (by decide)

example : (gAltGraph 2 3).Adj ((1, 1) : GridV 2 3) (1, 2) :=
  gAltGraph_adj_of_gAltAdj (by decide) (by decide)

example : (gAltGraph 2 2).Connected := gAltGraph_connected 2 2 (by norm_num) (by norm_num)

example : (gAltGraph 3 4).Connected := gAltGraph_connected 3 4 (by norm_num) (by norm_num)

example : Fintype.card (pairGraph 3 4).ConnectedComponent = 2 := by
  rw [pairGraph_connectedComponent_card 3 4 (by norm_num)]

example : Fintype.card (pairGraph 2 5).ConnectedComponent = 3 := by
  rw [pairGraph_connectedComponent_card 2 5 (by norm_num)]

end QuantumComplexityTheory.Shallow2DBoundary
