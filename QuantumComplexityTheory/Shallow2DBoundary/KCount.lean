import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Range
import Mathlib.Tactic

/-!

# shallow-2d formalization: the cross-cut layer count `k` of an alternating `H`/`V` layout

Source: `PAPER-STRUCTURED-v20.md` §4.3, proposition P4.2 (inventory row `P4.2`):
for an `H`/`V` alternating layout a column cut crosses only the `H` layers and a row
cut only the `V` layers. With `h = ⌈L/2⌉` horizontal and `v = ⌊L/2⌋` vertical layers,
the number of layers of a given kind whose offset matches the cut parity is at most
`⌈h/2⌉` (respectively `⌈v/2⌉`) when the offsets alternate, and `h` (respectively `v`)
when all layers of that kind share one offset.

Objects:

* `Kind` is the layer direction `H` (horizontal) or `V` (vertical), and a `HVLayer`
  is a pair `⟨kind, offset⟩` with `offset : ℕ` (named `HVLayer`, not `Layer`, so
  that this module can be imported together with `Basic.Layer n = List (Gate n)`);
* `layout off L` is the list of layers `0, …, L - 1` of an `H`-first alternating
  layout, layer `i` having kind `H` for even `i` and `V` for odd `i`, and offset
  `off i`;
* `altLayout L` takes the **alternating** offset function `offsetAlt i = (i / 2) % 2`,
  so the `j`-th layer of each kind has offset `j % 2` (`H₀ V₀ H₁ V₁ …`);
* `sameLayout L` takes the **same** offset function `offsetSame i = i % 2`, so all
  `H` layers have offset `0` and all `V` layers offset `1`;
* `kColOf ls c` / `kRowOf ls c` count the `H` / `V` layers of `ls` with offset
  `c % 2` (the `k_col(c)` / `k_row(c)` of P4.2), and `kCol` / `kRow` are these
  counts for `altLayout`;
* `hLayers L` / `vLayers L` are the `H` / `V` sublists of `altLayout L`.

Main results (with `h = (L + 1) / 2` and `v = L / 2`, `Nat` division):

* `kCol_zero` : `kCol L 0 = (h + 1) / 2`;
* `kCol_one`  : `kCol L 1 = h / 2`;
* `kRow_zero` : `kRow L 0 = (v + 1) / 2`;
* `kRow_one`  : `kRow L 1 = v / 2`;
* `kCol_eq` / `kRow_eq` : the same formulas for an arbitrary cut parity `c % 2`;
* `kColOf_same_zero` / `kColOf_same_one` / `kRowOf_same_zero` /
  `kRowOf_same_one` : in the **same-offset** layout the count of matching layers
  saturates at `h` (respectively `v`), which is the “same offset” half of P4.2;
* `hLayers_card` / `vLayers_card` : `altLayout L` has exactly `h` horizontal and
  `v` vertical layers;
* `kCol_eq_list_count` / `kRow_eq_list_count` : the list-counting reading
  `(layers with kind = H ∧ offset = c % 2).length` agrees with the `Finset` count;
* 文件末尾的 `example` / `decide` 复核给出深度 5 的 `HVHVH` 实例
  （`kCol 5 0 = 2`、`kCol 5 1 = 1`、`kRow 5 0 = 1`、`kRow 5 1 = 1`）。

Scope. This file is purely combinatorial: it counts layers of a layout by kind and
offset parity. It does **not** define gates, circuits, brickwork matchings, cut
matrices or cut ranks, and it does not connect the count `k` to the rank-one
recursion of §4.4, the phase criteria of P4.1 or the representation costs of §5.
It does not claim inventory row `P4.2`, §4 or the shallow-2d question as complete.
See `README.md`, phase 2bg.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

/-! ### Layers and layouts -/

/-- The direction of a layer: horizontal (`H`) or vertical (`V`). -/
inductive Kind where
  /-- A horizontal layer. -/
  | H
  /-- A vertical layer. -/
  | V
  deriving DecidableEq, Repr

/-- A layer of a layered circuit: its kind together with its offset. -/
structure HVLayer where
  /-- The direction of the layer. -/
  kind : Kind
  /-- The offset of the layer. -/
  offset : ℕ
  deriving DecidableEq, Repr

/-- The kind of layer `i` in an `H`-first layout: `H` for even `i`, `V` for odd `i`. -/
def kindAt (i : ℕ) : Kind :=
  if i % 2 = 0 then Kind.H else Kind.V

/-- Alternating offsets: the `j`-th layer of each kind has offset `j % 2`
(since layer `i` is the `(i / 2)`-th layer of its kind). -/
def offsetAlt (i : ℕ) : ℕ :=
  i / 2 % 2

/-- Same offsets: every layer has offset `i % 2`, so all `H` layers have offset `0`
and all `V` layers offset `1`. -/
def offsetSame (i : ℕ) : ℕ :=
  i % 2

/-- The layer at index `i` of a layout whose offsets are given by `off`. -/
def layerAt (off : ℕ → ℕ) (i : ℕ) : HVLayer :=
  ⟨kindAt i, off i⟩

/-- The layers `0, …, L - 1` of an `H`-first alternating layout with offset
function `off`. -/
def layout (off : ℕ → ℕ) (L : ℕ) : List HVLayer :=
  (List.range L).map (layerAt off)

/-- The alternating layout `HVHV…`: `H` for even `i`, `V` for odd `i`, offsets
alternating inside each kind (`H₀ V₀ H₁ V₁ …`). -/
def altLayout (L : ℕ) : List HVLayer :=
  layout offsetAlt L

/-- The same-offset layout: `H` for even `i`, `V` for odd `i`, offset `i % 2`
(all `H` layers offset `0`, all `V` layers offset `1`). -/
def sameLayout (L : ℕ) : List HVLayer :=
  layout offsetSame L

/-- The `H` layers of a layer list. -/
def hLayersOf (ls : List HVLayer) : List HVLayer :=
  ls.filter (fun l => l.kind = Kind.H)

/-- The `V` layers of a layer list. -/
def vLayersOf (ls : List HVLayer) : List HVLayer :=
  ls.filter (fun l => l.kind = Kind.V)

/-- The `H` layers of the alternating layout. -/
def hLayers (L : ℕ) : List HVLayer :=
  hLayersOf (altLayout L)

/-- The `V` layers of the alternating layout. -/
def vLayers (L : ℕ) : List HVLayer :=
  vLayersOf (altLayout L)

/-! ### The counts `k_col` and `k_row` -/

/-- `k_col(c)` of a layer list: the number of `H` layers whose offset equals
`c % 2`. -/
def kColOf (ls : List HVLayer) (c : ℕ) : ℕ :=
  (ls.filter (fun l => l.kind = Kind.H ∧ l.offset = c % 2)).length

/-- `k_row(c)` of a layer list: the number of `V` layers whose offset equals
`c % 2`. -/
def kRowOf (ls : List HVLayer) (c : ℕ) : ℕ :=
  (ls.filter (fun l => l.kind = Kind.V ∧ l.offset = c % 2)).length

/-- `k_col(c)` of the alternating layout. -/
def kCol (L c : ℕ) : ℕ :=
  kColOf (altLayout L) c

/-- `k_row(c)` of the alternating layout. -/
def kRow (L c : ℕ) : ℕ :=
  kRowOf (altLayout L) c

/-! ### Counting helpers -/

/-- `kindAt i` is `H` exactly for even `i`. -/
@[simp] lemma kindAt_eq_H_iff {i : ℕ} : kindAt i = Kind.H ↔ i % 2 = 0 := by
  unfold kindAt
  split <;> simp_all

/-- `kindAt i` is `V` exactly for odd `i`. -/
@[simp] lemma kindAt_eq_V_iff {i : ℕ} : kindAt i = Kind.V ↔ i % 2 = 1 := by
  unfold kindAt
  split <;> simp_all

/-- The alternating offset function at `2 * j`. -/
@[simp] lemma offsetAlt_two_mul (j : ℕ) : offsetAlt (2 * j) = j % 2 := by
  unfold offsetAlt
  rw [Nat.mul_div_cancel_left j (by norm_num : 0 < 2)]

/-- The alternating offset function at `2 * j + 1`. -/
@[simp] lemma offsetAlt_two_mul_add_one (j : ℕ) : offsetAlt (2 * j + 1) = j % 2 := by
  unfold offsetAlt
  rw [show (2 * j + 1) / 2 = j by omega]

/-- The same-offset function at `2 * j`. -/
@[simp] lemma offsetSame_two_mul (j : ℕ) : offsetSame (2 * j) = 0 := by
  unfold offsetSame
  omega

/-- The same-offset function at `2 * j + 1`. -/
@[simp] lemma offsetSame_two_mul_add_one (j : ℕ) : offsetSame (2 * j + 1) = 1 := by
  unfold offsetSame
  omega

/-- In an alternating layout, layer `2 * j` is the horizontal layer `j`. -/
@[simp] lemma layerAt_alt_two_mul (j : ℕ) :
    layerAt offsetAlt (2 * j) = ⟨Kind.H, j % 2⟩ := by
  unfold layerAt
  simp

/-- In an alternating layout, layer `2 * j + 1` is the vertical layer `j`. -/
@[simp] lemma layerAt_alt_two_mul_add_one (j : ℕ) :
    layerAt offsetAlt (2 * j + 1) = ⟨Kind.V, j % 2⟩ := by
  unfold layerAt
  simp

/-- ***Bridge***: filtering a mapped range is filtering the index range and then
mapping, so its length is the length of the filtered index list. -/
lemma length_map_filter_range {β : Type*} (f : ℕ → β) (L : ℕ) (p : β → Prop)
    [DecidablePred p] :
    (((List.range L).map f).filter p).length
      = ((List.range L).filter (fun i => p (f i))).length := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.filter_append, List.length_append,
      List.map_singleton, List.filter_singleton, List.filter_append, List.length_append, ih]
    by_cases h : p (f n) <;> simp [h]

/-- ***Bridge***: the length of a filtered `List.range` is the cardinality of the
corresponding filtered `Finset.range`. -/
lemma length_range_filter_eq_card (L : ℕ) (q : ℕ → Prop) [DecidablePred q] :
    ((List.range L).filter q).length = ((Finset.range L).filter q).card := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, List.filter_singleton,
      Finset.range_add_one, Finset.filter_insert]
    by_cases h : q n <;> simp [h, ih]

/-- The count `kColOf` is the cardinality of the filtered index range: the layer
predicate only depends on the layer at an index. -/
lemma kColOf_layout_eq_card (off : ℕ → ℕ) (L c : ℕ) :
    kColOf (layout off L) c
      = ((Finset.range L).filter
          (fun i => kindAt i = Kind.H ∧ off i = c % 2)).card := by
  unfold kColOf layout
  rw [length_map_filter_range, length_range_filter_eq_card]
  congr 1

/-- The count `kRowOf` is the cardinality of the filtered index range. -/
lemma kRowOf_layout_eq_card (off : ℕ → ℕ) (L c : ℕ) :
    kRowOf (layout off L) c
      = ((Finset.range L).filter
          (fun i => kindAt i = Kind.V ∧ off i = c % 2)).card := by
  unfold kRowOf layout
  rw [length_map_filter_range, length_range_filter_eq_card]
  congr 1

/-- The number of even indices below `n`. -/
lemma card_range_filter_mod_two_zero (n : ℕ) :
    ((Finset.range n).filter (fun j => j % 2 = 0)).card = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : n % 2 = 0
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp), ih]
      omega
    · rw [ite_eq_right h, ih]
      have h1 : n % 2 = 1 := by
        have := Nat.mod_lt n (by norm_num : 0 < 2)
        omega
      omega

/-- The number of odd indices below `n`. -/
lemma card_range_filter_mod_two_one (n : ℕ) :
    ((Finset.range n).filter (fun j => j % 2 = 1)).card = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : n % 2 = 1
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp), ih]
      omega
    · rw [ite_eq_right h, ih]
      have h0 : n % 2 = 0 := by
        have := Nat.mod_lt n (by norm_num : 0 < 2)
        omega
      omega

/-! ### The even and odd index sets as images -/

/-- The even indices below `L` whose half has parity `c` are the doubled indices
below `(L + 1) / 2` with parity `c`. -/
lemma evenIndexSet_eq_image (L c : ℕ) :
    ((Finset.range L).filter (fun i => i % 2 = 0 ∧ i / 2 % 2 = c))
      = ((Finset.range ((L + 1) / 2)).filter (fun j => j % 2 = c)).image
          (fun j => 2 * j) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hiL, hpar, hoff⟩
    refine ⟨i / 2, ⟨by omega, hoff⟩, by omega⟩
  · rintro ⟨j, ⟨hj, hoff⟩, rfl⟩
    refine ⟨by omega, by omega, by omega⟩

/-- The odd indices below `L` whose half has parity `c` are the `2 * j + 1` for the
indices `j` below `L / 2` with parity `c`. -/
lemma oddIndexSet_eq_image (L c : ℕ) :
    ((Finset.range L).filter (fun i => i % 2 = 1 ∧ i / 2 % 2 = c))
      = ((Finset.range (L / 2)).filter (fun j => j % 2 = c)).image
          (fun j => 2 * j + 1) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hiL, hpar, hoff⟩
    refine ⟨i / 2, ⟨by omega, hoff⟩, by omega⟩
  · rintro ⟨j, ⟨hj, hoff⟩, rfl⟩
    refine ⟨by omega, by omega, by omega⟩

/-- Doubling is injective on `ℕ`. -/
lemma two_mul_injective : Function.Injective (fun j : ℕ => 2 * j) := by
  intro a b h
  exact Nat.mul_left_cancel (by norm_num : 0 < 2) h

/-- `2 * j + 1` is injective on `ℕ`. -/
lemma two_mul_add_one_injective : Function.Injective (fun j : ℕ => 2 * j + 1) := by
  intro a b h
  have h' : 2 * a + 1 = 2 * b + 1 := h
  omega

/-! ### `k_col` and `k_row` of the alternating layout -/

/-- `k_col` as a cardinality over the even index range. -/
lemma kCol_eq_card (L c : ℕ) :
    kCol L c = ((Finset.range L).filter
      (fun i => i % 2 = 0 ∧ i / 2 % 2 = c % 2)).card := by
  unfold kCol altLayout
  rw [kColOf_layout_eq_card]
  congr 1
  ext i
  simp [offsetAlt]

/-- `k_row` as a cardinality over the odd index range. -/
lemma kRow_eq_card (L c : ℕ) :
    kRow L c = ((Finset.range L).filter
      (fun i => i % 2 = 1 ∧ i / 2 % 2 = c % 2)).card := by
  unfold kRow altLayout
  rw [kRowOf_layout_eq_card]
  congr 1
  ext i
  simp [offsetAlt]

/-- **P4.2, alternating layout, `k_col 0`**: `(h + 1) / 2` with `h = (L + 1) / 2`. -/
theorem kCol_zero (L : ℕ) : kCol L 0 = ((L + 1) / 2 + 1) / 2 := by
  rw [kCol_eq_card, evenIndexSet_eq_image]
  rw [Finset.card_image_of_injective _ two_mul_injective, card_range_filter_mod_two_zero]

/-- **P4.2, alternating layout, `k_col 1`**: `h / 2` with `h = (L + 1) / 2`. -/
theorem kCol_one (L : ℕ) : kCol L 1 = (L + 1) / 2 / 2 := by
  rw [kCol_eq_card, evenIndexSet_eq_image]
  rw [Finset.card_image_of_injective _ two_mul_injective, card_range_filter_mod_two_one]

/-- **P4.2, alternating layout, `k_row 0`**: `(v + 1) / 2` with `v = L / 2`. -/
theorem kRow_zero (L : ℕ) : kRow L 0 = (L / 2 + 1) / 2 := by
  rw [kRow_eq_card, oddIndexSet_eq_image]
  rw [Finset.card_image_of_injective _ two_mul_add_one_injective,
    card_range_filter_mod_two_zero]

/-- **P4.2, alternating layout, `k_row 1`**: `v / 2` with `v = L / 2`. -/
theorem kRow_one (L : ℕ) : kRow L 1 = L / 2 / 2 := by
  rw [kRow_eq_card, oddIndexSet_eq_image]
  rw [Finset.card_image_of_injective _ two_mul_add_one_injective,
    card_range_filter_mod_two_one]

/-- **P4.2 for an arbitrary cut parity**: the `H` layers of the alternating layout
with offset `c % 2` are `(h + 1) / 2` for even `c` and `h / 2` for odd `c`. -/
theorem kCol_eq (L c : ℕ) :
    kCol L c = if c % 2 = 0 then ((L + 1) / 2 + 1) / 2 else (L + 1) / 2 / 2 := by
  have hc : c % 2 = 0 ∨ c % 2 = 1 := by
    have := Nat.mod_lt c (by norm_num : 0 < 2)
    omega
  rcases hc with h | h
  · rw [ite_eq_left h]
    have h0 : kCol L c = kCol L 0 := by simp [kCol, kColOf, h]
    rw [h0, kCol_zero]
  · rw [ite_eq_right (by omega)]
    have h1 : kCol L c = kCol L 1 := by simp [kCol, kColOf, h]
    rw [h1, kCol_one]

/-- **P4.2 for an arbitrary cut parity**: the `V` layers of the alternating layout
with offset `c % 2` are `(v + 1) / 2` for even `c` and `v / 2` for odd `c`. -/
theorem kRow_eq (L c : ℕ) :
    kRow L c = if c % 2 = 0 then (L / 2 + 1) / 2 else L / 2 / 2 := by
  have hc : c % 2 = 0 ∨ c % 2 = 1 := by
    have := Nat.mod_lt c (by norm_num : 0 < 2)
    omega
  rcases hc with h | h
  · rw [ite_eq_left h]
    have h0 : kRow L c = kRow L 0 := by simp [kRow, kRowOf, h]
    rw [h0, kRow_zero]
  · rw [ite_eq_right (by omega)]
    have h1 : kRow L c = kRow L 1 := by simp [kRow, kRowOf, h]
    rw [h1, kRow_one]

/-! ### HVLayer counts `h` and `v` -/

/-- The alternating layout has exactly `(L + 1) / 2` horizontal layers. -/
theorem hLayers_card (L : ℕ) : (hLayers L).length = (L + 1) / 2 := by
  unfold hLayers hLayersOf altLayout layout
  rw [length_map_filter_range, length_range_filter_eq_card]
  have hset : ((Finset.range L).filter (fun i => (layerAt offsetAlt i).kind = Kind.H))
      = (Finset.range L).filter (fun i => i % 2 = 0) := by
    apply Finset.filter_congr
    intro i _
    simp [layerAt]
  rw [hset, card_range_filter_mod_two_zero]

/-- The alternating layout has exactly `L / 2` vertical layers. -/
theorem vLayers_card (L : ℕ) : (vLayers L).length = L / 2 := by
  unfold vLayers vLayersOf altLayout layout
  rw [length_map_filter_range, length_range_filter_eq_card]
  have hset : ((Finset.range L).filter (fun i => (layerAt offsetAlt i).kind = Kind.V))
      = (Finset.range L).filter (fun i => i % 2 = 1) := by
    apply Finset.filter_congr
    intro i _
    simp [layerAt]
  rw [hset, card_range_filter_mod_two_one]

/-! ### The list-counting reading of `k_col` and `k_row` -/

/-- `k_col` equals the number of `H` layers with offset `c % 2`, counted in the
layer list. -/
theorem kCol_eq_list_count (L c : ℕ) :
    kCol L c
      = ((altLayout L).filter (fun l => l.kind = Kind.H ∧ l.offset = c % 2)).length :=
  rfl

/-- `k_row` equals the number of `V` layers with offset `c % 2`, counted in the
layer list. -/
theorem kRow_eq_list_count (L c : ℕ) :
    kRow L c
      = ((altLayout L).filter (fun l => l.kind = Kind.V ∧ l.offset = c % 2)).length :=
  rfl

/-! ### The same-offset layout -/

/-- **P4.2, same offset**: in the layout where every `H` layer has offset `0`, the
even cut crosses all `h = (L + 1) / 2` horizontal layers. -/
theorem kColOf_same_zero (L : ℕ) :
    kColOf (sameLayout L) 0 = (L + 1) / 2 := by
  unfold sameLayout
  rw [kColOf_layout_eq_card]
  have hset : ((Finset.range L).filter
        (fun i => kindAt i = Kind.H ∧ offsetSame i = 0 % 2))
      = (Finset.range L).filter (fun i => i % 2 = 0) := by
    apply Finset.filter_congr
    intro i _
    simp [offsetSame]
  rw [hset, card_range_filter_mod_two_zero]

/-- **P4.2, same offset**: in the layout where every `H` layer has offset `0`, the
odd cut crosses no horizontal layer. -/
theorem kColOf_same_one (L : ℕ) : kColOf (sameLayout L) 1 = 0 := by
  unfold sameLayout
  rw [kColOf_layout_eq_card]
  rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨i, hi⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨-, hkind, hoff⟩ := hi
  rw [kindAt_eq_H_iff] at hkind
  simp [offsetSame] at hoff
  omega

/-- **P4.2, same offset**: in the layout where every `V` layer has offset `1`, the
even cut crosses no vertical layer. -/
theorem kRowOf_same_zero (L : ℕ) : kRowOf (sameLayout L) 0 = 0 := by
  unfold sameLayout
  rw [kRowOf_layout_eq_card]
  rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨i, hi⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨-, hkind, hoff⟩ := hi
  rw [kindAt_eq_V_iff] at hkind
  simp [offsetSame] at hoff
  omega

/-- **P4.2, same offset**: in the layout where every `V` layer has offset `1`, the
odd cut crosses all `v = L / 2` vertical layers. -/
theorem kRowOf_same_one (L : ℕ) : kRowOf (sameLayout L) 1 = L / 2 := by
  unfold sameLayout
  rw [kRowOf_layout_eq_card]
  have hset : ((Finset.range L).filter
        (fun i => kindAt i = Kind.V ∧ offsetSame i = 1 % 2))
      = (Finset.range L).filter (fun i => i % 2 = 1) := by
    apply Finset.filter_congr
    intro i _
    simp [offsetSame]
  rw [hset, card_range_filter_mod_two_one]

/-! ### The depth-5 example `HVHVH` -/

/-- The alternating layout of depth 5 is `H₀ V₀ H₁ V₁ H₀`. -/
example : altLayout 5 =
    [⟨Kind.H, 0⟩, ⟨Kind.V, 0⟩, ⟨Kind.H, 1⟩, ⟨Kind.V, 1⟩, ⟨Kind.H, 0⟩] := by
  decide

/-- `L = 5`, `k_col 0 = 2`. -/
example : kCol 5 0 = 2 := by decide

/-- `L = 5`, `k_col 1 = 1`. -/
example : kCol 5 1 = 1 := by decide

/-- `L = 5`, `k_row 0 = 1`. -/
example : kRow 5 0 = 1 := by decide

/-- `L = 5`, `k_row 1 = 1`. -/
example : kRow 5 1 = 1 := by decide

/-- The depth-5 layout has three horizontal and two vertical layers. -/
example : (hLayers 5).length = 3 ∧ (vLayers 5).length = 2 := by decide

/-- **P4.2 (depth 5, `HVHVH`)**: the four counts of the alternating layout. -/
example : kCol 5 0 = 2 ∧ kCol 5 1 = 1 ∧ kRow 5 0 = 1 ∧ kRow 5 1 = 1 := by
  decide

end QuantumComplexityTheory.Shallow2DBoundary
