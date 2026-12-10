import QuantumComplexityTheory.Shallow2DBoundary.TileKronecker

/-!

# P9.135, third step: renumbering and the one-edge splitting of the tile kernel

Source: the research notes (inventory row `P9.135`, source
P34-4).  `SingleCrossing.lean` defines the matching kernel of a single crossing `CZ`
layer as a product over the edge index `Fin M.card`,

`tileKernel S M hcross a b = ∏ i : Fin M.card, czKernel (a (edgeRowFin i)) (b (edgeColFin i))`,

and `TileKronecker.lean` decomposed it on a product support.  This file supplies the two
remaining bookkeeping steps towards the main formula `rank B_S = 2 ^ free(M)`:

* §1 the **coordinate split** `splitAt S x : (↥S → Bool) ≃ (↥(S.erase x.val) → Bool) × Bool`
  and its round-trip lemmas;
* §2 the **edge-set product** `tileKernelEdges`, a product over the edge subtype `↥M`
  instead of `Fin M.card`, together with the renumbering
  `tileKernel_eq_edges`;
* §3 the **one-edge splitting** `tileKernel_eq_czKernel_mul_erase`: deleting one edge of
  the layer turns the tile into the `CZ` kernel of that edge times the tile of the
  remaining edges (the product form, which is insensitive to the `Fin` indexing);
* §4 the **single-side split**: the remaining tile depends only on the components of
  `splitAt` that forget the two endpoints of the deleted edge, so the tile is literally
  `czKernel (a u) (b v)` times a tile of the erased coordinate sets.

## What is *not* proved here

* No `freeCount`/main formula `rank B_S = 2 ^ free(M)`; §3–§4 are one step of the
  induction that computes the rank, and the induction itself is not assembled here.
* No state-level statement (`cutMatrix_tile`, `rank_diag_scale`) is combined with the
  split.
* No uniform/edge-set-free statement of the rank formula.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped Matrix

noncomputable section

variable {n : ℕ}

/-! ## 1. Splitting off one coordinate

For `x : ↥S`, an assignment `↥S → Bool` is its restriction to `S.erase x.val`
together with its value at `x`.  This is the index bookkeeping behind "delete the two
endpoints of a crossing edge from the cut index sets". -/

/-- **Coordinate split**, forward map: restrict to `S \ {x}` and read the bit at
`x`. -/
def splitFwd (S : Finset (Fin n)) (x : ↥S) (a : ↥S → Bool) :
    (↥(S.erase x.val) → Bool) × Bool :=
  (fun y => a ⟨y.val, (Finset.mem_erase.mp y.2).2⟩, a x)

/-- **Coordinate split**, inverse map: combine an assignment on `S \ {x}` with the bit
at `x`. -/
def splitBwd (S : Finset (Fin n)) (x : ↥S) (p : (↥(S.erase x.val) → Bool) × Bool) :
    ↥S → Bool :=
  fun q => if h : q.val = x.val then p.2
    else p.1 ⟨q.val, Finset.mem_erase.mpr ⟨h, q.2⟩⟩

/-- **Coordinate split.**  An assignment on `S` is the same thing as an assignment on
`S \ {x}` together with the bit at `x`. -/
def splitAt (S : Finset (Fin n)) (x : ↥S) :
    (↥S → Bool) ≃ (↥(S.erase x.val) → Bool) × Bool where
  toFun := splitFwd S x
  invFun := splitBwd S x
  left_inv a := by
    funext q
    unfold splitBwd splitFwd
    dsimp only
    by_cases h : q.val = x.val
    · rw [dite_eq_left h]
      exact congrArg a (Subtype.ext h.symm)
    · rw [dite_eq_right h]
  right_inv p := by
    obtain ⟨f, b⟩ := p
    refine Prod.ext ?_ ?_
    · funext y
      unfold splitBwd splitFwd
      dsimp only
      have hy : ¬ y.val = x.val := (Finset.mem_erase.mp y.2).1
      rw [dite_eq_right hy]
    · unfold splitBwd splitFwd
      dsimp only
      rw [dite_eq_left rfl]

@[simp]
lemma splitAt_apply (S : Finset (Fin n)) (x : ↥S) (a : ↥S → Bool) :
    splitAt S x a = splitFwd S x a := rfl

/-- The first component of `splitAt` is the restriction to `S.erase x.val`. -/
lemma splitAt_fst_apply (S : Finset (Fin n)) (x : ↥S) (a : ↥S → Bool)
    (y : ↥(S.erase x.val)) :
    (splitAt S x a).1 y = a ⟨y.val, (Finset.mem_erase.mp y.2).2⟩ := rfl

/-- The second component of `splitAt` is the value at the removed coordinate. -/
@[simp]
lemma splitAt_snd (S : Finset (Fin n)) (x : ↥S) (a : ↥S → Bool) :
    (splitAt S x a).2 = a x := rfl

/-- The inverse of `splitAt` reads the second component at the removed coordinate. -/
@[simp]
lemma splitAt_symm_apply_self (S : Finset (Fin n)) (x : ↥S)
    (p : (↥(S.erase x.val) → Bool) × Bool) :
    (splitAt S x).symm p x = p.2 := by
  change splitBwd S x p x = p.2
  unfold splitBwd
  rw [dite_eq_left rfl]

/-- The inverse of `splitAt` reads the first component away from the removed
coordinate. -/
lemma splitAt_symm_apply_of_ne (S : Finset (Fin n)) (x : ↥S)
    (p : (↥(S.erase x.val) → Bool) × Bool) {q : ↥S} (h : q.val ≠ x.val) :
    (splitAt S x).symm p q = p.1 ⟨q.val, Finset.mem_erase.mpr ⟨h, q.2⟩⟩ := by
  change splitBwd S x p q = p.1 ⟨q.val, Finset.mem_erase.mpr ⟨h, q.2⟩⟩
  unfold splitBwd
  rw [dite_eq_right h]

/-- **Round trip of `splitAt`**: recombining the components recovers the
assignment. -/
@[simp]
lemma splitAt_symm_splitAt (S : Finset (Fin n)) (x : ↥S) (a : ↥S → Bool) :
    (splitAt S x).symm (splitAt S x a) = a :=
  (splitAt S x).symm_apply_apply a

/-- **Round trip of `splitAt`**, component form: the inverse of the split agrees with
the original assignment away from the removed coordinate. -/
lemma splitAt_symm_splitAt_apply (S : Finset (Fin n)) (x : ↥S) (a : ↥S → Bool)
    {q : ↥S} (h : q.val ≠ x.val) :
    (splitAt S x).symm (splitAt S x a) q = a q := by
  rw [splitAt_symm_apply_of_ne S x _ h]
  exact congrArg a (Subtype.ext rfl)

/-- **Single-side split, round trip**: away from the removed coordinate, the inverse of
`splitAt` reads only the first component; the bit inserted at the removed coordinate is
irrelevant. -/
lemma splitAt_symm_fst_apply (S : Finset (Fin n)) (x : ↥S) (a : ↥S → Bool) (c : Bool)
    {q : ↥S} (h : q.val ≠ x.val) :
    (splitAt S x).symm ((splitAt S x a).1, c) q = a q := by
  rw [splitAt_symm_apply_of_ne S x ((splitAt S x a).1, c) h]
  exact congrArg a (Subtype.ext rfl)

/-! ## 2. The tile as a product over the edge set

`tileKernel` indexes the edges by `Fin M.card`.  Deleting an edge changes that index
type, so we first record the same product over the edge subtype `↥M`, which is stable
under deleting one edge. -/

/-- The crossing hypothesis survives deleting an edge. -/
theorem crossErase (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (e : Fin n × Fin n) :
    ∀ f ∈ M.erase e, f.1 ∈ S ∧ f.2 ∉ S :=
  fun f hf => hcross f (Finset.mem_erase.mp hf).2

/-- **The matching kernel as a product over the edges themselves**, without the
`Fin M.card` renumbering. -/
def tileKernelEdges (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) : ℂ :=
  ∏ e : ↥M, czKernel (a (edgeRow S M hcross e)) (b (edgeCol S M hcross e))

/-- **Renumbering.**  The `Fin M.card`-indexed tile kernel is the product over the edge
subtype; the two differ only by `Finset.equivFin`. -/
lemma tileKernel_eq_edges (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    tileKernel S M hcross a b = tileKernelEdges S M hcross a b := by
  unfold tileKernel tileKernelEdges
  exact (Fintype.prod_equiv (Finset.equivFin M)
    (fun e : ↥M => czKernel (a (edgeRow S M hcross e)) (b (edgeCol S M hcross e)))
    (fun i : Fin M.card =>
      czKernel (a (edgeRowFin S M hcross i)) (b (edgeColFin S M hcross i)))
    (fun e => by simp [edgeRowFin, edgeColFin])).symm

/-! ## 3. Deleting one edge

Erasing one edge from the edge set turns the product into the `CZ` kernel of that edge
times the product over the remaining edges. -/

/-- **Deleting an edge**: the edges of `M` other than `e` are the edges of `M.erase e`. -/
def eraseEdgeEquiv (M : Finset (Fin n × Fin n)) (e : Fin n × Fin n) (he : e ∈ M) :
    {x : ↥M // x ≠ ⟨e, he⟩} ≃ ↥(M.erase e) where
  toFun x :=
    ⟨x.1.1, Finset.mem_erase.mpr ⟨fun h => x.2 (Subtype.ext h), x.1.2⟩⟩
  invFun y :=
    ⟨⟨y.1, (Finset.mem_erase.mp y.2).2⟩, fun h =>
      (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h)⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- The `S`-endpoint of an edge is unchanged by renumbering through `eraseEdgeEquiv`. -/
lemma edgeRow_eraseEdgeEquiv (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (e : Fin n × Fin n) (he : e ∈ M)
    (x : {x : ↥M // x ≠ ⟨e, he⟩}) :
    edgeRow S M hcross x.1
      = edgeRow S (M.erase e) (crossErase S M hcross e) (eraseEdgeEquiv M e he x) :=
  Subtype.ext rfl

/-- The `Sᶜ`-endpoint of an edge is unchanged by renumbering through
`eraseEdgeEquiv`. -/
lemma edgeCol_eraseEdgeEquiv (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (e : Fin n × Fin n) (he : e ∈ M)
    (x : {x : ↥M // x ≠ ⟨e, he⟩}) :
    edgeCol S M hcross x.1
      = edgeCol S (M.erase e) (crossErase S M hcross e) (eraseEdgeEquiv M e he x) :=
  Subtype.ext rfl

/-- **One-edge splitting, product form.**  The tile of the layer `M` is the `CZ` kernel
of the edge `e` times the tile of the remaining edges.  Matching is not needed: erasing
the pair `e` removes exactly that edge. -/
lemma tileKernelEdges_eq_mul_erase (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (e : Fin n × Fin n) (he : e ∈ M)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    tileKernelEdges S M hcross a b =
      czKernel (a ⟨e.1, (hcross e he).1⟩) (b ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩) *
        tileKernelEdges S (M.erase e) (crossErase S M hcross e) a b := by
  classical
  unfold tileKernelEdges
  set g : ↥M → ℂ :=
    fun x => czKernel (a (edgeRow S M hcross x)) (b (edgeCol S M hcross x)) with hg
  let e₀ : ↥M := ⟨e, he⟩
  have hsplit : (∏ x : ↥M, g x) = g e₀ * ∏ x : {x : ↥M // x ≠ e₀}, g x.1 := by
    rw [← Finset.prod_erase_mul (Finset.univ : Finset ↥M) g (Finset.mem_univ e₀)]
    rw [mul_comm]
    congr 1
    rw [Finset.prod_subtype (p := fun x : ↥M => x ≠ e₀)
      (s := (Finset.univ : Finset ↥M).erase e₀) (fun x => by simp)]
  rw [hsplit]
  have hbig : (∏ x : {x : ↥M // x ≠ e₀}, g x.1) =
      ∏ y : ↥(M.erase e),
        czKernel (a (edgeRow S (M.erase e) (crossErase S M hcross e) y))
          (b (edgeCol S (M.erase e) (crossErase S M hcross e) y)) := by
    refine Fintype.prod_equiv (eraseEdgeEquiv M e he) _ _ (fun x => ?_)
    rw [hg]
    dsimp only
    rw [edgeRow_eraseEdgeEquiv, edgeCol_eraseEdgeEquiv]
  rw [hbig]
  rfl

/-- **One-edge splitting of the tile kernel.**  The `Fin M.card`-indexed tile splits into
the `CZ` kernel of one edge times the tile of the erased edge set. -/
theorem tileKernel_eq_czKernel_mul_erase (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (e : Fin n × Fin n) (he : e ∈ M)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    tileKernel S M hcross a b =
      czKernel (a ⟨e.1, (hcross e he).1⟩) (b ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩) *
        tileKernel S (M.erase e) (crossErase S M hcross e) a b := by
  rw [tileKernel_eq_edges, tileKernelEdges_eq_mul_erase S M hcross e he, tileKernel_eq_edges]

/-! ## 4. The single-side split

Under the matching hypothesis the remaining edges of `M.erase e` do not touch the two
endpoints of `e`, so the tile of the remaining edges depends only on the components of
`splitAt` that forget those endpoints.  This is the statement used in the rank induction:
one crossing edge contributes a factor `czKernel (a u) (b v)`, and the rest of the tile
lives on the erased cut index sets. -/

/-- **Edges other than `e` miss the first endpoint of `e`.**  This is the only use of the
matching hypothesis in the splitting. -/
lemma fst_ne_of_mem_erase (M : Finset (Fin n × Fin n)) (hmatch : Matching M)
    (e : Fin n × Fin n) (he : e ∈ M) (f : Fin n × Fin n) (hf : f ∈ M.erase e) :
    f.1 ≠ e.1 := by
  intro h
  have hfe : f ≠ e := (Finset.mem_erase.mp hf).1
  exact hfe (hmatch e he f (Finset.mem_erase.mp hf).2 (Or.inl h.symm)).symm

/-- **Edges other than `e` miss the second endpoint of `e`.** -/
lemma snd_ne_of_mem_erase (M : Finset (Fin n × Fin n)) (hmatch : Matching M)
    (e : Fin n × Fin n) (he : e ∈ M) (f : Fin n × Fin n) (hf : f ∈ M.erase e) :
    f.2 ≠ e.2 := by
  intro h
  have hfe : f ≠ e := (Finset.mem_erase.mp hf).1
  exact hfe (hmatch e he f (Finset.mem_erase.mp hf).2
    (Or.inr (Or.inr (Or.inr h.symm)))).symm

/-- The row endpoints of the erased layer miss `e.1`. -/
lemma edgeRowFin_erase_val_ne (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M)
    (e : Fin n × Fin n) (he : e ∈ M) (i : Fin (M.erase e).card) :
    (edgeRowFin S (M.erase e) (crossErase S M hcross e) i).val ≠ e.1 :=
  fst_ne_of_mem_erase M hmatch e he _ (((M.erase e).equivFin.symm i)).2

/-- The column endpoints of the erased layer miss `e.2`. -/
lemma edgeColFin_erase_val_ne (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M)
    (e : Fin n × Fin n) (he : e ∈ M) (i : Fin (M.erase e).card) :
    (edgeColFin S (M.erase e) (crossErase S M hcross e) i).val ≠ e.2 :=
  snd_ne_of_mem_erase M hmatch e he _ (((M.erase e).equivFin.symm i)).2

/-- **One-edge splitting, single-side form.**  The tile of the crossing layer is the `CZ`
kernel of the edge `e` times the tile of the remaining edges, computed on the splitting
components that forget the two endpoints of `e`. -/
theorem tileKernel_eq_czKernel_mul_split
    (S : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (hcross : ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S) (hmatch : Matching M)
    (e : Fin n × Fin n) (he : e ∈ M)
    (a : ↥S → Bool) (b : ComplIndex S → Bool) :
    tileKernel S M hcross a b =
      czKernel (a ⟨e.1, (hcross e he).1⟩) (b ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩) *
        tileKernel S (M.erase e) (crossErase S M hcross e)
          ((splitAt S ⟨e.1, (hcross e he).1⟩).symm
            (((splitAt S ⟨e.1, (hcross e he).1⟩) a).1, false))
          ((splitAt (complFinset S) ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩).symm
            (((splitAt (complFinset S) ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩) b).1,
              false)) := by
  rw [tileKernel_eq_czKernel_mul_erase S M hcross e he]
  congr 1
  refine tileKernel_eq_of_eq_on_edges S (M.erase e) (crossErase S M hcross e) a _ b _ ?_ ?_
  · intro i
    exact (splitAt_symm_fst_apply S ⟨e.1, (hcross e he).1⟩ a false
      (edgeRowFin_erase_val_ne S M hcross hmatch e he i)).symm
  · intro i
    exact (splitAt_symm_fst_apply (complFinset S)
      ⟨e.2, mem_complFilter.mpr (hcross e he).2⟩ b false
      (edgeColFin_erase_val_ne S M hcross hmatch e he i)).symm

/-! ## 5. The concrete one-edge strip on two qubits

A sanity instance: on `Fin 2` with the cut `{0}` and the single crossing edge `(0,1)`,
the tile has one factor, so it *is* the `CZ` kernel of that edge.  This is the base case
of the rank induction, and it also exercises the splitting statement of §3 in the
shortest possible instance (`M.erase e = ∅`). -/

/-- The concrete coordinate split on `S = {0,1} ⊆ Fin 2` at `x = 0`. -/
def twoQubitSplit :
    (↥({0, 1} : Finset (Fin 2)) → Bool) ≃ (↥({1} : Finset (Fin 2)) → Bool) × Bool :=
  splitAt {0, 1} ⟨0, by decide⟩

/-- The single-qubit cut `{0}` of the two-qubit register. -/
def oneQubitCut : Finset (Fin 2) := {0}

/-- The single crossing edge `(0, 1)` on two qubits. -/
def oneEdge : Finset (Fin 2 × Fin 2) := {(0, 1)}

/-- The edge `(0,1)` crosses the cut `{0} | {1}`. -/
lemma oneEdge_cross : ∀ e ∈ oneEdge, e.1 ∈ oneQubitCut ∧ e.2 ∉ oneQubitCut := by
  intro e he
  simp only [oneEdge, Finset.mem_singleton] at he
  subst he
  decide

/-- The single edge is a matching. -/
lemma oneEdge_matching : Matching oneEdge := by
  intro e he f hf _
  simp only [oneEdge, Finset.mem_singleton] at he hf
  rw [he, hf]

/-- **The single-edge strip**: on two qubits with one crossing edge, the tile is exactly
the `CZ` kernel of that edge. -/
theorem tileKernel_oneEdge (a : ↥oneQubitCut → Bool) (b : ComplIndex oneQubitCut → Bool) :
    tileKernel oneQubitCut oneEdge oneEdge_cross a b =
      czKernel (a ⟨0, by decide⟩) (b ⟨1, mem_complFilter.mpr (by decide)⟩) := by
  rw [tileKernel_eq_czKernel_mul_erase oneQubitCut oneEdge oneEdge_cross (0, 1) (by decide)]
  have hcard : (oneEdge.erase (0, 1)).card = 0 := by decide
  have hone : tileKernel oneQubitCut (oneEdge.erase (0, 1))
      (crossErase oneQubitCut oneEdge oneEdge_cross (0, 1)) a b = 1 := by
    unfold tileKernel
    exact @Fintype.prod_empty _ ℂ _ _ (by rw [hcard]; infer_instance) _
  rw [hone, mul_one]

/-- **The two-edge strip splits**: deleting the edge `(0,1)` from the two-edge matching of
`TileKronecker` leaves the `CZ` kernel of `(0,1)` times the tile of the remaining edge
`(2,3)`; iterating gives `H2 ⊗ H2` and hence rank `4`. -/
theorem tileKernel_twoEdge_split (a : ↥twoEdgeCut → Bool)
    (b : ComplIndex twoEdgeCut → Bool) :
    tileKernel twoEdgeCut twoEdgeMatching twoEdgeMatching_cross a b =
      czKernel (a ⟨0, by decide⟩) (b ⟨1, mem_complFilter.mpr (by decide)⟩) *
        tileKernel twoEdgeCut (twoEdgeMatching.erase (0, 1))
          (crossErase twoEdgeCut twoEdgeMatching twoEdgeMatching_cross (0, 1)) a b := by
  rw [tileKernel_eq_czKernel_mul_erase twoEdgeCut twoEdgeMatching twoEdgeMatching_cross
    (0, 1) (by decide)]

end
