import QuantumComplexityTheory.Shallow2DBoundary.CliffordTruncationB

/-!

# shallow-2d formalization: the column-pair constraint (P11.9) and the zero
threshold (C11.10) for the B family

Source: the research draft
propositions B3/B4 and corollary C11.10, inventory rows `P11.9` and `C11.10`.

`CliffordTruncation.lean` already proves that every connected component of the
B-family effective graph `G_eff = M2 ∪ M1` occupies at most two adjacent columns
(`compM1_col_dist_le_one`, `compM1Family_col_dist_le_one`) and that the entropy of
a block-product output distribution is additive over those components
(`CliffordTruncationB.regionEntropy_eq_sum_localMarg`). This file turns those two
facts into the **column-pair constraint** and its entropic consequence:

## 1. Column separation

* `colOf W H i` is the brickwork column `w` of the register site `i`
  (`i.val / H` for the row-major numbering of `DeltaStarGrid`);
* `colDist W H i j = |colOf i − colOf j|` and `colDist_le_gridDist` bounds it by
  the Chebyshev distance `gridDist`;
* `ColumnSeparated W H A C` says every pair `i ∈ A`, `j ∈ C` has `colDist ≥ 2`,
  i.e. `A` and `C` are separated by at least one intervening column;
* `singleColumn W H k` and `columnBand W H K` are the site sets sitting in one
  column, respectively in a set of columns; `columnSegment W H k l` is the
  contiguous column band `k … l`. `columnSeparated_singleColumn` and
  `columnSeparated_columnBand` discharge `ColumnSeparated` from the corresponding
  conditions on column indices.

## 2. The column-pair constraint (P11.9)

`not_same_block_of_columnSeparated_M1` is the contrapositive of B3: two sites at
column distance two or more cannot lie in a common `M1` block, and
`block_separated_of_columnSeparated_M1` upgrades this to sets: no block of
`compM1Family W H` meets both `A` and `C`. Feeding this separation to the
four-term cancellation of `CliffordTruncation.classicalCMI_eq_zero_of_block_additive`
gives

* `classicalCMI_eq_zero_of_columnSeparated_M1`: **`I_p(A : C | B) = 0` for every
  conditioner `B`** whenever `ColumnSeparated W H A C` (P11.9, conditioning form);
* `classicalMutualInfo_eq_zero_of_columnSeparated_M1`: the unconditional mutual
  information `I_p(A : C) = 0` (P11.9, the form written in the source document),
  from the same separation plus the normalization of `p`;
* `classicalCMI_eq_zero_of_circuit_columnSeparated_M1`: the same statement for the
  output distribution of a circuit whose gates stay inside the `M1` blocks, with
  no entropy hypothesis left — only the normalization of the output state.

## 3. The zero threshold (C11.10)

`dmaxM1 W H` records the B-family `D_max`, and `compM1Family_diam_le_dmaxM1`
proves that it bounds every block diameter (B3). Since `D_max = 1`, any two column
sets at `distInf (gridDist) ≥ 2` have zero CMI:

* `classicalCMI_eq_zero_of_distInf_gt_dmax_M1` is the pointwise form of C11.10;
* `classicalCMI_eq_zero_of_gridSeparated_M1` is the same statement with the
  threshold `1 < l` spelled as `2 ≤ gridDist`;
* `deltaStarGrid_eq_zero_of_gt_dmax_M1` is the aggregate `δ_*(l) = 0` for
  `l > D_max`, obtained from `CliffordTruncationB.deltaStarGrid_eq_zero_of_circuit_M1`
  by unfolding `dmaxM1`.

## Scope and honest gaps

Everything below is stated for the concrete `M1` (B-family) block family, matching
`CliffordTruncationB`; the `M2 ∪ M3` layout has no column-pair file of its own.
The non-entropic content ("`A` and `C` are independent") is delivered in the
entropic form `I_p(A : C) = 0`, not as the pointwise factorization
`marginal p (A ∪ C) a = F (a|_A) * G (a|_C)` of the marginal on `A ∪ C`; the
remaining gap is listed in the directory README. Theorems carrying the entropy
additivity hypothesis `hH` inherit it from
`CliffordTruncation.classicalCMI_eq_zero_of_block_additive`, exactly as in
`CliffordTruncation` and `CliffordTruncationB`.

Nothing here touches an inventory row beyond recording progress on `P11.9` and
`C11.10`; nothing here claims `P11.6`, `P11.8`, the shallow-2d problem as a whole
or the general-Clifford obstruction of P13 §4.3.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

/-! ### 1. Columns and column separation -/

/-- **The brickwork column of a register site.** For the row-major numbering
`gridIdx W H (w, h) = h + H * w` of `DeltaStarGrid`, the first coordinate of
`gridOf W H i` is the column `w = i.val / H` (not the row: `DeltaStarGrid` uses the
opposite naming in its comments, while `EffectiveGraph` and `CliffordTruncation`
call this coordinate the column). -/
def colOf (W H : ℕ) (i : Fin (W * H)) : ℕ := (gridOf W H i).1.val

/-- The column of a register site, as the quotient of its row-major number. -/
theorem colOf_eq_div (W H : ℕ) (i : Fin (W * H)) : colOf W H i = i.val / H :=
  gridOf_fst_val W H i

/-- **The column distance of two register sites.** -/
def colDist (W H : ℕ) (i j : Fin (W * H)) : ℕ :=
  Nat.dist (colOf W H i) (colOf W H j)

/-- The column distance is symmetric. -/
theorem colDist_comm (W H : ℕ) (i j : Fin (W * H)) :
    colDist W H i j = colDist W H j i :=
  Nat.dist_comm _ _

/-- **The column distance is bounded by the Chebyshev distance.** The Chebyshev
distance is the maximum of the column and row distances. -/
theorem colDist_le_gridDist (W H : ℕ) (i j : Fin (W * H)) :
    colDist W H i j ≤ gridDist W H i j := by
  unfold colDist colOf gridDist cheb
  exact le_max_left _ _

/-- **Two site sets are column-separated** when every pair of sites has column
distance at least two, i.e. at least one full column lies between them. This is the
"non-adjacent columns" relation of P11.9. -/
def ColumnSeparated (W H : ℕ) (A C : Finset (Fin (W * H))) : Prop :=
  ∀ i ∈ A, ∀ j ∈ C, 2 ≤ colDist W H i j

/-- **Two site sets are grid-separated** when every pair of sites is at Chebyshev
distance at least two. This is the `distInf ≥ 2` condition of C11.10. -/
def GridSeparated (W H : ℕ) (A C : Finset (Fin (W * H))) : Prop :=
  ∀ i ∈ A, ∀ j ∈ C, 2 ≤ gridDist W H i j

/-- Column separation follows from grid separation, since the column distance is at
most the Chebyshev distance. -/
theorem gridSeparated_of_columnSeparated {W H : ℕ} {A C : Finset (Fin (W * H))}
    (h : ColumnSeparated W H A C) : GridSeparated W H A C :=
  fun i hi j hj => (h i hi j hj).trans (colDist_le_gridDist W H i j)

/-- **The sites sitting in a single brickwork column.** -/
def singleColumn (W H : ℕ) (k : ℕ) : Finset (Fin (W * H)) :=
  Finset.univ.filter (fun i => colOf W H i = k)

/-- Membership in a single column, unfolded. -/
theorem mem_singleColumn {W H : ℕ} {k : ℕ} {i : Fin (W * H)} :
    i ∈ singleColumn W H k ↔ colOf W H i = k := by
  simp [singleColumn]

/-- **The sites sitting in a set of brickwork columns.** -/
def columnBand (W H : ℕ) (K : Finset ℕ) : Finset (Fin (W * H)) :=
  Finset.univ.filter (fun i => colOf W H i ∈ K)

/-- Membership in a column band, unfolded. -/
theorem mem_columnBand {W H : ℕ} {K : Finset ℕ} {i : Fin (W * H)} :
    i ∈ columnBand W H K ↔ colOf W H i ∈ K := by
  simp [columnBand]

/-- **A contiguous column segment** `k … l`: a column band indexed by `Finset.Icc`. -/
def columnSegment (W H : ℕ) (k l : ℕ) : Finset (Fin (W * H)) :=
  columnBand W H (Finset.Icc k l)

/-- **Single columns at distance at least two are column-separated.** -/
theorem columnSeparated_singleColumn {W H : ℕ} {k l : ℕ} (h : 2 ≤ Nat.dist k l) :
    ColumnSeparated W H (singleColumn W H k) (singleColumn W H l) := by
  intro i hi j hj
  rw [mem_singleColumn] at hi hj
  unfold colDist
  rw [hi, hj]
  exact h

/-- **Column bands with index sets at distance at least two are column-separated.** -/
theorem columnSeparated_columnBand {W H : ℕ} {K L : Finset ℕ}
    (h : ∀ k ∈ K, ∀ l ∈ L, 2 ≤ Nat.dist k l) :
    ColumnSeparated W H (columnBand W H K) (columnBand W H L) := by
  intro i hi j hj
  rw [mem_columnBand] at hi hj
  exact h _ hi _ hj

/-- **Adjacent column segments are not column-separated**, i.e. the criterion is
tight for the contiguous reading: columns `k … l` and `l + 1 … m` are separated
exactly when there is at least one unused column between them. -/
theorem columnSeparated_columnSegment {W H : ℕ} {k l k' l' : ℕ}
    (h : ∀ a ∈ Finset.Icc k l, ∀ b ∈ Finset.Icc k' l', 2 ≤ Nat.dist a b) :
    ColumnSeparated W H (columnSegment W H k l) (columnSegment W H k' l') :=
  columnSeparated_columnBand h

/-! ### 2. The column-pair constraint (P11.9) -/

/-- **Two sites at column distance two or more lie in different `M1` blocks.**
This is the contrapositive of B3 (`compM1Family_col_dist_le_one`): a block spans at
most two adjacent columns. -/
theorem not_same_block_of_colDist_ge_two_M1 {W H : ℕ} {i j : Fin (W * H)}
    (h : 2 ≤ colDist W H i j) {b : Finset (Fin (W * H))}
    (hb : b ∈ compM1Family W H) (hi : i ∈ b) (hj : j ∈ b) : False := by
  have hle : colDist W H i j ≤ 1 := compM1Family_col_dist_le_one hb hi hj
  omega

/-- **Two sites at Chebyshev distance two or more lie in different `M1` blocks.**
This is the contrapositive of the diameter bound `compM1Family_gridDist_le_one`,
and it covers the same-column / different-row-pair case that column separation does
not see. -/
theorem not_same_block_of_gridDist_ge_two_M1 {W H : ℕ} {i j : Fin (W * H)}
    (h : 2 ≤ gridDist W H i j) {b : Finset (Fin (W * H))}
    (hb : b ∈ compM1Family W H) (hi : i ∈ b) (hj : j ∈ b) : False := by
  have hle : gridDist W H i j ≤ 1 := compM1Family_gridDist_le_one hb hi hj
  omega

/-- **The column-pair constraint on blocks**: when `A` and `C` are column-separated,
no `M1` block meets both. This is the `hsep` hypothesis of
`classicalCMI_eq_zero_of_block_additive`, discharged geometrically. -/
theorem block_separated_of_columnSeparated_M1 {W H : ℕ}
    {A C : Finset (Fin (W * H))} (hsep : ColumnSeparated W H A C)
    {b : Finset (Fin (W * H))} (hb : b ∈ compM1Family W H) :
    (A ∩ b).Nonempty → C ∩ b = ∅ := by
  intro hne
  refine Finset.eq_empty_iff_forall_notMem.mpr (fun c hc => ?_)
  obtain ⟨a, ha⟩ := hne
  rw [Finset.mem_inter] at ha hc
  have h1 : colDist W H a c ≤ 1 := compM1Family_col_dist_le_one hb ha.2 hc.2
  have h2 : 2 ≤ colDist W H a c := hsep a ha.1 c hc.1
  omega

/-- **The grid-pair constraint on blocks**: when `A` and `C` are grid-separated, no
`M1` block meets both. -/
theorem block_separated_of_gridSeparated_M1 {W H : ℕ}
    {A C : Finset (Fin (W * H))} (hsep : GridSeparated W H A C)
    {b : Finset (Fin (W * H))} (hb : b ∈ compM1Family W H) :
    (A ∩ b).Nonempty → C ∩ b = ∅ := by
  intro hne
  refine Finset.eq_empty_iff_forall_notMem.mpr (fun c hc => ?_)
  obtain ⟨a, ha⟩ := hne
  rw [Finset.mem_inter] at ha hc
  have h1 : gridDist W H a c ≤ 1 := compM1Family_gridDist_le_one hb ha.2 hc.2
  have h2 : 2 ≤ gridDist W H a c := hsep a ha.1 c hc.1
  omega

/-- **P11.9, geometric form.** For column-separated `A` and `C`, the `M1` blocks
meeting `A` and the `M1` blocks meeting `C` are two disjoint subfamilies of
`compM1Family`: no component can serve both columns. -/
theorem blocks_meeting_disjoint_of_columnSeparated_M1 {W H : ℕ}
    {A C : Finset (Fin (W * H))} (hsep : ColumnSeparated W H A C) :
    Disjoint ((compM1Family W H).filter (fun b => (A ∩ b).Nonempty))
      ((compM1Family W H).filter (fun b => (C ∩ b).Nonempty)) := by
  rw [Finset.disjoint_left]
  intro b hbA hbC
  rw [Finset.mem_filter] at hbA hbC
  have hempty : C ∩ b = ∅ :=
    block_separated_of_columnSeparated_M1 hsep hbA.1 hbA.2
  rw [hempty] at hbC
  exact Finset.not_nonempty_empty hbC.2

/-- **P11.9 for two single columns, geometric form.** Two columns at index distance
at least two are served by disjoint sets of `M1` blocks. -/
theorem singleColumn_blocks_disjoint_M1 {W H : ℕ} {k l : ℕ} (h : 2 ≤ Nat.dist k l) :
    Disjoint ((compM1Family W H).filter
        (fun b => (singleColumn W H k ∩ b).Nonempty))
      ((compM1Family W H).filter
        (fun b => (singleColumn W H l ∩ b).Nonempty)) :=
  blocks_meeting_disjoint_of_columnSeparated_M1 (columnSeparated_singleColumn h)

/-- **P11.9, conditioning form.** If the region entropy is block-additive over the
B-family components `M2 ∪ M1` and `A`, `C` are column-separated, then
`I_p(A : C | B) = 0` **for every conditioner `B`**: no component meets both `A`
and `C`, so the four-term cancellation of `DELTA-VALT-P17.md` §3.2 applies. -/
theorem classicalCMI_eq_zero_of_columnSeparated_M1 {W H : ℕ} (p : Prob (W * H))
    (g : Finset (Fin (W * H)) → Finset (Fin (W * H)) → ℝ)
    (hH : ∀ S : Finset (Fin (W * H)),
      regionEntropy p S = ∑ b ∈ compM1Family W H, g b (S ∩ b))
    {A B C : Finset (Fin (W * H))} (hsep : ColumnSeparated W H A C) :
    classicalCMI p A B C = 0 :=
  classicalCMI_eq_zero_of_block_additive p (compM1Family W H) g hH
    (fun _ hb => block_separated_of_columnSeparated_M1 hsep hb)

/-- **P11.9 for grid-separated sets.** The same four-term cancellation, with the
Chebyshev distance in place of the column distance; this also covers pairs in one
column but different row pairs. -/
theorem classicalCMI_eq_zero_of_gridSeparated_M1 {W H : ℕ} (p : Prob (W * H))
    (g : Finset (Fin (W * H)) → Finset (Fin (W * H)) → ℝ)
    (hH : ∀ S : Finset (Fin (W * H)),
      regionEntropy p S = ∑ b ∈ compM1Family W H, g b (S ∩ b))
    {A B C : Finset (Fin (W * H))} (hsep : GridSeparated W H A C) :
    classicalCMI p A B C = 0 :=
  classicalCMI_eq_zero_of_block_additive p (compM1Family W H) g hH
    (fun _ hb => block_separated_of_gridSeparated_M1 hsep hb)

/-! ### 3. The mutual information `I_p(A : C)` -/

/-- **The (unconditional) classical mutual information** of two site sets:
`I_p(A : C) = H(A) + H(C) − H(A ∪ C)`. This is `classicalCMI p A ∅ C` up to the
entropy of the empty region; the two agree whenever `regionEntropy p ∅ = 0`
(`classicalCMI_empty_cond`). -/
def classicalMutualInfo {n : ℕ} (p : Prob n) (A C : Finset (Fin n)) : ℝ :=
  regionEntropy p A + regionEntropy p C - regionEntropy p (A ∪ C)

/-- **The CMI with an empty conditioner is the mutual information**, up to
`H(∅)`. -/
theorem classicalCMI_empty_cond {n : ℕ} (p : Prob n)
    (A C : Finset (Fin n)) :
    classicalCMI p A ∅ C = classicalMutualInfo p A C - regionEntropy p ∅ := by
  unfold classicalCMI classicalMutualInfo
  simp only [Finset.empty_union, Finset.union_empty]
  ring

/-- **Assignments on the complement of the empty set are bit strings.** -/
def complEmptyEquiv (n : ℕ) : ComplAssign (∅ : Finset (Fin n)) ≃ BitString n where
  toFun c := fun q => c ⟨q, by simp⟩
  invFun x := fun q => x q.1
  left_inv c := by
    funext q
    exact congrArg c (Subtype.ext rfl)
  right_inv x := by
    funext q
    rfl

/-- **The marginal on the empty region is the total mass.** There is exactly one
assignment on the empty site set, and gluing it with any complement assignment
gives the corresponding bit string. -/
theorem marginal_empty {n : ℕ} (p : Prob n)
    (a : ↥(∅ : Finset (Fin n)) → Bool) :
    marginal p (∅ : Finset (Fin n)) a = ∑ x : BitString n, p x := by
  classical
  unfold marginal
  have hglue : ∀ c : ComplAssign (∅ : Finset (Fin n)),
      glueBits (∅ : Finset (Fin n)) a c = complEmptyEquiv n c := by
    intro c
    funext q
    simp [glueBits, complEmptyEquiv]
  simp_rw [hglue]
  exact Fintype.sum_equiv (complEmptyEquiv n)
    (fun c => p (complEmptyEquiv n c)) (fun x => p x) (fun _ => rfl)

/-- **The entropy of the empty region vanishes for a normalized distribution.** -/
theorem regionEntropy_empty {n : ℕ} (p : Prob n)
    (hsum : ∑ x : BitString n, p x = 1) :
    regionEntropy p (∅ : Finset (Fin n)) = 0 := by
  have hm : marginal p (∅ : Finset (Fin n)) = fun _ => (1 : ℝ) := by
    funext a
    rw [marginal_empty p a, hsum]
  unfold regionEntropy
  rw [hm]
  unfold shannonEntropy
  simp

/-- **P11.9, mutual-information form.** For a normalized block-additive output
distribution and column-separated `A`, `C`, the mutual information vanishes:
`I_p(A : C) = 0`. -/
theorem classicalMutualInfo_eq_zero_of_columnSeparated_M1 {W H : ℕ}
    (p : Prob (W * H))
    (g : Finset (Fin (W * H)) → Finset (Fin (W * H)) → ℝ)
    (hH : ∀ S : Finset (Fin (W * H)),
      regionEntropy p S = ∑ b ∈ compM1Family W H, g b (S ∩ b))
    (hsum : ∑ x : BitString (W * H), p x = 1)
    {A C : Finset (Fin (W * H))} (hsep : ColumnSeparated W H A C) :
    classicalMutualInfo p A C = 0 := by
  have h := classicalCMI_eq_zero_of_columnSeparated_M1 p g hH (B := ∅) hsep
  rw [classicalCMI_empty_cond, regionEntropy_empty p hsum] at h
  linarith

/-- **P11.9 for two single columns.** Columns `k`, `l` at index distance at least
two have zero mutual information. -/
theorem singleColumn_mutualInfo_eq_zero_M1 {W H : ℕ} (p : Prob (W * H))
    (g : Finset (Fin (W * H)) → Finset (Fin (W * H)) → ℝ)
    (hH : ∀ S : Finset (Fin (W * H)),
      regionEntropy p S = ∑ b ∈ compM1Family W H, g b (S ∩ b))
    (hsum : ∑ x : BitString (W * H), p x = 1)
    {k l : ℕ} (hkl : 2 ≤ Nat.dist k l) :
    classicalMutualInfo p (singleColumn W H k) (singleColumn W H l) = 0 :=
  classicalMutualInfo_eq_zero_of_columnSeparated_M1 p g hH hsum
    (columnSeparated_singleColumn hkl)

/-- **P11.9 for two contiguous column segments.** -/
theorem columnSegment_mutualInfo_eq_zero_M1 {W H : ℕ} (p : Prob (W * H))
    (g : Finset (Fin (W * H)) → Finset (Fin (W * H)) → ℝ)
    (hH : ∀ S : Finset (Fin (W * H)),
      regionEntropy p S = ∑ b ∈ compM1Family W H, g b (S ∩ b))
    (hsum : ∑ x : BitString (W * H), p x = 1)
    {k l k' l' : ℕ}
    (h : ∀ a ∈ Finset.Icc k l, ∀ b ∈ Finset.Icc k' l', 2 ≤ Nat.dist a b) :
    classicalMutualInfo p (columnSegment W H k l) (columnSegment W H k' l') = 0 :=
  classicalMutualInfo_eq_zero_of_columnSeparated_M1 p g hH hsum
    (columnSeparated_columnSegment h)

/-! ### 4. The zero threshold (C11.10) -/

/-- **The B-family `D_max`**: every component of `G_eff = M2 ∪ M1` has Chebyshev
diameter at most one, so the maximal component diameter is `1`. The value is
recorded as a definition so that the statements of C11.10 read literally
`l > D_max`. -/
def dmaxM1 (_W _H : ℕ) : ℕ := 1

/-- **`D_max` bounds every `M1` block diameter.** -/
theorem compM1Family_diam_le_dmaxM1 {W H : ℕ} {b : Finset (Fin (W * H))}
    (hb : b ∈ compM1Family W H) {i j : Fin (W * H)} (hi : i ∈ b) (hj : j ∈ b) :
    gridDist W H i j ≤ dmaxM1 W H :=
  (compM1Family_gridDist_le_one hb hi hj).trans (by simp [dmaxM1])

/-- **C11.10, pointwise form.** If the minimal grid distance between `A` and `C`
exceeds `D_max`, then `I_p(A : C | B) = 0` for every conditioner `B`: a common
block would force the distance to be at most `D_max`. -/
theorem classicalCMI_eq_zero_of_distInf_gt_dmax_M1 {W H : ℕ} (p : Prob (W * H))
    (g : Finset (Fin (W * H)) → Finset (Fin (W * H)) → ℝ)
    (hH : ∀ S : Finset (Fin (W * H)),
      regionEntropy p S = ∑ b ∈ compM1Family W H, g b (S ∩ b))
    {A B C : Finset (Fin (W * H))}
    (hdist : dmaxM1 W H < distInf (gridDist W H) A C) :
    classicalCMI p A B C = 0 := by
  refine classicalCMI_eq_zero_of_block_additive p (compM1Family W H) g hH ?_
  intro b hb hne
  refine Finset.eq_empty_iff_forall_notMem.mpr (fun c hc => ?_)
  obtain ⟨a, ha⟩ := hne
  rw [Finset.mem_inter] at ha hc
  have h1 : gridDist W H a c ≤ dmaxM1 W H := compM1Family_diam_le_dmaxM1 hb ha.2 hc.2
  have h2 : dmaxM1 W H < gridDist W H a c :=
    lt_of_lt_of_le hdist (distInf_le (gridDist W H) ha.1 hc.1)
  omega

/-- **C11.10 with the threshold `2`.** Since `D_max = 1`, `distInf ≥ 2` is exactly
the hypothesis `l ≥ 2 > D_max`. -/
theorem classicalCMI_eq_zero_of_distInf_ge_two_M1 {W H : ℕ} (p : Prob (W * H))
    (g : Finset (Fin (W * H)) → Finset (Fin (W * H)) → ℝ)
    (hH : ∀ S : Finset (Fin (W * H)),
      regionEntropy p S = ∑ b ∈ compM1Family W H, g b (S ∩ b))
    {A B C : Finset (Fin (W * H))} (hdist : 2 ≤ distInf (gridDist W H) A C) :
    classicalCMI p A B C = 0 := by
  refine classicalCMI_eq_zero_of_distInf_gt_dmax_M1 p g hH ?_
  simp only [dmaxM1]
  omega

/-- **C11.10 for all candidate triples of `δ_*`.** If `2 ≤ distInf` then the CMI of
the candidate vanishes, so in particular the aggregate `δ_*` is zero once
`l ≥ 2`. The `l`-indexed aggregate statement is
`deltaStarGrid_eq_zero_of_gt_dmax_M1` below. -/
theorem classicalCMI_eq_zero_of_isDeltaCandidate_ge_two_M1 {W H : ℕ}
    (p : Prob (W * H))
    (g : Finset (Fin (W * H)) → Finset (Fin (W * H)) → ℝ)
    (hH : ∀ S : Finset (Fin (W * H)),
      regionEntropy p S = ∑ b ∈ compM1Family W H, g b (S ∩ b))
    {l : ℕ} (hl : 2 ≤ l) {A B C : Finset (Fin (W * H))}
    (hc : IsDeltaCandidate (gridDist W H) l A B C) :
    classicalCMI p A B C = 0 :=
  classicalCMI_eq_zero_of_distInf_ge_two_M1 p g hH (le_trans hl hc.2.2.2)

/-- **C11.10, aggregate form.** For a circuit whose gates stay inside the `M1`
blocks and whose output is normalized, `δ_*(l) = 0` once `l > D_max`. -/
theorem deltaStarGrid_eq_zero_of_gt_dmax_M1 {W H : ℕ} (K : Circuit (W * H))
    (hgate : CircuitWithinBlocks K (compM1Family W H))
    (hprob : ∑ x : BitString (W * H),
      genProb (applyCircuit K (allZeroState (W * H))) x = 1)
    {l : ℕ} (hl : dmaxM1 W H < l) :
    deltaStarGrid (outputDistribution (applyCircuit K (allZeroState (W * H)))) l = 0 := by
  have hl' : 1 < l := by simpa [dmaxM1] using hl
  exact deltaStarGrid_eq_zero_of_circuit_M1 K hgate hprob hl'

/-! ### 5. P11.9 for circuit outputs -/

/-- **P11.9 for the output distribution of a circuit.** If every gate of `K` stays
inside an `M1` block and the output state is normalized, then column-separated
`A`, `C` have `I_p(A : C | B) = 0` for every conditioner `B`.

This is the unconditional (in the entropic sense) form: the block additivity `hH`
is derived from the circuit through `EffectiveComponents.effectiveComponents_factorization`
and `CliffordTruncationB.exists_entropy_blockAdditive`, leaving only the
normalization of the output state, exactly as in
`CliffordTruncationB.deltaStarGrid_eq_zero_of_circuit_M1`. -/
theorem classicalCMI_eq_zero_of_circuit_columnSeparated_M1 {W H : ℕ}
    (K : Circuit (W * H))
    (hgate : CircuitWithinBlocks K (compM1Family W H))
    (hprob : ∑ x : BitString (W * H),
      genProb (applyCircuit K (allZeroState (W * H))) x = 1)
    {A B C : Finset (Fin (W * H))} (hsep : ColumnSeparated W H A C) :
    classicalCMI (outputDistribution (applyCircuit K (allZeroState (W * H)))) A B C = 0 := by
  obtain ⟨φ, hφ, -⟩ := effectiveComponents_factorization K (compM1Family W H)
    (compM1Family_pairwiseDisjoint W H) (compM1Family_biUnion W H) hgate
  have hprob' : ∑ x : BitString (W * H),
      genProb (blockProduct (compM1Family W H) φ) x = 1 := by
    rw [← hφ]
    exact hprob
  obtain ⟨f, hf, hfac⟩ := exists_normalized_factors (compM1Family_pairwiseDisjoint W H)
    (compM1Family_biUnion W H) φ hprob'
  obtain ⟨g, hg⟩ := exists_entropy_blockAdditive (compM1Family_pairwiseDisjoint W H)
    (compM1Family_biUnion W H) f hf
  have hzero := classicalCMI_eq_zero_of_columnSeparated_M1
    (fun x => ∏ A : ↥(compM1Family W H),
      f A (restrictBits (A : Finset (Fin (W * H))) x)) g hg
    (A := A) (B := B) (C := C) hsep
  rw [← hzero]
  refine congrArg (fun p => classicalCMI p A B C) ?_
  funext x
  change genProb (applyCircuit K (allZeroState (W * H))) x =
    ∏ A : ↥(compM1Family W H),
      f A (restrictBits (A : Finset (Fin (W * H))) x)
  rw [hφ, hfac x]

/-- **P11.9 for circuit outputs, mutual-information form**: column-separated single
columns have `I_p(A : C) = 0`. -/
theorem classicalMutualInfo_eq_zero_of_circuit_columnSeparated_M1 {W H : ℕ}
    (K : Circuit (W * H))
    (hgate : CircuitWithinBlocks K (compM1Family W H))
    (hprob : ∑ x : BitString (W * H),
      genProb (applyCircuit K (allZeroState (W * H))) x = 1)
    {A C : Finset (Fin (W * H))} (hsep : ColumnSeparated W H A C) :
    classicalMutualInfo (outputDistribution (applyCircuit K (allZeroState (W * H)))) A C = 0 := by
  obtain ⟨φ, hφ, -⟩ := effectiveComponents_factorization K (compM1Family W H)
    (compM1Family_pairwiseDisjoint W H) (compM1Family_biUnion W H) hgate
  have hprob' : ∑ x : BitString (W * H),
      genProb (blockProduct (compM1Family W H) φ) x = 1 := by
    rw [← hφ]
    exact hprob
  obtain ⟨f, hf, hfac⟩ := exists_normalized_factors (compM1Family_pairwiseDisjoint W H)
    (compM1Family_biUnion W H) φ hprob'
  obtain ⟨g, hg⟩ := exists_entropy_blockAdditive (compM1Family_pairwiseDisjoint W H)
    (compM1Family_biUnion W H) f hf
  have hsum : ∑ x : BitString (W * H), (∏ A : ↥(compM1Family W H),
      f A (restrictBits (A : Finset (Fin (W * H))) x)) = 1 := by
    rw [← hprob']
    exact Finset.sum_congr rfl (fun x _ => (hfac x).symm)
  have hzero := classicalMutualInfo_eq_zero_of_columnSeparated_M1
    (fun x => ∏ A : ↥(compM1Family W H),
      f A (restrictBits (A : Finset (Fin (W * H))) x)) g hg hsum hsep
  rw [← hzero]
  refine congrArg (fun p => classicalMutualInfo p A C) ?_
  funext x
  change genProb (applyCircuit K (allZeroState (W * H))) x =
    ∏ A : ↥(compM1Family W H),
      f A (restrictBits (A : Finset (Fin (W * H))) x)
  rw [hφ, hfac x]

end

end QuantumComplexityTheory.Shallow2DBoundary
