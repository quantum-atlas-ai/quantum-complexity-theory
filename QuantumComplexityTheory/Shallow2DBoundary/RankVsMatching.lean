import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!

# shallow-2d formalization: `rank ≥ matching` is false (source P26-2.2)

the research draft, §2.2, proposition 2.2
(inventory row `P26-2.2`) records a **counterexample** to the naive hope

> the maximum matching of the bipartite graph `Γ[S, Sᶜ]` is a lower bound for
> `rank_{𝔽₂} Γ[S, Sᶜ]`,

i.e. to "route A" of the class-level bond lower bound: a matching only provides
one monomial in the determinant expansion, and over `𝔽₂` the remaining monomials
may cancel it. The source row exhibits a `4 × 4` open-boundary `V_alt` cut with
`|S| = |Sᶜ| = 8` whose cut matrix has `𝔽₂`-rank `6` while its bipartite graph has
a matching of size `7`.

Grid model. The `4 × 4` grid has vertices `Fin 16` indexed by `q = 4*w + h`
(`gx q = w`, `gy q = h`). Its `V_alt` edge set is: **all** horizontal edges
`(w,h)–(w+1,h)`, and the vertical edges `(w,h)–(w,h+1)` whose **lower** endpoint
has `w + h` even (`valtAdj`, `valtEdges`; `36` ordered pairs, i.e. `18`
undirected edges).

The cut. `S = {0, 1, 3, 5, 7, 8, 10, 13}` (`S_eq_explicit`), which in grid
coordinates is `{(0,0), (0,1), (0,3), (1,1), (1,3), (2,0), (2,2), (3,1)}`; its
complement is `{2, 4, 6, 9, 11, 12, 14, 15}`. The two index lists `sIdx`,
`tIdx : Fin 8 → Fin 16` enumerate `S` and `Sᶜ` (`image_tIdx`).

The cut matrix. `gammaGraph i j = 1` exactly when `(sIdx i, tIdx j)` is a `V_alt`
edge, so `gammaGraph` is the adjacency submatrix `Γ[S, Sᶜ]` reindexed by the two
enumeration lists; `gamma` is the same `8 × 8` matrix written out explicitly, and
`gamma_eq_gammaGraph` proves the two agree entrywise. `matEdges gamma` is the set
of its nonzero entries (the bipartite edge set, `13` edges), so that
`mem_matEdges_gamma` reads the matrix entry back as a grid adjacency.

Main results.

* `gamma_rank_le_six` : `rank gamma ≤ 6`, by exhibiting the factorization
  `gamma = gammaLeft * gammaRight` with `gammaRight` a `6 × 8` matrix;
* `gamma_rank_ge_six`, `gammaSub_rank` : `6 ≤ rank gamma`, via the `6 × 6`
  submatrix `gammaSub` (rows `0,2,3,4,5,6`, columns `0,1,2,3,4,5`), whose
  explicit inverse `gammaSubInv` satisfies `gammaSub * gammaSubInv = 1`;
* `gamma_rank` : `rank gamma = 6`;
* `sevenMatching`, `sevenMatching_isMatching`, `matching_card_le_seven`,
  `maxMatching_eq_seven` : the bipartite graph of `gamma` has maximum matching
  `7` — `7` at least by the explicit pairwise-disjoint edges
  `(0,1), (2,0), (3,2), (4,4), (5,5), (6,6), (7,3)`, and `7` at most because the
  seven nonzero rows (`vertexCover = univ.erase 1`) form a vertex cover;
* `rank_lt_matching`, `proposition_2_2` : `rank gamma = 6 < 7 = max matching`;
* `rank_ge_matching_false` : the universally quantified "matching ≤ rank" claim is
  **false**: it fails at `gamma` and `sevenMatching`.

Scope. This file formalizes the combinatorial and `𝔽₂`-linear content of
proposition 2.2 only. The source row supports the `7`-matching with a `7 × 7`
minor whose determinant is `2` over `ℤ` (hence `0` over `𝔽₂`); that integral
statement is not formalized, and the rank lower bound is instead obtained from a
`6 × 6` invertible submatrix. Nothing here mentions state amplitudes, the
state-level cut matrix `B_S`, the rank formula `rank B_S = 2^{ρ(S)}`, or the
class `V_alt` itself; see the README's unfinished-work list.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open Matrix

noncomputable section

/-! ### The `4 × 4` grid and the `V_alt` edge set -/

/-- The column index `w` of the grid vertex `q = 4 * w + h`. -/
def gx : Fin 16 → ℕ := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3]

/-- The row index `h` of the grid vertex `q = 4 * w + h`. -/
def gy : Fin 16 → ℕ := ![0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]

/-- The `V_alt` adjacency of the `4 × 4` open-boundary grid: every horizontal edge
`(w,h)–(w+1,h)` is present, and the vertical edge `(w,h)–(w,h+1)` is present
exactly when `w + h` is even at its lower endpoint `(w, min h h')`. -/
def valtAdj (u v : Fin 16) : Prop :=
  (gy u = gy v ∧ (gx u + 1 = gx v ∨ gx v + 1 = gx u)) ∨
    (gx u = gx v ∧ (gy u + 1 = gy v ∨ gy v + 1 = gy u) ∧
      (gx u + min (gy u) (gy v)) % 2 = 0)

instance valtAdjDecidable (u v : Fin 16) : Decidable (valtAdj u v) := by
  unfold valtAdj
  infer_instance

/-- The `V_alt` edge set, as a set of ordered pairs (both orientations listed). -/
def valtEdges : Finset (Fin 16 × Fin 16) :=
  Finset.univ.filter fun p => valtAdj p.1 p.2

/-- `V_alt` has `18` undirected edges: `12` horizontal and `6` vertical ones. -/
theorem valtEdges_card : valtEdges.card = 36 := by decide

/-! ### The cut `S` and the enumeration of the two sides -/

/-- The left side `S` of the cut, enumerated increasingly. -/
def sIdx : Fin 8 → Fin 16 := ![0, 1, 3, 5, 7, 8, 10, 13]

/-- The right side `Sᶜ` of the cut, enumerated increasingly. -/
def tIdx : Fin 8 → Fin 16 := ![2, 4, 6, 9, 11, 12, 14, 15]

/-- The cut `S = {0, 1, 3, 5, 7, 8, 10, 13}`. -/
def S : Finset (Fin 16) := Finset.univ.image sIdx

theorem S_eq_explicit : S = ({0, 1, 3, 5, 7, 8, 10, 13} : Finset (Fin 16)) := by
  decide

theorem card_S : S.card = 8 := by
  rw [S_eq_explicit]
  decide

/-- The right side really is the complement of `S`. -/
theorem image_tIdx : Finset.univ.image tIdx = Sᶜ := by
  decide

theorem sIdx_injective : Function.Injective sIdx := by
  decide

theorem tIdx_injective : Function.Injective tIdx := by
  decide

/-! ### The cut matrix `Γ[S, Sᶜ]` -/

/-- The cut matrix `Γ[S, Sᶜ]` read off the `V_alt` grid: its `(i,j)` entry is `1`
exactly when `(sIdx i, tIdx j)` is a `V_alt` edge. -/
def gammaGraph : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  fun i j => if valtAdj (sIdx i) (tIdx j) then 1 else 0

/-- The same cut matrix written out explicitly. -/
def gamma : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 1, 0, 1, 0, 1, 0, 0;
     0, 0, 1, 0, 1, 0, 1, 0;
     0, 0, 0, 1, 0, 0, 1, 0]

/-- **The explicit matrix is the grid cut matrix of `S`.** -/
theorem gamma_eq_gammaGraph : gamma = gammaGraph := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-! ### Nonzero entries and the bipartite edge set -/

/-- The bipartite graph of a matrix: its nonzero entries, as a set of row/column
pairs. -/
def matEdges (M : Matrix (Fin 8) (Fin 8) (ZMod 2)) : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter fun p => M p.1 p.2 ≠ 0

@[simp]
lemma mem_matEdges {M : Matrix (Fin 8) (Fin 8) (ZMod 2)} {p : Fin 8 × Fin 8} :
    p ∈ matEdges M ↔ M p.1 p.2 ≠ 0 := by
  simp [matEdges]

/-- An entry of `Γ[S, Sᶜ]` is nonzero exactly when the corresponding grid pair is a
`V_alt` edge crossing the cut. -/
theorem gamma_ne_zero_iff {i j : Fin 8} :
    gamma i j ≠ 0 ↔ valtAdj (sIdx i) (tIdx j) := by
  rw [gamma_eq_gammaGraph]
  by_cases h : valtAdj (sIdx i) (tIdx j)
  · simp [gammaGraph, h]
  · simp [gammaGraph, h]

/-- The edge set of the cut matrix is the grid edge set restricted to `S × Sᶜ`. -/
theorem mem_matEdges_gamma {i j : Fin 8} :
    (i, j) ∈ matEdges gamma ↔ valtAdj (sIdx i) (tIdx j) := by
  rw [mem_matEdges, gamma_ne_zero_iff]

/-- The bipartite edge set of `Γ[S, Sᶜ]` (`13` crossed edges: `8` horizontal and
`5` vertical). -/
def cutEdges : Finset (Fin 8 × Fin 8) := matEdges gamma

theorem cutEdges_card : cutEdges.card = 13 := by
  decide

/-- Row `1` of the cut matrix is identically zero: the vertex `1 = (0,1)` has no
`V_alt` neighbour outside `S`. -/
theorem gamma_row_one (j : Fin 8) : gamma 1 j = 0 := by
  fin_cases j <;> decide

theorem cutEdges_fst_ne_one {p : Fin 8 × Fin 8} (hp : p ∈ cutEdges) : p.1 ≠ 1 := by
  intro h
  exact (mem_matEdges.mp hp) (by rw [h]; exact gamma_row_one p.2)

/-- The seven nonzero rows of `Γ[S, Sᶜ]`, i.e. the vertex cover of size `7`. -/
def vertexCover : Finset (Fin 8) := Finset.univ.erase 1

theorem vertexCover_card : vertexCover.card = 7 := by
  decide

/-- Every edge of the cut graph is incident to one of the seven nonzero rows. -/
theorem cutEdges_cover {p : Fin 8 × Fin 8} (hp : p ∈ cutEdges) : p.1 ∈ vertexCover := by
  simp only [vertexCover, Finset.mem_erase, Finset.mem_univ, and_true]
  exact cutEdges_fst_ne_one hp

/-! ### Bipartite matchings of the cut graph -/

/-- A bipartite matching of the nonzero entries of `M`: a set of edges of the
bipartite graph with pairwise distinct left and right endpoints. -/
def IsMatching (M : Matrix (Fin 8) (Fin 8) (ZMod 2)) (N : Finset (Fin 8 × Fin 8)) : Prop :=
  N ⊆ matEdges M ∧ (N.image Prod.fst).card = N.card ∧ (N.image Prod.snd).card = N.card

/-- The `7` pairwise-disjoint crossing edges
`0↦4, 3↦2, 5↦6, 7↦11, 8↦12, 10↦14, 13↦9`, written as index pairs. -/
def sevenMatching : Finset (Fin 8 × Fin 8) :=
  {(0, 1), (2, 0), (3, 2), (4, 4), (5, 5), (6, 6), (7, 3)}

theorem sevenMatching_card : sevenMatching.card = 7 := by
  decide

/-- **There is a matching of size `7`.** -/
theorem sevenMatching_isMatching : IsMatching gamma sevenMatching := by
  refine ⟨?_, by decide, by decide⟩
  intro p hp
  simp only [sevenMatching, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **No matching has more than `7` edges**: the seven nonzero rows form a vertex
cover, and a matching uses distinct rows. -/
theorem matching_card_le_seven {N : Finset (Fin 8 × Fin 8)} (h : IsMatching gamma N) :
    N.card ≤ 7 := by
  have hsub : N.image Prod.fst ⊆ vertexCover := by
    intro x hx
    obtain ⟨p, hpN, rfl⟩ := Finset.mem_image.mp hx
    exact cutEdges_cover (h.1 hpN)
  calc N.card = (N.image Prod.fst).card := h.2.1.symm
    _ ≤ vertexCover.card := Finset.card_le_card hsub
    _ = 7 := vertexCover_card

/-- **The maximum matching of `Γ[S, Sᶜ]` is `7`.** -/
theorem maxMatching_eq_seven :
    (∃ N, IsMatching gamma N ∧ N.card = 7) ∧ ∀ N, IsMatching gamma N → N.card ≤ 7 :=
  ⟨⟨sevenMatching, sevenMatching_isMatching, sevenMatching_card⟩,
    fun _ => matching_card_le_seven⟩

/-! ### The `𝔽₂`-rank of the cut matrix -/

/-- The `6 × 6` submatrix of `gamma` on the rows `0,2,3,4,5,6` and the columns
`0,1,2,3,4,5`. -/
def gammaSub : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  gamma.submatrix ![0, 2, 3, 4, 5, 6] ![0, 1, 2, 3, 4, 5]

/-- An explicit inverse of `gammaSub`, so that `gammaSub * gammaSubInv = 1`. -/
def gammaSubInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  !![0, 1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 1;
     0, 0, 1, 1, 0, 1;
     0, 0, 0, 1, 0, 0;
     1, 0, 1, 1, 1, 1]

theorem gammaSub_mul_inv : gammaSub * gammaSubInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The submatrix is invertible, hence has rank `6`. -/
theorem gammaSub_rank : gammaSub.rank = 6 := by
  have hge : 6 ≤ gammaSub.rank := by
    have h := Matrix.rank_mul_le_left gammaSub gammaSubInv
    rw [gammaSub_mul_inv, Matrix.rank_one] at h
    simpa using h
  have hle : gammaSub.rank ≤ 6 := by
    calc gammaSub.rank ≤ Fintype.card (Fin 6) := Matrix.rank_le_card_height gammaSub
      _ = 6 := by simp
  omega

/-- **The rank is at least `6`**: the invertible `6 × 6` submatrix `gammaSub`
propagates its rank to `gamma`. -/
theorem gamma_rank_ge_six : 6 ≤ gamma.rank := by
  have h := Matrix.rank_submatrix_le gamma ![0, 2, 3, 4, 5, 6] ![0, 1, 2, 3, 4, 5]
  rw [show gamma.submatrix ![0, 2, 3, 4, 5, 6] ![0, 1, 2, 3, 4, 5] = gammaSub from rfl,
    gammaSub_rank] at h
  exact h

/-- The `8 × 6` matrix of the first six columns of `gamma`. -/
def gammaLeft : Matrix (Fin 8) (Fin 6) (ZMod 2) :=
  gamma.submatrix id ![0, 1, 2, 3, 4, 5]

/-- The `6 × 8` matrix expressing every column of `gamma` in the first six. -/
def gammaRight : Matrix (Fin 6) (Fin 8) (ZMod 2) :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 0, 1, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 1, 0]

theorem gamma_eq_left_mul_right : gamma = gammaLeft * gammaRight := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- **The rank is at most `6`**: `gamma` factors through a `6`-dimensional space. -/
theorem gamma_rank_le_six : gamma.rank ≤ 6 := by
  rw [gamma_eq_left_mul_right]
  calc (gammaLeft * gammaRight).rank ≤ gammaRight.rank := Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card (Fin 6) := Matrix.rank_le_card_height gammaRight
    _ = 6 := by simp

/-- **`rank_{𝔽₂} Γ[S, Sᶜ] = 6`.** -/
theorem gamma_rank : gamma.rank = 6 :=
  le_antisymm gamma_rank_le_six gamma_rank_ge_six

/-! ### `rank < matching` -/

/-- **The rank is strictly smaller than the maximum matching size.** -/
theorem rank_lt_matching : gamma.rank < 7 := by
  rw [gamma_rank]
  norm_num

/-- Proposition 2.2 in packaged form: rank `6`, a matching of size `7`, and no
larger matching. -/
theorem proposition_2_2 :
    gamma.rank = 6 ∧ (∃ N, IsMatching gamma N ∧ N.card = 7) ∧
      ∀ N, IsMatching gamma N → N.card ≤ 7 :=
  ⟨gamma_rank, maxMatching_eq_seven⟩

/-- **The universal "matching ≤ rank" bound is false.** The cut matrix `gamma` has
a `7`-edge matching while its `𝔽₂`-rank is only `6`; a matching certifies a single
monomial of the determinant expansion, and over `𝔽₂` the remaining monomials can
cancel it. -/
theorem rank_ge_matching_false :
    ¬ ∀ (M : Matrix (Fin 8) (Fin 8) (ZMod 2)) (N : Finset (Fin 8 × Fin 8)),
        IsMatching M N → N.card ≤ M.rank := by
  intro h
  have h7 := h gamma sevenMatching sevenMatching_isMatching
  rw [sevenMatching_card, gamma_rank] at h7
  omega

end

end QuantumComplexityTheory.Shallow2DBoundary
