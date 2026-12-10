import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic
import QuantumComplexityTheory.Shallow2DBoundary.EffectiveGraph

/-!

# shallow-2d formalization: the straight column cut has `w_col = 1` and `k_S = 1`

Source: `AFFINE-HULL-GENERAL-P9.md` §3.2, proposition 3.1 (inventory row `P9.9`):
for a **straight column cut** `S_cut = {(w, h) | w ≤ c}` with `0 ≤ c < W - 1`, the
profile of every row-pair strip `R_j = {2j, 2j+1} × [W]` is a prefix of `1`s
followed by a suffix of `0`s, the column width is `w_col = 1`, and exactly one of
the three brickwork layers (`H_0`, `V`, `H_1`) contains a gate crossing the cut,
i.e. `k_S = 1` — the layer `H_0` when `c` is even and `H_1` when `c` is odd.

The grid is the rectangular `W × H` grid `GridV W H = Fin W × Fin H` of
`EffectiveGraph.lean`, and the three layers are its `hAdjM1` (`H_0`), `vAdj` (`V`)
and `hAdjM3` (`H_1`).

Objects:

* `columnCut W H c = {v | v.1.val ≤ c}` is the straight column cut;
* `stripColProfile S j w : R_j → Bool` is the column-`w` profile of `S` inside
  the strip `R_j`, `h ↦ [(w, h) ∈ S]`;
* `ProfileAllTrue` / `ProfileAllFalse` / `ProfileConstant` / `ProfileMixed`
  spell out "the profile is all `1`", "all `0`", "constant", and "neither all `1`
  nor all `0`";
* `ProfileStep S j w` says that the profiles of columns `w` and `w + 1` differ;
* `colWidth S j` is `w_col` of `S` inside `R_j`:
  `#{w | p_w` mixed`} + #{w | p_w ≠ p_{w+1}}`;
* `h0Crosses` / `vCrosses` / `h1Crosses` say that the corresponding layer
  contains a gate with exactly one endpoint in `S`, and `crossLayerCount S` is
  `k_S`, the number of the three layers that do.

Main results:

* `columnCut_profile_allTrue` / `columnCut_profile_allFalse` /
  `columnCut_profile_allTrue_iff` / `columnCut_profile_allFalse_iff`: the column
  profile of a strip is all `1` exactly on the columns `w < c + 1` and all `0`
  exactly on the columns `c < w`;
* `columnCut_profile_prefix` / `columnCut_profile_suffix`: the profile of a
  strip is an all-`1` prefix followed by an all-`0` suffix in the column order;
* `columnCut_colWidth`: `w_col = 1` for `c + 1 < W`;
* `h0Crosses_columnCut_iff` / `h1Crosses_columnCut_iff`: `H_0` crosses iff `c` is
  even, `H_1` crosses iff `c` is odd, and `V` never crosses
  (`not_vCrosses_columnCut`);
* `columnCut_crossLayerCount`: `k_S = 1` for `c + 1 < W`;
* `columnCut_last_eq_univ` / `columnCut_last_colWidth` /
  `columnCut_last_crossLayerCount`: the boundary case `c = W - 1`, where the cut
  is the whole grid and nothing crosses, gives `w_col = 0` and `k_S = 0`;
* `columnCut_profile` / `columnCut_last_profile`: the collected statements.

Scope. This file is purely combinatorial and graph-level: it records the
set-level strip profile, the counting quantity `w_col` and the layer count `k_S`
of a straight column cut. It does **not** formalize the rank-one cut-matrix
consequence, the constant-block decomposition or the `O(n)` decision procedure
of P9, and it does not claim inventory row `P9.9`, `T9.11`, P9 or the shallow-2d
question as complete. See `README.md`, phase 2ar.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

/-! ### The straight column cut -/

/-- The straight column cut `S_cut = {(w, h) | w ≤ c}` at column position `c`. -/
def columnCut (W H c : ℕ) : Finset (GridV W H) :=
  Finset.univ.filter (fun v : GridV W H => v.1.val ≤ c)

@[simp] lemma mem_columnCut {W H c : ℕ} {v : GridV W H} :
    v ∈ columnCut W H c ↔ v.1.val ≤ c := by
  simp [columnCut]

/-- The straight column cut is monotone in the cut position. -/
lemma columnCut_subset_columnCut {W H c c' : ℕ} (h : c ≤ c') :
    columnCut W H c ⊆ columnCut W H c' := by
  intro v hv
  rw [mem_columnCut] at hv ⊢
  omega

/-- A cut position at or beyond the last column cuts the whole grid. -/
lemma columnCut_eq_univ_of_le {W H c : ℕ} (h : W - 1 ≤ c) :
    columnCut W H c = Finset.univ := by
  ext v
  simp only [mem_columnCut, Finset.mem_univ, iff_true]
  have := v.1.isLt
  omega

/-- **Boundary case `c = W - 1`**: the cut is the whole grid. -/
lemma columnCut_last_eq_univ (W H : ℕ) : columnCut W H (W - 1) = Finset.univ :=
  columnCut_eq_univ_of_le le_rfl

/-! ### Column profiles of a strip -/

/-- The column-`w` profile of `S` inside the row-pair strip `R_j`:
`p_w : R_j → Bool`, `h ↦ [(w, h) ∈ S]`. -/
def stripColProfile {W H : ℕ} (S : Finset (GridV W H)) (j : ℕ) (w : Fin W) :
    (rows H j) → Bool :=
  fun h => decide ((w, h.1) ∈ S)

@[simp] lemma stripColProfile_apply {W H : ℕ} (S : Finset (GridV W H)) (j : ℕ)
    (w : Fin W) (h : rows H j) :
    stripColProfile S j w h = decide ((w, h.1) ∈ S) := rfl

/-- All entries of a Boolean profile are `true`. -/
abbrev ProfileAllTrue {α : Type*} (p : α → Bool) : Prop := ∀ a, p a = true

/-- All entries of a Boolean profile are `false`. -/
abbrev ProfileAllFalse {α : Type*} (p : α → Bool) : Prop := ∀ a, p a = false

/-- A profile is constant: all `true` or all `false`. -/
abbrev ProfileConstant {α : Type*} (p : α → Bool) : Prop :=
  ProfileAllTrue p ∨ ProfileAllFalse p

/-- A profile is mixed: neither all `true` nor all `false`. -/
abbrev ProfileMixed {α : Type*} (p : α → Bool) : Prop :=
  ¬ ProfileAllTrue p ∧ ¬ ProfileAllFalse p

lemma profileMixed_iff_not_constant {α : Type*} {p : α → Bool} :
    ProfileMixed p ↔ ¬ ProfileConstant p := by
  simp [ProfileMixed, ProfileConstant, not_or]

/-- The profiles of columns `w` and `w + 1` differ. -/
abbrev ProfileStep {W H : ℕ} (S : Finset (GridV W H)) (j : ℕ) (w : Fin W) : Prop :=
  ∃ h : Fin W, h.val = w.val + 1 ∧ stripColProfile S j w ≠ stripColProfile S j h

/-- `w_col` of `S` inside the strip `R_j`: the number of mixed columns plus the
number of column pairs whose profiles differ. -/
def colWidth {W H : ℕ} (S : Finset (GridV W H)) (j : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin W)).filter
      (fun w => ProfileMixed (stripColProfile S j w))).card
    + ((Finset.univ : Finset (Fin W)).filter
      (fun w => ProfileStep S j w)).card

/-! ### The profile of a straight column cut -/

/-- For `w ≤ c` the column profile is all `1`. -/
lemma columnCut_profile_allTrue {W H c j : ℕ} {w : Fin W} (hw : w.val ≤ c) :
    ProfileAllTrue (stripColProfile (columnCut W H c) j w) := by
  intro h
  simp [stripColProfile, columnCut, hw]

/-- For `c < w` the column profile is all `0`. -/
lemma columnCut_profile_allFalse {W H c j : ℕ} {w : Fin W} (hw : c < w.val) :
    ProfileAllFalse (stripColProfile (columnCut W H c) j w) := by
  intro h
  have hnc : ¬ w.val ≤ c := by omega
  simp [stripColProfile, columnCut, hnc]

/-- Every column profile of a straight column cut is constant. -/
lemma columnCut_profile_constant (W H c j : ℕ) (w : Fin W) :
    ProfileConstant (stripColProfile (columnCut W H c) j w) := by
  by_cases h : w.val ≤ c
  · exact Or.inl (columnCut_profile_allTrue h)
  · exact Or.inr (columnCut_profile_allFalse (by omega))

/-- The column profile is all `1` exactly on the cut side. -/
lemma columnCut_profile_allTrue_iff {W H c j : ℕ} {w : Fin W}
    (hj : (rows H j).Nonempty) :
    ProfileAllTrue (stripColProfile (columnCut W H c) j w) ↔ w.val ≤ c := by
  constructor
  · intro hall
    obtain ⟨h, hh⟩ := hj
    have h1 : stripColProfile (columnCut W H c) j w ⟨h, hh⟩ = true := hall ⟨h, hh⟩
    rw [stripColProfile_apply] at h1
    have h2 : (w, h) ∈ columnCut W H c := of_decide_eq_true h1
    rw [mem_columnCut] at h2
    simpa using h2
  · exact columnCut_profile_allTrue

/-- The column profile is all `0` exactly past the cut. -/
lemma columnCut_profile_allFalse_iff {W H c j : ℕ} {w : Fin W}
    (hj : (rows H j).Nonempty) :
    ProfileAllFalse (stripColProfile (columnCut W H c) j w) ↔ c < w.val := by
  constructor
  · intro hall
    obtain ⟨h, hh⟩ := hj
    have h1 : stripColProfile (columnCut W H c) j w ⟨h, hh⟩ = false := hall ⟨h, hh⟩
    rw [stripColProfile_apply] at h1
    have h2 : (w, h) ∉ columnCut W H c := of_decide_eq_false h1
    rw [mem_columnCut] at h2
    have : ¬ w.val ≤ c := by simpa using h2
    omega
  · exact columnCut_profile_allFalse

/-- **Prefix form**: if a later column is in `S`, so is every earlier column. -/
lemma columnCut_profile_prefix {W H c j : ℕ} {w w' : Fin W} (hww' : w.val ≤ w'.val)
    {h : rows H j}
    (hin : stripColProfile (columnCut W H c) j w' h = true) :
    stripColProfile (columnCut W H c) j w h = true := by
  rw [stripColProfile_apply] at hin ⊢
  have hmem : (w', h.1) ∈ columnCut W H c := of_decide_eq_true hin
  rw [mem_columnCut] at hmem
  have hle : w'.val ≤ c := by simpa using hmem
  simp [show w.val ≤ c by omega]

/-- **Suffix form**: if an earlier column is outside `S`, so is every later one. -/
lemma columnCut_profile_suffix {W H c j : ℕ} {w w' : Fin W} (hww' : w.val ≤ w'.val)
    {h : rows H j}
    (hout : stripColProfile (columnCut W H c) j w h = false) :
    stripColProfile (columnCut W H c) j w' h = false := by
  rw [stripColProfile_apply] at hout ⊢
  have hmem : (w, h.1) ∉ columnCut W H c := of_decide_eq_false hout
  rw [mem_columnCut] at hmem
  have hgt : c < w.val := by
    have : ¬ w.val ≤ c := by simpa using hmem
    omega
  simp [show ¬ w'.val ≤ c by omega]

/-! ### `w_col` of a straight column cut -/

/-- A profile change of a straight column cut can only happen at the cut column. -/
lemma eq_of_columnCut_profileStep {W H c j : ℕ} {w : Fin W}
    (hstep : ProfileStep (columnCut W H c) j w) : w.val = c := by
  obtain ⟨h, hh, hne⟩ := hstep
  by_contra hwc
  apply hne
  funext x
  by_cases hle : h.val ≤ c
  · have hle' : w.val ≤ c := by omega
    simp [stripColProfile, columnCut, hle, hle']
  · have hnc' : ¬ w.val ≤ c := by omega
    simp [stripColProfile, columnCut, hle, hnc']

/-- At the cut column the profile changes, provided the next column exists and
the strip is nonempty. -/
lemma columnCut_profileStep_of_eq {W H c j : ℕ} {w : Fin W} (hwc : w.val = c)
    (hcW : c + 1 < W) (hj : (rows H j).Nonempty) :
    ProfileStep (columnCut W H c) j w := by
  obtain ⟨x, hx⟩ := hj
  refine ⟨⟨c + 1, hcW⟩, by simp [hwc], ?_⟩
  intro heq
  have h1 : stripColProfile (columnCut W H c) j w ⟨x, hx⟩ = true := by
    have : w.val ≤ c := by omega
    simp [stripColProfile, columnCut, this]
  have h2 : stripColProfile (columnCut W H c) j ⟨c + 1, hcW⟩ ⟨x, hx⟩ = false := by
    have : ¬ (c + 1 ≤ c) := by omega
    simp [stripColProfile, columnCut, this]
  rw [heq] at h1
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- A profile change occurs exactly at the cut column. -/
lemma columnCut_profileStep_iff {W H c j : ℕ} {w : Fin W}
    (hcW : c + 1 < W) (hj : (rows H j).Nonempty) :
    ProfileStep (columnCut W H c) j w ↔ w.val = c :=
  ⟨eq_of_columnCut_profileStep, fun h => columnCut_profileStep_of_eq h hcW hj⟩

/-- No column of a straight column cut is mixed. -/
lemma columnCut_mixed_card (W H c j : ℕ) :
    ((Finset.univ : Finset (Fin W)).filter
        (fun w => ProfileMixed (stripColProfile (columnCut W H c) j w))).card = 0 := by
  rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨w, hw⟩
  rw [Finset.mem_filter] at hw
  exact (profileMixed_iff_not_constant.mp hw.2) (columnCut_profile_constant W H c j w)

/-- A straight column cut has exactly one profile change, at column `c`. -/
lemma columnCut_step_card {W H c j : ℕ} (hcW : c + 1 < W)
    (hj : (rows H j).Nonempty) :
    ((Finset.univ : Finset (Fin W)).filter
        (fun w => ProfileStep (columnCut W H c) j w)).card = 1 := by
  have hset : ((Finset.univ : Finset (Fin W)).filter
        (fun w => ProfileStep (columnCut W H c) j w)) = {(⟨c, by omega⟩ : Fin W)} := by
    ext w
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hstep⟩
      exact Fin.ext (eq_of_columnCut_profileStep hstep)
    · rintro rfl
      exact ⟨Finset.mem_univ _, columnCut_profileStep_of_eq rfl hcW hj⟩
  rw [hset, Finset.card_singleton]

/-- **P9.9, `w_col = 1`**: for a straight column cut with `c + 1 < W` and a
nonempty strip, the column width of every strip is `1`. -/
theorem columnCut_colWidth {W H c j : ℕ} (hcW : c + 1 < W)
    (hj : (rows H j).Nonempty) :
    colWidth (columnCut W H c) j = 1 := by
  unfold colWidth
  rw [columnCut_mixed_card, columnCut_step_card hcW hj]

/-! ### The three brickwork layers and `k_S` -/

/-- The layer `H_0` (the matching `M1`) contains a gate crossing `S`. -/
abbrev h0Crosses {W H : ℕ} (S : Finset (GridV W H)) : Prop :=
  ∃ u v : GridV W H, hAdjM1 u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S))

/-- The layer `V` (the matching `M2`) contains a gate crossing `S`. -/
abbrev vCrosses {W H : ℕ} (S : Finset (GridV W H)) : Prop :=
  ∃ u v : GridV W H, vAdj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S))

/-- The layer `H_1` (the matching `M3`) contains a gate crossing `S`. -/
abbrev h1Crosses {W H : ℕ} (S : Finset (GridV W H)) : Prop :=
  ∃ u v : GridV W H, hAdjM3 u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S))

/-- `k_S`: the number of the three layers `H_0`, `V`, `H_1` that contain at
least one gate crossing `S`. -/
def crossLayerCount {W H : ℕ} (S : Finset (GridV W H)) : ℕ :=
  (if h0Crosses S then 1 else 0) + (if vCrosses S then 1 else 0)
    + (if h1Crosses S then 1 else 0)

/-- The vertical layer `V` never crosses a straight column cut. -/
lemma not_vCrosses_columnCut (W H c : ℕ) : ¬ vCrosses (columnCut W H c) := by
  rintro ⟨u, v, hv, hcross | hcross⟩
  · rcases hcross with ⟨hu, hvS⟩
    apply hvS
    rw [mem_columnCut] at hu ⊢
    calc v.1.val = u.1.val := by rw [hv.1]
      _ ≤ c := hu
  · rcases hcross with ⟨hu, hvS⟩
    apply hu
    rw [mem_columnCut] at hvS ⊢
    calc u.1.val = v.1.val := by rw [hv.1]
      _ ≤ c := hvS

/-- Two naturals with the same half and distinct are consecutive. (Local copy of
`EffectiveGraph.div_two_eq_imp` kept private to this file's argument.) -/
private lemma consecutive_of_half_eq {a b : ℕ} (h : a / 2 = b / 2) (hne : a ≠ b) :
    a = b + 1 ∨ b = a + 1 := by
  have ha : 2 * (a / 2) + a % 2 = a := Nat.div_add_mod a 2
  have hb : 2 * (b / 2) + b % 2 = b := Nat.div_add_mod b 2
  have h1 : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h2 : b % 2 < 2 := Nat.mod_lt _ (by norm_num)
  omega

private lemma even_of_div_two_eq_succ_div_two {c : ℕ} (h : c / 2 = (c + 1) / 2) :
    c % 2 = 0 := by
  have h1 : 2 * (c / 2) + c % 2 = c := Nat.div_add_mod c 2
  have h2 : 2 * ((c + 1) / 2) + (c + 1) % 2 = c + 1 := Nat.div_add_mod (c + 1) 2
  have h3 : c % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h4 : (c + 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  omega

private lemma div_two_eq_succ_div_two_of_even {c : ℕ} (h : c % 2 = 0) :
    c / 2 = (c + 1) / 2 := by
  have h1 : 2 * (c / 2) + c % 2 = c := Nat.div_add_mod c 2
  have h2 : 2 * ((c + 1) / 2) + (c + 1) % 2 = c + 1 := Nat.div_add_mod (c + 1) 2
  have h3 : (c + 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  omega

private lemma odd_of_succ_div_two_eq_succ_succ_div_two {c : ℕ}
    (h : (c + 1) / 2 = (c + 2) / 2) : c % 2 = 1 := by
  have h1 : 2 * ((c + 1) / 2) + (c + 1) % 2 = c + 1 := Nat.div_add_mod (c + 1) 2
  have h2 : 2 * ((c + 2) / 2) + (c + 2) % 2 = c + 2 := Nat.div_add_mod (c + 2) 2
  have h3 : (c + 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h4 : (c + 2) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  omega

private lemma succ_div_two_eq_succ_succ_div_two_of_odd {c : ℕ} (h : c % 2 = 1) :
    (c + 1) / 2 = (c + 2) / 2 := by
  have h1 : 2 * ((c + 1) / 2) + (c + 1) % 2 = c + 1 := Nat.div_add_mod (c + 1) 2
  have h2 : 2 * ((c + 2) / 2) + (c + 2) % 2 = c + 2 := Nat.div_add_mod (c + 2) 2
  have h3 : (c + 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h4 : (c + 2) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  omega

/-- A one-row-per-quantity witness: if a crossing `M1` edge is cut at `c`, then
`c` is even. -/
private lemma even_of_hAdjM1_cross {W H c : ℕ} {u v : GridV W H}
    (hadj : hAdjM1 u v) (hu : u.1.val ≤ c) (hv : c < v.1.val) : c % 2 = 0 := by
  have hne : u.1.val ≠ v.1.val := fun h => hadj.2.2 (Fin.ext h)
  have hstep := consecutive_of_half_eq hadj.2.1 hne
  have hveq : v.1.val = u.1.val + 1 := by omega
  have hueq : u.1.val = c := by omega
  have hv' : v.1.val = c + 1 := by omega
  have hdiv : c / 2 = (c + 1) / 2 := by
    rw [← hv', ← hueq]
    exact hadj.2.1
  exact even_of_div_two_eq_succ_div_two hdiv

/-- A crossing `M3` edge implies an odd cut position. -/
private lemma odd_of_hAdjM3_cross {W H c : ℕ} {u v : GridV W H}
    (hadj : hAdjM3 u v) (hu : u.1.val ≤ c) (hv : c < v.1.val) : c % 2 = 1 := by
  have hne : u.1.val + 1 ≠ v.1.val + 1 := by
    intro h
    exact hadj.2.2 (Fin.ext (by omega))
  have hstep := consecutive_of_half_eq hadj.2.1 hne
  have hveq : v.1.val = u.1.val + 1 := by omega
  have hueq : u.1.val = c := by omega
  have hv' : v.1.val + 1 = c + 2 := by omega
  have hdiv : (c + 1) / 2 = (c + 2) / 2 := by
    rw [← hv', ← hueq]
    exact hadj.2.1
  exact odd_of_succ_div_two_eq_succ_succ_div_two hdiv

/-- **`H_0` crosses a straight column cut exactly when `c` is even.** -/
theorem h0Crosses_columnCut_iff {W H c : ℕ} (hcW : c + 1 < W) (hH : 0 < H) :
    h0Crosses (columnCut W H c) ↔ c % 2 = 0 := by
  constructor
  · rintro ⟨u, v, hadj, hcross | hcross⟩
    · rcases hcross with ⟨hu, hv⟩
      rw [mem_columnCut] at hu
      have hv' : c < v.1.val := by
        by_contra h
        exact hv (by rw [mem_columnCut]; omega)
      exact even_of_hAdjM1_cross hadj hu hv'
    · rcases hcross with ⟨hu, hv⟩
      rw [mem_columnCut] at hv
      have hu' : c < u.1.val := by
        by_contra h
        exact hu (by rw [mem_columnCut]; omega)
      have hadj' := hAdjM1_symm hadj
      exact even_of_hAdjM1_cross hadj' hv hu'
  · intro hc
    have hcol : c < W := by omega
    refine ⟨(⟨c, hcol⟩, ⟨0, hH⟩), (⟨c + 1, hcW⟩, ⟨0, hH⟩), ?_, Or.inl ⟨?_, ?_⟩⟩
    · refine ⟨rfl, div_two_eq_succ_div_two_of_even hc, ?_⟩
      intro h
      have := congrArg Fin.val h
      simp only at this
      omega
    · rw [mem_columnCut]
    · rw [mem_columnCut]; simp

/-- **`H_1` crosses a straight column cut exactly when `c` is odd.** -/
theorem h1Crosses_columnCut_iff {W H c : ℕ} (hcW : c + 1 < W) (hH : 0 < H) :
    h1Crosses (columnCut W H c) ↔ c % 2 = 1 := by
  constructor
  · rintro ⟨u, v, hadj, hcross | hcross⟩
    · rcases hcross with ⟨hu, hv⟩
      rw [mem_columnCut] at hu
      have hv' : c < v.1.val := by
        by_contra h
        exact hv (by rw [mem_columnCut]; omega)
      exact odd_of_hAdjM3_cross hadj hu hv'
    · rcases hcross with ⟨hu, hv⟩
      rw [mem_columnCut] at hv
      have hu' : c < u.1.val := by
        by_contra h
        exact hu (by rw [mem_columnCut]; omega)
      have hadj' := hAdjM3_symm hadj
      exact odd_of_hAdjM3_cross hadj' hv hu'
  · intro hc
    have hcol : c < W := by omega
    refine ⟨(⟨c, hcol⟩, ⟨0, hH⟩), (⟨c + 1, hcW⟩, ⟨0, hH⟩), ?_, Or.inl ⟨?_, ?_⟩⟩
    · refine ⟨rfl, succ_div_two_eq_succ_succ_div_two_of_odd hc, ?_⟩
      intro h
      have := congrArg Fin.val h
      simp only at this
      omega
    · rw [mem_columnCut]
    · rw [mem_columnCut]; simp

/-- **P9.9, `k_S = 1`**: a straight column cut with `c + 1 < W` is crossed by
exactly one of the three layers. -/
theorem columnCut_crossLayerCount {W H c : ℕ} (hcW : c + 1 < W) (hH : 0 < H) :
    crossLayerCount (columnCut W H c) = 1 := by
  have hv : ¬ vCrosses (columnCut W H c) := not_vCrosses_columnCut W H c
  have hpar : c % 2 = 0 ∨ c % 2 = 1 := by
    have := Nat.mod_lt c (by norm_num : 0 < 2)
    omega
  unfold crossLayerCount
  rw [ite_eq_right hv]
  rcases hpar with h | h
  · have h0 : h0Crosses (columnCut W H c) := (h0Crosses_columnCut_iff hcW hH).mpr h
    have h1 : ¬ h1Crosses (columnCut W H c) := by
      intro hc1
      have := (h1Crosses_columnCut_iff hcW hH).mp hc1
      omega
    rw [ite_eq_left h0, ite_eq_right h1]
  · have h0 : ¬ h0Crosses (columnCut W H c) := by
      intro hc0
      have := (h0Crosses_columnCut_iff hcW hH).mp hc0
      omega
    have h1 : h1Crosses (columnCut W H c) := (h1Crosses_columnCut_iff hcW hH).mpr h
    rw [ite_eq_right h0, ite_eq_left h1]

/-! ### Boundary case `c = W - 1`: nothing is cut -/

/-- In the boundary cut `c = W - 1` every column profile is all `1`. -/
lemma columnCut_last_profile_allTrue (W H j : ℕ) (w : Fin W) :
    ProfileAllTrue (stripColProfile (columnCut W H (W - 1)) j w) := by
  intro h
  have hw : w.val ≤ W - 1 := by
    have := w.isLt
    omega
  simp [stripColProfile, columnCut, hw]

/-- In the boundary cut `c = W - 1` no profile changes. -/
lemma columnCut_last_profileStep_false (W H j : ℕ) (w : Fin W) :
    ¬ ProfileStep (columnCut W H (W - 1)) j w := by
  rintro ⟨v, -, hne⟩
  apply hne
  funext x
  have hw : w.val ≤ W - 1 := by
    have := w.isLt
    omega
  have hv : v.val ≤ W - 1 := by
    have := v.isLt
    omega
  simp [stripColProfile, columnCut, hw, hv]

/-- **Boundary `c = W - 1`, `w_col = 0`.** -/
theorem columnCut_last_colWidth (W H j : ℕ) :
    colWidth (columnCut W H (W - 1)) j = 0 := by
  classical
  unfold colWidth
  have hm : ((Finset.univ : Finset (Fin W)).filter
      (fun w => ProfileMixed (stripColProfile (columnCut W H (W - 1)) j w))).card = 0 := by
    rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
    rintro ⟨w, hw⟩
    rw [Finset.mem_filter] at hw
    exact (profileMixed_iff_not_constant.mp hw.2)
      (Or.inl (columnCut_last_profile_allTrue W H j w))
  have hs : ((Finset.univ : Finset (Fin W)).filter
      (fun w => ProfileStep (columnCut W H (W - 1)) j w)).card = 0 := by
    rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
    rintro ⟨w, hw⟩
    rw [Finset.mem_filter] at hw
    exact columnCut_last_profileStep_false W H j w hw.2
  rw [hm, hs]

/-- No layer crosses the whole-grid cut. -/
lemma not_h0Crosses_of_eq_univ {W H : ℕ} {S : Finset (GridV W H)}
    (hS : S = Finset.univ) : ¬ h0Crosses S := by
  rintro ⟨u, v, -, hcross | hcross⟩
  · exact hcross.2 (hS ▸ Finset.mem_univ v)
  · exact hcross.1 (hS ▸ Finset.mem_univ u)

lemma not_vCrosses_of_eq_univ {W H : ℕ} {S : Finset (GridV W H)}
    (hS : S = Finset.univ) : ¬ vCrosses S := by
  rintro ⟨u, v, -, hcross | hcross⟩
  · exact hcross.2 (hS ▸ Finset.mem_univ v)
  · exact hcross.1 (hS ▸ Finset.mem_univ u)

lemma not_h1Crosses_of_eq_univ {W H : ℕ} {S : Finset (GridV W H)}
    (hS : S = Finset.univ) : ¬ h1Crosses S := by
  rintro ⟨u, v, -, hcross | hcross⟩
  · exact hcross.2 (hS ▸ Finset.mem_univ v)
  · exact hcross.1 (hS ▸ Finset.mem_univ u)

/-- **Boundary `c = W - 1`, `k_S = 0`.** -/
theorem columnCut_last_crossLayerCount (W H : ℕ) :
    crossLayerCount (columnCut W H (W - 1)) = 0 := by
  have hS := columnCut_last_eq_univ W H
  unfold crossLayerCount
  rw [ite_eq_right (not_h0Crosses_of_eq_univ hS), ite_eq_right (not_vCrosses_of_eq_univ hS),
    ite_eq_right (not_h1Crosses_of_eq_univ hS)]

/-! ### Collected statements -/

/-- **P9.9 (column cut, `0 ≤ c < W - 1`)**: every strip profile of a straight
column cut is an all-`1` prefix followed by an all-`0` suffix, `w_col = 1` and
`k_S = 1`; the crossing layer is `H_0` for even `c` and `H_1` for odd `c`. -/
theorem columnCut_profile {W H c j : ℕ} (hcW : c + 1 < W) (hH : 0 < H)
    (hj : (rows H j).Nonempty) :
    (∀ w : Fin W, ProfileConstant (stripColProfile (columnCut W H c) j w)) ∧
    (∀ w w' : Fin W, w.val ≤ w'.val → ∀ h : rows H j,
      stripColProfile (columnCut W H c) j w' h = true →
      stripColProfile (columnCut W H c) j w h = true) ∧
    colWidth (columnCut W H c) j = 1 ∧
    crossLayerCount (columnCut W H c) = 1 :=
  ⟨fun w => columnCut_profile_constant W H c j w,
    fun _ _ hww' _ hin => columnCut_profile_prefix hww' hin,
    columnCut_colWidth hcW hj, columnCut_crossLayerCount hcW hH⟩

/-- **P9.9 boundary case `c = W - 1`**: the cut covers the whole grid, every
strip profile is all `1`, `w_col = 0` and `k_S = 0`. -/
theorem columnCut_last_profile (W H j : ℕ) :
    (∀ w : Fin W, ProfileAllTrue (stripColProfile (columnCut W H (W - 1)) j w)) ∧
    colWidth (columnCut W H (W - 1)) j = 0 ∧
    crossLayerCount (columnCut W H (W - 1)) = 0 :=
  ⟨columnCut_last_profile_allTrue W H j, columnCut_last_colWidth W H j,
    columnCut_last_crossLayerCount W H⟩

end QuantumComplexityTheory.Shallow2DBoundary
