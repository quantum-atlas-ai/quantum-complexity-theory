import QuantumComplexityTheory.Shallow2DBoundary.SupportStabilizer
import Mathlib.LinearAlgebra.Span.Defs

/-!

# C9.2: the rank-one criterion is blockwise

Source: the research draft §3.3
(also `PAPER-STRUCTURED-v20.md` §9.16.2), inventory row `C9.2`.

Fix a partition of the `H` boundary coordinates into pairwise disjoint blocks
(`BlockPartition`). For each block `j` let `WA j`, `WB j` be `𝔽₂`-submodules of
`F2Vec H = Fin H → ZMod 2` whose vectors are supported inside the block `j`, and
let `WA_total = ⨆ j ∈ P, WA j` (written `P.blocks.sup WA`) and `WB_total`
likewise. Then

* `orth_total_iff`: `∀ d ∈ WA_total, ∀ e ∈ WB_total, dot d e = 0` holds **iff**
  it holds blockwise, `∀ j ∈ P.blocks, ∀ d ∈ WA j, ∀ e ∈ WB j, dot d e = 0`;
* `beta_total_iff`: the same statement for the `CPhase` phase form
  `betaForm θ d e = ∑ h, θ h * d h * e h`, with arbitrary real angles
  `θ : Fin H → ℝ`.

Both are instances of one statement for a general bilinear form
`form ℓ θ d e = ∑ h, θ h * ℓ (d h) * ℓ (e h)`, where `ℓ : ZMod 2 → R` is any
lift of the `𝔽₂` coefficients into a commutative semiring `R` with `ℓ 0 = 0`
(for `dot`, `R = ZMod 2` and `ℓ = id`; for `betaForm`, `R = ℝ` and
`ℓ = bitLift`). No additivity of `ℓ` is needed.

The proof does not expand the cross terms. It uses the decomposition
`d = ∑ j ∈ P, f j` of a vector of the total direct sum into block-supported
pieces (`exists_block_decomp`), observes that at a coordinate `h ∈ j` only the
`j`-th piece contributes (`value_eq_block`), and splits the defining sum over
the blocks (`BlockPartition.sum_blocks`). The cross terms therefore vanish
without ever being written down, which also covers the `CPhase` case where the
form is **not** linear over `𝔽₂` in its arguments.

What this file does **not** do: it does not prove `W_A = ⨁ j, W_{A,j}` itself
(that is the block decomposition `T9.1`), does not construct `W_A` from a
marginal distribution or a circuit, and does not formalize the decision
algorithm `T9.3` or the general BOUNDARY-AFFINE-HULL problem. See `README.md`
for the exact boundary.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open Finset

variable {H : ℕ}

/-! ## 1. Block partitions of the boundary coordinates -/

/-- A partition of the `H` boundary coordinates into finitely many pairwise
disjoint blocks covering every coordinate. The blocks are the blocks of a
cut-induced light-cone decomposition `T9.1`. -/
structure BlockPartition (H : ℕ) where
  /-- The blocks of the partition. -/
  blocks : Finset (Finset (Fin H))
  /-- Distinct blocks are disjoint. -/
  disjoint : ∀ a ∈ blocks, ∀ b ∈ blocks, a ≠ b → Disjoint a b
  /-- Every coordinate lies in some block. -/
  cover : ∀ h : Fin H, ∃ a ∈ blocks, h ∈ a

namespace BlockPartition

variable (P : BlockPartition H)

/-- A coordinate determines its block: two blocks containing `h` coincide. -/
lemma eq_of_mem {h : Fin H} {a b : Finset (Fin H)}
    (ha : a ∈ P.blocks) (hb : b ∈ P.blocks) (hha : h ∈ a) (hhb : h ∈ b) :
    a = b := by
  by_contra hne
  have hd := P.disjoint a ha b hb hne
  exact (Finset.disjoint_left.mp hd) hha hhb

/-- The blocks cover all coordinates. -/
lemma biUnion_eq_univ : P.blocks.biUnion id = univ := by
  ext h
  simp only [mem_biUnion, mem_univ, iff_true]
  exact P.cover h

/-- **Splitting a sum over the coordinates into the blocks.** A sum over all
coordinates equals the sum over the blocks of the sums over each block. -/
lemma sum_blocks {M : Type*} [AddCommMonoid M] (f : Fin H → M) :
    ∑ a ∈ P.blocks, ∑ h ∈ a, f h = ∑ h, f h := by
  have h := Finset.sum_biUnion (s := P.blocks) (t := id) (f := f)
    (fun a ha b hb hne => P.disjoint a ha b hb hne)
  rw [P.biUnion_eq_univ] at h
  exact h.symm

end BlockPartition

/-! ## 2. Support of a vector in a block -/

/-- A vector of `𝔽₂^H` is supported in the coordinate set `a`: it vanishes
outside `a`. -/
def SupportedIn (x : F2Vec H) (a : Finset (Fin H)) : Prop :=
  ∀ h, h ∉ a → x h = 0

/-- A submodule of `𝔽₂^H` is supported in `a` when all of its vectors are. -/
def SupportedSubmodule (W : Submodule (ZMod 2) (F2Vec H)) (a : Finset (Fin H)) :
    Prop :=
  ∀ x ∈ W, SupportedIn x a

lemma SupportedSubmodule.mono {W : Submodule (ZMod 2) (F2Vec H)}
    {a b : Finset (Fin H)} (hs : SupportedSubmodule W a) (hab : a ⊆ b) :
    SupportedSubmodule W b :=
  fun x hx _ hh => hs x hx _ (fun hha => hh (hab hha))

/-! ## 3. Decomposing a vector of a finite supremum -/

/-- **Decomposition into block-supported pieces.** A vector in the supremum
`⨆ j ∈ s, W j` of finitely many block-supported submodules is a pointwise sum
of vectors `f j ∈ W j`. -/
theorem exists_block_decomp :
    ∀ (s : Finset (Finset (Fin H)))
      (W : Finset (Fin H) → Submodule (ZMod 2) (F2Vec H)),
      (∀ j ∈ s, SupportedSubmodule (W j) j) →
      ∀ d : F2Vec H, d ∈ s.sup W →
      ∃ f : Finset (Fin H) → F2Vec H,
        (∀ j ∈ s, f j ∈ W j) ∧ ∀ h, d h = ∑ j ∈ s, f j h := by
  intro s
  induction s using Finset.induction with
  | empty =>
      intro W _ d hd
      refine ⟨fun _ => 0, by simp, fun h => ?_⟩
      have hd0 : d = 0 := by simpa using hd
      simp [hd0]
  | insert a t ha ih =>
      intro W hW d hd
      rw [Finset.sup_insert] at hd
      obtain ⟨y, hy, z, hz, hxz⟩ := Submodule.mem_sup.mp hd
      obtain ⟨g, hg, hgz⟩ :=
        ih W (fun j hj => hW j (mem_insert_of_mem hj)) z hz
      refine ⟨fun j => if j = a then y else g j, ?_, ?_⟩
      · intro j hj
        by_cases hja : j = a
        · simp [hja]; exact hy
        · simp [hja]; exact hg j (mem_of_mem_insert_of_ne hj hja)
      · intro h
        have hstep : ∀ j ∈ t, (if j = a then y else g j) h = g j h := by
          intro j hj
          have hja : j ≠ a := fun h' => ha (h' ▸ hj)
          simp [hja]
        calc d h = (y + z) h := by rw [hxz]
          _ = y h + z h := rfl
          _ = y h + ∑ j ∈ t, g j h := by rw [hgz h]
          _ = ∑ j ∈ insert a t, (if j = a then y else g j) h := by
                rw [Finset.sum_insert ha, Finset.sum_congr rfl hstep]
                simp

/-! ## 4. The value at a coordinate is given by the piece of its block -/

/-- **Only the piece of the block containing `h` contributes at `h`.** -/
theorem value_eq_block
    (s : Finset (Finset (Fin H)))
    (W : Finset (Fin H) → Submodule (ZMod 2) (F2Vec H))
    (hW : ∀ j ∈ s, SupportedSubmodule (W j) j)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint a b)
    {d : F2Vec H} (hd : d ∈ s.sup W) {a : Finset (Fin H)} (ha : a ∈ s)
    {h : Fin H} (hha : h ∈ a) :
    ∃ f : Finset (Fin H) → F2Vec H, (∀ j ∈ s, f j ∈ W j) ∧ d h = f a h := by
  obtain ⟨f, hf, hdf⟩ := exists_block_decomp s W hW d hd
  refine ⟨f, hf, ?_⟩
  rw [hdf h]
  refine Finset.sum_eq_single a ?_ ?_
  · intro b hb hba
    have hnot : h ∉ b := by
      intro hhb
      have hd0 := hdisj a ha b hb (fun hEq => hba hEq.symm)
      exact (Finset.disjoint_left.mp hd0) hha hhb
    exact hW b hb (f b) (hf b hb) h hnot
  · intro hna
    exact absurd ha hna

/-! ## 5. The general bilinear form and its blockwise splitting -/

/-- The bilinear form `∑ h, θ h * ℓ (d h) * ℓ (e h)`. The map
`ℓ : ZMod 2 → R` lifts `𝔽₂` coefficients into the value ring; only `ℓ 0 = 0` is
used, so that zero coordinates contribute nothing. -/
def form {R : Type*} [CommSemiring R] (ℓ : ZMod 2 → R) (θ : Fin H → R)
    (d e : F2Vec H) : R :=
  ∑ h, θ h * ℓ (d h) * ℓ (e h)

/-- **The form of two total vectors is the sum of the blockwise forms.** There
are block-supported decompositions `d = ∑ j, f j`, `e = ∑ j, g j` for which the
form of `(d, e)` is the sum over the blocks of the forms of `(f a, g a)`. -/
theorem form_eq_sum_blocks {R : Type*} [CommSemiring R]
    (P : BlockPartition H) (ℓ : ZMod 2 → R) (hℓ : ℓ 0 = 0) (θ : Fin H → R)
    (WA WB : Finset (Fin H) → Submodule (ZMod 2) (F2Vec H))
    (hA : ∀ j ∈ P.blocks, SupportedSubmodule (WA j) j)
    (hB : ∀ j ∈ P.blocks, SupportedSubmodule (WB j) j)
    {d e : F2Vec H} (hd : d ∈ P.blocks.sup WA) (he : e ∈ P.blocks.sup WB) :
    ∃ f g : Finset (Fin H) → F2Vec H,
      (∀ j ∈ P.blocks, f j ∈ WA j) ∧ (∀ j ∈ P.blocks, g j ∈ WB j) ∧
        form ℓ θ d e = ∑ a ∈ P.blocks, form ℓ θ (f a) (g a) := by
  obtain ⟨f, hf, hdf⟩ := exists_block_decomp P.blocks WA hA d hd
  obtain ⟨g, hg, heg⟩ := exists_block_decomp P.blocks WB hB e he
  refine ⟨f, g, hf, hg, ?_⟩
  -- `d` and `e` agree with the piece of the block containing the coordinate.
  have hvalA : ∀ a ∈ P.blocks, ∀ h ∈ a, d h = f a h := by
    intro a ha h hha
    rw [hdf h]
    refine Finset.sum_eq_single a ?_ ?_
    · intro b hb hba
      have hnot : h ∉ b := by
        intro hhb
        have hd0 := P.disjoint a ha b hb (fun hEq => hba hEq.symm)
        exact (Finset.disjoint_left.mp hd0) hha hhb
      exact hA b hb (f b) (hf b hb) h hnot
    · intro hna
      exact absurd ha hna
  have hvalB : ∀ a ∈ P.blocks, ∀ h ∈ a, e h = g a h := by
    intro a ha h hha
    rw [heg h]
    refine Finset.sum_eq_single a ?_ ?_
    · intro b hb hba
      have hnot : h ∉ b := by
        intro hhb
        have hd0 := P.disjoint a ha b hb (fun hEq => hba hEq.symm)
        exact (Finset.disjoint_left.mp hd0) hha hhb
      exact hB b hb (g b) (hg b hb) h hnot
    · intro hna
      exact absurd ha hna
  -- split the defining sum over the blocks, then extend each block sum to all
  -- coordinates using that the pieces vanish outside their block
  rw [form, ← P.sum_blocks (fun h => θ h * ℓ (d h) * ℓ (e h))]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have hcongr : ∑ h ∈ a, θ h * ℓ (d h) * ℓ (e h) =
      ∑ h ∈ a, θ h * ℓ (f a h) * ℓ (g a h) := by
    refine Finset.sum_congr rfl (fun h hha => ?_)
    rw [hvalA a ha h hha, hvalB a ha h hha]
  rw [hcongr, form]
  have hzero : ∀ h ∈ (univ : Finset (Fin H)), h ∉ a →
      θ h * ℓ (f a h) * ℓ (g a h) = 0 := by
    intro h _ hha
    rw [hA a ha (f a) (hf a ha) h hha, hB a ha (g a) (hg a ha) h hha, hℓ]
    simp
  exact Finset.sum_subset (Finset.subset_univ a) hzero

/-- **C9.2 for a general bilinear form: the total criterion is the blockwise
criterion.** -/
theorem form_sup_iff {R : Type*} [CommSemiring R]
    (P : BlockPartition H) (ℓ : ZMod 2 → R) (hℓ : ℓ 0 = 0) (θ : Fin H → R)
    (WA WB : Finset (Fin H) → Submodule (ZMod 2) (F2Vec H))
    (hA : ∀ j ∈ P.blocks, SupportedSubmodule (WA j) j)
    (hB : ∀ j ∈ P.blocks, SupportedSubmodule (WB j) j) :
    (∀ d ∈ P.blocks.sup WA, ∀ e ∈ P.blocks.sup WB, form ℓ θ d e = 0) ↔
      ∀ a ∈ P.blocks, ∀ d ∈ WA a, ∀ e ∈ WB a, form ℓ θ d e = 0 := by
  constructor
  · intro h a ha d hd e he
    exact h d (Finset.le_sup (f := WA) ha hd) e (Finset.le_sup (f := WB) ha he)
  · intro h d hd e he
    obtain ⟨f, g, hf, hg, hEq⟩ := form_eq_sum_blocks P ℓ hℓ θ WA WB hA hB hd he
    rw [hEq]
    exact Finset.sum_eq_zero (fun a ha => h a ha (f a) (hf a ha) (g a) (hg a ha))

/-! ## 6. Restricting the angles to a block -/

/-- If `d` and `e` are supported in a block `a` and the angles `θ` and `θ'`
agree on `a`, then the two forms agree. This is the `β_{θ|j}` reading of the
blockwise criterion: the local criterion only sees the angles inside the block. -/
theorem form_eq_of_supportedIn {R : Type*} [CommSemiring R]
    (ℓ : ZMod 2 → R) (hℓ : ℓ 0 = 0) {θ θ' : Fin H → R}
    {d e : F2Vec H} {a : Finset (Fin H)}
    (hd : SupportedIn d a) (he : SupportedIn e a) (hθ : ∀ h ∈ a, θ h = θ' h) :
    form ℓ θ d e = form ℓ θ' d e := by
  refine Finset.sum_congr rfl (fun h _ => ?_)
  by_cases hha : h ∈ a
  · rw [hθ h hha]
  · rw [hd h hha, he h hha, hℓ]
    simp

/-! ## 7. The two instances: the `𝔽₂` dot product and the `CPhase` phase form -/

/-- **`C9.2`, `CZ` case.** With the standard `𝔽₂` dot product, the total
orthogonality `W_A ⊥ W_B` holds iff it holds on every block. -/
theorem orth_total_iff
    (P : BlockPartition H)
    (WA WB : Finset (Fin H) → Submodule (ZMod 2) (F2Vec H))
    (hA : ∀ j ∈ P.blocks, SupportedSubmodule (WA j) j)
    (hB : ∀ j ∈ P.blocks, SupportedSubmodule (WB j) j) :
    (∀ d ∈ P.blocks.sup WA, ∀ e ∈ P.blocks.sup WB, dot d e = 0) ↔
      ∀ a ∈ P.blocks, ∀ d ∈ WA a, ∀ e ∈ WB a, dot d e = 0 := by
  simpa [form, dot] using
    form_sup_iff (R := ZMod 2) P (fun x => x) rfl (fun _ => 1) WA WB hA hB

/-- The `0/1` lift of an `𝔽₂` coefficient into `ℝ`, i.e. `0 ↦ 0`, `1 ↦ 1`.
This is the coefficient map used by the `CPhase` phase form. -/
def bitLift (x : ZMod 2) : ℝ := (x.val : ℝ)

@[simp] lemma bitLift_zero : bitLift 0 = 0 := by simp [bitLift]

@[simp] lemma bitLift_one : bitLift 1 = 1 := by
  simp [bitLift, ZMod.val_one]

/-- The `CPhase` phase form `β_θ(d, e) = ∑ h, θ h * d h * e h`, with the
binary coefficients of `d, e` read as `0/1` real numbers. -/
def betaForm (θ : Fin H → ℝ) (d e : F2Vec H) : ℝ :=
  ∑ h, θ h * bitLift (d h) * bitLift (e h)

/-- `betaForm` is the general form `form` at the `0/1` lift. -/
theorem betaForm_eq_form (θ : Fin H → ℝ) (d e : F2Vec H) :
    betaForm θ d e = form bitLift θ d e := rfl

/-- **`C9.2`, `CPhase` case.** For any real angles `θ`, the total phase
condition `β_θ(W_A, W_B) = 0` holds iff it holds on every block. -/
theorem beta_total_iff
    (P : BlockPartition H) (θ : Fin H → ℝ)
    (WA WB : Finset (Fin H) → Submodule (ZMod 2) (F2Vec H))
    (hA : ∀ j ∈ P.blocks, SupportedSubmodule (WA j) j)
    (hB : ∀ j ∈ P.blocks, SupportedSubmodule (WB j) j) :
    (∀ d ∈ P.blocks.sup WA, ∀ e ∈ P.blocks.sup WB, betaForm θ d e = 0) ↔
      ∀ a ∈ P.blocks, ∀ d ∈ WA a, ∀ e ∈ WB a, betaForm θ d e = 0 := by
  simpa only [betaForm_eq_form] using
    form_sup_iff (R := ℝ) P bitLift bitLift_zero θ WA WB hA hB

/-! ## 8. Consistency checks -/

/-- The two-block partition `{{0}, {1}}` of two coordinates. -/
def twoBlockPartition : BlockPartition 2 where
  blocks := {({0} : Finset (Fin 2)), {1}}
  disjoint := by decide
  cover := by decide

/-- A vector supported on the first coordinate and one supported on the second
are orthogonal. -/
example :
    dot (fun h : Fin 2 => if h = 0 then 1 else 0)
        (fun h : Fin 2 => if h = 1 then 1 else 0) = 0 := by
  decide

/-- Both forms vanish on this disjoint pair, for every angle `θ`. -/
example (θ : Fin 2 → ℝ) :
    betaForm θ (fun h : Fin 2 => if h = 0 then 1 else 0)
      (fun h : Fin 2 => if h = 1 then 1 else 0) = 0 := by
  simp [betaForm, Fin.sum_univ_two, bitLift]

/-- With one coordinate, the `CPhase` form is a single term, so it vanishes for
a pair of nonzero vectors only when the angle vanishes. -/
example (θ : Fin 1 → ℝ) :
    betaForm θ (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) = θ 0 := by
  simp [betaForm, bitLift, ZMod.val_one]

end

end QuantumComplexityTheory.Shallow2DBoundary
