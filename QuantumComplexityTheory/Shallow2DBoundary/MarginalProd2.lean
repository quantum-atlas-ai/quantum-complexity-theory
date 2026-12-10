import QuantumComplexityTheory.Shallow2DBoundary.EntropyProd
import QuantumComplexityTheory.Shallow2DBoundary.ProductDist

set_option autoImplicit false

/-!

# `L9.52` (two-block case): marginals and region entropies of a product of two blocks

This file formalises the two-block special case of inventory row `L9.52` (source
document `P20-5`, quoted in `PAPER-STRUCTURED-v20.md` §9.26.8).  The sites are split
into two blocks `Q0`, `Q1` that are disjoint and cover everything
(`hdisj : Disjoint Q0 Q1`, `hunion : Q0 ∪ Q1 = univ`).  The distributions `q0`, `q1`
live on the two blocks, and the product distribution on all sites is

`prod2 Q0 Q1 q0 q1 z = q0 (z ↾ Q0) * q1 (z ↾ Q1)`.

The two main results are

* `gMarginal_prod2`: the marginal on a region `S` factors as the product of the two
  block marginals, at the transcriptions `partIn Q0 S` of `S ∩ Q0` and `partIn Q1 S` of
  `S ∩ Q1`;
* `gRegionEntropy_prod2`: consequently `gRegionEntropy (prod2 ..) S` is the sum of the
  region entropies of the two blocks, `H(S) = H_0(S ∩ Q0) + H_1(S ∩ Q1)`.

This is the entropy ingredient of the additivity
`gCMI (prod2 q0 q1) A B C = gCMI q0 (A∩Q0) (B∩Q0) (C∩Q0) + gCMI q1 (…)`; the
`gCMI` statement itself is in `CMIAdditivity2.lean`.

Route.  The marginal factorisation is delegated to the general finite-partition
machinery of `ProductDist.lean`: the two blocks are presented as the `Bool`-indexed
family `blockFam Q0 Q1`, and `gMarginal_prodDist` is instantiated at it.  The entropy
step then splits the assignment space `↥S → Bool` along the block decomposition of the
sites: `splitEquiv` is the bijection

`(↥S → Bool) ≃ (↥(S ∩ Q0) → Bool) × (↥(S ∩ Q1) → Bool)`

sending an assignment to its two block restrictions, and `shannonEntropy_prod_equiv`
(`EntropyProd.lean`) factors the entropy along it.  No positivity is required: the
factorisation is algebraic in `Real.negMulLog`, and only the normalisations
`∑ q0 = 1`, `∑ q1 = 1` enter.

Scope. Two blocks only.  Nothing here proves the general finite-partition version of
`L9.52`, and nothing here touches the shallow-2d problem beyond this identity.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### 1. Regions inside a block -/

/-- **The part of a region `S` inside a block `Q`**, as a finset of the block's own
index type `↥Q`.  This is the transcription to `↥Q` of the intersection `S ∩ Q`. -/
def partIn (Q S : Finset ι) : Finset ↥Q :=
  Finset.univ.filter (fun i => (i : ι) ∈ S)

omit [Fintype ι] in
/-- **Membership in `partIn`** is membership of the underlying site in `S`. -/
theorem mem_partIn {Q S : Finset ι} {i : ↥Q} : i ∈ partIn Q S ↔ (i : ι) ∈ S := by
  simp [partIn]

omit [Fintype ι] in
/-- **`partIn` of a union is the union of the `partIn`s.**  Filtering commutes with
union. -/
theorem partIn_union (Q S T : Finset ι) : partIn Q (S ∪ T) = partIn Q S ∪ partIn Q T := by
  ext i
  simp [mem_partIn, Finset.mem_union]

/-! ### 2. The two-block hypothesis and the product distribution -/

variable (Q0 Q1 : Finset ι)

/-- **A site outside `Q0` is in `Q1`**, because the two blocks cover everything. -/
theorem mem_right_of_not_mem_left (hunion : Q0 ∪ Q1 = Finset.univ) {i : ι}
    (h : i ∉ Q0) : i ∈ Q1 := by
  have hmem : i ∈ Q0 ∪ Q1 := by rw [hunion]; exact Finset.mem_univ i
  rcases Finset.mem_union.mp hmem with h' | h'
  · exact absurd h' h
  · exact h'

omit [Fintype ι] [DecidableEq ι] in
/-- **A site in `Q0` is outside `Q1`**, because the two blocks are disjoint. -/
theorem not_mem_right_of_mem_left (hdisj : Disjoint Q0 Q1) {i : ι} (h : i ∈ Q0) : i ∉ Q1 :=
  Finset.disjoint_left.mp hdisj h

omit [Fintype ι] [DecidableEq ι] in
/-- **A site in `Q1` is outside `Q0`**. -/
theorem not_mem_left_of_mem_right (hdisj : Disjoint Q0 Q1) {i : ι} (h : i ∈ Q1) : i ∉ Q0 :=
  Finset.disjoint_right.mp hdisj h

/-- **The product distribution of two independent blocks.** -/
def prod2 (q0 : Conf ↥Q0 → ℝ) (q1 : Conf ↥Q1 → ℝ) : Conf ι → ℝ :=
  fun z => q0 (gRestrict Q0 z) * q1 (gRestrict Q1 z)

/-- **The two blocks as a `Bool`-indexed family**: `blockFam Q0 Q1 false = Q0` and
`blockFam Q0 Q1 true = Q1`, both definitionally.  This is the shape required by the
general partition machinery of `ProductDist.lean`. -/
def blockFam : Bool → Finset ι := fun b => cond b Q1 Q0

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem blockFam_false : blockFam Q0 Q1 false = Q0 := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem blockFam_true : blockFam Q0 Q1 true = Q1 := rfl

/-- **Every site lies in exactly one of the two blocks**, in the `existsUnique` form the
partition machinery wants. -/
theorem existsUnique_blockFam (hunion : Q0 ∪ Q1 = Finset.univ) (hdisj : Disjoint Q0 Q1)
    (i : ι) : ∃! b : Bool, i ∈ blockFam Q0 Q1 b := by
  have hmem : i ∈ Q0 ∪ Q1 := by rw [hunion]; exact Finset.mem_univ i
  rcases Finset.mem_union.mp hmem with h | h
  · refine ⟨false, h, ?_⟩
    intro b hb
    cases b
    · rfl
    · exact absurd hb (not_mem_right_of_mem_left Q0 Q1 hdisj h)
  · refine ⟨true, h, ?_⟩
    intro b hb
    cases b
    · exact absurd hb (not_mem_left_of_mem_right Q0 Q1 hdisj h)
    · rfl

/-- **The two block distributions as a `Bool`-indexed family of distributions.** -/
def blockDist (q0 : Conf ↥Q0 → ℝ) (q1 : Conf ↥Q1 → ℝ) :
    (b : Bool) → Conf ↥(blockFam Q0 Q1 b) → ℝ
  | false => q0
  | true => q1

omit [Fintype ι] [DecidableEq ι] in
/-- **`prodDist` at the two-block family is `prod2`.**  The product over `Bool` is the
two-term product, in the order `true`, `false`, hence the commutativity. -/
theorem prodDist_blockFam (q0 : Conf ↥Q0 → ℝ) (q1 : Conf ↥Q1 → ℝ) (z : Conf ι) :
    prodDist (blockFam Q0 Q1) (blockDist Q0 Q1 q0 q1) z = prod2 Q0 Q1 q0 q1 z := by
  rw [prodDist, prod2, Fintype.prod_bool]
  exact mul_comm _ _

omit [Fintype ι] [DecidableEq ι] in
/-- **`prodDist` at the two-block family is `prod2`**, as an equality of functions. -/
theorem prodDist_blockFam_fun (q0 : Conf ↥Q0 → ℝ) (q1 : Conf ↥Q1 → ℝ) :
    prodDist (blockFam Q0 Q1) (blockDist Q0 Q1 q0 q1) = prod2 Q0 Q1 q0 q1 :=
  funext (prodDist_blockFam Q0 Q1 q0 q1)

/-! ### 3. The marginal of a product distribution factorises over the two blocks -/

/-- **The marginal of `prod2` at a restriction factorises over the blocks.**  This is
`gMarginal_prodDist` at the `Bool`-indexed two-block family: the marginal of the product
distribution on `S`, evaluated at the restriction of `z`, is the product of the two
block marginals, each on its own `S ∩ Q_j`. -/
theorem gMarginal_prod2_restrict (hunion : Q0 ∪ Q1 = Finset.univ)
    (hdisj : Disjoint Q0 Q1) (q0 : Conf ↥Q0 → ℝ) (q1 : Conf ↥Q1 → ℝ)
    (S : Finset ι) (z : Conf ι) :
    gMarginal (prod2 Q0 Q1 q0 q1) S (gRestrict S z)
      = gMarginal q0 (partIn Q0 S) (gRestrict (partIn Q0 S) (gRestrict Q0 z))
        * gMarginal q1 (partIn Q1 S) (gRestrict (partIn Q1 S) (gRestrict Q1 z)) := by
  have h := gMarginal_prodDist (blockFam Q0 Q1) (existsUnique_blockFam Q0 Q1 hunion hdisj)
    S (blockDist Q0 Q1 q0 q1) z
  rw [prodDist_blockFam_fun, Fintype.prod_bool, mul_comm] at h
  exact h

/-! ### 4. Splitting the assignment space of a region along the blocks -/

/-- **The `Q0`-part of an assignment on `S`**, read as an assignment on `S ∩ Q0`. -/
def rho0 (S : Finset ι) (a : ↥S → Bool) : ↥(partIn Q0 S) → Bool :=
  fun i => a ⟨(i : ι), mem_partIn.mp i.2⟩

/-- **The `Q1`-part of an assignment on `S`**, read as an assignment on `S ∩ Q1`. -/
def rho1 (S : Finset ι) (a : ↥S → Bool) : ↥(partIn Q1 S) → Bool :=
  fun i => a ⟨(i : ι), mem_partIn.mp i.2⟩

omit [Fintype ι] in
/-- **Restriction to a block commutes with restriction to the region**: restricting an
assignment on `Q0` to `S ∩ Q0` is the `Q0`-part of its restriction to `S`. -/
theorem rho0_restrict (S : Finset ι) (z : Conf ι) :
    gRestrict (partIn Q0 S) (gRestrict Q0 z) = rho0 Q0 S (gRestrict S z) := rfl

omit [Fintype ι] in
/-- **Restriction to a block commutes with restriction to the region** (`Q1`). -/
theorem rho1_restrict (S : Finset ι) (z : Conf ι) :
    gRestrict (partIn Q1 S) (gRestrict Q1 z) = rho1 Q1 S (gRestrict S z) := rfl

/-- **An assignment on `S` splits into its two block parts.** -/
def splitFun (S : Finset ι) (a : ↥S → Bool) :
    (↥(partIn Q0 S) → Bool) × (↥(partIn Q1 S) → Bool) :=
  (rho0 Q0 S a, rho1 Q1 S a)

/-- **The splitting is injective.**  Two assignments on `S` agree as soon as they agree
on `S ∩ Q0` and on `S ∩ Q1`, because every site of `S` lies in one of the two blocks. -/
theorem splitFun_injective (hunion : Q0 ∪ Q1 = Finset.univ) (S : Finset ι) :
    Function.Injective (splitFun Q0 Q1 S) := by
  intro a a' h
  have h0 : rho0 Q0 S a = rho0 Q0 S a' := congrArg Prod.fst h
  have h1 : rho1 Q1 S a = rho1 Q1 S a' := congrArg Prod.snd h
  funext j
  by_cases hj : (j : ι) ∈ Q0
  · have hmem := congrFun h0 (⟨⟨(j : ι), hj⟩, mem_partIn.mpr j.2⟩ : ↥(partIn Q0 S))
    simpa [rho0] using hmem
  · have hj1 : (j : ι) ∈ Q1 := mem_right_of_not_mem_left Q0 Q1 hunion hj
    have hmem := congrFun h1 (⟨⟨(j : ι), hj1⟩, mem_partIn.mpr j.2⟩ : ↥(partIn Q1 S))
    simpa [rho1] using hmem

/-- **The splitting is surjective**: any pair of block assignments comes from the
assignment on `S` that reads each site in its own block. -/
theorem splitFun_surjective (hunion : Q0 ∪ Q1 = Finset.univ) (hdisj : Disjoint Q0 Q1)
    (S : Finset ι) : Function.Surjective (splitFun Q0 Q1 S) := by
  rintro ⟨x0, x1⟩
  refine ⟨fun i => if hi : (i : ι) ∈ Q0
      then x0 ⟨⟨(i : ι), hi⟩, mem_partIn.mpr i.2⟩
      else x1 ⟨⟨(i : ι), mem_right_of_not_mem_left Q0 Q1 hunion hi⟩,
        mem_partIn.mpr i.2⟩, ?_⟩
  refine Prod.ext ?_ ?_
  · funext j
    have hmem : (j : ι) ∈ Q0 := j.1.2
    simp only [splitFun, rho0]
    rw [dite_eq_left hmem]
  · funext j
    have hmem : (j : ι) ∉ Q0 := not_mem_left_of_mem_right Q0 Q1 hdisj j.1.2
    simp only [splitFun, rho1]
    rw [dite_eq_right hmem]

/-- **The bijection between assignments on a region and pairs of block assignments.**
This is the two-block instance of the decomposition `↥S ≃ (S ∩ Q0) ⊔ (S ∩ Q1)`. -/
def splitEquiv (hunion : Q0 ∪ Q1 = Finset.univ) (hdisj : Disjoint Q0 Q1) (S : Finset ι) :
    (↥S → Bool) ≃ (↥(partIn Q0 S) → Bool) × (↥(partIn Q1 S) → Bool) :=
  Equiv.ofBijective (splitFun Q0 Q1 S)
    ⟨splitFun_injective Q0 Q1 hunion S, splitFun_surjective Q0 Q1 hunion hdisj S⟩

/-- **Evaluation of the splitting bijection**: it is the pair of block restrictions. -/
theorem splitEquiv_apply (hunion : Q0 ∪ Q1 = Finset.univ) (hdisj : Disjoint Q0 Q1)
    (S : Finset ι) (a : ↥S → Bool) :
    splitEquiv Q0 Q1 hunion hdisj S a = (rho0 Q0 S a, rho1 Q1 S a) := rfl

/-! ### 5. The marginal factorisation for every assignment on the region -/

/-- **The marginal of `prod2` on `S` factorises over the blocks.**  For every assignment
`a` on `S` (not only the restrictions of a global assignment), the marginal is the
product of the two block marginals of the corresponding block assignments. -/
theorem gMarginal_prod2 (hunion : Q0 ∪ Q1 = Finset.univ) (hdisj : Disjoint Q0 Q1)
    (q0 : Conf ↥Q0 → ℝ) (q1 : Conf ↥Q1 → ℝ) (S : Finset ι) (a : ↥S → Bool) :
    gMarginal (prod2 Q0 Q1 q0 q1) S a
      = gMarginal q0 (partIn Q0 S) (rho0 Q0 S a)
        * gMarginal q1 (partIn Q1 S) (rho1 Q1 S a) := by
  have h := gMarginal_prod2_restrict Q0 Q1 hunion hdisj q0 q1 S
    (gGlue S a (fun _ => false))
  rw [rho0_restrict, rho1_restrict, gRestrict_glue] at h
  exact h

/-- **The marginals sum to the total mass.**  The sum of `gMarginal p S` over all
assignments on `S` is the sum of `p` over all configurations. -/
theorem sum_gMarginal (p : Conf ι → ℝ) (S : Finset ι) :
    (∑ a : ↥S → Bool, gMarginal p S a) = ∑ z : Conf ι, p z := by
  have h := gSumMarginalMul p S (fun _ => (1 : ℝ))
  simpa using h

/-! ### 6. The region entropy factorises over the two blocks -/

/-- **The region entropy of `prod2` is the sum of the two block region entropies.**
Only the normalisations `∑ q0 = 1` and `∑ q1 = 1` are needed: the marginal
factorisation `gMarginal_prod2` and the entropy factorisation
`shannonEntropy_prod_equiv` along `splitEquiv`. -/
theorem gRegionEntropy_prod2 (hunion : Q0 ∪ Q1 = Finset.univ) (hdisj : Disjoint Q0 Q1)
    (q0 : Conf ↥Q0 → ℝ) (q1 : Conf ↥Q1 → ℝ)
    (hq0 : ∑ z, q0 z = 1) (hq1 : ∑ z, q1 z = 1) (S : Finset ι) :
    gRegionEntropy (prod2 Q0 Q1 q0 q1) S
      = gRegionEntropy q0 (partIn Q0 S) + gRegionEntropy q1 (partIn Q1 S) := by
  change shannonEntropy (gMarginal (prod2 Q0 Q1 q0 q1) S)
    = shannonEntropy (gMarginal q0 (partIn Q0 S))
      + shannonEntropy (gMarginal q1 (partIn Q1 S))
  have hM : gMarginal (prod2 Q0 Q1 q0 q1) S
      = fun a => gMarginal q0 (partIn Q0 S) (rho0 Q0 S a)
          * gMarginal q1 (partIn Q1 S) (rho1 Q1 S a) :=
    funext (gMarginal_prod2 Q0 Q1 hunion hdisj q0 q1 S)
  rw [hM]
  refine shannonEntropy_prod_equiv (splitEquiv Q0 Q1 hunion hdisj S)
    (gMarginal q0 (partIn Q0 S)) (gMarginal q1 (partIn Q1 S)) ?_ ?_
  · rw [sum_gMarginal, hq0]
  · rw [sum_gMarginal, hq1]

end

end QuantumComplexityTheory.Shallow2DBoundary
