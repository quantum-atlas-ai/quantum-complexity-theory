import QuantumComplexityTheory.Shallow2DBoundary.GraphStabilizerAction
import QuantumComplexityTheory.Shallow2DBoundary.GraphPauliWeight
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-!

# shallow-2d formalization: the weight of a stabilizer element and an upper bound on its
# minimum

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It continues `GraphStabilizerAction.lean`, which defines
the product string `stabilizerPauliProd G T = ∏ i ∈ T, stabilizerPauli G i` of the
generators over a vertex set `T`, and `GraphPauliWeight.lean`, which computes the weight
of a **single** generator.

* §1 the weight of a stabilizer element, `stabilizerWeight G T = pauliWeight
  (stabilizerPauliProd G T)`, the trivial element (`T = ∅`) has weight `0`, and a
  singleton `T = {i}` has the weight of the generator `X_i ∏_{j ∈ N_G(i)} Z_j`;
* §2 the minimum weight `minStabWeight G` over **all** vertex sets `T`, together with the
  generic upper bound `minStabWeight G ≤ stabilizerWeight G T`;
* §3 the two bounds asked for: `minStabWeight G ≤ pauliWeight (stabilizerPauli G i)` for
  every vertex `i`, and, when `G` is simple at `i`, the degree bound
  `minStabWeight G ≤ 1 + |N_G(i)|`;
* §4 an honest sanity check on the definition of §2: since `T = ∅` is one of the
  admissible vertex sets and the empty product is the trivial Pauli string of weight `0`,
  the minimum is **always** zero (`minStabWeight_eq_zero`).  The upper bounds of §3 are
  therefore true but not informative; a mathematically meaningful minimum has to exclude
  the trivial element (or work inside the stabilizer group without its identity), which
  is **not** done here.

**Boundary.**  This is a definition-and-upper-bound layer only.  It does **not** prove
`t_× = minStabWeight` (or any relation between the two), does **not** prove any lower
bound on `minStabWeight`, does **not** identify the minimum with the distance of a
stabilizer code, does **not** define the stabilizer group as a Lean `Subgroup`, and does
not claim any of `P9.116`, `P9.117`, `P9.118`, `P9.141`.  The only mathematical content
is the transfer of the single-generator weight formula to a minimum over a finite set.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. The weight of a stabilizer element -/

/-- **The weight of a stabilizer element**: the Pauli weight of the product string of the
generators selected by the vertex set `T`,
`stabilizerWeight G T = pauliWeight (∏ i ∈ T, stabilizerPauli G i)`.

The definition is `noncomputable` only because `pauliWeight` counts a `Finset`; there is
no choice involved. -/
def stabilizerWeight {n : ℕ} (G : Finset (Fin n × Fin n)) (T : Finset (Fin n)) : ℕ :=
  pauliWeight (stabilizerPauliProd G T)

/-- **The trivial stabilizer element has weight zero**: the empty product is the trivial
Pauli string `⟨∅, ∅⟩`, whose weight is `0`. -/
@[simp] lemma stabilizerWeight_empty {n : ℕ} (G : Finset (Fin n × Fin n)) :
    stabilizerWeight G ∅ = 0 := by
  rw [stabilizerWeight, stabilizerPauliProd_empty]
  exact pauliWeight_empty

/-- **A one-element vertex set has the weight of its generator.**  The product over `{i}`
is the single generator (`stabilizerPauliProd_singleton`), so this is a restatement of the
definition.  The monoid unit laws used to collapse the product (`one_pauliMul`,
`pauliMul_one`) and the singleton product lemma are inherited from
`GraphStabilizerAction.lean`; nothing about `pauliMul` is reproved here. -/
theorem stabilizerWeight_singleton {n : ℕ} (G : Finset (Fin n × Fin n)) (i : Fin n) :
    stabilizerWeight G {i} = pauliWeight (stabilizerPauli G i) := by
  rw [stabilizerWeight, stabilizerPauliProd_singleton]

/-- **The weight of a single generator at a simple vertex**: combining
`stabilizerWeight_singleton` with the degree formula `pauliWeight_stabilizerPauli_simple`
gives `1 + |N_G(i)|`.  This is the bridge used by `minStabWeight_le_one_add_degree`. -/
theorem stabilizerWeight_singleton_simple {n : ℕ} (G : Finset (Fin n × Fin n)) (i : Fin n)
    (h : IsSimpleGraphAt G i) : stabilizerWeight G {i} = 1 + (neighborSet G i).card := by
  rw [stabilizerWeight_singleton, pauliWeight_stabilizerPauli_simple G i h]

/-! ## 2. The minimum weight over all vertex sets -/

/-- **The image of the weight function is non-empty**: `Finset (Fin n)` is a `Fintype`, so
`Finset.univ` is non-empty, and it contains `T = ∅` in particular.  This is the non-empty
proof needed by `Finset.min'`. -/
lemma minStabWeight_image_nonempty {n : ℕ} (G : Finset (Fin n × Fin n)) :
    (Finset.univ.image (fun T : Finset (Fin n) => stabilizerWeight G T)).Nonempty :=
  ⟨_, Finset.mem_image.mpr ⟨∅, Finset.mem_univ _, rfl⟩⟩

/-- **The minimum weight of a stabilizer element**: the minimum of `stabilizerWeight G T`
over all vertex sets `T : Finset (Fin n)`.  This is the quantity the `P9.118` line is
about; only its definition and the upper bounds of §3 are treated here. -/
def minStabWeight {n : ℕ} (G : Finset (Fin n × Fin n)) : ℕ :=
  (Finset.univ.image (fun T : Finset (Fin n) => stabilizerWeight G T)).min'
    (minStabWeight_image_nonempty G)

/-- **The minimum is attained**: the minimum value is the weight of some element.  This is
the `Finset.min'_mem` form, recorded because the value is used as a minimum in §3. -/
lemma minStabWeight_mem {n : ℕ} (G : Finset (Fin n × Fin n)) :
    minStabWeight G ∈
      Finset.univ.image (fun T : Finset (Fin n) => stabilizerWeight G T) :=
  Finset.min'_mem _ _

/-- **Every stabilizer element has weight at least the minimum**: the generic upper bound
on the minimum, obtained from `Finset.min'_le` and the fact that `stabilizerWeight G T`
lies in the image of `Finset.univ`. -/
theorem minStabWeight_le_stabilizerWeight {n : ℕ} (G : Finset (Fin n × Fin n))
    (T : Finset (Fin n)) : minStabWeight G ≤ stabilizerWeight G T :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨T, Finset.mem_univ T, rfl⟩)

/-! ## 3. Upper bounds on the minimum -/

/-- **The minimum is at most the weight of any single generator.**  Apply §2 to the
singleton `T = {i}` and rewrite its weight with `stabilizerWeight_singleton`. -/
theorem minStabWeight_le_singleton {n : ℕ} (G : Finset (Fin n × Fin n)) (i : Fin n) :
    minStabWeight G ≤ pauliWeight (stabilizerPauli G i) := by
  rw [← stabilizerWeight_singleton G i]
  exact minStabWeight_le_stabilizerWeight G {i}

/-- **The degree bound**: at a vertex where `G` looks like a simple graph, the minimum
weight is at most `1 + |N_G(i)|`, the weight of the generator `X_i ∏_{j ∈ N_G(i)} Z_j`
(`pauliWeight_stabilizerPauli_simple`).

This is an upper bound only.  No lower bound and no identification of `minStabWeight` with
`t_×` is proved. -/
theorem minStabWeight_le_one_add_degree {n : ℕ} (G : Finset (Fin n × Fin n)) (i : Fin n)
    (h : IsSimpleGraphAt G i) :
    minStabWeight G ≤ 1 + (neighborSet G i).card :=
  calc minStabWeight G ≤ pauliWeight (stabilizerPauli G i) := minStabWeight_le_singleton G i
    _ = 1 + (neighborSet G i).card := pauliWeight_stabilizerPauli_simple G i h

/-! ## 4. The minimum over all vertex sets is zero -/

/-- **As defined, the minimum is always zero.**  The empty vertex set is admissible and
gives the trivial element of weight `0` (`stabilizerWeight_empty`), so
`minStabWeight G = 0` for every edge set `G`.  Consequently the bounds of §3 hold
trivially.

This is recorded rather than hidden: the definition of §2 minimises over *all* subset
products, including the identity.  A non-trivial minimum weight (the quantity `P9.118`
needs) must exclude the trivial element or restrict the search to the stabilizer group
minus its identity; that variant is **not** defined here. -/
theorem minStabWeight_eq_zero {n : ℕ} (G : Finset (Fin n × Fin n)) :
    minStabWeight G = 0 := by
  refine Nat.le_antisymm ?_ (Nat.zero_le _)
  have h := minStabWeight_le_stabilizerWeight G (∅ : Finset (Fin n))
  rwa [stabilizerWeight_empty] at h

end

end QuantumComplexityTheory.Shallow2DBoundary
