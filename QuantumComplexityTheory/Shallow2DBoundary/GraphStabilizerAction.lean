import QuantumComplexityTheory.Shallow2DBoundary.GraphStabilizerSubgroup
import Mathlib.Data.Finset.SymmDiff

/-!

# shallow-2d formalization: a product of stabilizer generators as one Pauli string

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It continues `GraphPauliProd.lean` (`pauliMul`,
`pauliPhase`, `pauliApply_mul`) and `GraphStabilizerSubgroup.lean`
(`IsStabilizerUpToPhase`, `isStabilizerUpToPhase_pauliMul`,
`isStabilizerUpToPhase_stabilizerPauli`) and answers one question: **is a product of
stabilizer generators again a single Pauli string, and does that string stabilise the
graph state?**

* §1 `PauliString n` as a commutative monoid under `pauliMul` (identity `⟨∅, ∅⟩`), so
  that the factors of a product of generators combine by symmetric difference;
* §2 the product `stabilizerPauliProd G T = ∏ i ∈ T, stabilizerPauli G i` over a finite
  vertex set `T`, its recursion on `T`, and the identification of its `X` part with `T`;
* §3 the abstract statement `isStabilizerUpToPhase_prod`: **any** finite product of
  Pauli strings that stabilise `G` up to phase stabilises `G` up to phase (this is the
  order-free form of a `foldl` statement, see the README);
* §4 the main theorem `isStabilizerUpToPhase_stabilizerPauliProd`: a product of
  generators over `T` stabilises the graph state up to a sign, provided `G` looks like a
  simple graph at every vertex of `T` (`IsSimpleGraphAt G i`, inherited from
  `isStabilizerUpToPhase_stabilizerPauli`);
* §5 the expectation `pauliExpectation (graphState G) (stabilizerPauliProd G T)` is `±1`,
  via the general lemma `pauliExpectation_eq_of_smul` (a state sent to `c • ψ` has
  expectation `c`) and `normSq_graphState`;
* §6 the two degenerate checks: a single generator still has expectation `1`, and on the
  two-vertex single-edge graph the product of the two generators really has expectation
  `-1`, so the `∨` in §5 is not vacuous.

Boundary: this is a **product-string** layer only.  It does **not** define the stabilizer
group as a Lean `Subgroup`, does not treat independent generators, the group order, the
minimum weight of a stabilizer element or `t_×`, and it does not claim any of `P9.116`,
`P9.117`, `P9.118`, `P9.141`.

**Sign caveat (inherited).**  `PauliString` stores no global phase, so the product string
of two stabilising generators acts as `±1` times the graph state; §4 is therefore stated
for `IsStabilizerUpToPhase`, and §5 records only that the expectation is `±1`, not that it
is `1`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped symmDiff

/-! ## 1. `PauliString n` as a commutative monoid -/

/-- Multiplication of Pauli strings is `pauliMul`: both the `X` part and the `Z` part
combine by symmetric difference. -/
instance instMulPauliString {n : ℕ} : Mul (PauliString n) := ⟨pauliMul⟩

/-- The unit of the Pauli-string product is the trivial string `⟨∅, ∅⟩`, which carries no
factor at all. -/
instance instOnePauliString {n : ℕ} : One (PauliString n) := ⟨⟨∅, ∅⟩⟩

/-- The `X` part of a product is the symmetric difference of the `X` parts. -/
@[simp] lemma mul_xset {n : ℕ} (P Q : PauliString n) :
    (P * Q).xset = P.xset ∆ Q.xset := rfl

/-- The `Z` part of a product is the symmetric difference of the `Z` parts. -/
@[simp] lemma mul_zset {n : ℕ} (P Q : PauliString n) :
    (P * Q).zset = P.zset ∆ Q.zset := rfl

/-- The trivial Pauli string has empty `X` part. -/
@[simp] lemma one_xset {n : ℕ} : (1 : PauliString n).xset = ∅ := rfl

/-- The trivial Pauli string has empty `Z` part. -/
@[simp] lemma one_zset {n : ℕ} : (1 : PauliString n).zset = ∅ := rfl

/-- **Associativity of the Pauli-string product**, because symmetric difference is
associative on each of the two parts. -/
lemma pauliMul_assoc {n : ℕ} (P Q R : PauliString n) :
    pauliMul (pauliMul P Q) R = pauliMul P (pauliMul Q R) := by
  simp [pauliMul, symmDiff_assoc]

/-- The trivial string is a left unit for the Pauli-string product. -/
lemma one_pauliMul {n : ℕ} (P : PauliString n) :
    pauliMul ⟨∅, ∅⟩ P = P := by
  obtain ⟨Px, Pz⟩ := P
  simp [pauliMul]

/-- The trivial string is a right unit for the Pauli-string product. -/
lemma pauliMul_one {n : ℕ} (P : PauliString n) :
    pauliMul P ⟨∅, ∅⟩ = P := by
  obtain ⟨Px, Pz⟩ := P
  simp [pauliMul]

/-- **`PauliString n` is a commutative monoid** under `pauliMul`: the product string of a
finite family of generators is well defined independently of the order, which is why
`stabilizerPauliProd` below can be written as a `Finset` product instead of a `foldl`. -/
instance commMonoidPauliString {n : ℕ} : CommMonoid (PauliString n) where
  mul := (· * ·)
  one := 1
  mul_assoc := pauliMul_assoc
  one_mul := one_pauliMul
  mul_one := pauliMul_one
  mul_comm := pauliMul_comm

/-! ## 2. The product of stabilizer generators over a vertex set -/

/-- **The product of the stabilizer generators over the vertex set `T`**, as a single
Pauli string: `∏_{i ∈ T} (X_i ∏_{j ∈ N_G(i)} Z_j)`.  The `X` parts combine by symmetric
difference (they are the singletons `{i}`), so the `X` part is exactly `T`; the `Z` parts
combine by symmetric difference as well, which is where the parity of neighbourhoods
enters. -/
def stabilizerPauliProd {n : ℕ} (G : Finset (Fin n × Fin n)) (T : Finset (Fin n)) :
    PauliString n :=
  ∏ i ∈ T, stabilizerPauli G i

/-- The empty product is the trivial string. -/
@[simp] lemma stabilizerPauliProd_empty {n : ℕ} (G : Finset (Fin n × Fin n)) :
    stabilizerPauliProd G ∅ = 1 := by
  simp [stabilizerPauliProd]

/-- Adding one generator multiplies the product by `stabilizerPauli G a`. -/
lemma stabilizerPauliProd_insert {n : ℕ} (G : Finset (Fin n × Fin n)) {a : Fin n}
    {T : Finset (Fin n)} (ha : a ∉ T) :
    stabilizerPauliProd G (insert a T) = stabilizerPauli G a * stabilizerPauliProd G T := by
  simp [stabilizerPauliProd, Finset.prod_insert ha]

/-- The product over a single vertex is that generator. -/
@[simp] lemma stabilizerPauliProd_singleton {n : ℕ} (G : Finset (Fin n × Fin n))
    (i : Fin n) : stabilizerPauliProd G {i} = stabilizerPauli G i := by
  simp [stabilizerPauliProd]

/-- **The `X` part of the product string is the vertex set `T`**: every generator carries
`X` on exactly its own vertex and nowhere else, and symmetric difference of singletons
over a set collects the set itself. -/
theorem stabilizerPauliProd_xset {n : ℕ} (G : Finset (Fin n × Fin n))
    (T : Finset (Fin n)) : (stabilizerPauliProd G T).xset = T := by
  unfold stabilizerPauliProd
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_xset, stabilizerPauli_xset, ih]
    ext j
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro (⟨rfl, hj⟩ | ⟨hj, hja⟩)
      · exact Or.inl rfl
      · exact Or.inr hj
    · rintro (rfl | hj)
      · exact Or.inl ⟨rfl, ha⟩
      · exact Or.inr ⟨hj, fun hja => ha (hja ▸ hj)⟩

/-! ## 3. Any finite product of stabilising strings stabilises up to phase -/

/-- The trivial Pauli string is the monoid unit, so the trivial-string statement is
available with `1` written as the product unit. -/
lemma isStabilizerUpToPhase_pauliStringOne {n : ℕ} (G : Finset (Fin n × Fin n)) :
    IsStabilizerUpToPhase G (1 : PauliString n) :=
  isStabilizerUpToPhase_one G

/-- **A finite product of Pauli strings that stabilise up to phase stabilises up to
phase.**  This is the order-free form of an induction over a `foldl`: the `Finset` product
is defined by `Finset.prod`, and `IsStabilizerUpToPhase` is closed under `pauliMul`
(`isStabilizerUpToPhase_pauliMul`), so the induction is the `Finset` induction. -/
theorem isStabilizerUpToPhase_prod {n : ℕ} {ι : Type} (G : Finset (Fin n × Fin n))
    (s : Finset ι) (f : ι → PauliString n)
    (hf : ∀ i ∈ s, IsStabilizerUpToPhase G (f i)) :
    IsStabilizerUpToPhase G (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isStabilizerUpToPhase_pauliStringOne G
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isStabilizerUpToPhase_pauliMul G (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-! ## 4. The generator product stabilises the graph state up to a sign -/

/-- **A product of stabilizer generators stabilises the graph state up to phase.**  Each
factor stabilises up to phase (`isStabilizerUpToPhase_stabilizerPauli`), and the predicate
is closed under the product (§3).  The hypothesis `IsSimpleGraphAt G i` is inherited from
the single-generator theorem, which needs it to translate `stabilizerGen` into
`pauliApply (stabilizerPauli G i)`. -/
theorem isStabilizerUpToPhase_stabilizerPauliProd {n : ℕ}
    (G : Finset (Fin n × Fin n)) (T : Finset (Fin n))
    (hT : ∀ i ∈ T, IsSimpleGraphAt G i) :
    IsStabilizerUpToPhase G (stabilizerPauliProd G T) :=
  isStabilizerUpToPhase_prod G T (stabilizerPauli G)
    (fun i hi => isStabilizerUpToPhase_stabilizerPauli G i (hT i hi))

/-! ## 5. The expectation of the product string is `±1` -/

/-- **A state sent to `c • ψ` by a Pauli string has expectation `c`.**  This is
`pauliExpectation_eq_one_of_fixes` with the fixed point relaxed to a scalar multiple:
`∑ x, conj (ψ x) * (c * ψ x) = c * ∑ x, conj (ψ x) * ψ x = c * normSq ψ = c`. -/
theorem pauliExpectation_eq_of_smul {n : ℕ} (ψ : State n) (P : PauliString n) {c : ℂ}
    (h : pauliApply P ψ = c • ψ) (hnorm : normSq ψ = 1) :
    pauliExpectation ψ P = c := by
  have hpt : ∀ x, star (ψ x) * pauliApply P ψ x = c * (Complex.normSq (ψ x) : ℂ) := by
    intro x
    have hx : pauliApply P ψ x = c * ψ x := by simpa using congrFun h x
    have hconj : star (ψ x) * ψ x = (Complex.normSq (ψ x) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    calc star (ψ x) * pauliApply P ψ x
        = star (ψ x) * (c * ψ x) := by rw [hx]
      _ = c * (star (ψ x) * ψ x) := by ring
      _ = c * (Complex.normSq (ψ x) : ℂ) := by rw [hconj]
  have hsum : (∑ x, (Complex.normSq (ψ x) : ℂ)) = 1 := by
    have h2 : ((∑ x, Complex.normSq (ψ x) : ℝ) : ℂ) = 1 := by
      rw [show (∑ x, Complex.normSq (ψ x)) = normSq ψ from rfl, hnorm]
      norm_num
    push_cast at h2
    exact h2
  unfold pauliExpectation
  calc ∑ x, star (ψ x) * pauliApply P ψ x
      = ∑ x, c * (Complex.normSq (ψ x) : ℂ) := Finset.sum_congr rfl (fun x _ => hpt x)
    _ = c * ∑ x, (Complex.normSq (ψ x) : ℂ) := Finset.mul_sum .. |>.symm
    _ = c * 1 := by rw [hsum]
    _ = c := mul_one c

/-- **The expectation of a product of graph-state stabilizer generators is `±1`.**  The
product string acts as `c • graphState G` with `c = ±1` (§4), the graph state is
normalised (`normSq_graphState`), and §5's general lemma turns that into
`pauliExpectation = c`.  The sign itself is **not** determined here. -/
theorem pauliExpectation_stabilizerPauliProd_eq_pm_one {n : ℕ}
    (G : Finset (Fin n × Fin n)) (T : Finset (Fin n))
    (hT : ∀ i ∈ T, IsSimpleGraphAt G i) :
    pauliExpectation (graphState G) (stabilizerPauliProd G T) = 1 ∨
      pauliExpectation (graphState G) (stabilizerPauliProd G T) = -1 := by
  obtain ⟨c, hc, hcapp⟩ := isStabilizerUpToPhase_stabilizerPauliProd G T hT
  rw [pauliExpectation_eq_of_smul (graphState G) (stabilizerPauliProd G T) hcapp
    (normSq_graphState G)]
  exact hc

/-! ## 6. The two degenerate checks -/

/-- **A single generator has expectation `1`**, consistent with
`pauliExpectation_stabilizerGen_graphState`: the product over `{i}` is `stabilizerPauli G i`
and that string fixes the graph state exactly, not merely up to sign. -/
theorem pauliExpectation_stabilizerPauliProd_singleton {n : ℕ}
    (G : Finset (Fin n × Fin n)) (i : Fin n) (hG : IsSimpleGraphAt G i) :
    pauliExpectation (graphState G) (stabilizerPauliProd G {i}) = 1 := by
  rw [stabilizerPauliProd_singleton]
  exact pauliExpectation_stabilizerGen_graphState G i hG

/-- **On the single-edge graph the product of both generators has expectation `-1`.**
This is `pauliApply_pauliMul_singleEdgeGraph` (the product string `X₀X₁Z₀Z₁` acts as
`-1`) read through §5, so the `∨` in
`pauliExpectation_stabilizerPauliProd_eq_pm_one` is not vacuous: the `-1` branch really
occurs. -/
theorem pauliExpectation_stabilizerPauliProd_singleEdgeGraph :
    pauliExpectation (graphState singleEdgeGraph) (stabilizerPauliProd singleEdgeGraph {0, 1})
      = -1 := by
  have hprod :
      stabilizerPauliProd singleEdgeGraph {0, 1}
        = pauliMul (stabilizerPauli singleEdgeGraph 0) (stabilizerPauli singleEdgeGraph 1) := by
    rw [show ({0, 1} : Finset (Fin 2)) = insert 0 {1} from rfl,
      stabilizerPauliProd_insert _ (by simp), stabilizerPauliProd_singleton]
    rfl
  have hact :
      pauliApply
          (pauliMul (stabilizerPauli singleEdgeGraph 0) (stabilizerPauli singleEdgeGraph 1))
          (graphState singleEdgeGraph) = (-1 : ℂ) • graphState singleEdgeGraph := by
    rw [pauliApply_pauliMul_singleEdgeGraph, neg_one_smul]
  rw [hprod, pauliExpectation_eq_of_smul (graphState singleEdgeGraph) _ hact
    (normSq_graphState singleEdgeGraph)]

end

end QuantumComplexityTheory.Shallow2DBoundary
