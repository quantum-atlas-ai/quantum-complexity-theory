import QuantumComplexityTheory.Shallow2DBoundary.PauliSupport
import QuantumComplexityTheory.Shallow2DBoundary.GraphStabilizerClassify
import QuantumComplexityTheory.Shallow2DBoundary.GraphStabilizerSubgroup
import QuantumComplexityTheory.Shallow2DBoundary.Rank

/-!

# shallow-2d formalization: the product `𝔄𝔅` of the two one-sided stabilizer groups

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It continues `PauliSupport.lean`, which defines the support
`pauliSupport P` and the one-sided membership predicate `InStabilizerGroupOn G S P`, and
`GraphStabilizerSubgroup.lean`, which supplies the Pauli product `pauliMul`, the composite
phase `pauliPhase` and the composition law `pauliApply_mul`.

For a stabilizer state and a region `S`, the two objects that the finite minimum of
`P31-6` refers to are the subgroups `𝔄` of stabilizer elements supported inside `S` and
`𝔅` of those supported inside the complement `Sᶜ`.  This module defines the **product
`𝔄𝔅` at the level of individual Pauli strings, up to a nonzero phase**:

* §1 `InAB G S P`: `P` is the operator action of a product `P₁P₂`, where `P₁` belongs to
  the one-sided group of `S` and `P₂` to that of the complement `Sᶜ`, and where a global
  scalar `c ≠ 0` is allowed.  The phase is kept because `PauliString` records no global
  sign;
* §2 the basic closure properties: the trivial string lies in `𝔄𝔅` (`InAB.one`), each
  one-sided group embeds into `𝔄𝔅` (`InAB.of_left`, `InAB.of_right`), and `𝔄𝔅` is closed
  under `pauliMul` (`InAB.mul`);
* §3 the support of an element of `𝔄𝔅` is contained in `S ∪ Sᶜ`, which is the whole
  register (`InAB.support_subset`).

To prove closure without a simplicity hypothesis on `G`, the file first records two
auxiliary facts that are useful in their own right:

* `stabilizerPauliProd_mul`: the product of two generator products is the generator
  product over the symmetric difference of the two vertex sets;
* `inStabilizerGroup_pauliMul`: the up-to-phase stabilizer-group predicate is closed
  under `pauliMul` for an **arbitrary** edge set `G` (the existing
  `InStabilizerGroupOn.mul` reaches the same conclusion through the graph state and
  therefore carries `∀ i, IsSimpleGraphAt G i`; the direct action computation below
  avoids that hypothesis entirely).

**Boundary.**  This is a **definition and closure** layer only.  It does **not** define
`𝔄` or `𝔅` as `Finset`s or `Subgroup`s, does **not** prove that `𝔄𝔅` exhausts the
stabilizer group minus the two one-sided pieces, does **not** state or prove any form of
`t_×(S) = min { wt(g) : g ∈ G ∖ 𝔄𝔅 }` (the `P31-6` equality), does **not** define or
estimate `t_×`, and does **not** claim any of `P9.116`, `P9.117`, `P9.118`, `P9.141`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

open scoped symmDiff

/-! ## 1. The product of the two one-sided stabilizer groups -/

/-- **`P` belongs to `𝔄𝔅` up to a nonzero phase**: `P` acts like a product `P₁P₂`, where
`P₁` is a stabilizer element supported inside `S` and `P₂` one supported inside the
complement `Sᶜ`.

The scalar `c ≠ 0` is not restricted to `±1`: it records the global phase that a
`PauliString` does not carry, and the product decomposition is what the finite minimum of
`P31-6` is meant to exclude. -/
def InAB {n : ℕ} (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (P : PauliString n) : Prop :=
  ∃ P1 P2 : PauliString n,
    InStabilizerGroupOn G S P1 ∧
    InStabilizerGroupOn G (complFinset S) P2 ∧
    ∃ c : ℂ, c ≠ 0 ∧ pauliApply P = c • pauliApply (pauliMul P1 P2)

/-- The predicate unfolds definitionally. -/
theorem inAB_iff {n : ℕ} (G : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (P : PauliString n) :
    InAB G S P ↔
      ∃ P1 P2 : PauliString n,
        InStabilizerGroupOn G S P1 ∧
        InStabilizerGroupOn G (complFinset S) P2 ∧
        ∃ c : ℂ, c ≠ 0 ∧ pauliApply P = c • pauliApply (pauliMul P1 P2) :=
  Iff.rfl

/-- **The region and its complement cover the whole register.** -/
@[simp] theorem union_complFinset {n : ℕ} (S : Finset (Fin n)) :
    S ∪ complFinset S = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_complFinset, Finset.mem_univ]
  tauto

/-! ## 2. Auxiliary closure facts used for `𝔄𝔅` -/

/-- **The product of two strings that commute with `R` commutes with `R`.**  Written for
the string-level commutation predicate of `GraphStabilizerCommute.lean`. -/
theorem commute_pauliMul_of_commute {n : ℕ} {P Q R : PauliString n}
    (hP : Commute P R) (hQ : Commute Q R) : Commute (pauliMul P Q) R := by
  unfold Commute at hP hQ ⊢
  rw [pauliPhase_mul_left, pauliPhase_mul_right, hP, hQ]

/-- **The product of two generator products is the generator product over the symmetric
difference of the vertex sets.**  Both strings commute with every generator
(`commute_stabilizerPauliProd_stabilizerPauli`), so the classification
`eq_stabilizerPauliProd_of_commute_all` identifies the product with the generator product
over its own `X` part, which is the symmetric difference of `T` and `U`. -/
theorem stabilizerPauliProd_mul {n : ℕ} (G : Finset (Fin n × Fin n))
    (T U : Finset (Fin n)) :
    pauliMul (stabilizerPauliProd G T) (stabilizerPauliProd G U)
      = stabilizerPauliProd G (T ∆ U) := by
  have hcomm : ∀ i, Commute
      (pauliMul (stabilizerPauliProd G T) (stabilizerPauliProd G U))
      (stabilizerPauli G i) := fun i =>
    commute_pauliMul_of_commute
      (commute_stabilizerPauliProd_stabilizerPauli G T i)
      (commute_stabilizerPauliProd_stabilizerPauli G U i)
  rw [eq_stabilizerPauliProd_of_commute_all G _ hcomm]
  rw [pauliMul_xset, stabilizerPauliProd_xset, stabilizerPauliProd_xset]

/-- **Multiplying two actions that are known up to a scalar.**  If `U_P = c • U_R` and
`U_Q = d • U_T`, then the action of the product string is the action of `U_{RT}` times
`φ(P,Q) · c · d · φ(R,T)`, where `φ` is the composite phase of `GraphPauliProd.lean`.  The
computation is `pauliApply_mul` applied twice, with the `±1` phases moved across `•`. -/
theorem pauliApply_pauliMul_eq_smul_pauliMul {n : ℕ} (P Q R T : PauliString n)
    {c d : ℂ} (hP : pauliApply P = c • pauliApply R)
    (hQ : pauliApply Q = d • pauliApply T) :
    pauliApply (pauliMul P Q)
      = (pauliPhase P Q * c * d * pauliPhase R T) • pauliApply (pauliMul R T) := by
  funext ψ
  have hPQ : pauliApply (pauliMul P Q) ψ
      = pauliPhase P Q • pauliApply P (pauliApply Q ψ) := by
    have h := pauliApply_mul P Q ψ
    calc pauliApply (pauliMul P Q) ψ
        = (pauliPhase P Q * pauliPhase P Q) • pauliApply (pauliMul P Q) ψ := by
            rw [pauliPhase_mul_self P Q, one_smul]
      _ = pauliPhase P Q •
            (pauliPhase P Q • pauliApply (pauliMul P Q) ψ) := by rw [smul_smul]
      _ = pauliPhase P Q • pauliApply P (pauliApply Q ψ) := by rw [← h]
  have hQψ : pauliApply Q ψ = d • pauliApply T ψ := congrFun hQ ψ
  have hPψ : pauliApply P (pauliApply T ψ) = c • pauliApply R (pauliApply T ψ) :=
    congrFun hP _
  have hRT := pauliApply_mul R T ψ
  calc pauliApply (pauliMul P Q) ψ
      = pauliPhase P Q • pauliApply P (pauliApply Q ψ) := hPQ
    _ = pauliPhase P Q • pauliApply P (d • pauliApply T ψ) := by rw [hQψ]
    _ = pauliPhase P Q • (d • pauliApply P (pauliApply T ψ)) := by
          rw [pauliApply_smul]
    _ = pauliPhase P Q • (d • (c • pauliApply R (pauliApply T ψ))) := by rw [hPψ]
    _ = (pauliPhase P Q * d * c) • pauliApply R (pauliApply T ψ) := by
          rw [smul_smul, smul_smul]
    _ = (pauliPhase P Q * d * c) •
          (pauliPhase R T • pauliApply (pauliMul R T) ψ) := by rw [hRT]
    _ = (pauliPhase P Q * c * d * pauliPhase R T) •
          pauliApply (pauliMul R T) ψ := by
          rw [smul_smul]
          rw [show pauliPhase P Q * d * c * pauliPhase R T
                = pauliPhase P Q * c * d * pauliPhase R T by ring]

/-- **The stabilizer-group predicate is closed under `pauliMul` for an arbitrary edge
set.**  Write `SP = stabilizerPauliProd G P.xset` and `SQ` likewise; the two hypothesis
decompositions replace `U_P` and `U_Q` by `±1` multiples of `U_SP` and `U_SQ`, the
previous lemma computes the product action, and `stabilizerPauliProd_mul` identifies the
remaining string product with `stabilizerPauliProd G (pauliMul P Q).xset`. -/
theorem inStabilizerGroup_pauliMul {n : ℕ} (G : Finset (Fin n × Fin n))
    {P Q : PauliString n} (hP : InStabilizerGroup G P)
    (hQ : InStabilizerGroup G Q) : InStabilizerGroup G (pauliMul P Q) := by
  obtain ⟨c, hc, hPc⟩ := hP
  obtain ⟨d, hd, hQd⟩ := hQ
  refine ⟨pauliPhase P Q * c * d *
      pauliPhase (stabilizerPauliProd G P.xset) (stabilizerPauliProd G Q.xset), ?_, ?_⟩
  · exact mul_eq_one_or_neg_one
      (mul_eq_one_or_neg_one (mul_eq_one_or_neg_one (pauliPhase_eq_one_or_neg_one P Q) hc) hd)
      (pauliPhase_eq_one_or_neg_one _ _)
  · have haction := pauliApply_pauliMul_eq_smul_pauliMul P Q
      (stabilizerPauliProd G P.xset) (stabilizerPauliProd G Q.xset) hPc hQd
    rw [stabilizerPauliProd_mul] at haction
    simpa [pauliMul_xset] using haction

/-- **The one-sided predicate is closed under `pauliMul`, with no simplicity hypothesis**:
membership comes from `inStabilizerGroup_pauliMul`, the support condition from
`pauliSupport_pauliMul_subset_of_subset`. -/
theorem inStabilizerGroupOn_pauliMul {n : ℕ} {G : Finset (Fin n × Fin n)}
    {S : Finset (Fin n)} {P Q : PauliString n}
    (hP : InStabilizerGroupOn G S P) (hQ : InStabilizerGroupOn G S Q) :
    InStabilizerGroupOn G S (pauliMul P Q) :=
  ⟨inStabilizerGroup_pauliMul G hP.1 hQ.1,
    pauliSupport_pauliMul_subset_of_subset hP.2 hQ.2⟩

/-! ## 3. Basic closure properties of `𝔄𝔅` -/

/-- **The trivial string belongs to `𝔄𝔅`**: it is the product of the two trivial strings,
one on each side, with phase `1`. -/
theorem InAB.one {n : ℕ} (G : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    InAB G S (1 : PauliString n) := by
  refine ⟨1, 1, InStabilizerGroupOn.one G S, InStabilizerGroupOn.one G (complFinset S),
    ⟨1, one_ne_zero, ?_⟩⟩
  change pauliApply (⟨∅, ∅⟩ : PauliString n) = (1 : ℂ) •
    pauliApply (pauliMul (⟨∅, ∅⟩ : PauliString n) ⟨∅, ∅⟩)
  rw [pauliMul_one, one_smul]

/-- **Every element supported on `S` belongs to `𝔄𝔅`**: pair it with the trivial string
on the complement. -/
theorem InAB.of_left {n : ℕ} {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)}
    {P : PauliString n} (h : InStabilizerGroupOn G S P) : InAB G S P := by
  refine ⟨P, 1, h, InStabilizerGroupOn.one G (complFinset S), ⟨1, one_ne_zero, ?_⟩⟩
  change pauliApply P = (1 : ℂ) • pauliApply (pauliMul P ⟨∅, ∅⟩)
  rw [pauliMul_one, one_smul]

/-- **Every element supported on the complement belongs to `𝔄𝔅`**: pair the trivial
string on `S` with it. -/
theorem InAB.of_right {n : ℕ} {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)}
    {P : PauliString n} (h : InStabilizerGroupOn G (complFinset S) P) : InAB G S P := by
  refine ⟨1, P, InStabilizerGroupOn.one G S, h, ⟨1, one_ne_zero, ?_⟩⟩
  change pauliApply P = (1 : ℂ) • pauliApply (pauliMul ⟨∅, ∅⟩ P)
  rw [one_pauliMul, one_smul]

/-- **`𝔄𝔅` is closed under `pauliMul`.**  Multiply the left factors on the left and the
right factors on the right; both products stay in their one-sided group by
`inStabilizerGroupOn_pauliMul`, and the four factors can be re-associated because
`PauliString n` is a commutative monoid under `pauliMul`.  The phase of the composite is
the product of the two phases, hence still nonzero. -/
theorem InAB.mul {n : ℕ} {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)}
    {P Q : PauliString n} (hP : InAB G S P) (hQ : InAB G S Q) :
    InAB G S (pauliMul P Q) := by
  obtain ⟨P1, P2, hP1, hP2, c, hc, hPc⟩ := hP
  obtain ⟨Q1, Q2, hQ1, hQ2, d, hd, hQd⟩ := hQ
  refine ⟨pauliMul P1 Q1, pauliMul P2 Q2,
    inStabilizerGroupOn_pauliMul hP1 hQ1, inStabilizerGroupOn_pauliMul hP2 hQ2,
    pauliPhase P Q * c * d * pauliPhase (pauliMul P1 P2) (pauliMul Q1 Q2), ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pauliPhase_ne_zero P Q) hc) hd)
      (pauliPhase_ne_zero _ _)
  · have haction := pauliApply_pauliMul_eq_smul_pauliMul P Q
      (pauliMul P1 P2) (pauliMul Q1 Q2) hPc hQd
    have hstr : pauliMul (pauliMul P1 P2) (pauliMul Q1 Q2)
        = pauliMul (pauliMul P1 Q1) (pauliMul P2 Q2) := by
      change (P1 * P2) * (Q1 * Q2) = (P1 * Q1) * (P2 * Q2)
      ac_rfl
    rw [hstr] at haction
    exact haction

/-! ## 4. The support of an element of `𝔄𝔅` -/

/-- **An element of `𝔄𝔅` is supported on `S ∪ Sᶜ`.**  The right-hand side is the whole
register, so the statement is a sanity check on the definition rather than a constraint;
it records that no qubit outside the two sides can occur. -/
theorem InAB.support_subset {n : ℕ} {G : Finset (Fin n × Fin n)} {S : Finset (Fin n)}
    {P : PauliString n} (_h : InAB G S P) :
    pauliSupport P ⊆ S ∪ complFinset S := by
  rw [union_complFinset]
  exact Finset.subset_univ _

end

end QuantumComplexityTheory.Shallow2DBoundary
