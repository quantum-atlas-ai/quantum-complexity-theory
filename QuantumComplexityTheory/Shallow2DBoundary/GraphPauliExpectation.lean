import QuantumComplexityTheory.Shallow2DBoundary.GraphStabilizerAction

/-!

# shallow-2d formalization: linearity and multiplicativity of the Pauli expectation

This file is **infrastructure** for the graph-state / stabilizer line (`P9.116`,
`P9.117`, `P9.118`, `P9.141`).  It continues `GraphPauli.lean`
(`pauliExpectation ψ P = ∑ x, conj (ψ x) * pauliApply P ψ x`), `GraphPauliProd.lean`
(`pauliMul`, `pauliPhase`, `pauliApply_mul`, `pauliPhase_eq_one_or_neg_one`) and
`GraphStabilizerAction.lean` (`IsStabilizerUpToPhase`, `pauliExpectation_eq_of_smul`),
and records the two elementary ways a scalar can be pulled out of an expectation, and
the corresponding **product rule**.

* §1 **the state argument is sesquilinear, not linear.**  Scaling the state by `c` scales
  the expectation by `star c * c`, i.e. by `‖c‖²`
  (`pauliExpectation_smul`).  The factor is `star c * c` and not `c`: the expectation
  `⟨ψ| P |ψ⟩` is linear in `P |ψ⟩` but conjugate-linear in `⟨ψ|`.  Consequently a global
  phase (`star c * c = 1`) leaves the expectation unchanged
  (`pauliExpectation_smul_of_star_mul_eq_one`);
* §2 **the operator argument is linear.**  If `R` acts on `ψ` exactly as `c` times the
  action of `P`, then the expectation of `R` is `c` times that of `P`
  (`pauliExpectation_eq_mul_of_apply_eq_smul`).  This is the scalar-extraction step that
  the product rule uses, and it needs no normalisation of `ψ`;
* §3 **the product rule.**  If `Q` stabilises the graph state up to phase, then the
  product string `pauliMul P Q` has expectation equal to `c` times the expectation of
  `P`, with a single `±1` constant `c` (`pauliExpectation_pauliMul_of_stabilizer`).
  The constant is explicitly `pauliPhase P Q * c_Q`, where `c_Q` is the sign by which
  `Q` acts; it is **not** claimed to be `1`, and the theorem does not say how to decide
  its sign;
* §4 **the `±1` corollary.**  If in addition `P` stabilises up to phase, the expectation
  of the product string is `1` or `-1`
  (`pauliExpectation_pauliMul_pm_one`), and if `P` is arbitrary while `Q` stabilises
  exactly, the expectation of the product is `pauliPhase P Q` times that of `P`
  (`pauliExpectation_pauliMul_of_isStabilizer`, the case `c_Q = 1` of §3).

Boundary: this is an **expectation-algebra** layer only.  It does **not** prove that a
non-stabiliser Pauli string has expectation `0`, does not determine the sign of the
product string in general, does not define the stabilizer group, the minimum weight of a
stabilizer element or `t_×`, and it does not claim any of `P9.116`, `P9.117`, `P9.118`,
`P9.141`.
-/

namespace QuantumComplexityTheory.Shallow2DBoundary

noncomputable section

/-! ## 1. Scaling the state: the expectation is sesquilinear -/

/-- **Scaling the state scales the expectation by `star c * c`.**  The expectation
`pauliExpectation ψ P = ∑ x, conj (ψ x) * pauliApply P ψ x` is conjugate-linear in the
first factor and linear in the action: replacing `ψ` by `x ↦ c * ψ x` multiplies the
bra by `star c` and the ket by `c`, so the whole sum picks up `star c * c = ‖c‖²`.

This is the mathematically correct form of "pulling the scalar `c` out of the
expectation".  A factor `c` alone is **not** available in general: on `n = 0` with the
trivial state `ψ = 1`, the trivial Pauli string and `c = 2`, the left-hand side is `4`
while `c * pauliExpectation ψ P` is `2`. -/
theorem pauliExpectation_smul {n : ℕ} (ψ : State n) (P : PauliString n) (c : ℂ) :
    pauliExpectation (fun x => c * ψ x) P = (star c * c) * pauliExpectation ψ P := by
  have happly : ∀ x, pauliApply P (fun x => c * ψ x) x = c * pauliApply P ψ x := by
    intro x
    rw [pauliApply_apply, pauliApply_apply]
    ring
  unfold pauliExpectation
  calc ∑ x, star ((fun x => c * ψ x) x) * pauliApply P (fun x => c * ψ x) x
      = ∑ x, (star c * c) * (star (ψ x) * pauliApply P ψ x) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [happly x, star_mul]
        ring
    _ = (star c * c) * ∑ x, star (ψ x) * pauliApply P ψ x := by
        rw [Finset.mul_sum]

/-- **A global phase does not change the expectation.**  If `star c * c = 1` (for
instance `c` of unit modulus, such as `c = ±1` or `c = ±i`), multiplying the state by
`c` leaves every Pauli expectation unchanged.  This is the physical statement that the
global phase of a state is unobservable. -/
theorem pauliExpectation_smul_of_star_mul_eq_one {n : ℕ} (ψ : State n) (P : PauliString n)
    {c : ℂ} (hc : star c * c = 1) :
    pauliExpectation (fun x => c * ψ x) P = pauliExpectation ψ P := by
  rw [pauliExpectation_smul, hc, one_mul]

/-! ## 2. Extracting a scalar from the action -/

/-- **Scalar extraction in the operator argument.**  If the Pauli string `R` acts on `ψ`
exactly as `c` times the action of `P` (`pauliApply R ψ = c • pauliApply P ψ`), then the
expectation of `R` is `c` times the expectation of `P`.  No normalisation of `ψ` is
needed: this is pure linearity of the sum in the second factor. -/
theorem pauliExpectation_eq_mul_of_apply_eq_smul {n : ℕ} (ψ : State n)
    {P R : PauliString n} {c : ℂ} (h : pauliApply R ψ = c • pauliApply P ψ) :
    pauliExpectation ψ R = c * pauliExpectation ψ P := by
  unfold pauliExpectation
  rw [h]
  simp only [Pi.smul_apply, smul_eq_mul]
  calc ∑ x, star (ψ x) * (c * pauliApply P ψ x)
      = ∑ x, c * (star (ψ x) * pauliApply P ψ x) := by
        refine Finset.sum_congr rfl (fun x _ => by ring)
    _ = c * ∑ x, star (ψ x) * pauliApply P ψ x := by
        rw [Finset.mul_sum]

/-! ## 3. The product rule -/

/-- **The product rule with an explicit sign.**  If `Q` acts on the graph state as
`d • graphState G`, then applying `pauliMul P Q` is the same as applying `P` and then
multiplying by the single constant `pauliPhase P Q * d`.  Hence

`⟨G| pauliMul P Q |G⟩ = (pauliPhase P Q * d) * ⟨G| P |G⟩`.

No hypothesis on `P` and no normalisation of the graph state are needed: this is the
composition law `pauliApply_mul` followed by scalar extraction (§2). -/
theorem pauliExpectation_pauliMul_of_smul {n : ℕ} (G : Finset (Fin n × Fin n))
    {P Q : PauliString n} {d : ℂ} (hQ : pauliApply Q (graphState G) = d • graphState G) :
    pauliExpectation (graphState G) (pauliMul P Q) =
      (pauliPhase P Q * d) * pauliExpectation (graphState G) P := by
  have hmul := pauliApply_mul P Q (graphState G)
  rw [hQ, pauliApply_smul] at hmul
  -- `hmul : d • pauliApply P (graphState G) = pauliPhase P Q • pauliApply (pauliMul P Q) (graphState G)`
  have hX : pauliApply (pauliMul P Q) (graphState G)
      = (pauliPhase P Q * d) • pauliApply P (graphState G) := by
    have h := congrArg (fun s => pauliPhase P Q • s) hmul
    simpa [smul_smul, pauliPhase_mul_self P Q] using h.symm
  exact pauliExpectation_eq_mul_of_apply_eq_smul (graphState G) hX

/-- **The expectation of `pauliMul P Q` when `Q` stabilises up to phase.**  This is
`pauliExpectation_pauliMul_of_smul` with the sign `d = ±1` produced by
`IsStabilizerUpToPhase`.  The constant `pauliPhase P Q * d` is packaged existentially
together with the proof that it is `±1`. -/
theorem pauliExpectation_pauliMul_of_stabilizer {n : ℕ} (G : Finset (Fin n × Fin n))
    {P Q : PauliString n} (hQ : IsStabilizerUpToPhase G Q) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
      pauliExpectation (graphState G) (pauliMul P Q) =
        c * pauliExpectation (graphState G) P := by
  obtain ⟨d, hd, hQd⟩ := hQ
  exact ⟨pauliPhase P Q * d,
    mul_eq_one_or_neg_one (pauliPhase_eq_one_or_neg_one P Q) hd,
    pauliExpectation_pauliMul_of_smul (P := P) G hQd⟩

/-- **The exact-stabiliser case of the product rule.**  If `Q` stabilises the graph state
exactly (`d = 1`), the remaining constant is the composite phase `pauliPhase P Q`. -/
theorem pauliExpectation_pauliMul_of_isStabilizer {n : ℕ} (G : Finset (Fin n × Fin n))
    {P Q : PauliString n} (hQ : IsStabilizer G Q) :
    pauliExpectation (graphState G) (pauliMul P Q) =
      pauliPhase P Q * pauliExpectation (graphState G) P := by
  have hQd : pauliApply Q (graphState G) = (1 : ℂ) • graphState G := by
    rw [one_smul]
    exact hQ
  have h := pauliExpectation_pauliMul_of_smul (P := P) G hQd
  simpa using h

/-! ## 4. The `±1` corollary for two stabilising strings -/

/-- **Two strings that stabilise up to phase have a product expectation `±1`.**  The
product string stabilises up to phase (`isStabilizerUpToPhase_pauliMul`), and a state sent
to `c • ψ` has expectation `c` (`pauliExpectation_eq_of_smul`), with `c = ±1` and
`‖graphState G‖ = 1`. -/
theorem pauliExpectation_pauliMul_pm_one {n : ℕ} (G : Finset (Fin n × Fin n))
    {P Q : PauliString n} (hP : IsStabilizerUpToPhase G P)
    (hQ : IsStabilizerUpToPhase G Q) :
    pauliExpectation (graphState G) (pauliMul P Q) = 1 ∨
      pauliExpectation (graphState G) (pauliMul P Q) = -1 := by
  obtain ⟨c, hc, hcapp⟩ := isStabilizerUpToPhase_pauliMul G hP hQ
  rw [pauliExpectation_eq_of_smul (graphState G) (pauliMul P Q) hcapp
    (normSq_graphState G)]
  exact hc

/-- **A stabilising string itself has expectation `±1`.**  This is the single-string case
of `pauliExpectation_pauliMul_pm_one` (`P` stabilises up to phase, so
`pauliExpectation (graphState G) P = c` for a sign `c`). -/
theorem pauliExpectation_eq_pm_one_of_stabilizer {n : ℕ} (G : Finset (Fin n × Fin n))
    {P : PauliString n} (hP : IsStabilizerUpToPhase G P) :
    pauliExpectation (graphState G) P = 1 ∨ pauliExpectation (graphState G) P = -1 := by
  obtain ⟨c, hc, hcapp⟩ := hP
  rw [pauliExpectation_eq_of_smul (graphState G) P hcapp (normSq_graphState G)]
  exact hc

end

end QuantumComplexityTheory.Shallow2DBoundary
