# QuantumComplexityTheory

Lean 4 formalization of the quantum complexity theory research line: the boundary of shallow two-dimensional circuits (cut rank, rank-one criteria, the decision complexity of explicit circuit families, entropy and conditional-mutual-information chains, graph states and stabilizers, light-cone independence, and the chain of premises from purity criteria to the frontier theorem), together with the classical-oracle separation model, legacy propositions of the QMA-QCMA relation, the classical comparison for an image-search model, quantum-PCP normalization, circuit-simulation cost, conservative exchange with partial mixing and East glass relaxation. This is a public snapshot exported from the QuantumAtlas open-question research repository. It contains only Lean sources, strict consumers and a short formalization note — no question cards, research drafts or internal review records.

- Package: `QuantumComplexityTheory`; test library: `QuantumComplexityTheoryTests`.
- Toolchain: `leanprover/lean4:v4.35.0`, `autoImplicit = false`.
- Dependency: the public [`qatlib`](https://github.com/quantum-atlas-ai/qatlib) library pinned at `724710d0eb110c0f5c28c9e1efa3a9e8f2c251d7` (with its transitive dependencies Mathlib, Physlib, …). No private dependency.
- License: Apache-2.0; provenance and the exact export changes are in [NOTICE](NOTICE).

## Contents

394 library modules and 32 strict consumer files in 9 research units:

| Unit | Modules | Contents |
| --- | ---: | --- |
| `Shallow2DBoundary` | 369 | The boundary of shallow two-dimensional circuits: cut rank, rank-one criteria and the tensor witness, the decision complexity of explicit circuit families such as V_even and V_alt, entropy and conditional-mutual-information chains, graph states and stabilizers, light-cone independence, and the chain of premises from purity criteria to the frontier theorem |
| `BQPPH` | 5 | An integer representation of explicit two-fold Forrelation, exact integer thresholds and Boolean phase elimination, and the classical-oracle separation model; the model modules state that the legacy model does not represent a standard BQP/PH oracle machine and that the finite identities assert no complexity-class inclusion or separation |
| `QmaQcmaRelation` | 2 | Definitions of three legacy propositions (QMA membership of the spectral language, that the spectral language is not in QCMA, and a uniform complexity encoding that would give both), with proofs that the latter two are false |
| `NPAdvantage` | 6 | The classical comparison for the image-search model: correctness of the finite-list classical image scan, explicit finite coefficient scanning, and the definition of quality-threshold success with four properties |
| `QuantumPCP` | 1 | Exact normalization under copying and zero padding: copying every term equally leaves the normalized matrix unchanged, and appending literal zero checks reduces it by the ratio of the term counts |
| `CircuitSimulationCostFrontier` | 1 | The SOP variable graph of the H-CZ-T-H construction: the combinatorial part of Lemma 7 of arXiv:2605.29944 |
| `Foundations/Analysis` | 6 | Analytic tools: a cubic coefficient witness turned into a remainder lower bound, covariance lost by conditioning an orthogonal product, local positivity from a gap and a pair-flip cross term, a relative Gram comparison for the graph logarithmic remainder, left-relative composition through the reference heat operator, and finite weighted Cauchy–Schwarz bounds |
| `ConservativeExchangePartialMixing` | 2 | A finite phase sum, one-failure contraction and a transcript-tilting inequality, and diagonal and transcript penalties in the low-frequency cosine test |
| `EastTerminalGlassRelaxation` | 2 | Single-site East duality and the finite matrix-power observation identity, and legal prefix routes with a capacity obstruction for East absorption blocks |

The modules and the scope of each unit are in [docs/formalization.md](docs/formalization.md). `verification/QuantumComplexityTheoryTests/` holds the strict consumers: independent modules that import the library interfaces and check public theorem types, definitional unfolding and small-instance conclusions. `AxiomAudit.lean` audits the axiom closure of every theorem in the library at compile time; only `propext`, `Classical.choice` and `Quot.sound` are allowed, and any other axiom fails the build.

## Build

```bash
lake exe get_cache   # fetch the prebuilt outputs of the public library and its dependencies
lake build           # build the library and all strict consumers (including the axiom audit)
```

## Optional remote verification

For a small, complete module closure, [Qatlib Lean Verification](https://lean-lsp.qatlas.chenzhaoyun.com) can run a remote build and independent axiom audit. Follow the [shared guide](https://github.com/quantum-atlas-ai/qatlib-tools/blob/main/docs/en/verification.md#remote-verifier) to compare this repository's Qatlib `rev` with the actual revision reported by the service's `/healthz`; submit only when they agree. A run counts as passed only when it reports `passed` and its diagnostics contain `AXIOM_AUDIT_OK`; a remote result does not replace the full build above or the CI of this repository.

## Maintenance

This repository began as a public snapshot of one research line, exported from the QuantumAtlas open-question research repository; the source commit and every change made during the export are recorded in `NOTICE`. Since the backfill recorded there, the Lean sources and strict consumers of this line are maintained here: changes are proposed as pull requests to this repository and judged by its GitHub Actions, while question cards and research drafts stay in the source repository. Module paths and namespaces were renamed as described in `NOTICE`; use the source commit when comparing the snapshot with the source repository.
