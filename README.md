# Coarse Q-learning in Lean 4

**Aviman Satpathy** · Formalization of Chapter 1 · Version 1.0.0-rc.1

A learner gives a single score to several distinct products. Raising that score can change which products the learner observes, even if all rewards are stationary. When does learning converge? Can a unique smooth valuation equilibrium coexist with persistent cycling? How does a seller’s choice of which products to promote affect long-run sales?

This repository accompanies *Learning to Choose with Categories: Theory and an Application to Algorithmic Prominence* by **Philippe Jehiel and Aviman Satpathy**. The [theorem index](docs/THEOREMS.md) follows the manuscript of 24 December 2026, including Appendices A–I. The manuscript is distributed separately.

[Model](docs/MODEL.md) · [Assumptions](docs/ASSUMPTIONS.md) · [Selected results](docs/RESULTS.md) · [Verification](docs/REPRODUCIBILITY.md) · [Limitations](docs/LIMITATIONS.md)

## Three entry points

| Question | Manuscript | Lean |
| --- | --- | --- |
| When does corrective feedback give a unique, globally stable joint equilibrium? | [Theorem 4](docs/claims/main.md#theorem-4) | [Covariance condition and conclusion](CQL/Dynamics/CorrectiveFeedback.lean#L86) |
| Can valuations cycle almost surely despite a unique smooth valuation equilibrium? | [Theorem E.1](docs/claims/e.md#theorem-e1) | [Three-menu example](CQL/CycleCapture/Example.lean#L63) |
| When is promoting only the high state uniquely optimal? | [Proposition G.17](docs/claims/g.md#proposition-g17) | [Three-state optimum](CQL/Prominence/ThreeCostOptimum.lean#L85) |

The [correspondence table](verification/claims.tsv) covers **100 named statements**, including definitions, assumptions and a remark. Its **818 overlapping records** include subclaims, examples and intermediate steps. They cite [2,564 distinct declarations](verification/declarations.tsv), all accessible through `import CQL`. The supplementary [conditional library](CQLConditional.lean) is separate. See [how the correspondence was assessed](docs/METHODOLOGY.md).

## Reproduce the results

Use Git, Bash, Python 3.10 or later and Lean through Elan. The [toolchain](lean-toolchain) selects Lean 4.36.0. The [lock file](lake-manifest.json) pins Mathlib and eight other dependencies. From a fresh checkout, run

```bash
lake exe cache get
./scripts/verify.sh --cold
```

This checks the inputs and index, runs nine arithmetic experiments, builds both libraries with warnings treated as errors, repeats the build and compiles [the examples](Tests/Core.lean). For the extended checks, use `./scripts/verify.sh --full --output ../cql-reports`. The [reproduction guide](docs/REPRODUCIBILITY.md) gives the full clean procedure, resource requirements and instructions for [offline search](docs/REPRODUCIBILITY.md#offline-index).

To inspect the first result in Lean after building, try

```lean
import CQL

#check CQL.CovarianceOnBox.mainTheorem4
#print axioms CQL.CovarianceOnBox.mainTheorem4
```

## Interpreting verification

The [clean run of 29 December 2026](verification/RECEIPT.md) completed 10,629 Lake jobs. All 1,780 Lean test programs matched their recorded outputs. The [transcripts and checksums](verification/reproduction.zip) can be inspected without rebuilding Lean.

The [verification record](verification/README.md) distinguishes Lean type checking, comparison with recorded outputs and the mathematical judgment that a Lean statement captures a manuscript claim. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Two uncited declarations have incomplete axiom reports. A separate diagnostic found visibility failures for 39 private equations. [Known limitations](docs/LIMITATIONS.md) explains the affected imports and how to reproduce the findings.

## Citation and licence

Cite Aviman Satpathy, *Coarse Q-learning in Lean 4*, version 1.0.0-rc.1, with the revision tested. Cite the paper separately when using its results. [CITATION.cff](CITATION.cff) and [BibTeX](CITATION.bib) give both records. The [methodology](docs/METHODOLOGY.md#authorship-and-review) describes the use of AI assistance.

The original software and documentation are covered by the [MIT licence](LICENSE). The seven vendored files from The-Anh Vu-Le’s [fixed-point library](vendor/lean4-fixed-point/README.cql.md) retain their [Apache 2.0 licence](vendor/lean4-fixed-point/LICENSE). The software licence does not cover the manuscript.

[Changes](CHANGELOG.md) · [Contributing](CONTRIBUTING.md)
