# Limitations

## Reading the result

The [correspondence](THEOREMS.md) relates one edition of the manuscript to one frozen library. A successful build establishes that Lean accepts the declarations in that environment. It cannot certify the translation from prose, the economic plausibility of the assumptions or the completeness of an informal proof. The examples, counterexamples and subsidiary obligations overlap. The number of records therefore has no interpretation as a count of independent theorems.

The [assumptions](ASSUMPTIONS.md) and each Lean type delimit the result. In particular, uniqueness of smooth valuation equilibrium alone does not imply convergence. A conclusion almost surely at each fixed sensitivity need not hold on one common event for every sensitivity. The limiting orbit in [Theorem E.1](claims/e.md#theorem-e1) may depend on the sample path. The market results concern the specified classes of promotion rules and the stated order of limits. A general communicating Markov decision process is outside this formalization.

## Axiom reporting

Two entries of the ordinary declaration sweep have empty axiom lists that understate the actual dependencies.

- `CQL.ExponentialLearning.Counts`
- `CQL.ExponentialLearning.Counts.ctorIdx`

The supplementary comparison at the verified revision reproduced the omissions by varying the visit order in the Lean 4.36.0 collector. The [targeted traversal](../verification/lean/Counts.lean) independently follows references from types, bodies and constructors. It reaches **all three** permitted axioms from both names. Neither name is cited directly in the claim table. The comparison for the 2,564 cited names agreed with the underlying dependency analysis.

The [declaration test](../verification/DECLARATIONS.md) checks both the original output and the targeted traversal. Matching an empty list in the former cannot establish axiom independence. The tests permit propositional extensionality, classical choice and quotient soundness. Axiom reports also do not express assumptions passed as theorem arguments.

## Visibility of private equations

A supplementary check of the exported module records failed in both roots. Some generated private equation theorems refer to definitions that an ordinary import of their defining module leaves unavailable. The same equation can occur in both roots.

| Observation | `CQL` | `CQLConditional` |
| --- | ---: | ---: |
| Defining modules affected | 31 | 7 |
| Private equations with missing references at the defining module | 39 | 7 |
| Equations still affected after importing the whole root | 38 | 6 |
| Missing targets reached from the eligible nonprivate local names in the exported graph | 0 | 0 |

All seven conditional cases also occur in the ordinary table. The [direct experiment](../verification/visibility/Probe.lean) takes each affected equation’s type and proof and submits them to the Lean kernel under a fresh name. The ordinary import rejects all 39 submissions on a predicted missing constant. With `import all` the same 39 submissions succeed. These are fresh checks of stored private equation records. They differ from elaborating user code that refers to a public theorem.

To run this experiment alone after building, use

```bash
python3 -IB scripts/diagnose_visibility.py --output ../visibility-reports
```

The program exits successfully only if it reproduces the documented rejections, acceptances and missing dependencies. See the [defining modules](../verification/visibility/results.tsv), [ordinary records](../verification/visibility/CQL-absent.tsv) and [conditional records](../verification/visibility/CQLConditional-absent.tsv).

The original exported-graph analysis started from 15,858 eligible nonprivate local names in the [ordinary view](../verification/visibility/CQL-graph.json) and 2,402 in the [conditional view](../verification/visibility/CQLConditional-graph.json). These starting sets and the axiom sweeps use different inclusion criteria. Within the selected graph, the search reached neither a missing target nor a private local declaration. Following hidden implementation bodies can reach affected equations. The publication diagnostic repeats the direct experiments and preserves the earlier graph summaries. It makes no general guarantee about arbitrary imports, elaboration or reduction.

## Reproducibility boundary

The extended checks exercise one source snapshot. Earlier test programs run against **that same snapshot**. The checks do not rebuild earlier revisions or reconstruct the private review process. They also do not repeat every independent diagnostic from development. The [verification record](../verification/README.md) specifies the retained evidence.

The procedure uses Lean, Lake, the system toolchain and pinned upstream packages. The recorded build reused compiled upstream dependencies. A check of their tracked revisions leaves the provenance of any precompiled artifacts as a separate trust assumption. The commands do not bootstrap Lean from source or invoke a second proof kernel. The finite arithmetic experiments check selected cases. General mathematical claims depend on the Lean proofs and the accuracy of the formal statements.
