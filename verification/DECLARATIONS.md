# Declaration checks

After a strict build of both roots, run the following from the repository root. The transcript directory must be new.

```bash
python3 -B scripts/check_axioms.py --output ../declaration-reports
python3 -B scripts/check_axioms.py --check-logs ../declaration-reports
```

The first command launches Lean through Lake and saves the observations. Omitting `--output` runs the same checks in memory. The second command validates existing files without running Lean. A successful readback certifies agreement with the saved reference. It cannot establish that the logs came from a particular local build.

## What the comparison measures

The [checker](../scripts/check_axioms.py) follows transitive imports in the compiled environment with [Discover.lean](lean/Discover.lean). It runs [Exports.lean](lean/Exports.lean) once with an ordinary import and once with `import all` for every reachable project module in that root. The second view must contain all the reports in the first, plus additional private declarations. Module counts include the root and exclude external modules.

| Root | Project modules | Ordinary sweep | Private-inclusive sweep | Distinct names cited by the register |
|---|---:|---:|---:|---:|
| `CQL` | 1,601 | 15,827 | 18,242 | 2,564 |
| `CQLConditional` | 246 | 2,290 | 2,727 | 0 |

The roots share 236 modules. The ordinary root excludes `CQL.Conditional` modules. The [claim table](claims.tsv) associates 818 overlapping records with declarations. The checker compares each identifier’s set of citations with the archived associations, then reconstructs a Lean client with `#check` and `#print axioms` for every distinct cited name. All these names belong to the ordinary sweep. The conditional client imports its root without requesting any claims.

The [vendor check](lean/Vendor.lean) covers 185 declarations in the [seven pinned fixed-point modules](vendor.sha256). Three small compatibility fixtures retain their original [source](lean/Audit/M15/independent-brouwer/Source.lean), [client](lean/Audit/M15/independent-brouwer/Client.lean) and [application](lean/Audit/M15/brouwer-release/Applications.lean) paths relative to `verification/lean`. Lean includes the module path in generated private names. The checker compiles these fixtures in temporary storage and compares 23 axiom reports. A separate [library probe](lean/Probe.lean) checks 48 project and Mathlib names.

## Reference data

[The reference file](axiom-reference.json) identifies the tested source and the commit containing the original clean receipt. Its `receipt_sha256` entries cover the twelve selected client sources and transcripts after gzip decompression where applicable. Standard output must agree byte for byte, including type displays. The two module lists and the additional dependency test below are recorded separately. All checks use SHA-256.

* For each root, sort the module names and write one per line.
* For the citation digest, sort the rows by identifier. Write each identifier, a tab, and its sorted declaration names separated by a single space.
* For the query digest, sort the Lean query files by path relative to `verification/lean`. Write the SHA-256 of each file, two spaces and its relative path with forward slashes.

Use UTF-8 and terminate every line with LF. The [vendor manifest](vendor.sha256) hashes source files and the upstream licence relative to `vendor/lean4-fixed-point`.

## Limits on interpretation

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The two ordinary sweeps preserve empty lists for `CQL.ExponentialLearning.Counts` and `CQL.ExponentialLearning.Counts.ctorIdx`. Those lists understate the actual dependencies. Neither name is cited directly in the register. A separate [targeted traversal](lean/Counts.lean) follows references from types, bodies and inductive constructors in the kernel environment. It checks paths to all three axioms for both names, with `Nat` and `Classical.choice` as controls. The expected output is the corresponding subset of the original supplementary diagnostic.

The comparison does not repeat the separate private-equation visibility study. That study found unresolved references in 39 private equations under ordinary imports of their defining modules in the ordinary root and seven in the conditional root. Agreement of the selected transcripts gives no general guarantee about arbitrary consumer imports, elaboration or reduction. Correspondence with the manuscript requires separate mathematical review.
