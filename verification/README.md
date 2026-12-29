# Verification record

The [reproduction guide](../docs/REPRODUCIBILITY.md) gives the commands. The [methodology](../docs/METHODOLOGY.md) defines the edition and the unit of analysis. Read the [limitations](../docs/LIMITATIONS.md) alongside the counts.

## Frozen source

The verified development revision is `56397a36002ba3b03683d10874a211fb288df41c`. Its original Git tree was `3f9dd019102fac563f13596302adc615286e36c3`. These identify the source of the extracted library. The publication repository has its own history.

The [input manifest](inputs.sha256) identifies the files carried over byte for byte. It covers 1,609 Lean files in `CQL/`, two top-level Lean imports, one example file, the toolchain and two Lake files, seven external Lean files and their licence. The 1,623 files were matched against the development revision. To check them from this repository's root, run

```bash
python3 -IB scripts/check_inputs.py
```

The [manifest of dependencies](../lake-manifest.json) pins nine upstream Git revisions. The [vendor manifest](vendor.sha256) independently identifies the fixed-point code. The other publication files supply documentation, search, checks and evidence.

## Reference observations

The original clean run ended on 29 December 2026. Its [summary](reference/complete-review.log), [driver output](reference/driver.log), [toolchain](reference/toolchain.log), [tested revision](reference/revision.log) and [exit code](reference/exit-code.txt) are preserved verbatim. These are selected records from evidence commit `46fead3cc78d374c1628fcaefd01111c36a0a985`. The original complete file inventory has SHA-256 `53a6780261cbcaab33fa771b092c9926cd2982a6378e379423ce11e07f88e6cb`. The original archive and review history are separate. The [publication run](RECEIPT.md) records execution using the scripts distributed here.

| Check | Expected observation |
| --- | --- |
| Strict build | Both roots, 10,629 Lake jobs including dependencies, then a repeat build and core examples |
| Main import | 1,601 local modules, 15,827 ordinary and 18,242 private-inclusive reports |
| Conditional import | 246 local modules, 2,290 ordinary and 2,727 private-inclusive reports |
| Manuscript citations | 818 records, 4,660 associations, 2,564 distinct ordinary Lean names and zero conditional citations |
| External fixed-point library | 185 declarations in seven modules, 23 additional client and application reports |
| Library probes | 48 reports |
| Production programs | 1,560 checked inputs and 32,371 axiom reports, counting repetitions |
| Other Lean programs | 178 compatibility programs and 42 additional checks |
| Arithmetic | Nine executable experiments with exact output comparisons |

The two roots share 236 modules. A private-inclusive count contains the ordinary count. The counts should not be added as independent declarations. The [declaration notes](DECLARATIONS.md) specify the comparisons and two exceptions.

## What the clients do

A client is a small Lean program that imports the library and exercises a result from the point of view of a user. The [primary manifest](regressions/manifest.tsv) contains the production and compatibility programs. The [additional manifest](regressions/additional.tsv) covers the other programs. Each row specifies a source digest, compilation mode, dependencies on earlier clients and a digest of the expected output. The two compressed archives contain only Lean text, with the original relative paths needed for imports and generated names.

The [client checker](../scripts/check_clients.py) checks the archives before extracting anything. It uses the exact input given to Lean in the reference run, including assembled sources. `run` invokes Lean on a file, `stdin` supplies its bytes through standard input and `export` also writes a temporary module. The latter is available to dependent clients. Temporary modules are isolated from the library. Every program runs with warnings treated as errors and must match its expected output. For five specified production inputs, the axiom parser recognizes the recorded universe annotations on `Classical.choice` and `Quot.sound`. The byte comparison remains exact.

The 178 compatibility programs test the current library. No check in this distribution builds historical revisions. The additional 42 include the two root clients, examples, application tests and composite programs. The [arithmetic inputs](grids/checks.tsv) provide supplementary tests of exact calculations and boundary cases.

## Supplementary findings

The [axiom reference](axiom-reference.json) records the digests of the selected transcripts and inputs. The [independent traversal](lean/Counts.lean) reaches three permitted axioms from each of two uncited declarations whose original reports were empty.

The [visibility probe](visibility/Probe.lean) reproduces 39 rejections after ordinary imports and 39 acceptances after `import all`. The [owner table](visibility/results.tsv), [log digests](visibility/reports.sha256) and graph summaries come from the separate supplementary comparison at the same library revision. The two strict visibility checks failed. The [diagnostic script](../scripts/diagnose_visibility.py) requires exactly the expected failures and control outcomes. It does not issue a general certificate of dependency visibility.
