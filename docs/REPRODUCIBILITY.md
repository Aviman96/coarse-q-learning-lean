# Reproducing Chapter 1

Use the tag `v1.0.0-rc.1` or record the exact commit of your checkout. The commands below run from the project root. They use the files in this repository and the upstream dependencies in the [Lake manifest](../lake-manifest.json). They require no access to the development repository or the manuscript.

## Quick inspection

With Python 3.10 or later and Bash, run

```bash
./scripts/verify.sh --static
```

This checks the frozen inputs, reference files, archived Lean client sources, declaration assignments, manuscript links and generated Markdown. Six negative controls test whether the checkers reject deliberately altered inputs and reports. It also executes nine Python arithmetic experiments. A successful static check says nothing about whether Lean compiled the library locally.

## Environment

The reference platform is 64-bit Linux. Install Git, Bash, Python 3.10 or later and [Elan](https://github.com/leanprover/elan). The checks use only the Python standard library. The [toolchain file](../lean-toolchain) selects Lean 4.36.0. The expected compiler commit is `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Mathlib is pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The seven source files for the fixed-point theorem are [vendored](../vendor/lean4-fixed-point/README.cql.md).

The [clean publication run](../verification/RECEIPT.md) took 5 hours, 16 minutes and 50 seconds on a Linux system with a four-core CPU quota and cached upstream dependencies. As a planning estimate, provide 16 GiB RAM and at least 25 GiB free disk space, including the toolchain, dependencies, caches and temporary outputs. The measured toolchain and installed upstream packages together occupied about 10.4 GiB. If memory is limited, use one client process and set `LEAN_NUM_THREADS=1`. Time and disk use vary with the platform and cache.

## Clean extended run

Use an empty destination for the clone and a new directory for the reports. Access to the repository is required for the clone. If using a source archive, start inside its extracted directory and omit the first two commands.

```bash
git clone --branch v1.0.0-rc.1 --depth 1 https://github.com/Aviman96/coarse-q-learning-lean.git
cd coarse-q-learning-lean
lean --version
lake --version
lake exe cache get
export LEAN_NUM_THREADS=2
./scripts/verify.sh --cold --full --jobs 2 --output ../cql-reports
```

The cache command downloads upstream artifacts and can require substantial network access. The checked-in manifest supplies the dependency revisions. Running `lake update` can change them. The strict comparison expects the supplied pins. Elan must select the project toolchain even if a different default is installed.

The [verification driver](../scripts/verify.sh) stops on a failed check. It requires a new output directory whose parent exists. The following options can be combined as described by `./scripts/verify.sh --help`.

| Option | Effect |
| --- | --- |
| No mode flag | Run the static checks, build both roots, check the installed Git revisions, repeat the build and compile [Tests/Core.lean](../Tests/Core.lean). |
| `--cold` | Refuse an existing `.lake/build` directory. Use a fresh checkout. Upstream artifacts may be cached. |
| `--full` | Also run the declaration sweeps, the private-equation diagnostic and 1,780 client programs on this library. |
| `--jobs N` | Limit simultaneous client processes. The default is one. Lake parallelism is a separate setting. |
| `--output DIR` | Write logs and validate the saved extended transcripts. Write `PASS` only after all requested steps succeed. |

For a shorter build, use `./scripts/verify.sh --cold` in place of the last command. A later `./scripts/verify.sh --full` can reuse the local build. The underlying build and example commands are

```bash
lake --wfail -KwarningAsError=true build
lake env lean -DwarningAsError=true Tests/Core.lean
```

The default targets are [`CQL`](../CQL.lean) and [`CQLConditional`](../CQLConditional.lean). A build of a single file or of the first target alone does not reproduce the extended checks.

## Expected observations

Compare with the [verification record](../verification/README.md). The reference build reports 10,629 Lake jobs including dependencies. The checks compare both module closures, all 2,564 cited names, the selected axiom reports, 1,560 production programs, 178 compatibility programs and 42 further programs. There are 32,371 production axiom reports with repetitions. The [known limitations](LIMITATIONS.md) include two incomplete axiom lists and **39 expected ordinary-import rejections**. A successful diagnostic reproduces the rejections and the positive controls.

After an extended run with saved reports, inspect them again without Lean using

```bash
python3 -IB scripts/check_axioms.py --check-logs ../cql-reports/declarations
python3 -IB scripts/diagnose_visibility.py --check-logs ../cql-reports/visibility
python3 -IB scripts/check_clients.py --check-logs ../cql-reports/clients
```

Readback establishes equality with the expected observations. Only a fresh run tests the local compiler and proof source. If output differs, retain the first failing log, the Git revision, toolchain versions and manifest hash. An interrupted attempt leaves a partial directory without a completion marker. Choose another directory when retrying.

## Offline use

A source archive contains the library, fixed-point files, dependency pins, scripts and reference data. To run Lean without a network connection, first install the exact toolchain and prepare `.lake/packages` with all nine pinned Git checkouts and their compatible build products. A copy of the prepared package directory must retain the Git metadata used for the revision check. Start with no project `.lake/build` and omit `lake exe cache get` on the disconnected machine. The two source tables, Markdown pages, static checks and search index need no installed Lean packages.

## Offline index

Generate a self-contained HTML reader from a checkout or source archive with

```bash
python3 -IB scripts/catalogue.py --html build/Chapter-1-Explorer.html
```

Open the new file locally with JavaScript enabled. Press `/` to find a title, declaration or identifier. Enter `page 20` to select records by physical page. Switch to **All records** for supporting material. Each declaration opens its source file at the cited line. A fragment such as `#G.17` selects a record. The reader embeds the 894 directly cited files. The [Markdown index](THEOREMS.md) offers the same correspondence without JavaScript.

For a plain-text alternative, follow the tab-separated [claims](../verification/claims.tsv) and [declarations](../verification/declarations.tsv) files. To inspect the regression programs outside their compressed archives, use `python3 -IB scripts/check_clients.py --extract ../cql-client-sources` with a new destination.
