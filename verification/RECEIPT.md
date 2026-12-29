# Clean reproduction from the publication source

**The clean build and extended comparisons completed.** The run reproduced the [documented limitations](../docs/LIMITATIONS.md), including 39 private equations that fail a fresh kernel check under an ordinary import. This record describes an execution from a clean source export. The [earlier reference summary](reference/complete-review.log) and the [verification record](README.md) identify the separate development run.

| Item | Observed value |
| --- | --- |
| Tested publication commit | [`aeb61cd2c5306f762fe8ac881f46efe02eb501bc`](https://github.com/Aviman96/coarse-q-learning-lean/tree/aeb61cd2c5306f762fe8ac881f46efe02eb501bc) |
| Git tree | `68a615b2a9955348334b9a833e463fd6810942f9` |
| Original library revision | `56397a36002ba3b03683d10874a211fb288df41c` |
| [Input manifest](inputs.sha256) SHA-256 | `39e3a10b50a80f726a2a8603fcc838937f2c6760bb4b2d29b6b81755c61da58a` |
| Start | 2026-12-29 14:25:36 UTC |
| Finish | 2026-12-29 19:42:26 UTC |
| Elapsed time for the driver | 5 h 16 min 50 s |
| Platform | Linux x86-64, Lean 4.36.0, Lake 5.0.0-src+611c117, Python 3.13.5 |

The tested commit precedes the addition of this record. The release preserves the same checked sources and test scripts. The export had no local Lean build products. The execution environment had a four-core CPU quota and a 16 GiB memory limit. Temporary storage for the build was memory-backed. A prepared toolchain and the nine pinned upstream Git checkouts with their compiled dependencies were available. The process tree could neither create sockets nor initiate connections. The input and dependency checks agreed before and after the run.

## Procedure

```bash
export LEAN_NUM_THREADS=2
bash ./scripts/verify.sh --cold --full --jobs 2 --output ../cql-reports
```

The driver completed all six negative-control tests and nine arithmetic experiments. Lake built all **1,618 local modules**, including seven vendored modules, within 10,629 jobs. The repeat build required no further compilation. The core examples passed. The example in the repository README also compiled in a separate check.

| Import | Local modules | Ordinary reports | Including private declarations | Names cited |
| --- | ---: | ---: | ---: | ---: |
| `CQL` | 1,601 | 15,827 | 18,242 | 2,564 |
| `CQLConditional` | 246 | 2,290 | 2,727 | 0 |

All 1,560 production programs, 178 compatibility programs and 42 further programs ran on this build. Output matched for all 1,780 programs, including 32,371 production axiom reports with repetitions. The declaration, visibility and client logs passed readback. The correspondence index matched 4,660 associations over 818 overlapping records.

Both incomplete axiom reports remained empty in the ordinary sweep. The separate traversal reached all three permitted axioms from each affected declaration. All 39 expected ordinary-import rejections and the 39 corresponding positive controls were reproduced. No historical revision was built.

## Inspect the evidence

[Download the transcripts](reproduction.zip). The ZIP file contains 1,849 files, including the driver logs, per-client output, declaration reports, visibility reports, metadata and a checksum list. Its SHA-256 is `ffaab5b131fbbbc368995b971f9b1cc245f8549c49aa6de5c99dcd9263bc751f`.

On Linux, use a new directory and run the following commands at the repository root. Readback checks the stored observations. The [reproduction guide](../docs/REPRODUCIBILITY.md) explains how to execute Lean afresh.

```bash
printf '%s  %s\n' 'ffaab5b131fbbbc368995b971f9b1cc245f8549c49aa6de5c99dcd9263bc751f' verification/reproduction.zip | sha256sum -c -
mkdir ../cql-evidence
python3 -m zipfile -e verification/reproduction.zip ../cql-evidence
(cd ../cql-evidence && sha256sum --quiet -c SHA256SUMS)
python3 -IB scripts/check_axioms.py --check-logs ../cql-evidence/declarations
python3 -IB scripts/diagnose_visibility.py --check-logs ../cql-evidence/visibility
python3 -IB scripts/check_clients.py --check-logs ../cql-evidence/clients
```
