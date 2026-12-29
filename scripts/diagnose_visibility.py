#!/usr/bin/env python3
"""Reproduce the known private-equation failures in fresh owner imports.

A zero exit status means that the diagnostic found the expected failures and
controls. It does not mean that ordinary imports expose all the dependencies.
"""

import argparse
from collections import Counter, defaultdict
import csv
import hashlib
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "verification/visibility"
REFERENCE = "d5c108cc414331a2e15ea15d8f97b8d77de7751d4155e1f9be0ecca47196347f"


def require(condition, label):
    if not condition:
        raise ValueError(label)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def table(filename):
    with (DATA / filename).open(encoding="utf-8", newline="") as src:
        return list(csv.DictReader(src, delimiter="\t"))


def inputs():
    manifest = "".join(f"{sha(p.read_bytes())}  {p.name}\n" for p in sorted(DATA.iterdir()))
    require(sha(manifest.encode()) == REFERENCE, "The visibility references changed")
    hashes = {}
    for line in (DATA / "reports.sha256").read_text(encoding="utf-8").splitlines():
        digest, filename = line.split("  ", 1)
        hashes[filename.removesuffix(".log")] = digest
    groups = defaultdict(dict)
    for row in table("results.tsv"):
        groups[row["owner"]][row["declaration"]] = row
    require(len(groups) == 31 and groups.keys() == hashes.keys(), "Owner count")
    pairs = {(m, n) for m in groups for n in groups[m]}

    def missing(root):
        return Counter((r["owner"], r["declaration"], r["dependency"])
                       for r in table(root + "-absent.tsv"))

    ordinary, conditional = missing("CQL"), missing("CQLConditional")
    require(conditional <= ordinary and conditional.total() == 14 and ordinary.total() == 113,
            "Reference counts")
    require({(m, n) for m, n, _ in ordinary} == pairs and len(pairs) == 39, "Affected equations")
    require(len({n for _, n, _ in conditional}) == 7, "Conditional subset")
    print("The 39 recorded equations have 31 owners. Seven also occur in the conditional table.")
    return groups, hashes, ordinary


def inspect(owner, rows, expected, raw):
    require(sha(raw) == expected, f"Different owner transcript for {owner}")
    absent = Counter()
    seen = Counter()
    for line in raw.decode().splitlines():
        tag, *fields = line.split()
        if tag in {"TYPE", "PROOF", "REJECT"}:
            mode, name, dependency = fields
            require(mode == "false" and name in rows, line)
            if tag == "REJECT":
                require(dependency == rows[name]["diagnostic_name"], line)
            else:
                absent[owner, name, dependency] += 1
            seen[name, tag] += 1
        elif tag == "ACCEPT":
            mode, name = fields
            require(mode == "true" and name in rows, line)
            seen[name, tag] += 1
        else:
            require(tag in {"IMPORT", "TESTED"}, line)
    for name, row in rows.items():
        require(seen[name, "REJECT"] == seen[name, "ACCEPT"] == 1, name)
        require(seen[name, "TYPE"] == int(row["missing_type"])
                and seen[name, "PROOF"] == int(row["missing_proof"]), name)
    return absent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--check-inputs", action="store_true", help="inspect the reference tables only")
    action.add_argument("--output", type=Path, help="save transcripts in a new directory")
    action.add_argument("--check-logs", type=Path, help="inspect saved diagnostic logs without Lean")
    parser.add_argument("--in-lake", action="store_true", help=argparse.SUPPRESS)
    options = parser.parse_args()
    if not (options.in_lake or options.check_inputs or options.check_logs):
        require((ROOT / ".lake/build/lib/lean/CQL.olean").is_file(), "Build the library first")
        env = {k: v for k, v in os.environ.items() if k not in {"LEAN_PATH", "LEAN_SRC_PATH"}}
        cmd = ["lake", "env", sys.executable, "-IB", Path(__file__).resolve(), "--in-lake"]
        if options.output:
            cmd.extend(["--output", options.output.absolute()])
        return subprocess.call(cmd, cwd=ROOT, env=dict(env, LEAN_NUM_THREADS="1"))
    groups, hashes, expected = inputs()
    if options.check_inputs:
        return 0
    if options.output:
        options.output.mkdir(parents=True)
    if options.check_logs:
        require({p.name for p in options.check_logs.iterdir()} == {m + ".log" for m in groups},
                "Wrong diagnostic inventory")
    found = Counter()
    for i, owner in enumerate(sorted(groups), 1):
        names = groups[owner]
        if options.check_logs:
            raw = (options.check_logs / (owner + ".log")).read_bytes()
        else:
            cmd = ["lean", "-DwarningAsError=true", "--run", DATA / "Probe.lean", owner, *sorted(names)]
            result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=ROOT)
            raw = result.stdout
            require(result.returncode == 0 and not result.stderr,
                    f"Probe failed for {owner}\n{(raw + result.stderr)[-1000:].decode(errors='replace')}")
            if options.output:
                (options.output / (owner + ".log")).write_bytes(raw)
        found.update(inspect(owner, names, hashes[owner], raw))
        print(f"[{i}/{len(groups)}] {owner}", flush=True)
    require(found == expected, "The missing dependencies differ")
    print("Confirmed the documented visibility failures. Ordinary imports rejected 39 fresh submissions.")
    print("Importing all declarations permitted the same 39 submissions. No graph search was repeated.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, KeyError, ValueError, csv.Error) as err:
        sys.exit(f"Visibility diagnostic mismatch. {err}")
