#!/usr/bin/env python3
"""Check all Lean client programs on this one library, without a Git history."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import gzip
import hashlib
import io
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "verification/regressions"
PINNED = {
    "manifest.tsv": "bb972d6cf68d25a337c27d236e4d4bac2f7cd0ee117f097ff391d94c66e0dba4",
    "clients.tar.gz": "102ca88e1a9ff5d0154d2e2f9512d44a7fdcdf4ff5827bb7aaa044e367e00589",
    "additional.tsv": "7cd7d37cc7194ec99097fe195e6a3b0804a2c0061194227e1257f32602d175fa",
    "additional.tar.gz": "8e5d7da123b0b24c3c0b3fc44da212efcc25ce1d2503a814b382d13963216b04",
}
SUITES = {"production": 1560, "regression": 178, "supplement": 42}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
UNIVERSE_CLIENTS = {
    "compact-crossing/Probe.lean", "compact-crossing/SourceProbe.lean",
    "orbit-welfare-final/Public.lean", "logit-entropy-blind/Public.lean",
    "normal-learning-blind/Public.lean",
}
PRINTED = re.compile(r"^'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
                     r"does not depend on any axioms)", re.M)
IMPORT = re.compile(r"^(?:(?:private|public) )?import (?:all )?(Audit\.[^\s]+)", re.M)


def require(ok, label):
    if not ok:
        raise ValueError(label)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(name):
    data = (DATA / name).read_bytes()
    require(sha(data) == PINNED[name], f"Reference changed at {name}")
    return data


def load():
    """Only materialize regular members after checking the inventory and hashes."""
    programs = {}
    seen = set()
    exported = set()
    for table, bundle in [("manifest.tsv", "clients.tar.gz"), ("additional.tsv", "additional.tar.gz")]:
        rows = list(csv.DictReader(io.StringIO(read(table).decode()), delimiter="\t"))
        with tarfile.open(fileobj=io.BytesIO(read(bundle)), mode="r:gz") as archive:
            require(archive.getnames() == [row["path"] for row in rows], bundle)
            for item, row in zip(archive, rows, strict=True):
                name = row["path"]
                require(item.isreg() and not Path(name).is_absolute() and ".." not in Path(name).parts
                        and "\\" not in name and name.endswith(".lean") and name.casefold() not in seen,
                        f"Invalid or duplicate client {name}")
                seen.add(name.casefold())
                source = archive.extractfile(item).read()
                require(sha(source) == row["source_sha256"], f"Changed client {name}")
                deps = [s.replace("«", "").replace("»", "").replace(".", "/") + ".lean"
                        for s in IMPORT.findall(source.decode())]
                require(deps == row["imports"].split() and set(deps) <= exported,
                        f"Missing or out-of-order imports in {name}")
                require(row["mode"] in ("stdin", "run", "export"), name)
                if row["mode"] == "export":
                    exported.add(name)
                programs[name] = (row, source)
    require(Counter(row["suite"] for row, _ in programs.values()) == SUITES, "Suite inventory")
    require(sum(int(row["reports"]) for row, _ in programs.values()
                if row["suite"] == "production") == 32371, "Production report count")
    return programs


def compare(row, raw):
    name = row["path"]
    require(sha(raw) == row["stdout_sha256"], f"Transcript mismatch for {name} ({sha(raw)})")
    text = raw.decode()
    require("sorryAx" not in text and not re.search(r"(?:^|\s)(?:error|warning):", text), name)
    if row["suite"] != "production":
        return
    matches = PRINTED.findall(text)
    require(len(matches) == int(row["reports"]), f"Unexpected report count in {name}")
    for declaration, values in matches:
        actual = {token.strip() for token in values.split(",") if token.strip()}
        if name.removeprefix("Audit/December/production/") in UNIVERSE_CLIENTS:
            spellings = {"Classical.choice.{u}": "Classical.choice", "Quot.sound.{u}": "Quot.sound"}
            actual = {spellings.get(token, token) for token in actual}
        require(actual <= AXIOMS, f"Unexpected axioms in {name} at {declaration}")


def materialize(directory, programs):
    directory.mkdir(parents=True, exist_ok=False)
    for name, (_, source) in programs.items():
        p = directory / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(source)


def execute(programs, output, jobs):
    # Use isolated objects for inter-client imports. No module is copied into CQL.
    if output:
        output.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory(prefix="cql-clients-") as tmp:
        base = Path(tmp)
        files, objects = base / "src", base / "obj"
        materialize(files, programs)
        objects.mkdir()
        paths = os.environ["LEAN_PATH"].split(os.pathsep)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(
            [str(objects)] + [str((ROOT / path).resolve()) for path in paths if path]))

        def compile_one(index, row, source, imports):
            for dependency in imports:
                dependency.result()
            name = row["path"]
            args = ["lean", "-DwarningAsError=true"]
            if row["mode"] == "export":
                dest = objects / Path(name).with_suffix(".olean")
                dest.parent.mkdir(parents=True, exist_ok=True)
                args.extend(["-o", dest])
            stdin = row["mode"] == "stdin"
            args.append("--stdin" if stdin else name)
            run = subprocess.run(args, cwd=files, env=env, input=source if stdin else None,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if output:
                (output / f"{index:04}.log.gz").write_bytes(gzip.compress(run.stdout, mtime=0))
            require(run.returncode == 0,
                    f"Lean failed at {name}\n{run.stdout[-1600:].decode(errors='replace')}")
            compare(row, run.stdout)

        futures = {}
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            try:
                for i, (name, (row, source)) in enumerate(programs.items(), 1):
                    deps = [futures[d] for d in row["imports"].split()]
                    futures[name] = pool.submit(compile_one, i, row, source, deps)
                for i, (name, future) in enumerate(futures.items(), 1):
                    future.result()
                    print(f"[{i}/{len(programs)}] {name}", flush=True)
            finally:
                for future in futures.values():
                    future.cancel()


def readback(programs, location):
    expected = {f"{i:04}.log.gz" for i in range(1, len(programs) + 1)}
    require({p.name for p in location.iterdir()} == expected, "Unexpected log inventory")
    for i, (row, _) in enumerate(programs.values(), 1):
        compare(row, gzip.decompress((location / f"{i:04}.log.gz").read_bytes()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--check-inputs", action="store_true", help="inspect archives without Lean")
    action.add_argument("--extract", type=Path, help="copy checked programs into a new directory")
    action.add_argument("--output", type=Path, help="save transcripts in a new directory")
    action.add_argument("--check-logs", type=Path, help="check saved transcripts without running Lean")
    parser.add_argument("--jobs", type=int, default=1, help="maximum concurrent Lean processes")
    parser.add_argument("--in-lake", action="store_true", help=argparse.SUPPRESS)
    options = parser.parse_args()
    require(options.jobs >= 1, "The job count must be positive")
    if not (options.in_lake or options.check_inputs or options.extract or options.check_logs):
        for root in ("CQL", "CQLConditional"):
            require((ROOT / ".lake/build/lib/lean" / (root + ".olean")).is_file(),
                    "Build both release roots before running the clients")
        cmd = ["lake", "env", sys.executable, "-IB", Path(__file__).resolve(),
               "--in-lake", "--jobs", str(options.jobs)]
        if options.output:
            cmd.extend(["--output", options.output.absolute()])
        env = {k: v for k, v in os.environ.items() if k not in {"LEAN_PATH", "LEAN_SRC_PATH"}}
        return subprocess.call(cmd, cwd=ROOT, env=env)
    programs = load()
    print("Validated 1,780 source programs, their dependency order and output references.", flush=True)
    if options.check_inputs:
        return 0
    if options.extract:
        materialize(options.extract, programs)
        return 0
    if options.check_logs:
        readback(programs, options.check_logs)
        print("Saved client transcripts matched the reference.")
    else:
        execute(programs, options.output, options.jobs)
        print("Lean client execution passed.")
    print("1,560 production programs with 32,371 reports, 178 regression programs and 42 additional checks.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, tarfile.TarError) as err:
        sys.exit(f"Client check failed. {err}")
