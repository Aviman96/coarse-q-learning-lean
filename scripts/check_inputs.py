#!/usr/bin/env python3
"""Check the frozen source, lock files and reference tables before reproducing a result."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
TABLES = {
    "inputs.sha256": "39e3a10b50a80f726a2a8603fcc838937f2c6760bb4b2d29b6b81755c61da58a",
    "claims.tsv": "0ce3bcf8cce9fbd1aa2061a4747a10988096cb2525f382f13c036219a353b998",
    "declarations.tsv": "2226abb15ae37f337a2dbac82d756fd8e5f8a18fd094859cd5960d87a36791ba",
    "grids/checks.tsv": "9907c47d5c86cf0a31cdcb7212baea08d485cdf819632a0e5b368fd6dbeea203",
    "axiom-reference.json": "9503db339e6a0c02342c2abd59fed83f86cad83922fb0d088f7de490c5075f07",
    "reference/complete-review.log": "f945929f7c71c3778f12d644118e668374c97b03fcf647d481da9e0f67d8faf7",
    "reference/driver.log": "8936dca6577cb19eceebf1a01f21e894bf2669f26d231c965a48d72ae351e081",
    "reference/exit-code.txt": "9a271f2a916b0b6ee6cecb2426f0b3206ef074578be55d9bc94f6f3fe3ab86aa",
    "reference/revision.log": "fbb8e1960f3e2dd33c7ac4a5b7bd8648c311c3e4ab27cf03b3fb95cefd7ded56",
    "reference/toolchain.log": "c751ff82e214efcfda0080e2c292ed742389efe305e56ef9ab766022306ff3ad",
}
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def check_file(path, digest):
    require(path.is_file() and not path.is_symlink(), f"Missing or linked file {path}")
    require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f"Changed file {path}")


def check_inputs(root):
    for name, digest in TABLES.items():
        check_file(root / "verification" / name, digest)
    lines = (root / "verification/inputs.sha256").read_text(encoding="utf-8").splitlines()
    expected = {}
    for line in lines:
        digest, name = line.split("  ", 1)
        expected[name] = digest
    require(len(lines) == len(expected) == 1623, "Unexpected input count")
    actual = {p.name for p in root.iterdir()
              if p.suffix == ".lean" or p.name in {"lean-toolchain", "lakefile.toml", "lake-manifest.json"}}
    for directory in ("CQL", "Tests", "vendor"):
        base = root / directory
        require(base.is_dir() and not base.is_symlink(), f"Missing or linked directory {base}")
        for path in base.rglob("*"):
            require(not path.is_symlink(), f"Linked input {path}")
            if path.is_file() and path.name.endswith(".lean"):
                actual.add(path.relative_to(root).as_posix())
    actual.add("vendor/lean4-fixed-point/LICENSE")
    require(actual == expected.keys(), f"Changed input inventory {sorted(actual ^ expected.keys())[:5]}")
    for name, digest in expected.items():
        check_file(root / name, digest)
    print("Matched all 1,623 build and test inputs and the reference tables.")


def capture(*cmd):
    env = dict(os.environ, GIT_OPTIONAL_LOCKS="0", GIT_NO_LAZY_FETCH="1", GIT_NO_REPLACE_OBJECTS="1")
    return subprocess.check_output(cmd, cwd=ROOT, env=env, text=True).strip()


def check_dependencies():
    version = capture("lean", "--version")
    require("version 4.36.0," in version and LEAN_COMMIT in version, version)
    print(version)
    print(capture("lake", "--version"))
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = manifest["packages"]
    require(len(packages) == len({p["name"] for p in packages}) == 9, "Wrong dependency inventory")
    for p in packages:
        path = ROOT / ".lake/packages" / p["name"]
        require(p["type"] == "git" and (path / ".git").exists(), f"Missing Git checkout {path}")
        git = ["git", "-C", path]
        require(capture(*git, "rev-parse", "HEAD") == p["rev"], f"Wrong revision in {path}")
        require(not capture(*git, "status", "--porcelain", "--untracked-files=no"),
                f"Modified tracked dependency files in {path}")
        print(p["name"], p["rev"])
    print("Matched the toolchain and all nine tracked dependency revisions.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dependencies", action="store_true", help="also check installed Lean and Git packages")
    args = parser.parse_args()
    check_inputs(ROOT)
    if args.dependencies:
        check_dependencies()


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        sys.exit(f"Input verification failed. {error}")
