#!/usr/bin/env python3
"""Check nine exact arithmetic experiments against the reference transcripts."""
import csv
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

DATA = Path(__file__).resolve().parents[1] / "verification/grids"


def check():
    with (DATA / "checks.tsv").open(encoding="utf-8", newline="") as src:
        rows = list(csv.DictReader(src, delimiter="\t"))
    if len(rows) != 9 or {r["file"] for r in rows} != {p.name for p in DATA.glob("*.py")}:
        raise ValueError("Unexpected grid inventory")
    for row in rows:
        path = DATA / row["file"]
        if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != row["input_sha256"]:
            raise ValueError(f"Changed input {path.name}")
        with tempfile.TemporaryDirectory() as work:
            result = subprocess.run([sys.executable, "-IB", path], cwd=work, check=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if hashlib.sha256(result.stdout).hexdigest() != row["stdout_sha256"]:
            raise ValueError(f"Unexpected output for {path.name}")
        print(f"Matched {path.name}", flush=True)
    print("All nine exact arithmetic experiments matched.")


if __name__ == "__main__":
    check()
