#!/usr/bin/env python3
"""Compare declaration and client reports from a built release with the reference."""

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
VERIFICATION = ROOT / "verification"
SOURCES = VERIFICATION / "lean"
REFERENCE = VERIFICATION / "axiom-reference.json"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXCEPTIONS = {"CQL.ExponentialLearning.Counts", "CQL.ExponentialLearning.Counts.ctorIdx"}
ROOTS = {"CQL": (1601, 15827, 18242), "CQLConditional": (246, 2290, 2727)}
ROW = re.compile(r"^([^\n]+?): \[([^\[\]]*)\]\n", re.M)
PRINTED = re.compile(r"^'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
                     r"does not depend on any axioms)\n", re.M)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def match(data, expected, label):
    actual = digest(data)
    require(actual == expected, f"SHA-256 mismatch for {label}. Found {actual}, expected {expected}")


def check_inputs(ref):
    """Pin the vendor, query sources and all row-to-declaration associations."""
    vendor = ROOT / "vendor/lean4-fixed-point"
    manifest = (VERIFICATION / "vendor.sha256").read_bytes()
    match(manifest, ref["vendor_manifest_sha256"], "vendor manifest")
    listed = set()
    for line in manifest.decode().splitlines():
        expected, path = line.split("  ", 1)
        match((vendor / path).read_bytes(), expected, path)
        listed.add(path)
    lean = {p.relative_to(vendor).as_posix() for p in vendor.rglob("*.lean")}
    require(len(lean) == 7 and lean | {"LICENSE"} == listed, "Unexpected vendored sources")
    queries = "".join(f"{digest(p.read_bytes())}  {p.relative_to(SOURCES).as_posix()}\n"
                      for p in sorted(SOURCES.rglob("*.lean")))
    match(queries.encode(), ref["queries_sha256"], "Lean queries")
    assignments = {}
    with (VERIFICATION / "claims.tsv").open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            key, names = row["id"], row["lean"].split()
            require(key and key not in assignments and names and len(names) == len(set(names)),
                    f"Missing or repeated identifier or name at {key}")
            require(all(re.fullmatch(r"CQL\.[\w.']+", n) and not n.startswith("CQL.Conditional.")
                        for n in names), f"Invalid ordinary citation at {key}")
            assignments[key] = sorted(names)
    links = "".join(key + "\t" + " ".join(assignments[key]) + "\n" for key in sorted(assignments))
    match(links.encode(), ref["links_sha256"], "claim links")
    names = {n for group in assignments.values() for n in group}
    require(len(assignments) == 818 and len(names) == 2564 and names.isdisjoint(EXCEPTIONS),
            "Wrong scope of the cited declarations")
    return sorted(names)


def client(root, names):
    return (f"import {root}\n\n" + "".join(
        f"#check @{n}\n#print axioms {n}\n" for n in names)).encode()


def lean(label, *args, source=None, env=None):
    if source is not None:
        args = ("--stdin",)
    result = subprocess.run(["lean", "-DwarningAsError=true", *args], cwd=ROOT, env=env,
                            input=source, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if result.returncode or result.stderr:
        detail = (result.stdout[-3000:] + result.stderr[-3000:]).decode(errors="replace")
        raise ValueError(f"{label} exited with status {result.returncode} or wrote to stderr\n{detail}")
    return result.stdout


def closure(root, listing, ref):
    names = listing.decode().splitlines()
    require(len(names) == len(set(names)) == ROOTS[root][0] and root in names, root + " module set")
    optional = [n for n in names if n == "CQLConditional" or n.startswith("CQL.Conditional.")]
    require(bool(optional) == (root == "CQLConditional"), root + " conditional reachability")
    match(listing, ref["modules_sha256"][root], root + " import closure")
    return names


def run_sweeps(root, ref):
    """Follow actual imports, then run the same checker in two distinct import views."""
    query = (SOURCES / "Discover.lean").read_text(encoding="utf-8")
    query = query.replace("import CQL\n", f"import {root}\n").replace("[`CQL]", f"[`{root}]")
    found = lean(root + " discovery", source=query.encode()).decode().splitlines()
    require(all(line.startswith("import all ") for line in found), "Unexpected discovery message")
    listing = "".join(name.removeprefix("import all ") + "\n" for name in sorted(found)).encode()
    names = closure(root, listing, ref)
    check = (SOURCES / "Exports.lean").read_text(encoding="utf-8")

    def sweep(imports):
        return lean(root + " sweep", source=check.replace("\nimport CQL\n", f"\n{imports}\n").encode())

    visible = sweep(f"import {root}")
    private = f"Importing private declarations from {len(names)} release modules.\n".encode()
    private += sweep("\n".join("import all " + name for name in names))
    return listing, visible, private


def run_checks(names, ref):
    print("Inspecting the two import closures and the ordinary and private-inclusive views.", flush=True)
    records = {}
    for root in ROOTS:
        listing, public, private = run_sweeps(root, ref)
        records[root + ".modules"] = listing
        if root == "CQL":
            records["public.log"], records["private.log"] = public, private
        else:
            marker = b"Checking public declarations from CQLConditional.\n"
            records["conditional.log"] = marker + public + private
        src = client(root, names if root == "CQL" else [])
        records[root + ".lean"] = src
        records[root + ".log"] = lean(root + " citations", source=src)

    print("Checking the vendor, independent applications and library probes.", flush=True)
    for source, log in [("Vendor", "vendor-axioms"), ("Probe", "probe"), ("Counts", "counts")]:
        records[log + ".log"] = lean(source, SOURCES / (source + ".lean"))

    # The original module paths determine the generated private names in Applications.lean.
    with tempfile.TemporaryDirectory(prefix="cql-brouwer-") as directory:
        env = dict(os.environ, LEAN_PATH=directory + os.pathsep + os.environ["LEAN_PATH"])
        for name in ("independent-brouwer/Source", "independent-brouwer/Client",
                     "brouwer-release/Applications"):
            path = Path("Audit/M15") / (name + ".lean")
            obj = Path(directory) / path.with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            records[name.replace("/", "-") + ".log"] = lean(
                name, "-R", SOURCES, "-o", obj, SOURCES / path, env=env)
    return records


def reports(text, pattern, count, label):
    rows = pattern.findall(text)
    result = {}
    for name, raw in rows:
        values = {w.strip() for w in raw.split(",") if w.strip()}
        require(name not in result, "Repeated axiom report for " + name)
        require(values <= ALLOWED, f"Unexpected axioms for {name} in {label} {values - ALLOWED}")
        result[name] = values
    require(len(result) == count, f"Expected {count} reports in {label}, found {len(result)}")
    return result


def compare(records, names, ref):
    """Check semantic invariants as well as equality of the complete recorded output bytes."""
    expected = ref["receipt_sha256"] | {"counts.log": ref["counts_diagnostic_sha256"]}
    require(set(records) == set(expected) | {r + ".modules" for r in ROOTS}, "Wrong transcript inventory")
    text = {key: value.decode() for key, value in records.items()}
    for key, data in text.items():
        require("sorryAx" not in data and not re.search(r"(?:^|\s)(warning|error):", data),
                "Unexpected warning, error or proof placeholder in " + key)
    for root, (modules, public_n, full_n) in ROOTS.items():
        closure(root, records[root + ".modules"], ref)
        banner = f"Importing private declarations from {modules} release modules.\n"
        if root == "CQL":
            public, private = text["public.log"], text["private.log"]
        else:
            public, banner_found, body = text["conditional.log"].partition(banner)
            require(banner_found, "No private conditional sweep")
            private = banner_found + body
        require(private.startswith(banner), "Missing module count for " + root)
        visible = reports(public, ROW, public_n, root)
        full = reports(private, ROW, full_n, root)
        require(visible.items() < full.items() and any(k.startswith("_private.") for k in full),
                "Expected a strict extension in the private view of " + root)
        cited = names if root == "CQL" else []
        require(records[root + ".lean"] == client(root, cited), "Wrong client input for " + root)
        checked = reports(text[root + ".log"], PRINTED, len(cited), root)
        require(list(checked) == cited and checked.items() <= visible.items(),
                "Unexpected cited names or conflicting reports in " + root)
        if root == "CQL":
            for name in EXCEPTIONS:
                require(visible.get(name) == set(), "The recorded incomplete list changed at " + name)
        print(f"{root}   {modules} modules, {public_n} public, {full_n} private-inclusive, "
              f"{len(cited)} cited.")
    vendor, marker, fixed = text["vendor-axioms.log"].partition(
        "Checked 185 private-inclusive declarations in 7 external proof modules.\n")
    require(marker, "Missing vendor count")
    reports(vendor, ROW, 185, "vendor")
    reports(fixed, PRINTED, 1, "fixed-point theorem")
    reports(text["independent-brouwer-Client.log"], PRINTED, 20, "Brouwer clients")
    reports(text["brouwer-release-Applications.log"], PRINTED, 3, "Brouwer applications")
    reports(text["probe.log"], PRINTED, 48, "library probes")
    for key, value in expected.items():
        match(records[key], value, key)
    print("Vendor   185 declarations in seven modules, 23 application reports and 48 library probes.")
    print("All selected release transcripts matched. Two empty axiom reports remain incomplete.")
    print("The separate Counts traversal reaches propext, Classical.choice and Quot.sound for both.")
    print("The private-equation visibility diagnostics are outside these tests.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--check-inputs", action="store_true", help="inspect queries and references without Lean")
    action.add_argument("--output", type=Path, help="save transcripts in a new directory")
    action.add_argument("--check-logs", type=Path, help="check saved transcripts without running Lean")
    parser.add_argument("--in-lake", action="store_true", help=argparse.SUPPRESS)
    options = parser.parse_args()
    if not (options.in_lake or options.check_logs or options.check_inputs):
        for root in ROOTS:
            require((ROOT / ".lake/build/lib/lean" / (root + ".olean")).is_file(),
                    "Build both release roots with lake build before running the checks.")
        cmd = ["lake", "env", sys.executable, "-IB", Path(__file__).resolve(), "--in-lake"]
        if options.output:
            cmd.extend(["--output", options.output.absolute()])
        env = {k: v for k, v in os.environ.items() if k not in {"LEAN_PATH", "LEAN_SRC_PATH"}}
        return subprocess.call(cmd, cwd=ROOT, env=env)

    ref = json.loads(REFERENCE.read_text(encoding="utf-8"))
    names = check_inputs(ref)
    if options.check_inputs:
        print(f"Matched {len(names):,} citations, their assignments, the vendor and the query files.")
        return 0
    if options.check_logs:
        print("Checking stored transcripts without executing Lean.")
        records = {p.name: p.read_bytes() for p in options.check_logs.iterdir()}
    else:
        if options.output:
            options.output.mkdir(parents=True)
        records = run_checks(names, ref)
        if options.output:
            for key, value in records.items():
                with (options.output / key).open("xb") as file:
                    file.write(value)
    compare(records, names, ref)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, csv.Error) as error:
        sys.exit(f"Declaration verification failed. {error}")
