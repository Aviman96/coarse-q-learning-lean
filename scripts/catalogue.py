#!/usr/bin/env python3
"""Check the manuscript map and generate the reader's index or a single offline HTML file."""

import argparse
from collections import Counter, defaultdict
import csv
import html
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
PARTS = ("Main", *"ABCDEFGHI")
KINDS = {"theorem": 16, "proposition": 41, "lemma": 24, "corollary": 14,
         "definition": 2, "assumption": 2, "remark": 1}


def require(condition, label):
    if not condition:
        raise ValueError(label)


def rows(filename, key):
    with (ROOT / "verification" / filename).open(encoding="utf-8", newline="") as file:
        data = list(csv.DictReader(file, delimiter="\t"))
    result = {row[key]: row for row in data}
    require(len(result) == len(data), f"Duplicate key in {filename}")
    return result


def display(span, limit=None):
    a, b = map(int, span.split("-"))
    require(1 <= a <= b and (limit is None or b <= limit), f"Invalid range {span}")
    return str(a) if a == b else f"{a}–{b}"


def chapter(code):
    return "Main text" if code == "Main" else "Appendix " + code


def anchor(row):
    return (row["heading"] or row["id"]).lower().replace(".", "").replace(" ", "-")


def label(row):
    return row["heading"] or row["id"]


def read_catalogue():
    claims = rows("claims.tsv", "id")
    declarations = rows("declarations.tsv", "name")
    groups = defaultdict(list)
    files = {}
    headings = Counter()
    citations = Counter()
    anchors = set()
    for name, row in declarations.items():
        path = row["origin"]
        require(path.startswith("CQL/") and path.endswith(".lean") and ".." not in Path(path).parts, path)
        require(not path.startswith("CQL/Conditional/"), path)
        if path not in files:
            files[path] = (ROOT / path).read_text(encoding="utf-8").splitlines()
        line = int(row["line"])
        require(0 < line <= len(files[path]) and name.split(".")[-1] in files[path][line - 1],
                f"Incorrect source location for {name}")
        require(row["axioms"].split() == ["Classical.choice", "Quot.sound", "propext"], name)
    for key, row in claims.items():
        parent = claims[row["parent"]]
        group = row["parent"]
        part = row["chapter"]
        require(parent["parent"] == group and parent["chapter"] == part and part in PARTS, key)
        require(re.fullmatch(r"[\w.-]+", key) and row["status"] == "VERIFIED" and row["scope"], key)
        require(bool(row["heading"]) == bool(row["title"]) == (row["kind"] in KINDS), key)
        require((part, anchor(row)) not in anchors, f"Ambiguous link for {key}")
        anchors.add((part, anchor(row)))
        if row["heading"]:
            require(group == key and row["heading"].split()[0].lower() == row["kind"], key)
            headings[row["kind"]] += 1
        display(row["lines"])
        display(row["pdf24"], 150)
        if row["proof_lines"] != "-":
            for span in row["proof_lines"].split():
                display(span)
        refs = row["lean"].split()
        require(refs and len(refs) == len(set(refs)) and set(refs) <= declarations.keys(), key)
        citations.update(refs)
        groups[group].append(row)
    require(len(claims) == 818 and headings == KINDS and len(groups) == 319, "Claim inventory")
    require(len(files) == 894 and len(declarations) == 2564 and citations.keys() == declarations.keys()
            and citations.total() == 4660, "Declaration inventory")
    require(sum(len(groups[k]) for k in groups if claims[k]["heading"]) == 595, "Named entries")
    return claims, declarations, groups, files


def page_order(row):
    return tuple(map(int, row["lines"].split("-")))


def paragraph(text):
    return re.sub(r"([*_\\\[\]`])", r"\\\1", html.escape(text, quote=False))


def detail(row, decls):
    level = "##" if row["id"] == row["parent"] else "###"
    lines = [f'{level} {label(row)}', ""]
    if row["heading"]:
        lines += [f'**{row["title"]}** · `{row["id"]}`', ""]
    locator = f'PDF {display(row["pdf24"])} · TeX {display(row["lines"])}'
    if row["proof_lines"] != "-":
        locator += " · Proof " + ", ".join(display(s) for s in row["proof_lines"].split())
    if not row["heading"]:
        locator = row["kind"].replace("_", " ").capitalize() + " · " + locator
    lines += [locator, "", paragraph(row["scope"]), ""]
    for name in row["lean"].split():
        d = decls[name]
        lines.append(f'- [`{name}`](../../{d["origin"]}#L{d["line"]})')
    return lines + [""]


def markdown(claims, declarations, groups):
    index = [
        "# Theorem index", "",
        "The 24 December 2026 manuscript has **100 named statements**. The tables give their "
        "printed titles and physical PDF pages. Select a statement to see its scope, TeX lines, "
        "subclaims and links to Lean. The final column counts the distinct declarations cited "
        "by the named entry itself.", "",
        "The chapter pages also cover definitions, assumptions, examples, context and individual proof "
        "steps. The [complete table](../verification/claims.tsv) has 818 overlapping records. "
        "These records include 595 for named statements and their parts and 223 for additional material. "
        "The [declaration table](../verification/declarations.tsv) gives 2,564 distinct source locations.", "",
        "[Model](MODEL.md) · [Assumptions](ASSUMPTIONS.md) · [Selected results](RESULTS.md) · "
        "[How the map was checked](METHODOLOGY.md) · [Offline search](REPRODUCIBILITY.md#offline-index)", "",
        " | ".join(f"[{chapter(part)}](#{chapter(part).lower().replace(' ', '-')})" for part in PARTS), "",
    ]
    for part in PARTS:
        path = f"claims/{part.lower()}.md"
        parents = sorted((claims[k] for k in groups if claims[k]["chapter"] == part), key=page_order)
        named = [row for row in parents if row["heading"]]
        count = sum(len(groups[row["id"]]) for row in parents)
        title = chapter(part)
        index += [f"## {title}", "", f"[All {count} records]({path})", "",
                  "| Statement | Title | PDF | Lean names |", "| --- | --- | ---: | ---: |"]
        page = [f"# {title}", "", "[Theorem index](../THEOREMS.md) · "
                "[Assumptions](../ASSUMPTIONS.md) · [Reading guide](../METHODOLOGY.md)", "",
                f"{len(named)} named {'statement' if len(named) == 1 else 'statements'} · "
                f"{count} records. PDF numbers count physical pages. TeX and proof locations refer to "
                "lines in the 24 December 2026 manuscript. A missing proof range means that the "
                "register gives no separate range. Each Lean link opens the cited declaration.", "",
                " · ".join(f"[{label(r)}](#{anchor(r)})" for r in named), ""]
        for r in named:
            index.append(f'| [{label(r)}]({path}#{anchor(r)}) | {r["title"]} | '
                         f'{display(r["pdf24"])} | {len(r["lean"].split())} |')
        index.append("")
        for r in parents:
            page += detail(r, declarations)
            for child in groups[r["id"]]:
                if child["id"] != r["id"]:
                    page += detail(child, declarations)
        yield ROOT / "docs" / path, "\n".join(page)
    yield ROOT / "docs/THEOREMS.md", "\n".join(index)


def explorer(dest, claims, declarations, files):
    data = {"claims": sorted(claims.values(), key=page_order), "declarations": declarations,
            "sources": files, "license": (ROOT / "LICENSE").read_text(encoding="utf-8")}
    payload = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
    template = (ROOT / "scripts/explorer.html").read_text(encoding="utf-8")
    require(template.count("CQL_INDEX_DATA") == 1, "Invalid HTML template")
    dest.parent.mkdir(parents=True, exist_ok=True)
    with dest.open("x", encoding="utf-8", newline="\n") as out:
        out.write(template.replace("CQL_INDEX_DATA", payload))
    print("Saved the self-contained index to", dest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true", help="compare generated Markdown")
    mode.add_argument("--write", action="store_true", help="regenerate Markdown under docs/")
    mode.add_argument("--html", type=Path, help="write the offline index to a new file")
    args = parser.parse_args()
    claims, declarations, groups, files = read_catalogue()
    print("Matched 100 named statements, 818 records, 4,660 citations and 2,564 Lean locations.")
    if args.html:
        explorer(args.html, claims, declarations, files)
        return
    for path, text in markdown(claims, declarations, groups):
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(text.encode())
        else:
            require(path.read_bytes() == text.encode(), f"Stale index {path}. Run with --write.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, ValueError, csv.Error) as err:
        sys.exit(f"Index error. {err}")
