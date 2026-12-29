#!/usr/bin/env python3
"""Exercise the failure paths of the release checks without invoking Lean."""

import csv
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_axioms as axioms
import check_clients as clients
import check_inputs as inputs


class Controls(unittest.TestCase):
    def test_change_input(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "Core.lean"
            data = (inputs.ROOT / "Tests/Core.lean").read_bytes()
            p.write_bytes(data)
            inputs.check_file(p, clients.sha(data))
            p.write_bytes(data + b"\n")
            with self.assertRaisesRegex(ValueError, "Changed file"):
                inputs.check_file(p, clients.sha(data))

    def test_remove_assignment(self):
        ref = json.loads(axioms.REFERENCE.read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as tmp:
            v = Path(tmp)
            shutil.copyfile(axioms.VERIFICATION / "vendor.sha256", v / "vendor.sha256")
            with (axioms.VERIFICATION / "claims.tsv").open(encoding="utf-8", newline="") as src:
                rows = list(csv.DictReader(src, delimiter="\t"))
            row = next(r for r in rows if len(r["lean"].split()) > 1)
            row["lean"] = " ".join(row["lean"].split()[1:])
            with (v / "claims.tsv").open("w", encoding="utf-8", newline="") as dest:
                writer = csv.DictWriter(dest, rows[0].keys(), delimiter="\t", lineterminator="\n")
                writer.writeheader()
                writer.writerows(rows)
            with patch.object(axioms, "VERIFICATION", v):
                with self.assertRaisesRegex(ValueError, "claim links"):
                    axioms.check_inputs(ref)

    def test_malformed_axiom_lists(self):
        good = "Example: [propext]\n"
        self.assertEqual(axioms.reports(good, axioms.ROW, 1, "example"), {"Example": {"propext"}})
        for text in ("", good * 2, "Example: [extraAxiom]\n"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                axioms.reports(text, axioms.ROW, 1, "example")

    def test_universe_spelling_is_local(self):
        raw = b"'Example' depends on axioms: [Classical.choice.{u}, Quot.sound.{u}]\n"
        row = dict(path="Audit/December/production/compact-crossing/Probe.lean",
                   suite="production", stdout_sha256=clients.sha(raw), reports="1")
        clients.compare(row, raw)
        row["path"] = "Other.lean"
        with self.assertRaisesRegex(ValueError, "Unexpected axioms"):
            clients.compare(row, raw)

    def test_altered_report(self):
        row = dict(path="Test.lean", suite="production", stdout_sha256=clients.sha(b""), reports="0")
        with self.assertRaisesRegex(ValueError, "Transcript mismatch"):
            clients.compare(row, b"\n")
        for raw in (b"warning: test\n", b"error: test\n", b"sorryAx\n"):
            row["stdout_sha256"] = clients.sha(raw)
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                clients.compare(row, raw)

    def test_changed_client_archive(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            (p / "clients.tar.gz").write_bytes(b"changed")
            with patch.object(clients, "DATA", p), self.assertRaisesRegex(ValueError, "Reference changed"):
                clients.read("clients.tar.gz")


if __name__ == "__main__":
    unittest.main()
