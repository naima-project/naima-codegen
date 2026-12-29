"""A policy selector map reading two columns that its summand writes in place
(tests/fixtures/selector-reads): accepted, since a map returning no function is an
ordinary value evaluated before any write (§3.4.8, §3.8.4); before the fix it was
refused with G10 ("the in-place updates of a, b read each other"), as the sync
transfer core of a private project was on its c_drop summand.

Needs mcrl22lps, and skips, saying so, without it."""

import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FIXTURE = ROOT / "tests" / "fixtures" / "selector-reads"


@unittest.skipIf(shutil.which("mcrl22lps") is None, "needs mcrl22lps")
class SelectorReads(unittest.TestCase):

    def test_a_selector_over_columns_written_in_place_is_accepted(self):
        with tempfile.TemporaryDirectory(prefix="naima-codegen-selector-") as d:
            proj = Path(d) / "proj"
            shutil.copytree(FIXTURE, proj)
            r = subprocess.run([sys.executable, "-B", "-m", "naima_codegen", "generate", "--project", str(proj)],
                               capture_output=True, text=True, encoding="utf-8", env=dict(os.environ, PYTHONPATH=str(ROOT)))
            self.assertEqual(r.returncode, 0, r.stdout[-2000:] + r.stderr[-2000:])
            self.assertNotIn("G10", r.stdout + r.stderr)


if __name__ == "__main__":
    unittest.main()
