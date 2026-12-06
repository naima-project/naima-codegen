"""A model with no output and no observers.mcrl2 (tests/fixtures/noout): generate accepts it, its TypeScript
type-checks under the strictest options (docs/spec.md §3.18.1), a label that is a word of mCRL2 is refused, and the
diagnostics are written as UTF-8 whatever the locale says.
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "tests" / "fixtures" / "noout"
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import codegen_ts as ts  # noqa: E402
from naima_codegen import cli  # noqa: E402
from naima_codegen.toolchain import Toolchain  # noqa: E402

PIN = "202607.0"


def _copy(dest: Path) -> Path:
    shutil.copytree(FIXTURE / "model", dest / "model")
    shutil.copyfile(FIXTURE / "codegen.toml", dest / "codegen.toml")
    return dest


class NoOutput(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if Toolchain().version() != PIN:
            raise unittest.SkipTest("the pinned mCRL2 toolset %s is not installed" % PIN)

    def setUp(self):
        self.root = Path(tempfile.mkdtemp(prefix="naima-codegen-noout-"))
        self.addCleanup(shutil.rmtree, self.root, True)

    def test_generate_accepts_a_model_without_observers_and_check_holds(self):
        _copy(self.root)
        self.assertFalse((self.root / "model" / "observers.mcrl2").exists())
        self.assertEqual(cli.main(["generate", "--project", str(self.root)]), 0)
        self.assertEqual(cli.main(["generate", "--check", "--project", str(self.root)]), 0)

    def test_the_typescript_of_a_model_with_no_output_type_checks(self):
        if ts.deno() is None:
            raise unittest.SkipTest("deno is not installed")
        _copy(self.root)
        self.assertEqual(cli.main(["generate", "--project", str(self.root)]), 0)
        d = self.root / "generated" / "typescript" / "noout"
        r = ts.check(d / "noout.ts", d / "noout.svelte.ts")
        self.assertEqual(r.returncode, 0, r.stderr[-3000:])

    def _hide(self) -> Path:
        """The fixture with its input c_ask renamed c_hide, in the model, the environment and the declaration."""
        _copy(self.root)
        for f in ("codegen.toml", "model/core.mcrl2", "model/env.mcrl2"):
            p = self.root / f
            p.write_text(re.sub(r"\bask\b", "hide", p.read_text(encoding="utf-8").replace("c_ask", "c_hide")), encoding="utf-8")
        return self.root

    def test_a_label_that_is_a_word_of_mcrl2_is_refused(self):
        root = self._hide()
        r = subprocess.run([sys.executable, "-m", "naima_codegen", "generate", "--project", str(root)],
                           capture_output=True, cwd=ROOT, env={**os.environ, "PYTHONIOENCODING": "cp1252", "PYTHONUTF8": "0"})
        err = r.stderr.decode("utf-8")  # UTF-8, not the locale's code page
        self.assertEqual(r.returncode, 1, err)
        self.assertIn("G6", err)
        self.assertIn("hide is a word of mCRL2", err.replace("the communicated name ", ""))
        self.assertIn("§3.9.7", err)


if __name__ == "__main__":
    unittest.main()
