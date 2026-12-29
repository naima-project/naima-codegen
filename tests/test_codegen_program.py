"""check-program: a whole program, compiled, takes the steps that mCRL2 gives."""

import contextlib
import io
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ("cargo", "mcrl22lps", "lps2lts", "ltscompare")

BUFFER = """act put, take, enter: Nat;
%%include %s
init allow({enter}, comm({put | take -> enter}, Producer(0) || Consumer));
"""
PARTS = """proc Producer(k: Nat) = put(k) . Producer((k + 1) mod %d);
     Consumer = sum n: Nat . (n < %d) -> take(n) . Consumer;
"""


def check(*argv):
    return subprocess.run([sys.executable, "-B", "-m", "naima_codegen", "check-program", *map(str, argv)],
                          cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=900)


class Usage(unittest.TestCase):
    def test_what_is_no_question(self):
        sys.path.insert(0, str(ROOT))
        from naima_codegen.cli import main

        for argv in ([], ["--max-states", "many", "m.mcrl2"], ["a.mcrl2", "b.mcrl2"], ["m.mcrl2", "--against"], ["nowhere.mcrl2"]):
            said = io.StringIO()
            with contextlib.redirect_stderr(said):
                self.assertEqual(main(["check-program", *argv]), 2, argv)
            self.assertTrue(said.getvalue(), argv)


@unittest.skipUnless(all(shutil.which(t) for t in TOOLS), "needs cargo and the mCRL2 tools")
class Program(unittest.TestCase):
    def test_the_same_another_and_no_answer(self):
        with tempfile.TemporaryDirectory() as folder:
            at = Path(folder)
            for name, n in (("three", 3), ("four", 4)):
                (at / f"{name}.parts.mcrl2").write_text(PARTS % (n, n), encoding="utf-8")
                (at / f"{name}.mcrl2").write_text(BUFFER % f"{name}.parts.mcrl2", encoding="utf-8")
            r = check(at / "three.mcrl2")
            self.assertEqual((r.returncode, r.stdout.split(",")[0]), (0, "three.mcrl2: same"), r.stdout + r.stderr)
            r = check("--against", at / "four.mcrl2", at / "three.mcrl2")
            self.assertEqual((r.returncode, r.stdout.split("\n")[0]), (1, "three.mcrl2: different"), r.stdout + r.stderr)
            r = check("--max-states=2", at / "three.mcrl2")
            self.assertEqual((r.returncode, r.stdout.split("\n")[0]), (2, "three.mcrl2: inconclusive"), r.stdout + r.stderr)


if __name__ == "__main__":
    unittest.main()
