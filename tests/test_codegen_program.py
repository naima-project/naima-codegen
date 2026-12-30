"""check-program: a whole program, compiled, takes the steps that mCRL2 gives."""

import contextlib
import importlib.util
import io
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ("cargo", "mcrl22lps", "lps2lts", "ltscompare")

BUFFER = """act put, take, enter: Nat;
%%include %s
init allow({enter}, comm({put | take -> enter}, Producer(0) || Consumer));
"""
PARTS = """proc Producer(k: Nat) = put(k) . Producer((k + 1) mod %d);
     Consumer = sum n: Nat . (n < %d) -> take(n) . Consumer;
"""


A = "act a;\ninit a.delta;\n"
# It can also go on in silence for ever, which the program of A never does.
B = "act a;\nproc Q = tau.Q + a.delta;\ninit Q || delta;\n"


def check(*argv, path=None):
    env = {**os.environ, **({"PATH": f"{path}{os.pathsep}{os.environ['PATH']}"} if path else {})}
    return subprocess.run([sys.executable, "-B", "-m", "naima_codegen", "check-program", *map(str, argv)],
                          cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=900, env=env)


def until(holds, seconds):
    end = time.monotonic() + seconds
    while not holds():
        assert time.monotonic() < end, "it took too long"
        time.sleep(0.05)


def is_running(pid):
    said = subprocess.run(["ps", "-o", "stat=", "-p", str(pid)], capture_output=True, text=True).stdout.strip()
    return bool(said) and not said.startswith("Z")


def script():
    spec = importlib.util.spec_from_file_location("program_against_mcrl2", ROOT / "compiler/scripts/program_against_mcrl2.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class Usage(unittest.TestCase):
    def test_what_is_no_question(self):
        sys.path.insert(0, str(ROOT))
        from naima_codegen.cli import main

        for argv in ([], ["--max-states", "many", "m.mcrl2"], ["a.mcrl2", "b.mcrl2"], ["m.mcrl2", "--against"], ["nowhere.mcrl2"],
                     [str(ROOT / "README.md"), "--source-root", "nowhere"]):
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

    def cases(self, files, cases):
        """Each case: what it is for, its arguments, the exit status, the verdict, and words that are said or, with `!`, not said."""
        with tempfile.TemporaryDirectory() as folder:
            at = Path(folder)
            for name, text in files.items():
                (at / name).parent.mkdir(parents=True, exist_ok=True)
                (at / name).write_text(text, encoding="utf-8")
            check()  # so that the compiler is built once
            with ThreadPoolExecutor(4) as pool:
                ran = list(pool.map(lambda c: check(*(at / w if w.endswith((".mcrl2", "/")) else w for w in c[1])), cases))
        for (why, argv, code, verdict, *words), r in zip(cases, ran):
            with self.subTest(why):
                said = r.stdout + r.stderr
                self.assertEqual((r.returncode, r.stdout.split("\n")[0].split(",")[0]), (code, f"{Path(argv[-1]).name}: {verdict}"), said)
                for word in words:
                    (self.assertNotIn if word[0] == "!" else self.assertIn)(word.lstrip("!"), said)

    def test_only_the_same_step_for_step_is_the_same(self):
        self.cases({"a.mcrl2": A, "b.mcrl2": B, "said.mcrl2": "% weak\n" + A, "near.mcrl2": "% weakly related note\n" + A,
                    "later.mcrl2": "act a;\ninit tau.a.delta;\n", "other.mcrl2": "act b;\ninit b.delta;\n",
                    "joint.mcrl2": "act a, b;\ninit hide({b}, a || b);\n",
                    **{name: (ROOT / "compiler/tests/program" / name).read_text(encoding="utf-8")
                       for name in ("alphabet_reduction.mcrl2", "alphabet_reduction.spec.mcrl2")}}, [
            ("one that can be silent for ever", ["--against", "b.mcrl2", "a.mcrl2"], 1, "different", "--weak"),
            ("asked for less, it says so", ["--weak", "--against", "b.mcrl2", "a.mcrl2"], 0, "weakly same"),
            ("asked for less, it may be more", ["--weak", "a.mcrl2"], 0, "same"),
            ("asked for less, and not even that", ["--weak", "--against", "other.mcrl2", "a.mcrl2"], 1, "different"),
            ("a comment asks for nothing", ["--against", "b.mcrl2", "said.mcrl2"], 1, "different"),
            ("another comment", ["--against", "later.mcrl2", "near.mcrl2"], 1, "different"),
            ("a silent step together with another", ["joint.mcrl2"], 1, "different", "--weak"),
            ("a program that offers the two together", ["--joint", "joint.mcrl2"], 0, "same", "made with --joint"),
            ("mCRL2 against itself", ["--against", "alphabet_reduction.spec.mcrl2", "alphabet_reduction.mcrl2"], 2, "disputed", "-z", "!different"),
        ])

    def test_includes_are_those_of_the_compiler(self):
        self.cases({"a.mcrl2": "%include a.mcrl2\n" + A, "good.mcrl2": A, "extra.mcrl2": "%include part extra\ninit a.delta;\n", "part": "act a;\n",
                    "round.mcrl2": "%include lib/x\n" + A, "lib/x": "\n%include ../round.mcrl2\n", "none.mcrl2": "%include nothing\n" + A,
                    "in/m.mcrl2": "%include ../part\ninit a.delta;\n", "in/n.mcrl2": "%include ../in/more % twice\n%include more\ninit a.delta;\n",
                    "in/more": "act a;\n"}, [
            ("itself", ["a.mcrl2"], 2, "refused", "a.mcrl2:1:1: fault: cyclic include"),
            ("a cycle", ["round.mcrl2"], 2, "refused", "lib/x:2:1: fault: cyclic include"),
            ("two words", ["extra.mcrl2"], 2, "refused", "extra.mcrl2:1:1: fault: expected one relative include path"),
            ("not there", ["none.mcrl2"], 2, "refused", "none.mcrl2:1:1: fault: cannot include `nothing`"),
            ("out of the root", ["in/m.mcrl2"], 2, "refused", "m.mcrl2:1:1: fault: file outside the source root"),
            ("in a wider root", ["--source-root", "in/../", "in/m.mcrl2"], 0, "same"),
            ("once for two names", ["in/n.mcrl2"], 0, "same"),
            ("of the other model", ["--against", "a.mcrl2", "good.mcrl2"], 2, "refused", "cyclic include"),
        ])

    @unittest.skipIf(os.name == "nt", "the tools are replaced by shell scripts")
    def test_a_tool_that_fails_tells_no_difference(self):
        with tempfile.TemporaryDirectory() as folder:
            at = Path(folder)
            (at / "a.mcrl2").write_text(A, encoding="utf-8")
            for tool in ("ltscompare", "lps2lts", "mcrl22lps", "rustc", "cargo"):
                (at / tool).mkdir()
                (at / tool / tool).write_text("#!/bin/sh\nexit 1\n", encoding="utf-8")
                (at / tool / tool).chmod(0o755)
                with self.subTest(tool):
                    r = check(at / "a.mcrl2", path=at / tool)
                    self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
                    self.assertRegex(r.stdout, r"(?m)^a\.mcrl2: (failed|invalid)$")
                    self.assertNotIn("different", r.stdout)

    def test_what_takes_too_long_tells_no_difference(self):
        for slow in ("compiler", "mcrl22lps", "lps2lts", "rustc", "walk0", "ltscompare"):
            with self.subTest(slow), tempfile.TemporaryDirectory() as folder:
                it, at = script(), Path(folder)
                (at / "a.mcrl2").write_text(A, encoding="utf-8")
                true = it.run
                late = lambda command, *more, **kw: None if Path(command[0]).stem == slow else true(command, *more, **kw)  # noqa: E731
                said = io.StringIO()
                with mock.patch.object(it, "run", late), contextlib.redirect_stdout(said):
                    code = it.check_file(at / "a.mcrl2", None, None, 1000, at / "tmp")
                self.assertEqual(code, 2, said.getvalue())
                self.assertRegex(said.getvalue(), r"^a\.mcrl2: (failed|invalid|inconclusive)\n")
                self.assertNotIn("different", said.getvalue())

    @unittest.skipIf(os.name == "nt", "the tools are replaced by shell scripts")
    def test_who_is_interrupted_leaves_nothing_running(self):
        for number in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
            with self.subTest(number), tempfile.TemporaryDirectory() as folder:
                at = Path(folder)
                (at / "a.mcrl2").write_text(A, encoding="utf-8")
                (at / "tmp").mkdir()
                (at / "mcrl22lps").write_text(f"#!/bin/sh\nsleep 300 &\necho $$ $! > {at}/new\nmv {at}/new {at}/pids\nwait\n", encoding="utf-8")
                (at / "mcrl22lps").chmod(0o755)
                env = {**os.environ, "PATH": f"{at}{os.pathsep}{os.environ['PATH']}", "TMPDIR": str(at / "tmp")}
                it = subprocess.Popen([sys.executable, "-B", ROOT / "compiler/scripts/program_against_mcrl2.py", "--file", at / "a.mcrl2"],
                                      env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                try:
                    until(lambda: (at / "pids").exists(), 300)
                    it.send_signal(number)
                    self.assertEqual(it.wait(30), 128 + number)
                finally:
                    it.kill()
                    it.wait()
                pids = [int(p) for p in (at / "pids").read_text().split()]
                until(lambda: not any(map(is_running, pids)), 30)
                self.assertEqual(list((at / "tmp").iterdir()), [])


if __name__ == "__main__":
    unittest.main()
