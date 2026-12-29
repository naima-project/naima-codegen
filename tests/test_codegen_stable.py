"""compiler/scripts/stable.py delivers what it checked: the release binary and the runtime, also when they are there already.
On a small repository that stands for the compiler, whose release build can be wrong where the other is right."""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXE = "compiler.exe" if os.name == "nt" else "compiler"
MANIFEST = '[package]\nname = "%s"\nversion = "0.0.0"\nedition = "2021"\n[workspace]\n'
CHECK = """from pathlib import Path
from subprocess import run
import under_test
said = run([under_test.compiler()], capture_output=True, text=True).stdout.strip()
runtime = (Path(__file__).resolve().parents[1] / "rt/src/lib.rs").read_text()
assert said == "right", said
assert "wrong" not in runtime
print("checked")
"""


def git(at, *words):
    subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", *words], cwd=at, check=True, capture_output=True)


@unittest.skipUnless(shutil.which("cargo") and shutil.which("git"), "needs cargo and git")
class Stable(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.at, self.out = Path(temporary.name).resolve() / "compiler", Path(temporary.name).resolve() / "stable"
        for folder in ("src", "rt/src", "scripts"):
            (self.at / folder).mkdir(parents=True)
        self.write("Cargo.toml", MANIFEST % "compiler")
        self.write("rt/Cargo.toml", MANIFEST % "rt")
        self.write("rt/src/lib.rs", "pub fn runs() {}\n")
        self.write("scripts/accept_one.py", CHECK)
        self.write(".gitignore", "target\nCargo.lock\n")
        for name in ("PROGRAM.md", "WIT.md", "manifest.schema.json"):
            self.write(name, name)
        for name in ("stable.py", "under_test.py"):
            shutil.copy(ROOT / "compiler/scripts" / name, self.at / "scripts" / name)
        git(self.at, "init", "-q")
        self.commit('"right"')

    def write(self, name, text):
        (self.at / name).write_text(text, encoding="utf-8")

    def commit(self, said):
        self.write("src/main.rs", 'fn main() { println!("{}", %s) }\n' % said)
        git(self.at, "add", "-A")
        git(self.at, "commit", "-q", "--allow-empty", "-m", "one")

    def stable(self, *checks):
        env = {k: v for k, v in os.environ.items() if not k.startswith("COMPILER_UNDER_TEST") and k != "CARGO_TARGET_DIR"}
        return subprocess.run([sys.executable, "-B", str(self.at / "scripts/stable.py"), str(self.out), *checks],
                              capture_output=True, text=True, encoding="utf-8", env=env, timeout=300)

    def held(self):
        return {p.relative_to(self.out).as_posix(): p.read_bytes() for p in self.out.rglob("*") if p.is_file()}

    def refused(self, *words, checks=()):
        before = self.held() if self.out.exists() else {}
        r = self.stable(*checks)
        self.assertNotEqual(r.returncode, 0, r.stdout)
        for word in words:
            self.assertIn(word, r.stdout + r.stderr)
        self.assertEqual(self.held(), before)

    def delivered(self):
        r = self.stable()
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        return json.loads((self.out / "stable.json").read_text(encoding="utf-8"))

    def test_the_release_binary_is_the_one_checked(self):
        self.commit('if cfg!(debug_assertions) { "right" } else { "wrong" }')
        self.refused("accept_one failed")
        self.assertEqual(self.held(), {})

    def test_what_is_there_already_is_checked_too(self):
        told = self.delivered()
        self.assertEqual(self.delivered(), told)
        binary, runtime = self.out / told["compiler"], self.out / told["rt"] / "src/lib.rs"

        good = runtime.read_bytes()
        runtime.write_bytes(good + b"// wrong\n")
        self.refused("rt/src/lib.rs")
        runtime.unlink()
        self.refused("rt/src/lib.rs")
        runtime.write_bytes(good)
        (runtime.parent / "more.rs").write_text("")
        self.refused("rt/src/more.rs")
        (runtime.parent / "more.rs").unlink()

        # Another binary: known by its hash where stable.json tells of it, and else by what it does.
        good = binary.read_bytes()
        self.commit('"wrong"')
        subprocess.run(["cargo", "build", "--offline", "--quiet"], cwd=self.at, check=True)
        git(self.at, "reset", "-q", "--hard", "HEAD^")
        binary.write_bytes((self.at / "target/debug" / EXE).read_bytes())
        self.refused("is not the one that")
        said = (self.out / "stable.json").read_bytes()
        (self.out / "stable.json").unlink()
        self.refused("accept_one failed")
        (self.out / "stable.json").write_bytes(said)
        binary.write_bytes(good)
        self.assertEqual(self.delivered(), told)

    def test_checks_that_run_another_binary_are_none(self):
        self.write("scripts/accept_one.py", 'print("checked")\n')
        self.commit('"right"')
        self.refused("no check ran the binary")


if __name__ == "__main__":
    unittest.main()
