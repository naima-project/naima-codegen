"""Foreign sorts (docs/spec.md §3.6.10), on the fixture tests/fixtures/shelf: the machine is compiled as a module of a
program whose own type, without an order, it holds under names that are strings, and answers as the model does; a model
that looks into a foreign sort, or declares it wrongly, is refused.

The tests need mcrl22lps, the first one cargo too, and skip, saying so, without them.
"""

import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "tests" / "fixtures" / "shelf"

MAIN = """#[path = "%s"]
#[allow(unused)]
mod shelf;

/// No order and no default, on purpose.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Parcel(Vec<f32Bits>);
#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(non_camel_case_types)]
pub struct f32Bits(u32);

use shelf::{Action, Config, Event, State};

fn step(m: &mut State, e: Event) -> Vec<Action> {
    let mut out = Vec::new();
    m.step(&e, &mut out).unwrap();
    out
}

fn main() {
    let p = |n: u32| Parcel(vec![f32Bits(n)]);
    let mut m = State::new(Config {}, &mut Vec::new()).unwrap();
    assert_eq!(step(&mut m, Event::Put("a".into(), p(1))), vec![]);
    assert_eq!(step(&mut m, Event::Put("a".into(), p(1))), vec![]);
    assert_eq!(step(&mut m, Event::Put("a".into(), p(2))), vec![Action::Give("a".into(), p(1))]);
    assert_eq!((m.holds(&"a".into()), m.holds(&"b".into()), m.busy()), (Ok(true), Ok(false), Ok(false)));
    assert_eq!(step(&mut m, Event::Take("b".into())), vec![]);
    assert_eq!(m.take("a".into()), Ok(Some(("a".into(), p(2)))));
    assert_eq!(m.take("a".into()), Ok(None));
    assert!(m.state().at.entries().is_empty());
    println!("ok");
}
"""


@unittest.skipIf(shutil.which("mcrl22lps") is None, "needs mcrl22lps")
class Foreign(unittest.TestCase):

    def setUp(self):
        self.dir = Path(tempfile.mkdtemp(prefix="naima-codegen-foreign-"))
        self.addCleanup(shutil.rmtree, self.dir, ignore_errors=True)
        self.proj = self.dir / "proj"
        shutil.copytree(FIXTURE, self.proj)

    def generate(self):
        return subprocess.run([sys.executable, "-m", "naima_codegen", "generate", "--project", str(self.proj)],
                              capture_output=True, text=True, env=dict(os.environ, PYTHONPATH=str(ROOT)))

    def edit(self, path, old, new):
        f = self.proj / path
        t = f.read_text()
        self.assertIn(old, t)
        f.write_text(t.replace(old, new))

    def refused(self, *words):
        r = self.generate()
        self.assertNotEqual(r.returncode, 0)
        for w in words:
            self.assertIn(w, r.stdout + r.stderr)

    @unittest.skipIf(shutil.which("cargo") is None, "needs cargo")
    def test_a_program_holds_its_own_types_in_the_machine(self):
        r = self.generate()
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        crate = self.proj / "generated" / "rust" / "shelf"
        self.assertFalse((crate / "Cargo.toml").exists())
        d = self.dir / "main"
        (d / "src").mkdir(parents=True)
        (d / "Cargo.toml").write_text('[package]\nname = "shelf-main"\nversion = "0.0.0"\nedition = "2024"\npublish = false\n\n'
                                      '[workspace]\n')
        (d / "src" / "main.rs").write_text(MAIN % (crate / "src" / "lib.rs"))
        shutil.copyfile(ROOT / "rust-toolchain.toml", d / "rust-toolchain.toml")
        env = dict(os.environ, CARGO_TARGET_DIR=os.environ.get("CARGO_TARGET_DIR", str(ROOT / "target" / "codegen-tests")))
        r = subprocess.run(["cargo", "run", "--quiet", "--offline"], cwd=d, capture_output=True, text=True, env=env)
        self.assertEqual((r.returncode, r.stdout), (0, "ok\n"), r.stderr[-4000:])

    def test_looking_into_a_foreign_value_is_refused(self):
        self.edit("model/core.mcrl2", "what(at(l)) != p,", "px(what(at(l))) < px(p),")
        self.refused("G3", "px looks into the foreign sort Parcel")

    def test_making_a_foreign_value_is_refused(self):
        self.edit("model/core.mcrl2", "(due == []) -> c_take(l)", "(due == [] && l != label(0)) -> c_take(l)")
        self.refused("G3", "label looks into the foreign sort Label")

    def test_a_foreign_sort_is_a_record_of_one_number(self):
        self.edit("codegen.toml", 'Label = "String"', 'Place = "String"')
        self.refused("G6", "Place is not a record with one field of sort Nat")

    def test_a_method_of_no_input_is_refused(self):
        self.edit("codegen.toml", 'event = "c_take"', 'event = "c_give"')
        self.refused("G6", "event c_give is not an input label")

    def test_a_loop_crate_is_refused(self):
        self.edit("codegen.toml", 'rust_crate = "shelf"', 'rust_crate = "shelf"\nrust_loop = "shelf_loop"')
        self.refused("G6", "rust_loop")


if __name__ == "__main__":
    unittest.main()
