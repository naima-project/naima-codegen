"""Foreign sorts (docs/spec.md §3.6.10), on the fixture tests/fixtures/shelf: the machine is compiled as a module of a
program whose own type, without an order, it holds under names that are strings, and answers as the model does; a model
that looks into a foreign sort, or declares it wrongly, is refused.

The tests need mcrl22lps, the first one cargo too, and skip, saying so, without them.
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


LEDGER = """#[path = "%s"]
#[allow(unused)]
mod ledger;

use ledger::{Action, Config, Event, Line, State};

fn ask(m: &mut State, t: &str) -> (Vec<(String, i128)>, i128) {
    let mut out = Vec::new();
    m.step(&Event::Ask(t.into()), &mut out).unwrap();
    let mut said = Vec::new();
    for a in out {
        match a {
            Action::Say(t, v) => said.push((t, v)),
            Action::Done(n) => return (said, n),
        }
    }
    unreachable!()
}

fn main() {
    let mut m = State::new(Config {}, &mut Vec::new()).unwrap();
    let go = |m: &mut State, e: Event| m.step(&e, &mut Vec::new()).unwrap();
    let l = |t: &str, v| (t.to_string(), v);
    for (t, v) in [("d", 4), ("b", 2), ("a", 1), ("c", 3), ("b", 5)] {
        go(&mut m, Event::Put(t.into(), v));
    }
    let all: Vec<(String, i128)> = m.all().unwrap().into_iter().map(|Line { lt, lv }| (lt, lv)).collect();
    assert_eq!(all, [l("a", 1), l("b", 5), l("c", 3), l("d", 4)]);
    assert_eq!((m.total_after(&"a".into()), m.total_after(&"d".into())), (Ok(12), Ok(0)));
    assert_eq!(ask(&mut m, "b"), (vec![l("c", 3), l("a", 1), l("b", 5)], 4));
    assert_eq!(ask(&mut m, "a"), (vec![l("b", 5), l("a", 1)], 4));
    assert_eq!(ask(&mut m, "bb"), (vec![l("c", 3), l("b", 5)], 4));
    assert_eq!(ask(&mut m, "z"), (vec![l("d", 4)], 4));
    go(&mut m, Event::Cut("c".into()));
    go(&mut m, Event::Cut("x".into()));
    go(&mut m, Event::Move("a".into(), "e".into()));
    go(&mut m, Event::Move("y".into(), "f".into()));
    assert_eq!(ask(&mut m, "d"), (vec![l("e", 1), l("b", 5), l("d", 4)], 3));
    go(&mut m, Event::Keep("d".into()));
    assert_eq!(ask(&mut m, "d"), (vec![l("b", 5), l("d", 4)], 2));
    go(&mut m, Event::Keep("a".into()));
    assert_eq!((ask(&mut m, "b"), m.state().lines.len()), ((vec![], 0), 0));
    let some = |l: &[(&str, i128)]| l.iter().map(|(t, v)| Line { lt: t.to_string(), lv: *v }).collect::<Vec<_>>();
    go(&mut m, Event::Again(false, some(&[("c", 1), ("a", 2), ("c", 3)])));
    assert_eq!(m.all().unwrap(), some(&[("a", 2), ("c", 3)]));
    go(&mut m, Event::Again(true, some(&[("b", 7)])));
    assert_eq!(m.all().unwrap(), some(&[("b", 7)]));
    println!("ok");
}
"""


@unittest.skipIf(shutil.which("mcrl22lps") is None, "needs mcrl22lps")
class Foreign(unittest.TestCase):

    def setUp(self):
        self.dir = Path(tempfile.mkdtemp(prefix="naima-codegen-foreign-"))
        self.addCleanup(shutil.rmtree, self.dir, ignore_errors=True)
        self.use(FIXTURE)

    def use(self, fixture):
        self.proj = self.dir / fixture.name
        shutil.copytree(fixture, self.proj)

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

    def run_main(self, name, main):
        r = self.generate()
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        crate = self.proj / "generated" / "rust" / name
        self.assertFalse((crate / "Cargo.toml").exists())
        d = self.dir / "main"
        (d / "src").mkdir(parents=True)
        (d / "Cargo.toml").write_text('[package]\nname = "%s-main"\nversion = "0.0.0"\nedition = "2024"\npublish = false\n\n'
                                      '[workspace]\n' % name)
        (d / "src" / "main.rs").write_text(main % (crate / "src" / "lib.rs"))
        shutil.copyfile(ROOT / "rust-toolchain.toml", d / "rust-toolchain.toml")
        env = dict(os.environ, CARGO_TARGET_DIR=os.environ.get("CARGO_TARGET_DIR", str(ROOT / "target" / "codegen-tests")))
        r = subprocess.run(["cargo", "run", "--quiet", "--offline"], cwd=d, capture_output=True, text=True, env=env)
        self.assertEqual((r.returncode, r.stdout), (0, "ok\n"), r.stderr[-4000:])

    @unittest.skipIf(shutil.which("cargo") is None, "needs cargo")
    def test_a_program_holds_its_own_types_in_the_machine(self):
        self.run_main("shelf", MAIN)

    def tally(self):
        """The shelf, answering with one value: what it gave, and how many labels were asked for before."""
        self.edit("codegen.toml", "[[parameter]]\nname = \"at\"", '[types]\nPlace = { option = true }\nCount = { native = "usize" }\n'
                  'Said = { named = true }\n\n[[parameter]]\nname = "n"\nrole = "scalar"\n\n[[parameter]]\nname = "at"')
        self.edit("codegen.toml", 'args = ["label", "parcel"]\n\n[[observable]]', 'args = ["said"]\n\n[[observable]]')
        self.edit("model/codegen-init.mcrl2", "Core(", "Core(times(0), ")
        for old, new in (("sort Label", "sort Count = struct times(cx: Nat);\n     Said = struct Nothing | Gave(label: Label, parcel: Parcel, after: Count)?is_gave;\n     Label"),
                         ("act  c_put, c_give: Label # Parcel;", "act  c_put: Label # Parcel;\n     c_give: Said;"),
                         ("Core(at: Label", "Core(n: Count, at: Label"),
                         ("      Core(at = at[l -> free],", "      Core(n = times(cx(n) + 1), at = at[l -> free],"),
                         ("sum l: Label, p: Parcel . (due != [] && l == dl(head(due)) && p == dp(head(due))) -> c_give(l, p)",
                          "sum g: Said . (due != [] && g == Gave(dl(head(due)), dp(head(due)), n)) -> c_give(g)")):
            self.edit("model/core.mcrl2", old, new)
        for old, new in (("act e_put, put, e_give, give: Label # Parcel;", "act e_put, put: Label # Parcel;\n    e_give, give: Said;"),
                         ("sum l: Label, p: Parcel . e_give(l, p)", "sum g: Said . e_give(g)"), ("Core(lambda", "Core(times(0), lambda")):
            self.edit("model/env.mcrl2", old, new)

    @unittest.skipIf(shutil.which("cargo") is None, "needs cargo")
    def test_sorts_written_as_the_language_has_them(self):
        self.tally()
        self.run_main("shelf", MAIN[:MAIN.index("fn main()")].replace("State};", "Said, State};") + """fn main() {
    let mut m = State::new(Config { }, &mut Vec::new()).unwrap();
    let p = Parcel(vec![f32Bits(1)]);
    assert_eq!(step(&mut m, Event::Put("a".into(), p.clone())), vec![]);
    let place: Option<Parcel> = shelf::Get::get(&m.state().at, &"a".to_string());
    assert_eq!(place, Some(p.clone()));
    let after: usize = 1;
    assert_eq!(m.take("a".into()), Ok(Some(Said::Gave { label: "a".into(), parcel: p, after })));
    println!("ok");
}
""")

    def test_a_native_sort_is_a_record_of_one_number(self):
        for how, want in (('Place = { native = "usize" }', "Place is not a record with one field of sort Nat"),
                          ("Due = { option = true }", "Due is not a constructor without fields, then one with one field"),
                          ("Due = { named = true }", "Due is not a union")):
            with self.subTest(how):
                self.use(FIXTURE) if not self.proj.exists() else None
                self.edit("codegen.toml", "[[parameter]]\nname = \"at\"", "[types]\n%s\n\n[[parameter]]\nname = \"at\"" % how)
                self.refused("G6", want)
                shutil.rmtree(self.proj)

    @unittest.skipIf(shutil.which("cargo") is None, "needs cargo")
    def test_a_function_found_by_hash_answers_the_same(self):
        self.edit("codegen.toml", 'role = "map"', 'role = "map"\nrepr = "hash"')
        self.run_main("shelf", MAIN)
        self.assertIn("pub at: HashFun<Label, Place>,", (self.proj / "generated/rust/shelf/src/lib.rs").read_text())

    @unittest.skipIf(shutil.which("cargo") is None, "needs cargo")
    def test_a_list_kept_by_key_is_an_ordered_map(self):
        self.use(FIXTURE.parent / "ledger")
        self.run_main("ledger", LEDGER)
        text = (self.proj / "generated" / "rust" / "ledger" / "src" / "lib.rs").read_text()
        self.assertIn("pub lines: BTreeMap<Tag, Line>,", text)
        self.assertIn("m_total_in(rt::kabove(", text)  # no copy of the lines after the tag
        for old, new in (("lines = upto(lines, t)", "lines = after(lines, t)"),
                         ("upto(r |> l, q) = if(lt(r) <= q,", "upto(r |> l, q) = if(lt(r) < q,")):
            shutil.rmtree(self.proj)
            self.use(FIXTURE.parent / "ledger")
            self.edit("model/core.mcrl2", old, new)
            self.refused("G6", "a new value of lines that is not lines under keyed writes by lt")

    def test_the_maps_of_a_keyed_list_are_written_for_a_model_that_names_it(self):
        def generated(declared):
            shutil.rmtree(self.proj, ignore_errors=True)
            self.use(FIXTURE.parent / "ledger")
            core = self.proj / "model" / "core.mcrl2"
            text = core.read_text()
            for old, new in (("fill", "puts"), ("cut", "drop"), ("after", "above"), ("before", "below")):
                text = re.sub(r"\b%s\b" % old, new, text)
            if declared:
                text = re.sub(r"(?m)^ +(put|puts|drop|upto|above|below)\(.*;\n", "", text)
                text = text.replace("eqn  put([], x) = [x];\n", "eqn\n").replace("map  put: List(Line) # Line -> List(Line);\n", "%@keyed Line Tag lt\nmap\n")
                text = text.replace("drop, upto, above, below, line_at:", "line_at:").replace("     puts: List(Line) # List(Line) -> List(Line);\n", "")
            core.write_text(text)
            self.edit("codegen.toml", "after(", "above(")
            self.assertEqual("puts(l, x |> m)" in text, not declared)
            r = self.generate()
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            rust = (self.proj / "generated" / "rust" / "ledger" / "src" / "lib.rs").read_text()
            return "".join(l for l in rust.splitlines(True) if not l.startswith("//"))
        self.assertEqual(sorted(generated(True).split("\n")), sorted(generated(False).split("\n")))

    def test_a_key_is_a_field_of_the_elements(self):
        self.use(FIXTURE.parent / "ledger")
        self.edit("codegen.toml", 'key = "lt"', 'key = "lx"')
        self.refused("G6", "repr keyed does not fit List(Line)")
        self.edit("codegen.toml", 'key = "lx"\n', "")
        self.refused("G6", "key names the key's projection")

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


class Emitting(unittest.TestCase):
    def test_a_function_written_in_place_is_written_after_those_that_read_it(self):
        from naima_codegen.expr import Var
        from naima_codegen.rustback import _readers_first
        a, b = ("gaps", Var("gaps", ("id", "X"))), ("heads", Var("gaps", ("id", "X")))
        self.assertEqual([n for n, _ in _readers_first([a, b])], ["heads", "gaps"])
        self.assertEqual([n for n, _ in _readers_first([b, a])], ["heads", "gaps"])

    def test_a_set_grown_by_its_own_value_is_found(self):
        from naima_codegen.expr import App, Op, Var
        from naima_codegen.rustback import _grown
        srt = ("id", "X")
        f, k, y = Var("f", srt), Var("k", srt), Var("y", srt)

        def update(grown):
            return App(Op("@func_update", srt), (f, k, App(Op("+", srt), (App(f, (grown,)), y))))
        self.assertEqual(_grown(update(k), "f"), ("+", k, y))
        self.assertIsNone(_grown(update(y), "f"))
        self.assertIsNone(_grown(update(k), "g"))

    def test_a_field_of_a_head_is_read_where_it_is(self):
        from naima_codegen.rustback import fields_in_place
        self.assertEqual(fields_in_place("f(&((rt::head_ref(&s.l)?).a), ((rt::kfirst(s.m.values())?).k).c, rt::dq_head(&s.q)?)"),
                         "f(&rt::head_at(&s.l)?.a, rt::kfirst_at(s.m.values())?.k.c.clone(), rt::dq_head(&s.q)?)")


if __name__ == "__main__":
    unittest.main()
