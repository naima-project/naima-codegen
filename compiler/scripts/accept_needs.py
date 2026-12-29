"""What a composed program must be able to do: each model in tests/needs, compiled, with what its `.rs` says of it.

    accept_needs.py [NAME ...]

The first line of a `.rs` has the flags of the compiler. Then come statements of a function that gives `rt::Ran<()>`."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
from sys import argv
from tempfile import TemporaryDirectory

import under_test

ROOT = Path(__file__).resolve().parents[1]
NEEDS = ROOT / "tests/needs"
HEAD = """use super::{name} as program;
use program::{{Action, State}};
fn hears(s: &mut State, a: Action) -> rt::Ran<bool> {{ s.receive(&a, |_, _| true) }}
fn does(s: &mut State, a: Action) -> rt::Ran<bool> {{ s.select(|l, _| l.len() == 1 && l[0] == a) }}
fn silent(s: &mut State) -> rt::Ran<bool> {{ s.select(|l, _| l.is_empty()) }}
pub fn goes() -> rt::Ran<()> {{
{body}
Ok(())
}}
"""


def generate(folder, model, flags, compiler):
    folder.mkdir()
    made = run([compiler, "rust", "--program", *flags, model, folder], capture_output=True, text=True, timeout=60)
    assert made.returncode == 0, (folder.name, made.stdout, made.stderr)
    return (folder / "program.rs").read_text()


def need(tmp, name, compiler):
    body = (NEEDS / f"{name}.rs").read_text()
    generate(tmp / name, NEEDS / f"{name}.mcrl2", body.splitlines()[0].removeprefix("// flags:").split(), compiler)
    (tmp / name / "goes.rs").write_text(HEAD.format(name=name, body=body))


def growth(tmp, compiler):
    """Domains side by side, each closed in itself, and one word that more and more hear: the text grows with the model."""
    def closed(n):
        each = range(1, n + 1)
        acts = ", ".join(f"a{i}, b{i}, c{i}" for i in each)
        procs = "\n".join(f"A{i} = a{i}(1) . A{i}; B{i} = sum n: Nat . b{i}(n) . B{i};" for i in each)
        parts = " || ".join(f"hide({{c{i}}}, allow({{c{i}}}, comm({{a{i}|b{i} -> c{i}}}, A{i} || B{i})))" for i in each)
        return f"act {acts}, out: Nat;\nproc O = out(1) . O;\n{procs}\ninit allow({{out}}, {parts} || O);\n"

    def heard(n):
        each = range(1, n + 1)
        hears = "\n".join(f"H{i} = sum v: Nat . h{i}(v) . (sum v: Nat . h{i}(v) . H{i} + sum v: Nat . (v > 3) -> h{i}(v) . sum v: Nat . h{i}(v) . H{i});" for i in each)
        return (f"act say, word, {', '.join(f'h{i}' for i in each)}: Nat;\nproc S = say(5) . S;\n{hears}\n"
                f"init allow({{word}}, comm({{say | {' | '.join(f'h{i}' for i in each)} -> word}}, S || {' || '.join(f'H{i}' for i in each)}));\n")

    for shape in (closed, heard):
        lines = []
        for n in (4, 12, 36):
            model = tmp / f"{shape.__name__}{n}.mcrl2"
            model.write_text(shape(n))
            lines.append(len(generate(tmp / f"{shape.__name__}{n}", model, [], compiler).splitlines()))
        assert lines[2] - lines[1] < 4 * (lines[1] - lines[0]), (shape.__name__, lines)
        print(f"{shape.__name__}: {lines} lines for 4, 12 and 36")


def main(tmp, names):
    under_test.cargo_build(ROOT / "rt")
    compiler = under_test.compiler()
    for name in names:
        need(tmp, name, compiler)
    mods = "".join(f'#[path = "{n}/program.rs"] mod {n};\n#[path = "{n}/goes.rs"] mod {n}_goes;\n' for n in names)
    calls = "".join(f'        "{n}" => {n}_goes::goes().expect("a fault"),\n' for n in names)
    (tmp / "main.rs").write_text(f"#![allow(warnings)]\n{mods}fn main() {{\n    match &*std::env::args().nth(1).unwrap() {{\n{calls}        _ => panic!(),\n    }}\n}}\n")
    deps = ROOT / "rt/target/debug"
    run(["rustc", "--edition=2024", "-L", f"dependency={deps}/deps", "--extern", f"rt={deps}/librt.rlib", tmp / "main.rs", "-o", tmp / "goes"], check=True)
    with ThreadPoolExecutor(4) as pool:
        ran = list(pool.map(lambda n: run([tmp / "goes", n], capture_output=True, text=True, timeout=60), names))
    bad = [(n, r.stderr) for n, r in zip(names, ran) if r.returncode]
    assert not bad, bad
    if len(names) > 1:
        growth(tmp, compiler)
    print(f"accept_needs: {len(names)} models do what they must")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        main(Path(folder), argv[1:] or sorted(p.stem for p in NEEDS.glob("*.mcrl2")))
