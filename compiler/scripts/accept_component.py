"""The component of `compiler rust --program --component`: the example is built for wasm32, run in a host with wasmtime, and
told against the native program on the same script. The adapter is then broken on purpose, and that must be noticed.

It needs cargo, the target wasm32-unknown-unknown, and the crates of the Cargo.lock files of examples/component (fetched by
the first run). Where one is missing it says so and fails: nothing is skipped."""
import os
import shutil
import sys
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import under_test

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples/component"
VALUES = EXAMPLE / "values"
TARGET = ROOT / "target/component"
WASM = TARGET / "wasm32-unknown-unknown/release/tally.wasm"
FLAGS = ["--input", "put", "--input", "leave", "--wit", "example:tally"]
VALUES_FLAGS = [w for name in ["num", "tree", "tab", "bag", "ask", "quit"] for w in ("--input", name)] + ["--wit", "test:values"]

# Names that are words of Rust or none of WIT, given sorts, functions that take a list, a value, a set, a record and a map, a
# sort made of itself, and a map that is a rule.
NAMES = """sort Id;
     Kind = struct red | green | Red;
     Item = struct item(owner: Id, kind: Kind, debt: Int, tags: FSet(Nat)) | none | one(type: Nat);
     Shelf = struct shelf(items: List(Item), seen: FSet(Kind));
     Tree = struct leaf | node(List(Tree), Id);
     Table = Nat -> Nat;
     Pair = struct pair(v1: Pos, v0: Int);
map holder: Item -> Id;
    first: List(Nat) # Bool -> Nat;
    me: Id;
    many: FSet(Kind) # Shelf # Table -> Pair;
act put: Item # Pair; got: Id # Nat; type, Tick_Tock: Shelf; match': Table; new: Nat; fn: Int # Pos; trees: Tree; async;
proc P = sum i: Item, p: Pair . put(i, p) . got(me, first([1, 2], true)) . type(shelf([i], {red})) . trees(node([leaf], holder(i)))
         . Tick_Tock(shelf([], {})) . fn(-1, 2) . async . P
     + new(7) . match'(lambda k: Nat . k) . P;
init P;
"""

GIVEN = """#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Id(pub u64);
impl rt::Val for Id {
    fn put(&self, o: &mut String) { rt::Val::put(&self.0, o) }
    fn get(s: &mut &str) -> Option<Self> { rt::Val::get(s).map(Id) }
    fn make(seed: &mut u64, _: u32) -> Self { Id(rt::roll(seed)) }
}
ENCODED
FUNCTIONS
"""
ENCODED = """impl super::component::Encoded for Id {
    fn encode(&self) -> Vec<u8> { self.0.to_le_bytes().to_vec() }
    fn decode(b: &[u8]) -> Option<Self> { b.try_into().ok().map(u64::from_le_bytes).map(Id) }
}"""


def missing(what):
    sys.exit(f"component: NOT checked: {what}")


def cargo(folder, *flags, check=True):
    result = run(["cargo", "build", "--locked", "--release", "--quiet", "--target-dir", TARGET, *flags], cwd=folder,
                 capture_output=True, text=True)
    if check and result.returncode != 0:
        missing(f"cargo could not build {folder.name} (without network, its crates must be fetched already)\n{result.stderr}")
    return result


def main(tmp):
    if not shutil.which("cargo"):
        missing("no cargo")
    libdir = run(["rustc", "--print", "target-libdir", "--target", "wasm32-unknown-unknown"], cwd=ROOT, capture_output=True, text=True)
    if libdir.returncode != 0 or not Path(libdir.stdout.strip()).is_dir():
        missing("the target wasm32-unknown-unknown (rustup target add wasm32-unknown-unknown)")
    compiler = under_test.compiler()

    def compile(model, folder, *flags):
        return run([compiler, "rust", "--program", *flags, model, folder], capture_output=True, text=True)

    generated = EXAMPLE / "generated"
    made = compile(EXAMPLE / "tally.mcrl2", generated, *FLAGS, "--component")
    assert made.returncode == 0, made.stdout + made.stderr
    assert compile(EXAMPLE / "tally.mcrl2", tmp / "plain", *FLAGS).returncode == 0
    assert not (tmp / "plain/component.rs").exists()
    for name in ["program.rs", "program.wit"]:
        assert (tmp / "plain" / name).read_bytes() == (generated / name).read_bytes(), f"--component changes {name}"

    cargo(EXAMPLE / "native")
    cargo(EXAMPLE / "host")
    cargo(EXAMPLE / "guest", "--target", "wasm32-unknown-unknown")

    def script(program, name):
        result = run([*program, EXAMPLE / name], capture_output=True, text=True, timeout=120)
        assert result.returncode == 0, result.stdout + result.stderr
        return result.stdout.splitlines()

    native = script([TARGET / "release/tally-native"], "script.txt")
    host = [TARGET / "release/tally-host", WASM]
    component = script(host, "script.txt")
    assert component == native, "\n".join(f"native    {a}\ncomponent {b}" for a, b in zip(native, component) if a != b)
    # What must be in it, so that the two do not agree on nothing.
    for part in ["fault tally.mcrl2:13:36 Range", "18446744073709551615", "-36893489246930731009", "idle(green, (1 5 (0)))", "bye(18446744073709551615)", "deadlock"]:
        assert any(part in line for line in native), (part, native)

    refused = script(host, "refused.txt")
    for line, why in zip(refused[1:5], ["0 is not a Pos", "is not the form of a value", "no negative zero", "a set has a value twice"]):
        assert "=> fault tally.mcrl2:9:" in line and why in line, (line, why)
    assert refused[5:] == ["put ada 1 0 - => step []", "advance => step [total(ADA, 1, -1, [], [0, 3])]"], refused

    # Broken on purpose: each must be told apart from the program.
    def broken(folder, run_it, expected, breaks):
        adapter = folder / "generated/component.rs"
        good = adapter.read_text()
        guest = folder / "guest" if folder == VALUES else EXAMPLE / "guest"
        try:
            for what, (old, new) in breaks.items():
                assert good.count(old) == 1, (what, old)
                adapter.write_text(good.replace(old, new))
                cargo(guest, "--target", "wasm32-unknown-unknown")
                assert run_it() != expected, f"not noticed: {what}"
        finally:
            adapter.write_text(good)
        cargo(guest, "--target", "wasm32-unknown-unknown")
        return len(breaks)

    noticed = broken(EXAMPLE, lambda: script(host, "script.txt"), native, {
        "a number is cut": ("low: x.size() as u64", "low: x.size() as u32 as u64"),
        "an output is lost": ("    Ok(all)\n", "    all.pop();\n    Ok(all)\n"),
        "a fault says another place": ("line, column, what }", "line: column, column: line, what }"),
    })

    # The values that are easiest to get wrong: Int past 64 bits, a sort made of itself, a map, sets, the end.
    made = compile(VALUES / "values.mcrl2", VALUES / "generated", *VALUES_FLAGS, "--component")
    assert made.returncode == 0, made.stdout + made.stderr
    cargo(VALUES / "native")
    cargo(VALUES / "guest", "--target", "wasm32-unknown-unknown")
    values_host = [TARGET / "release/values", WASM.with_name("values.wasm")]
    values = script([TARGET / "release/values-native"], VALUES / "script.txt")
    other = script(values_host, VALUES / "script.txt")
    assert other == values, "\n".join(f"native    {a}\ncomponent {b}" for a, b in zip(values, other) if a != b)
    for part in ["nums(36893489246930731008, -36893489246930731009)", "nums(-55340232221128654851, 55340232221128654850)", "trees((1 (1 (1 (0) 2 (0))",
                 "tabs(<1 -36893489246930731009;2 -5;3 4;|7>, 0)", "bags([-2, -1, 0, 36893489246930731009], 3)", "terminated []"]:
        assert any(part in line for line in values), (part, values)

    bad = script(values_host, VALUES / "refused.txt")
    whys = {"num -0": "negative zero", "bag 1,-0": "negative zero", "bag 4,4": "a value twice", "tree (1 (0) 0 (0))": "0 is not a Pos",
            "tree (1 (1 (0) 0 (0)) 1 (0))": "0 is not a Pos", "tab <1 0;|0>": "what holds anyway", "tab <1 !3;|0>": "no value at a key",
            "tab <|!3>": "for all other keys", "tab <1 5;|>": "for all other keys"}
    refusals = bad[1:-4]
    assert len(refusals) == 20, bad
    for line in refusals:
        asked, told = line.split(" => ")
        assert told.startswith("fault values.mcrl2:5:") and whys.get(asked, "is not the text of a value") in told, line
    # Nothing of them was taken; and a function that answers 0 as a `Pos` traps.
    assert bad[-4:] == ["num 8 => step []", "advance => step [nums(7, -8)]", "ask 13 => step []", "advance => trap: true"], bad

    noticed += broken(VALUES, lambda: script(values_host, VALUES / "script.txt"), values, {
        "the halves of an Int going out are swapped": ("high: (x.size() >> 64) as u64, low: x.size() as u64", "high: x.size() as u64, low: (x.size() >> 64) as u64"),
        "the halves of an Int coming in are swapped": ("u128::from(x.high) << 64 | u128::from(x.low)", "u128::from(x.low) << 64 | u128::from(x.high)"),
    })

    # Another model in a crate with the same dependencies: does the adapter compile for it, and what does it refuse?
    crate = TARGET / "names"
    shutil.rmtree(crate, ignore_errors=True)
    shutil.copytree(EXAMPLE / "guest", crate, ignore=shutil.ignore_patterns("target"))
    toml = (crate / "Cargo.toml").read_text().replace('"../../../rt"', f'"{(ROOT / "rt").as_posix()}"')
    (crate / "Cargo.toml").write_text(toml)
    lib = (crate / "src/lib.rs").read_text().replace("../../generated/", "../generated/")
    (crate / "src/lib.rs").write_text(lib)
    (tmp / "names.mcrl2").write_text(NAMES)
    made = compile(tmp / "names.mcrl2", crate / "generated", "--input", "put", "--wit", "test:names@0.1.0", "--component")
    assert made.returncode == 0, made.stdout + made.stderr

    def build(encoded=ENCODED, functions="pub use super::component::functions::*;"):
        (crate / "src/given.rs").write_text(GIVEN.replace("ENCODED", encoded).replace("FUNCTIONS", functions))
        return cargo(crate, "--target", "wasm32-unknown-unknown", check=False)

    built = build()
    assert built.returncode == 0, built.stderr
    turns = run([TARGET / "release/peek", WASM, "4"], capture_output=True, text=True, timeout=120)
    assert turns.returncode == 0, turns.stdout + turns.stderr
    turns = turns.stdout.splitlines()
    assert '"step"' in turns[0] and '"new"' in turns[0], turns
    assert all("a map that is a rule has no form in WIT" in t for t in turns[1:]) and len(set(turns[1:])) == 1, turns
    # What the model does not determine is asked for: nothing is made up.
    built = build(encoded="")
    assert built.returncode != 0 and "the component needs the bytes of the given sort" in built.stderr, built.stderr
    built = build(functions="")
    assert built.returncode != 0 and "cannot find function" in built.stderr, built.stderr

    for name, text, flags, why in [
        ("nowit", "act a; init a;", ["--component"], "give `--wit"),
        ("guest", "sort Guest = struct g;\nact a: Guest; init a(g);", ["--wit", "a:b", "--component"], "guest.mcrl2:1:6: --component: the sort `Guest`"),
        ("asks", "act a: Nat;\nproc P = a(1) . P;\ninit P;", ["--ask", "a", "--wit", "a:b", "--component"], "asks.mcrl2:1:5: --wit: the action `a` asks"),
        ("finite", "sort T = Bool -> Nat;\nact a: T;\nproc P = sum f: T . a(f) . P;\ninit P;", ["--input", "a", "--wit", "a:b", "--component"],
         "finite.mcrl2:2:5: --component: a map with finitely many keys"),
    ]:
        (tmp / f"{name}.mcrl2").write_text(text)
        result = compile(tmp / f"{name}.mcrl2", tmp / name, *flags)
        assert result.returncode != 0 and why in result.stdout, (name, result.stdout)
        assert not (tmp / name / "program.rs").exists(), name

    print(f"component: {len(native)} lines the same as the native program, {len(refused) - 1} lines of values that only a host can send, "
          f"{len(values)} lines of the other values the same, {len(refusals)} more refused, a trap, "
          f"{noticed} broken adapters noticed, names and refusals")


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        main(Path(directory).resolve())
