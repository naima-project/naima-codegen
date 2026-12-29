"""The manifest and the WIT package of `compiler rust --program`: their form, their bytes, and that a consumer can be
written from the manifest alone. No network and no external packages; `wasm-tools`, if there is one, checks the WIT."""
import hashlib
import json
import re
import shutil
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import under_test

ROOT = Path(__file__).resolve().parents[1]
SCHEMA = json.loads((ROOT / "manifest.schema.json").read_text())

# A bounded buffer between a producer and a consumer.
BUFFER = """act put, store, take, give, order, ship, move, hand: Nat;
proc Producer = sum n: Nat . order(n) . put(n) . Producer;
     Buffer(q: List(Nat)) = (#q < 2) -> sum n: Nat . store(n) . Buffer(q <| n)
                          + (q != []) -> give(head(q)) . Buffer(tail(q));
     Consumer = sum n: Nat . take(n) . ship(n) . Consumer;
init allow({order, ship, move, hand}, comm({put | store -> move, give | take -> hand}, Producer || Buffer([]) || Consumer));
"""

# Two processes and a lock; what they do with the lock is hidden.
MUTEX = """act get, got, free, freed, enter, leave: Pos;
    lock, unlock: Pos;
proc Lock = sum p: Pos . got(p) . freed(p) . Lock;
     User(p: Pos) = get(p) . enter(p) . leave(p) . free(p) . User(p);
init hide({lock, unlock},
       block({get, got, free, freed},
         comm({get | got -> lock, free | freed -> unlock}, Lock || User(1) || User(2))));
"""

# Sorts given from outside, structs, sets, maps, given functions, renaming, names that are words of Rust or no words of WIT.
STORE = """sort Id;
     Kind = struct red | green | Red;
     Item = struct item(owner: Id, kind: Kind, debt: Int, tags: FSet(Nat)) | none;
     Shelf = struct shelf(items: List(Item), seen: FSet(Kind));
     Table = Nat -> Nat;
map holder: Item -> Id;
    first: List(Nat) # Bool -> Nat;
    me: Id;
    zero: Nat -> Nat;
var j: Nat;
eqn zero = lambda k: Nat . 0;
act put: Item; got: Id # Nat; type, Tick_Tock: Shelf; match': Table; old, inner_2: Nat; fn: Int # Pos;
proc P(s: FSet(Item), m: Nat -> Nat) =
       sum i: Item . put(i) . got(me, first([1, 2], true)) . type(shelf([i], {red})) . P(s + {i}, m)
     + old(1) . Tick_Tock(shelf([], {})) . match'(m) . fn(-1, 2) . inner_2(3) . P(s, m);
init allow({put, got, type, Tick_Tock, match', new, fn}, rename({old -> new}, hide({inner_2}, P({}, zero))));
"""
STORE = STORE.replace("var j: Nat;\n", "").replace("old, inner_2: Nat;", "old, new, inner_2: Nat;")


def validate(value, schema, where="$"):
    """The parts of JSON Schema that the manifest's schema uses."""
    if "$ref" in schema:
        return validate(value, SCHEMA["$defs"][schema["$ref"].split("/")[-1]], where)
    if "const" in schema:
        assert value == schema["const"], (where, value)
    if "enum" in schema:
        assert value in schema["enum"], (where, value)
    if "type" in schema:
        kinds = schema["type"] if isinstance(schema["type"], list) else [schema["type"]]
        of = {"object": dict, "array": list, "string": str, "integer": int, "boolean": bool, "null": type(None)}
        assert any(type(value) is of[k] for k in kinds), (where, kinds, value)
    if isinstance(value, dict):
        for key in schema.get("required", []):
            assert key in value, (where, "missing", key)
        for key, one in value.items():
            assert key in schema.get("properties", {}) or schema.get("additionalProperties", True), (where, "extra", key)
            if key in schema.get("properties", {}):
                validate(one, schema["properties"][key], f"{where}.{key}")
    if isinstance(value, list) and "items" in schema:
        for k, one in enumerate(value):
            validate(one, schema["items"], f"{where}[{k}]")
    if isinstance(value, str) and "pattern" in schema:
        assert re.search(schema["pattern"], value), (where, value)
    if type(value) is int and "minimum" in schema:
        assert value >= schema["minimum"], (where, value)


class Consumer:
    """Rust written from a manifest: a `given` module, values, and a driver. It never reads program.rs."""

    def __init__(self, manifest):
        self.m = manifest
        self.sorts = {s["name"]: s for s in manifest["sorts"]}

    def value(self, t, over=()):
        """Some value of a type, as Rust; None where there is none without the sorts in `over`."""
        kind = t["kind"]
        if kind in ("bool", "nat", "pos", "int"):
            return {"bool": "true", "nat": "0", "pos": "1", "int": "rt::Int::new(false, 0)"}[kind]
        if kind == "list":
            return "Vec::new()"
        if kind == "set":
            return "rt::Set::new()"
        if kind == "map":
            return f"rt::Map::same_everywhere(Ok({self.value(t['value'], over)}))"
        sort = self.sorts[t["sort"]]
        if sort["given"]:
            return f"given::{sort['rust'].split('::')[-1]}(7)"
        for c in sort["constructors"]:
            if sort["name"] in over:
                break
            fields = [self.value(f["type"], (*over, sort["name"])) for f in c["fields"]]
            if None not in fields:
                return f"{sort['rust']}::{c['rust']}" + (f"({', '.join(fields)})" if fields else "")
        return None

    def given(self):
        out = ["#![allow(non_camel_case_types, non_snake_case, unused_variables, dead_code)]", "use super::program::*;"]
        for s in self.m["sorts"]:
            if not s["given"]:
                continue
            name = s["rust"].split("::")[-1]
            out.append(f"#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]\npub struct {name}(pub u64);")
            if "rt::Val" in s["needs"]:
                out.append(f"""impl rt::Val for {name} {{
    fn put(&self, o: &mut String) {{ rt::Val::put(&self.0, o) }}
    fn get(s: &mut &str) -> Option<Self> {{ rt::Val::get(s).map({name}) }}
    fn make(seed: &mut u64, _: u32) -> Self {{ {name}(rt::roll(seed)) }}
}}""")
        for f in self.m["functions"]:
            params = ", ".join(f"a{k}: {p['rust']}" for k, p in enumerate(f["params"]))
            # Inside `given` its own sorts have no prefix.
            body = self.value(f["result"]).replace("given::", "")
            out.append(f"pub fn {f['rust']}({params}) -> {f['result']['rust']} {{ {body} }}".replace("given::", ""))
        return "\n".join(out) + "\n"

    def main(self, steps):
        """Offers each input once when it can, else takes the steps that need none, and prints each label."""
        offers = []
        for a in self.m["actions"]:
            if a["direction"] == "input":
                values = [self.value(t) for t in a["values"]]
                offers.append(f"Action::{a['rust']}" + (f"({', '.join(values)})" if values else ""))
        return f"""mod given;
mod program;
use program::*;
fn main() {{
    let mut state = State::initial().unwrap();
    let mut offers: Vec<Action> = vec![{', '.join(offers)}];
    for _ in 0..{steps} {{
        if let Some(input) = offers.first().cloned() {{
            if state.receive(&input, |label, _| {{ println!("{{label:?}}"); true }}).unwrap() {{
                offers.remove(0);
                continue;
            }}
        }}
        if !state.select(|label, _| {{ println!("{{label:?}}"); true }}).unwrap() {{
            break;
        }}
    }}
}}
"""


FAMILY = """act b, c, e, f: Bool; seen, go;
proc P = (c(true)|f(true)) . seen . delta;
     Q = (b(true)|b(true)) . delta;
     M = go . (M || Q);
     R = e(true) . delta;
init allow({c, e, seen, go}, hide({f}, comm({c|f -> e}, rename({b -> f}, comm({b|c -> b}, P || M)) || R)));
"""
NEVER = """act a, b, c, d;
proc P = a . P; Q = b . Q; R = c . R;
init allow({d}, comm({a|b|c -> d}, P || allow({b, c}, Q || R)));
"""


def warns(compiler, tmp):
    """What is told of communications that no step has: compiled all the same, and told again when nothing changed."""
    def told(name, text, **more):
        folder = tmp / name
        folder.mkdir(parents=True)
        for file, body in {"main.mcrl2": text, **more}.items():
            (folder / file).write_text(body)
        runs = [run([compiler, "rust", "--program", folder / "main.mcrl2", folder / "out"], capture_output=True, text=True) for _ in range(2)]
        assert [r.returncode for r in runs] == [0, 0] and runs[0].stderr == runs[1].stderr, (name, runs)
        assert runs[1].stdout.count("same ") == 2, (name, runs[1].stdout)
        manifest = json.loads((folder / "out/manifest.json").read_text())
        validate(manifest, SCHEMA)
        found = manifest.get("warnings", [])
        assert len(found) == runs[0].stderr.count(": warning: ") and "warnings" in manifest or runs[0].stderr == "", (name, runs[0].stderr)
        return found, runs[0].stderr, (folder / "out/program.rs").read_bytes()

    def place(line, column, file="main.mcrl2"):
        return {"file": file, "line": line, "column": column}

    def people(**present):
        return [{"action": a, "present": is_there} for a, is_there in present.items()]

    found, text, code = told("never", NEVER)
    assert found == [{"kind": "communication-never-happens", "at": place(3, 23), "participants": people(a=True, b=True, c=True), "result": "d",
                      "removed_by": [{"operator": "allow", "at": place(3, 41), "actions": ["b", "c"]}]}], found
    assert text.startswith("main.mcrl2:3:23: warning: no step ever has the communication `a|b|c -> d`: the `allow` at main.mcrl2:3:41 does not let `b|c` through\n"), text
    # With what was missing there is nothing to tell.
    assert told("happens", NEVER.replace("{b, c}", "{b, c, b|c}"))[:2] == ([], "")
    # What it makes does not leave.
    found, text, _ = told("outside", NEVER.replace("{b, c}", "{b|c}").replace("allow({d}", "allow({a}"))
    assert [r["operator"] for r in found[0]["removed_by"]] == ["allow"] and found[0]["removed_by"][0] == {"operator": "allow", "at": place(3, 6), "actions": ["d"]}, found
    # One that nobody says, and one that a `block` takes away.
    found, text, _ = told("nobody", NEVER.replace("Q || R", "Q"))
    assert [p["present"] for p in found[0]["participants"]] == [True, True, False] and found[0]["removed_by"] == [] and "nobody says `c`" in text, (found, text)
    found, text, _ = told("blocked", NEVER.replace("allow({b, c}, ", "block({b}, "))
    assert found[0]["removed_by"] == [{"operator": "block", "at": place(3, 41), "actions": ["b"]}] and not found[0]["participants"][1]["present"], found
    # A hidden one happens, also in one step with something that is seen.
    assert told("hidden", "act a, b, c, x;\nproc P = (a|x) . P; Q = b . Q;\ninit allow({x}, hide({c}, comm({a|b -> c}, P || Q)));\n")[:2] == ([], "")
    # Processes that never begin are no news: neither those that nobody names, nor those after a step that nobody can take.
    apart = "allow({d}, comm({a|b -> d}, P || P))"
    assert told("unnamed", f"act a, b, d;\nproc P = a . P; N = {apart};\ninit P;\n")[:2] == ([], "")
    found, _, _ = told("after", f"act a, b, d, e, f, g;\nproc P = a . P; Q = e . {apart};\ninit allow({{g}}, comm({{e|f -> g}}, Q || P));\n")
    assert [w["result"] for w in found] == ["g"], found
    # Steps that the compiler does not look for: any number of processes say what is hidden, with values and somebody to meet.
    found, text, _ = told("missing", FAMILY)
    assert found == [{"kind": "hidden-steps-may-be-missing", "at": place(6, 57), "action": "f"}], found
    assert text.startswith("main.mcrl2:6:57: warning: the program may lack steps in which `f`, hidden outside this, "), text
    # None is missing with one of each, nor where an `allow` says how many there can be.
    assert told("few", FAMILY.replace("P || M)", "P || Q)"))[:2] == ([], "")
    assert told("listed", FAMILY.replace("rename({b -> f}", "allow({c, f, f|f, f|f|f, c|f, seen, go}, rename({b -> f}").replace("|| R)", ") || R)"))[:2] == ([], "")
    # In two places, and in one of them it happens.
    both = "act a, b, d, n, s: Nat;\nproc A(k: Nat) = a(k) . A(k); B(k: Nat) = b(k) . B(k);\n     Two(l: Bool) = comm({a|b -> d}, A(1) || (l -> B(1) <> A(2)));\n"
    assert told("twice", both + "init allow({d}, Two(true) || Two(false));\n")[:2] == ([], "")
    # In an included file.
    found, text, _ = told("included", "%include more\ninit All;\n", more=NEVER.replace("init", "     All ="))
    assert found[0]["at"] == place(3, 29, "more") and found[0]["removed_by"][0]["at"]["file"] == "more" and text.startswith("more:3:29: warning"), (found, text)


def main(tmp):
    under_test.cargo_build(ROOT / "rt")
    compiler = under_test.compiler()
    wasm_tools = shutil.which("wasm-tools") or shutil.which("wasm-tools", path=str(ROOT.parent / "target/tools/bin"))

    def generate(folder, files, *flags, refuse=False):
        for name, text in files.items():
            path = folder / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        result = run([compiler, "rust", "--program", *flags, folder / "main.mcrl2", folder / "out"],
                     capture_output=True, text=True)
        if refuse:
            assert result.returncode > 0 and not (folder / "out").exists(), result.stdout
            return result.stdout
        assert result.returncode == 0, (result.stdout, result.stderr)
        return {p.name: p.read_bytes() for p in (folder / "out").iterdir()}

    def case(name, files, *flags, expect, directions, steps=8):
        flags = (*flags, "--wit", f"test:{name}@0.1.0")
        made = generate(tmp / "a" / name, files, *flags)
        again = generate(tmp / "another/deeper" / name, files, *flags)
        assert made == again, (name, "not the same bytes from two folders")
        assert sorted(made) == ["manifest.json", "program.rs", "program.wit"], (name, sorted(made))
        assert str(tmp).encode() not in made["manifest.json"] + made["program.wit"], name
        m = json.loads(made["manifest.json"])
        validate(m, SCHEMA)
        assert m["sources"] == [{"path": p, "sha256": hashlib.sha256(files[p].encode()).hexdigest()} for p in sorted(files)]
        for thing in m["sorts"] + m["actions"] + m["functions"]:
            line = files[thing["at"]["file"]].splitlines()[thing["at"]["line"] - 1]
            assert line[thing["at"]["column"] - 1:].startswith(thing["name"]), (name, thing["name"], line)
        assert {a["name"]: a["direction"] for a in m["actions"]} == directions, (name, m["actions"])
        # The consumer: the manifest, and program.rs only as a file to compile.
        build = tmp / "build" / name
        build.mkdir(parents=True)
        consumer = Consumer(m)
        (build / "given.rs").write_text(consumer.given())
        (build / "main.rs").write_text(consumer.main(steps))
        (build / "program.rs").write_bytes(made["program.rs"])
        run(["rustc", "--edition=2021", "--cap-lints", "allow", "--extern", f"rt={ROOT}/rt/target/debug/librt.rlib",
             "main.rs", "-o", "check"], cwd=build, check=True)
        printed = run([build / "check"], capture_output=True, text=True, check=True).stdout
        for text in expect:
            assert text in printed, (name, text, printed)
        if wasm_tools:
            result = run([wasm_tools, "component", "wit", tmp / "a" / name / "out/program.wit"], capture_output=True, text=True)
            assert result.returncode == 0, (name, result.stderr, made["program.wit"].decode())
        return m, made["program.wit"].decode()

    case("buffer", {"main.mcrl2": BUFFER}, "--input", "order", expect=["[order(0)]", "[move_(0)]", "[hand(0)]", "[ship(0)]"],
         directions={"order": "input", "ship": "output", "move": "output", "hand": "output",
                     "put": "inner", "store": "inner", "take": "inner", "give": "inner"})
    case("mutex", {"main.mcrl2": MUTEX}, expect=["[]", "[enter(1)]", "[leave(1)]"],
         directions={**{a: "inner" for a in ["get", "got", "free", "freed", "lock", "unlock"]}, "enter": "output", "leave": "output"})
    m, wit = case("store", {"main.mcrl2": STORE}, "--input", "put", expect=["[put(item(Id(7), red", "[got(Id(7), 0)]", "[type_(shelf("],
                  directions={"put": "input", "got": "output", "type": "output", "Tick_Tock": "output", "match'": "output",
                              "old": "inner", "new": "output", "inner_2": "inner", "fn": "output"}, steps=4)
    by = {a["name"]: a for a in m["actions"]}
    assert by["type"]["wit"] == "type" and "%type(" in wit, by["type"]
    assert by["fn"]["rust"] == "fn_" and by["match'"]["rust"] == "matchq", (by["fn"], by["match'"])
    assert by["match'"]["wit"] == "match" and by["Tick_Tock"]["wit"] == "tick-tock", by
    # `red` keeps the plain identifier and `Red` comes after it.
    assert [c["wit"] for c in m["sorts"][1]["constructors"]] == ["red", "green", "red-n2"], m["sorts"][1]
    assert "rt::Val" in m["sorts"][0]["needs"] and "type id = list<u8>;" in wit
    assert [p["pass"] for p in m["functions"][1]["params"]] == ["slice", "value"], m["functions"][1]
    case("split", {"main.mcrl2": "%include sub/words\nproc P = go . stop . P;\ninit P;\n", "sub/words": "sort Tree = struct leaf | node(List(Tree));\nact go, stop;\n"},
         expect=["[go]", "[stop]"], directions={"go": "output", "stop": "output"})
    for bad in ["nocolon", "a:B", "a:b@1", "record:b"]:
        out = generate(tmp / "bad" / str(len(bad)), {"main.mcrl2": "act a; init a;"}, "--wit", bad, refuse=True)
        assert "--wit" in out, out
    warns(compiler, tmp / "warns")
    # A refusal leaves the previous output as it is.
    folder = tmp / "kept"
    before = generate(folder, {"main.mcrl2": "act a; init a;"})
    result = run([compiler, "rust", "--program", "--wit", "no", folder / "main.mcrl2", folder / "out"], capture_output=True)
    assert result.returncode > 0 and {p.name: p.read_bytes() for p in (folder / "out").iterdir()} == before

    checked = "WIT accepted by wasm-tools" if wasm_tools else "WIT NOT checked: no wasm-tools (see compiler/WIT.md)"
    print(f"manifest: 4 models, schema, warnings, same bytes, consumers compiled and run; {checked}")


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        main(Path(directory).resolve())
