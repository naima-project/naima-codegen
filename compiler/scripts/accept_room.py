"""Numbers past 64 bits on the way: random functions on `Nat`, worked out here with numbers of any length, and by the program.

    accept_room.py [N [SEED]]

A value that fits where it is kept is the one of the model; one that does not is a fault `Range`, at the line of the function,
and never another number. Either is taken only where the page PROGRAM.md says so: for what is past 128 bits on the way, and for a
number that is said to be equal to a variable."""
import random
import sys
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import under_test

ROOT = Path(__file__).resolve().parents[1]
MOST = 2**64 - 1
VALUES = [0, 1, 2, 3, 10, 2**32, 2**63, MOST - 1, MOST]


class Fault(Exception):
    pass


class Either(Exception):
    pass


def number(rng, deep, names):
    if deep == 0 or rng.random() < 0.1:
        return ("var", rng.choice(names)) if rng.random() < 0.75 else ("num", rng.choice([0, 1, 2, 7, 1000, MOST, MOST + 1]))
    one = lambda more=names: number(rng, deep - 1, more)
    kind = rng.choice(["+", "+", "+", "*", "div", "div", "mod", "max", "min", "if", "less", "back", "whr"])
    if kind == "if":
        return ("if", rng.choice(["<", "<=", "=="]), one(), one(), one(), one())
    if kind == "whr":
        w = f"w{rng.randrange(10**9)}"
        return ("whr", w, one(), one([*names, w, w]))
    return (kind, one(), one(), one()) if kind == "back" else (kind, one(), one())


def text(e):
    kind, *v = e
    if kind in ("var", "num"):
        return str(v[0])
    if kind == "if":
        return f"if({text(v[1])} {v[0]} {text(v[2])}, {text(v[3])}, {text(v[4])})"
    if kind == "whr":
        return f"({text(v[2])} whr {v[0]} = {text(v[1])} end)"
    if kind == "back":
        return f"Int2Nat(({text(v[0])} - {text(v[1])}) + {text(v[2])})"
    a, b = map(text, v)
    if kind in ("div", "mod"):
        return f"({a} {kind} Nat2Pos({b}))"
    if kind == "less":
        return f"Int2Nat({a} - {b})"
    return f"{kind}({a}, {b})" if kind in ("max", "min") else f"({a} {kind} {b})"


def value(e, known, lets=()):
    kind, *v = e
    if kind == "var":
        return known[v[0]]
    if kind == "num":
        return v[0]
    if kind == "whr":
        return value(v[2], {**known, v[0]: value(v[1], known, lets)}, (*lets, v[0]))
    if kind == "if":
        a, b = value(v[1], known, lets), value(v[2], known, lets)
        if v[0] == "==" and any(x[0] == "var" and x[1] not in lets for x in v[1:3]) and max(a, b) > MOST:
            raise Either
        return value(v[3] if {"<": a < b, "<=": a <= b, "==": a == b}[v[0]] else v[4], known, lets)
    a, b = value(v[0], known, lets), value(v[1], known, lets)
    if kind == "back":
        a, kind = a + value(v[2], known, lets), "less"
    if kind in ("div", "mod") and b == 0 or kind == "less" and a < b:
        raise Fault
    out = {"+": lambda: a + b, "*": lambda: a * b, "div": lambda: a // b, "mod": lambda: a % b, "max": lambda: max(a, b), "min": lambda: min(a, b), "less": lambda: a - b}[kind]()
    if out >= 2**128:
        raise Either
    return out


def main(tmp, count, seed):
    rng = random.Random(seed)
    under_test.cargo_build(ROOT / "rt")
    compiler = under_test.compiler()
    terms = [number(rng, rng.choice([1, 2, 2, 3, 4]), ["a", "b", "c"]) for _ in range(count)]
    lines = [f"act say: Nat;\nmap {', '.join(f'f{i}' for i in range(count))}: Nat # Nat # Nat -> Nat;\nvar a, b, c: Nat;\neqn"]
    lines += [f"f{i}(a, b, c) = {text(e)};" for i, e in enumerate(terms)]
    said = " + ".join(f"say(f{i}(0, 0, 0)) . P" for i in range(count))
    (tmp / "room.mcrl2").write_text("\n".join([*lines, f"proc P = {said};", "init allow({say}, P);", ""]))
    made = run([compiler, "rust", "--program", tmp / "room.mcrl2", tmp / "out"], capture_output=True, text=True)
    assert made.returncode == 0, made.stderr or made.stdout
    values = ", ".join(map(str, VALUES))
    calls = "".join(f"    for a in V {{ for b in V {{ for c in V {{ show(program::map_f{i}(a, b, c)); }} }} }}\n" for i in range(count))
    (tmp / "main.rs").write_text(f"""#![allow(warnings)]
#[path = "out/program.rs"] mod program;
const V: [u64; {len(VALUES)}] = [{values}];
fn show(r: rt::Ran<u64>) {{ match r {{ Ok(n) => println!("{{n}}"), Err(e) => println!("{{:?}} {{}}", e.what, program::AT[e.at as usize].1) }} }}
fn main() {{
{calls}}}
""")
    deps = ROOT / "rt/target/debug"
    run(["rustc", "--edition=2024", "-L", f"dependency={deps}/deps", "--extern", f"rt={deps}/librt.rlib", tmp / "main.rs", "-o", tmp / "room"], check=True)
    got = iter(run([tmp / "room"], capture_output=True, text=True, check=True).stdout.splitlines())
    tally = {"values": 0, "faults": 0, "either": 0}
    for i, e in enumerate(terms):
        for a in VALUES:
            for b in VALUES:
                for c in VALUES:
                    is_, line = next(got), 5 + i
                    try:
                        want = value(e, {"a": a, "b": b, "c": c})
                        fault = want > MOST
                    except Fault:
                        fault = True
                    except Either:
                        tally["either"] += 1
                        assert is_ == f"Range {line}" or is_.isdigit(), (text(e), a, b, c, is_)
                        continue
                    if fault:
                        tally["faults"] += 1
                        assert is_ == f"Range {line}", (text(e), a, b, c, is_, "a fault is meant")
                    else:
                        tally["values"] += 1
                        assert is_ == str(want), (text(e), a, b, c, is_, want)
    assert next(got, None) is None
    print(f"room: {count} functions, seed {seed}: " + ", ".join(f"{n} {k}" for k, n in tally.items()))


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        main(Path(folder), *(int(a) for a in (sys.argv[1:] + ["80", "1"][len(sys.argv) - 1:])))
