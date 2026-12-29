"""Compiling a whole program again: nothing is written when nothing changed, the same bytes everywhere, no invalid state,
and each place told in the file that it is in. Each guard has a case that must get through it. Standard library only."""
import hashlib
import json
import os
import re
import shutil
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import under_test

ROOT = Path(__file__).resolve().parents[1]
DEBUG = ROOT / "target/debug/compiler"
# The one that is delivered, when that is what is checked: `main` sets it.
RELEASE = ROOT / "target/release/compiler"
ALL = ["program.rs", "program.wit", "manifest.json"]
FLAGS = ["--input", "order", "--wit", "test:again@0.1.0"]
MODEL = {
    "main.mcrl2": "%include sub/words\nmap half: Nat -> Nat;\nvar n: Nat;\neqn half(n) = n div 2;\n"
                  "proc P = sum n: Nat . order(n) . ship(half(n) mod Nat2Pos(n)) . P;\ninit P;\n",
    "sub/words": "%include more\nact order: Nat;\n",
    "sub/more": "act ship: Nat;\n",
}
OLD = 1_000_000_000


def write(folder, files):
    for name, text in files.items():
        path = folder / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(text.encode())


def compile(folder, *flags, out="out", compiler=None, **more):
    return run([compiler or DEBUG, "rust", "--program", *flags, folder / "main.mcrl2", folder / out],
               capture_output=True, text=True, timeout=60, **more)


def made(folder, *flags, **more):
    """Compiles, and returns what was said of each output: `made` or `same`."""
    result = compile(folder, *flags, **more)
    assert result.returncode == 0, (result.stdout, result.stderr)
    return {Path(line[8:]).name: line[:4] for line in result.stdout.splitlines()}


def outputs(out):
    return {p.name: p.read_bytes() for p in out.iterdir()}


def age(out):
    for p in out.iterdir():
        os.utime(p, (OLD, OLD))


def touched(out):
    return sorted(p.name for p in out.iterdir() if p.stat().st_mtime != OLD)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def reseal(manifest, old, new):
    body = manifest.decode().rsplit(',\n  "seal": "', 1)[0]
    assert old in body
    body = body.replace(old, new)
    return f'{body},\n  "seal": "{sha(body.encode())}"\n}}\n'.encode()


def unchanged(tmp):
    folder, out = tmp / "same", tmp / "same/out"
    write(folder, MODEL)
    assert made(folder, *FLAGS) == dict.fromkeys(ALL, "made")
    first = outputs(out)
    m = json.loads(first["manifest.json"])
    assert m["outputs"] == [{"path": n, "sha256": sha(first[n])} for n in ALL[:2]]
    age(out)
    for name in MODEL:
        os.utime(folder / name)
    assert made(folder, *FLAGS) == dict.fromkeys(ALL, "same") and not touched(out), "a touched source"
    # The order and number of the flags say nothing.
    assert made(folder, *FLAGS, "--input", "order") == dict.fromkeys(ALL, "same") and not touched(out)

    def again(why, changed, flags=FLAGS):
        age(out)
        said = made(folder, *flags)
        assert sorted(n for n in said if said[n] == "made") == sorted(changed) == touched(out), (why, said, touched(out))
        assert made(folder, *flags) == dict.fromkeys(said, "same"), why

    # One byte of an include: a name in a comment changes the hash of the source and no text of the program.
    write(folder, {"sub/more": "act ship: Nat; % a\n"})
    again("a byte in an include", ["manifest.json"])
    write(folder, {"sub/more": "act ship: Nat; % b\n"})
    again("another byte", ["manifest.json"])
    write(folder, {"sub/more": MODEL["sub/more"], "sub/empty": "", "sub/words": "%include more\n%include empty\nact order: Nat;\n"})
    again("another set of files", ["manifest.json"])
    write(folder, MODEL)
    again("the sources as before", ["manifest.json"])
    assert outputs(out) == first

    for why, name, bytes_ in [
        ("an edited program", "program.rs", first["program.rs"] + b"\n"),
        ("an edited package", "program.wit", b""),
        ("a missing output", "program.rs", None),
        ("a missing manifest", "manifest.json", None),
        ("an empty manifest", "manifest.json", b""),
        ("a torn manifest", "manifest.json", first["manifest.json"][:-40]),
        ("a manifest of no text", "manifest.json", b"\xff\xfe"),
        ("an edited manifest", "manifest.json", first["manifest.json"].replace(b'"output"', b'"inner"')),
        ("another compiler", "manifest.json", reseal(first["manifest.json"], json.loads(first["manifest.json"])["build"], "0" * 64)),
    ]:
        assert bytes_ != first[name], why
        (out / name).unlink() if bytes_ is None else (out / name).write_bytes(bytes_)
        age(out)
        said = made(folder, *FLAGS)
        assert said[name] == "made" and outputs(out) == first and touched(out) == [name], (why, said, touched(out))
    # Who has the same `from` but another compiler cannot be: `from` holds the build. A forged one is not taken.
    (out / "manifest.json").write_bytes(reseal(first["manifest.json"], json.loads(first["manifest.json"])["from"], "0" * 64))
    assert made(folder, *FLAGS)["manifest.json"] == "made"

    # Each flag: the manifest is written again, and only the files whose bytes changed.
    for flags in [[*FLAGS, "--input", "ship"], ["--input", "order", "--wit", "test:other@0.1.0"], [*FLAGS, "--without", "indexes"],
                  [*FLAGS, "--source-root", str(tmp)], ["--input", "order"]]:
        made(folder, *FLAGS)
        before = outputs(out)
        age(out)
        said = made(folder, *flags)
        assert said["manifest.json"] == "made", (flags, said)
        for name, what in said.items():
            assert (what == "made") == (before[name] != (out / name).read_bytes()), (flags, name, what)
            assert (what == "made") == (name in touched(out)), (flags, name)
    bad = compile(folder, "--ask", "nothing")
    assert bad.returncode > 0 and "nothing" in bad.stdout, bad.stdout


def states(tmp):
    """What a compiler that died between two moves leaves, and one that cannot move."""
    folder, out = tmp / "crash", tmp / "crash/out"
    other = {**MODEL, "main.mcrl2": MODEL["main.mcrl2"].replace("div 2", "div 3")}
    write(folder, other)
    made(folder, *FLAGS)
    new = outputs(out)
    write(folder, MODEL)
    made(folder, *FLAGS)
    old = outputs(out)
    assert new["program.rs"] != old["program.rs"]
    # The sources are as before, or as after: in neither case is a half moved folder taken.
    for moved in [["program.rs"], ["program.wit"], ["program.rs", "program.wit"], ["manifest.json"]]:
        for files, good in [(MODEL, old), (other, new)]:
            write(folder, files)
            for name in ALL:
                (out / name).write_bytes((new if name in moved else old)[name])
            (out / "program.rs.1.0.tmp").write_bytes(b"left by the dead")
            consistent = all((new if n in moved else old)[n] == good[n] for n in ALL)
            said = made(folder, *FLAGS)
            assert (set(said.values()) == {"same"}) == consistent, (moved, said)
            assert {n: (out / n).read_bytes() for n in ALL} == good, moved
    (out / "program.rs.1.0.tmp").unlink()
    # One of the files cannot be put there: then none is, and what was there is as it was.
    write(folder, MODEL)
    made(folder, *FLAGS)
    write(folder, other)
    for name in ALL:
        others = [n for n in ALL if n != name]
        (out / name).unlink()
        (out / name).mkdir()
        age(out)
        result = compile(folder, *FLAGS)
        assert result.returncode > 0 and "cannot write" in result.stderr + result.stdout and name in result.stderr + result.stdout, result
        assert sorted(p.name for p in out.iterdir()) == sorted(ALL), "files left behind"
        assert {n: (out / n).read_bytes() for n in others} == {n: old[n] for n in others} and not touched(out), name
        (out / name).rmdir()
        assert made(folder, *FLAGS)[name] == "made" and outputs(out) == new, "after the obstacle is gone"
        write(folder, MODEL)
        made(folder, *FLAGS)
        assert outputs(out) == old
        write(folder, other)
    # The same in a folder that had nothing.
    shutil.rmtree(out)
    (out / "manifest.json").mkdir(parents=True)
    assert compile(folder, *FLAGS).returncode > 0 and [p.name for p in out.iterdir()] == ["manifest.json"]


def together(tmp, pool):
    """Many at once into one folder."""
    a, b, out = tmp / "a", tmp / "b", tmp / "one"
    write(a, MODEL)
    write(b, {**MODEL, "main.mcrl2": MODEL["main.mcrl2"].replace("div 2", "div 3")})
    made(a, *FLAGS)
    good = outputs(a / "out")
    for turn in range(4):
        for done in pool.map(lambda k: compile((a, b)[k % 2], *FLAGS, out=out), range(16)):
            assert done.returncode == 0, done
        assert sorted(p.name for p in out.iterdir()) == sorted(ALL), "files left behind"
        said = made(a, *FLAGS, out=out)
        assert outputs(out) == good, (turn, said, "a mixed folder was taken")


def everywhere(tmp, pool):
    """The same bytes from any folder, environment, build and company."""
    subprocess_env = dict(os.environ)
    plain = tmp / "plain"
    write(plain, MODEL)
    made(plain, *FLAGS)
    good = outputs(plain / "out")

    def one(k):
        folder = tmp / "far" / ("deep/" * (k % 3)) / f"at {k} è"
        write(folder, dict(reversed(list(MODEL.items()))) if k % 2 else MODEL)
        env = {**subprocess_env, "HOME": str(folder), "TZ": ["UTC", "Asia/Tokyo"][k % 2], "LANG": ["C", "tr_TR.UTF-8"][k % 2],
               "LC_ALL": ["C", "de_DE.UTF-8"][k % 2]}
        compiler = [DEBUG, RELEASE][k % 2]
        made(folder, *FLAGS, compiler=compiler, env=env, cwd=folder)
        assert outputs(folder / "out") == good, k
        # Warm, by the other build: the same sources of the compiler are the same compiler.
        said = made(folder, *FLAGS, compiler=[DEBUG, RELEASE][1 - k % 2], env=env)
        assert said == dict.fromkeys(ALL, "same"), (k, said)

    list(pool.map(one, range(12)))
    for name, data in good.items():
        assert str(tmp).encode() not in data and str(ROOT).encode() not in data, name


def build(tmp):
    """The hash of the compiler's sources: of their names and text, not of where they are or how their lines end."""
    script = tmp / "build-script"
    run(["rustc", "--edition=2021", ROOT / "build.rs", "-o", script], check=True)

    def of(folder):
        said = run([script], cwd=folder, capture_output=True, text=True, check=True).stdout
        return re.search(r"COMPILER_BUILD=(\w+)", said).group(1)

    here = of(ROOT)
    folder = tmp / "build-same"
    write(folder, MODEL)
    made(folder, *FLAGS)
    assert json.loads((folder / "out/manifest.json").read_text())["build"] == here, "the compiler is not of these sources"
    copy = tmp / "copy"
    for part in ["crates", "queue", "src"]:
        shutil.copytree(ROOT / part, copy / part)
    for part in ["Cargo.lock", "Cargo.toml"]:
        shutil.copy(ROOT / part, copy / part)
    for path in copy.rglob("*.rs"):
        path.write_bytes(path.read_bytes().replace(b"\n", b"\r\n"))
    (copy / "src/.hidden.rs").write_text("of an editor")
    assert of(copy) == here
    for name in ["src/main.rs", "crates/words/src/base.ts", "queue/queue.mcrl2", "Cargo.toml"]:
        kept = (copy / name).read_bytes()
        (copy / name).write_bytes(kept + b" ")
        assert of(copy) != here, name
        (copy / name).write_bytes(kept)
    (copy / "src/new.rs").write_text("")
    assert of(copy) != here, "a new file"


def diagnostics(tmp):
    folder, out = tmp / "wrong", tmp / "wrong/out"

    def refused(files, place, *words):
        shutil.rmtree(folder, ignore_errors=True)
        write(folder, MODEL)
        made(folder, *FLAGS)
        good = outputs(out)
        age(out)
        write(folder, files)
        result = compile(folder, *FLAGS)
        said = result.stdout + result.stderr
        assert result.returncode > 0 and "panicked" not in said, (place, said)
        assert any(line.startswith(place + ": ") for line in said.splitlines()), (place, said)
        assert all(w in said for w in words) and str(tmp) not in said, (place, said)
        assert outputs(out) == good and not touched(out), place

    refused({"sub/more": "act ship: Nat;\n  act bad: Absent;\n"}, "sub/more:2:12", "Absent")
    refused({"sub/words": "%include more\nact order: Nat;\n\n   act x: Gone;\n"}, "sub/words:4:11", "Gone")
    # An include in the middle of a statement, and twice: the lines after each are counted right.
    part = {"part": "order(1)\n", "main.mcrl2": "%include sub/words\ninit\n%include part\n. ship(absent);\n"}
    refused(part, "main.mcrl2:4:8", "absent")
    refused({**part, "part": "order(\n  lost)\n"}, "part:2:3", "lost")
    twice = "%include sub/words\n%include sub/more\ninit order(1)\n%include sub/words\n. ship(absent);\n"
    refused({"main.mcrl2": twice}, "main.mcrl2:5:8", "absent")
    refused({"sub/words": "act order: Nat;\n  %include nowhere\n"}, "sub/words:2:3", "nowhere")
    refused({"sub/more": "\n%include ../main.mcrl2\n"}, "sub/more:2:1", "cyclic")
    refused({"sub/more": "%include ../../outside\n", "../outside": ""}, "sub/more:1:1", "outside")
    refused({"sub/more": "%include a b\n"}, "sub/more:1:1", "one relative include")


def places(out):
    text = (out / "program.rs").read_text()
    line = next(line for line in text.splitlines() if line.startswith("pub const AT:"))
    return [(f, int(l), int(c)) for f, l, c in re.findall(r'\("([^"]*)", (\d+), (\d+)\)', line)]


def traced(tmp, name, files, flags, root):
    """Each place of `AT` is one of the model; blank lines and comments in one file move places and nothing else."""
    folder, out = tmp / "trace" / name, tmp / "trace" / name / "out"
    write(folder, files)
    made(folder, *flags)
    before, at = (out / "program.rs").read_text().splitlines(), places(out)
    assert at[0] == ("", 0, 0), name
    for file, line, column in at[1:]:
        source = files[file].splitlines()[line - 1]
        assert column <= len(source) and not source[column - 1].isspace(), (name, file, line, column)
    write(folder, {root: "% a comment\n\n" + files[root].replace("\n", "\n\n% more\n")})
    made(folder, *flags)
    after, moved = (out / "program.rs").read_text().splitlines(), places(out)
    differ = [x for x, y in zip(before, after) if x != y]
    assert len(before) == len(after) and all(x.startswith("pub const AT:") for x in differ), (name, differ[:3])
    assert len(moved) == len(at), name
    for (f, l, c), (g, m, d) in zip(at[1:], moved[1:]):
        assert (f, c) == (g, d) and m == (3 * l if f == root else l), (name, f, l, m)
    return len(at) - 1


def traces(tmp, pool):
    cases = [("split", MODEL, FLAGS, "main.mcrl2"), ("split-include", MODEL, FLAGS, "sub/more")]
    for model in sorted((ROOT / "tests/needs").glob("*.mcrl2")):
        flags = model.with_suffix(".rs").read_text().splitlines()[0].removeprefix("// flags:").split()
        cases.append((model.stem, {"main.mcrl2": model.read_text()}, flags, "main.mcrl2"))
    found = list(pool.map(lambda case: traced(tmp, *case), cases))
    assert found[0] >= 2 and sum(found) > 10, found
    assert {f for f, _, _ in places(tmp / "trace/split/out")[1:]} == {"main.mcrl2"}
    return len(cases), sum(found)


def main(tmp):
    global DEBUG, RELEASE
    RELEASE = under_test.compiler(release=True)
    under_test.cargo_build(ROOT)
    if RELEASE != ROOT / "target/release/compiler":
        # All that is asked below of the one of this tree is asked first of the one that is delivered.
        ours, DEBUG = DEBUG, RELEASE
        for name, part in [("unchanged", unchanged), ("states", states), ("build", build), ("diagnostics", diagnostics)]:
            (tmp / "delivered" / name).mkdir(parents=True)
            part(tmp / "delivered" / name)
        DEBUG = ours
    with ThreadPoolExecutor(8) as pool:
        parts = [pool.submit(f, tmp) for f in (unchanged, states, build, diagnostics)]
        for part in parts:
            part.result()
    with ThreadPoolExecutor(8) as pool:
        together(tmp, pool)
        everywhere(tmp, pool)
        models, at = traces(tmp, pool)
    print(f"again: unchanged, edited, half written, parallel, two builds, diagnostics; {at} places of {models} models traced")


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        main(Path(directory).resolve())
