"""The example in examples/jobs, from the model to both shells, and its closed models with the mCRL2 tools.

    accept_jobs.py

Without node the page's side is NOT checked, and without the mCRL2 tools the model is NOT checked; it says so."""
import json
import os
import shutil
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
JOBS = ROOT / "examples/jobs"
FLAGS = "--input add --input cancel --input finished --input tick --ask status --ask line".split()

# The page's glue with a clock that is turned by hand: what is due comes in the order of its time, and a tick each second.
NODE = """
import { readFileSync, writeFileSync } from 'node:fs';
const [web, wasmFile, out] = process.argv.slice(2);
const { load, Scheduler } = await import(web + '/jobs.mjs');
let now = 0, next = 1;
const due = new Map();
const timers = { setTimeout: (f, ms) => (due.set(next, [now + ms, f]), next++), clearTimeout: t => due.delete(t) };
const s = new Scheduler(await load(readFileSync(wasmFile)), timers, (s, events) => {
  if (events.includes('start 4 1')) queueMicrotask(() => s.cancel(4));
});
s.cancel(9);
for (const [priority, kind] of [[1, 0], [3, 1], [2, 2], [1, 3]]) s.add(priority, kind);
for (let second = 0; second < 60; second++) {
  for (;;) {
    await null;
    const first = [...due].sort((a, b) => a[1][0] - b[1][0] || a[0] - b[0])[0];
    if (!first || first[1][0] > now + 1000) break;
    due.delete(first[0]);
    const before = now;
    now = first[1][0];
    first[1][1]();
    now = before;
  }
  now += 1000;
  s.tick();
}
writeFileSync(out, JSON.stringify({ inputs: s.inputs, steps: s.steps, jobs: [...s.jobs.values()], line: s.line }));
"""


def sh(*command, **more):
    done = run([str(c) for c in command], capture_output=True, text=True, timeout=60, **more)
    assert done.returncode == 0, (command, done.stdout[-3000:], done.stderr[-3000:])
    return done.stdout


def verdicts(steps):
    closed = {w[1]: w[2] for w in map(str.split, steps) if w and w[0] == "closed"}
    tries = {k: sum(s.startswith(f"start {k} ") for s in steps) for k in closed}
    assert closed == {"1": "done", "2": "done", "3": "failed", "4": "cancelled"}, (closed, steps)
    assert tries == {"1": 1, "2": 2, "3": 3, "4": 1}, (tries, steps)


def shells(tmp):
    sh("cargo", "build", "--offline", "--quiet", cwd=ROOT)
    copy = tmp / "compiler/examples/jobs"
    shutil.copytree(JOBS, copy, ignore=shutil.ignore_patterns("target", "generated", "*.wasm", "Cargo.lock"))
    shutil.copytree(ROOT / "rt", tmp / "compiler/rt", ignore=shutil.ignore_patterns("target"))
    sh(ROOT / "target/debug/compiler", "rust", "--program", *FLAGS, copy / "jobs.mcrl2", copy / "generated")
    cargo = ["cargo", "build", "--offline", "--quiet", "--release"]
    sh(*cargo, cwd=copy / "app")
    native = copy / "app/target/release/jobs"
    demo = sh(native, "--demo").splitlines()
    verdicts(demo)
    assert demo[-1] == "end: 0 inputs not heard", demo[-1]
    print("native: --demo ends with the verdicts and tries it must")

    node = shutil.which("node") or max(map(str, Path.home().glob(".nvm/versions/node/*/bin/node")), default=None)
    if not node:
        print("page: NOT checked, there is no node")
        return
    sh(*cargo, "--lib", "--target", "wasm32-unknown-unknown", cwd=copy / "app")
    (tmp / "clock.mjs").write_text(NODE)
    sh(node, tmp / "clock.mjs", (copy / "web").as_uri(), copy / "app/target/wasm32-unknown-unknown/release/jobs.wasm", tmp / "ran.json")
    ran = json.loads((tmp / "ran.json").read_text())
    verdicts(ran["steps"])
    assert [j["phase"] for j in ran["jobs"]] == ["done", "done", "failed", "cancelled"] and not ran["line"], ran["jobs"]
    replayed = sh(native, "--replay", input="".join(i + "\n" for i in ran["inputs"])).splitlines()
    assert replayed == ran["steps"], next((p for p in zip(replayed, ran["steps"]) if p[0] != p[1]), (len(replayed), len(ran["steps"])))
    print(f"page: wasm under node with a fake clock, and native on the same {len(ran['inputs'])} inputs, commit the same {len(replayed)} steps")


def expand(path, seen):
    """The files as one, as the compiler reads `%include`; the mCRL2 tools take it for a comment."""
    if path.resolve() in seen:
        return ""
    seen.add(path.resolve())
    lines = path.read_text().splitlines(True)
    return "".join(expand(path.parent / l.split()[1], seen) if l.startswith("%include ") else l for l in lines)


def space(tmp, name, text):
    """The states of a closed model, the equal ones taken together: what the formulas are then asked."""
    model, lps, aut = tmp / f"{name}.mcrl2", tmp / f"{name}.lps", tmp / f"{name}.aut"
    model.write_text(text)
    sh("mcrl22lps", "-lregular2", model, lps)
    sh("lps2lts", "--cached", lps, aut)
    sh("ltsconvert", "-ebisim", aut, tmp / f"{name}.min.aut")


def holds(tmp, name, formula):
    pbes = tmp / f"{name}-{formula}.pbes"
    sh("lts2pbes", f"--lps={tmp / name}.lps", "-f", JOBS / f"closed/formulas/{formula}.mcf", tmp / f"{name}.min.aut", pbes)
    return sh("pbes2bool", pbes).strip().splitlines()[-1]


def models(tmp):
    if not all(map(shutil.which, ["mcrl22lps", "lps2lts", "ltsconvert", "lts2pbes", "pbes2bool"])):
        print("model: NOT checked, there are no mCRL2 tools")
        return
    one, two = (expand(JOBS / f"closed/{m}.mcrl2", set()) for m in ["one", "two"])
    models = {"one": one, "two": two}
    checks = [("one", f, "true") for f in ["no_deadlock", "one_verdict", "limit", "cancel"]]
    checks += [("two", f, "true") for f in ["no_deadlock", "one_worker"]]
    # Mistakes that a formula must see: a cancellation after the end gives a second verdict; one try too many.
    for name, old, new, formula in [
        ("again", "Over(k: Nat, v: Phase) = cancel(k) . Over(k, v)", "Over(k: Nat, v: Phase) = cancel(k) . closed(k, p_cancelled) . Over(k, v)", "one_verdict"),
        ("more", "(a < attempts)", "(a <= attempts)", "limit"),
    ]:
        assert old in one, old
        models[name] = one.replace(old, new)
        checks.append((name, formula, "false"))
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(lambda m: space(tmp, m, models[m]), models))
        got = list(pool.map(lambda c: holds(tmp, c[0], c[1]), checks))
    bad = [(c, g) for c, g in zip(checks, got) if g != c[2]]
    assert not bad, bad
    print("model: " + ", ".join(f"{c[0]}/{c[1]} {g}" for c, g in zip(checks, got)))


if __name__ == "__main__":
    with TemporaryDirectory() as folder, ThreadPoolExecutor(2) as both:
        tmp = Path(folder)
        for part in [both.submit(shells, tmp), both.submit(models, tmp)]:
            part.result()
    print("accept_jobs: the example does what it says")
