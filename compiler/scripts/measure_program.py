"""What a composed program costs: to compile, in memory, in code, and at each step; and what each optimisation is worth.

    measure_program.py [--json FILE] [NAME ...]

Each model is measured as it is compiled, and once more without each optimisation that `--without` can switch off. A step is
one committed step taken by the loop of `rt::steps`. The time of a step is told as the median and the 99th percentile of
many batches; `alloc` is how many times memory was asked for, per step, when all is warm."""
import argparse
import json
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from time import perf_counter

ROOT = Path(__file__).resolve().parents[1]
EVERY = [[], ["indexes"], ["parts"], ["sharing"]]


def many(n, one, sep=" || "):
    return sep.join(one(i) for i in range(1, n + 1))


def wide(n):
    return f"""act say, word, {many(n, lambda i: f'h{i}', ', ')}: Nat;
proc S(k: Nat) = say(k) . S((k + 1) mod 100);
{many(n, lambda i: f'H{i}(s: Nat) = sum v: Nat . h{i}(v) . H{i}((s + v) mod 1000);', chr(10))}
init allow({{word}}, comm({{say | {many(n, lambda i: f'h{i}', ' | ')} -> word}}, S(0) || {many(n, lambda i: f'H{i}(0)')}));"""


def domains(n):
    acts = many(n, lambda i: f"a{i}, b{i}, c{i}", ", ")
    procs = many(n, lambda i: f"A{i}(k: Nat) = a{i}(k) . A{i}((k + 1) mod 100); B{i}(s: Nat) = sum v: Nat . b{i}(v) . B{i}(v);", "\n")
    return f"act {acts}: Nat;\nproc {procs}\ninit {many(n, lambda i: f'allow({{c{i}}}, comm({{a{i}|b{i} -> c{i}}}, A{i}(0) || B{i}(0)))')};".replace("init ", f"init allow({{{many(n, lambda i: f'c{i}', ', ')}}}, ").replace(";", ";", 1)[:-1] + ");"


def family(n):
    return f"""act born, hit, count: Nat; call, answer, asked: Nat # Nat;
proc F(k: Nat) = (k < {n}) -> born(k) . (Member(k, 0) || F(k + 1)) <> Caller(0);
Member(k: Nat, seen: Nat) = answer(k, seen mod 4) . Member(k, seen + 1);
Caller(k: Nat) = sum s: Nat . call(k, s) . Caller((k * 7 + 13) mod {n});
init allow({{born, asked}}, comm({{call | answer -> asked}}, F(0)));"""


# Name: the model, the steps before all is warm, and the steps of a batch.
MODELS = {
    "sensor": ("""act emit, log, display, sample, logged, shown: Nat;
proc Source(k: Nat) = emit(k) . Source((k + 1) mod 100);
Journal = sum n: Nat . log(n) . logged(n) . Journal;
Panel = sum n: Nat . display(n) . shown(n) . Panel;
init allow({sample, logged, shown}, comm({emit | log | display -> sample}, Source(0) || Journal || Panel));""", 3000, 1000),
    "wide32": (wide(32), 1000, 200),
    "domains32": (domains(32), 3200, 1000),
    "philosophers20": (f"""act take, put, up, down, lift, lay: Nat # Nat; eat: Nat;
proc Phil(i: Nat) = take(i, i) . take(i, (i + 1) mod 20) . eat(i) . put(i, i) . put(i, (i + 1) mod 20) . Phil(i);
Left(i: Nat) = take(i, (i + 1) mod 20) . take(i, i) . eat(i) . put(i, i) . put(i, (i + 1) mod 20) . Left(i);
Fork(i: Nat) = sum p: Nat . up(p, i) . down(p, i) . Fork(i);
init allow({{lift, lay, eat}}, comm({{take | up -> lift, put | down -> lay}}, Left(0) || {many(19, lambda i: f'Phil({i})')} || {many(20, lambda i: f'Fork({i - 1})')}));""", 3000, 1000),
    "family1000": (family(1000), 5000, 1000),
    "family50000": (family(50000), 60000, 1000),
}

MAIN = """#![allow(warnings)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
mod program;
struct Counts;
static ASKED: AtomicU64 = AtomicU64::new(0);
static LIVE: AtomicU64 = AtomicU64::new(0);
unsafe impl GlobalAlloc for Counts {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 { ASKED.fetch_add(1, Relaxed); LIVE.fetch_add(l.size() as u64, Relaxed); unsafe { System.alloc(l) } }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) { LIVE.fetch_sub(l.size() as u64, Relaxed); unsafe { System.dealloc(p, l) } }
}
#[global_allocator]
static A: Counts = Counts;
fn main() {
    let (warm, batch): (u64, u64) = (WARM, BATCH);
    let mut s = program::State::initial().unwrap();
    let (mut cursor, mut label, mut at) = (rt::steps::Cursor::default(), vec![], vec![]);
    let mut step = |s: &mut program::State| assert!(rt::steps::take(s, &mut cursor, None, &mut label, &mut at).unwrap());
    let from = std::time::Instant::now();
    for _ in 0..warm { step(&mut s); }
    let warmed = from.elapsed().as_secs_f64();
    let (asked, begun) = (ASKED.load(Relaxed), std::time::Instant::now());
    let mut times = vec![];
    let mut steps = 0;
    while times.len() < 100 || times.len() < 5000 && begun.elapsed().as_secs_f64() < 1.0 {
        let from = std::time::Instant::now();
        for _ in 0..batch { step(&mut s); }
        times.push(from.elapsed().as_nanos() as f64 / batch as f64);
        steps += batch;
        if begun.elapsed().as_secs_f64() > 8.0 { break }
    }
    let asked = ASKED.load(Relaxed) - asked;
    times.sort_by(f64::total_cmp);
    println!("{{\\"warm_s\\": {warmed:.3}, \\"ns_p50\\": {:.0}, \\"ns_p99\\": {:.0}, \\"alloc\\": {:.3}, \\"live_kb\\": {}}}",
        times[times.len() / 2], times[times.len() * 99 / 100], asked as f64 / steps as f64, LIVE.load(Relaxed) / 1024);
}
"""


def measure(tmp, compiler, rt, name, without):
    model, warm, batch = MODELS[name]
    folder = tmp / "-".join([name, *without])
    folder.mkdir()
    (folder / "m.mcrl2").write_text(model)
    flags = [x for w in without for x in ("--without", w)]
    from_ = perf_counter()
    made = run([compiler, "rust", "--program", *flags, folder / "m.mcrl2", folder], capture_output=True, text=True, timeout=120)
    row = {"model": name, "without": without, "compile_ms": round((perf_counter() - from_) * 1000)}
    if made.returncode:
        return row | {"refused": made.stdout.split("refused: ")[-1].split("\n")[0]}
    row["lines"] = len((folder / "program.rs").read_text().splitlines())
    if row["lines"] > 50000:
        return row | {"built": "no, for its length"}
    (folder / "main.rs").write_text(MAIN.replace("WARM", str(warm)).replace("BATCH", str(batch)))
    from_ = perf_counter()
    run(["rustc", "--edition=2024", "-O", "-Cstrip=symbols", "-L", f"dependency={rt.parent}/deps", "--extern", f"rt={rt}", folder / "main.rs", "-o", folder / "goes"], check=True)
    row |= {"rustc_s": round(perf_counter() - from_, 1), "binary_kb": (folder / "goes").stat().st_size // 1024}
    ran = run([folder / "goes"], capture_output=True, text=True, timeout=300)
    return row | (json.loads(ran.stdout) if ran.returncode == 0 else {"failed": ran.stderr[-300:]})


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--json", type=Path)
    parser.add_argument("--whole", action="store_true", help="with every optimisation, and no more")
    parser.add_argument("names", nargs="*", default=list(MODELS))
    options = parser.parse_args()
    for folder in [ROOT, ROOT / "rt"]:
        run(["cargo", "build", "--offline", "--quiet", "--release"], cwd=folder, check=True)
    rows = []
    with TemporaryDirectory() as tmp:
        for name in options.names or MODELS:
            for without in EVERY[:1] if options.whole else EVERY:
                rows.append(measure(Path(tmp), ROOT / "target/release/compiler", ROOT / "rt/target/release/librt.rlib", name, without))
                print(" ".join(f"{k}={v}" for k, v in rows[-1].items()), flush=True)
    if options.json:
        options.json.write_text(json.dumps(rows, indent=1) + "\n")


if __name__ == "__main__":
    main()
