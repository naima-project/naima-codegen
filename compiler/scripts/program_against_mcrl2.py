"""The programs made by `compiler rust --program` make exactly the steps that mCRL2 says.

For each closed, finite model the generated Rust is walked through every state that
`State::select` reaches, and the transition system found is compared by `ltscompare`
with the one that `lps2lts` makes of the same model. A state that has terminated gets
a `Terminate` step, which is how mCRL2 shows termination, so that `terminated()` is
checked too, and with it the difference between an end and a deadlock.

    program_against_mcrl2.py [NAME ...]           the models in tests/program
    program_against_mcrl2.py --random N --seed S  random models, a difference is shrunk
    program_against_mcrl2.py --mutants            a broken compiler must be noticed
    program_against_mcrl2.py --file FILE [--spec SPEC] [--source-root DIR]
                                                  a model from anywhere, read with its includes by the compiler; exits 0
                                                  when the steps are the same (with --weak, or weakly the same), 1 when
                                                  they are different, 2 when this cannot be told, whatever the reason

`NAME.mcrl2` is what is compiled. Where mCRL2 cannot linearise it (a process that
creates others), `NAME.spec.mcrl2` says the same with all members there from the
start, and that is what lps2lts gets.

The same steps means strong bisimilarity, and nothing less is taken for it. A program does not offer a step together with
an independent silent one, so some that hide are different in that sense: it is a defect that is open, and the kept models
that show it (the smallest are silent_joint_visible and silent_joint_silent) are compared like the others and told as
known defects. Made with `--joint` a program offers those steps too, and is held to be the same with no exception. `--weak` asks another question, whose good answer is "weakly same" and never "same": a visible step must be
answered at once by the same label, followed by any number of silent ones, and a silent step by any number of silent
ones. So the labels enabled in matching states are the same. The known defects are asked that too, beside, not instead.

mCRL2 is asked once. Only where it does not give the steps of the program is it asked in other ways, to know whose the
difference is: where one of them does give them, mCRL2 disagrees with itself, and the verdict is "disputed", which is no
success. "different" is said only of steps that were compared; what a tool did not do is "failed" or "inconclusive".

At every state the steps met by a round of `rt::steps` are those of the search too.

A bound that is reached is "inconclusive" and fails like a difference does. So does a dispute.
"""
import argparse
import os
import random
import re
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import children  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
MODELS = ROOT / "tests/program"
JOBS = min(8, os.cpu_count() or 1)

# Models that the compiler of today refuses, with words of the diagnostic.
EXPECTED_REFUSED = {}
# Disagreements and faults of the compiler of today, each kept as a small model.
JOINT = "a silent step is never offered together with an independent one, and mCRL2 offers it"
KNOWN = {name: JOINT for name in """allow_of_hide comm_of_hide family_composite family_silent hide_of_comm silent_beside_visible
silent_joint_ordered silent_joint_silent silent_joint_visible silent_pairs""".split()}
# Models of which mCRL2 gives other steps when it is asked in another way, with words of what is said then. They are kept
# for that, and counted as disputed: no success, and no failure of the program either.
DISPUTED = {"alphabet_reduction": "with -z"}

# ---------------------------------------------------------------- labels

TOKEN = re.compile(r"\s*(-?\d+|[A-Za-z_][\w']*|\S)")


RUST_WORDS = set("""abstract as async await become box break const continue crate do dyn else enum extern final fn for
gen if impl in let loop macro match mod move mut override priv pub ref return self Self static struct super trait try
type typeof union unsafe unsized use virtual where while yield""".split())


def canonical(label):
    """One spelling for a label: the actions of a multi-action and the members of sets in a
    fixed order, and Rust's way of writing an integer read back as a number."""
    tokens = TOKEN.findall(label)
    at = 0

    def peek():
        return tokens[at] if at < len(tokens) else ""

    def take():
        nonlocal at
        at += 1
        return tokens[at - 1]

    def items(close):
        out = []
        while peek() and peek() != close:
            out.append(term())
            if peek() == ",":
                take()
        take()
        return out

    def term():
        head = take()
        if head == "[":
            out = "[" + ", ".join(items("]")) + "]"
        elif head == "{":
            out = "{" + ", ".join(sorted(items("}"))) + "}"
        elif head == "Int" and peek() == "{":
            # `Int { below: true, size: 3 }`
            take()
            words = []
            while peek() != "}":
                words.append(take())
            take()
            out = ("-" if words[2] == "true" else "") + words[-1]
        else:
            # A name that Rust keeps for itself is written with `_` after it in the program.
            if head.endswith("_") and head[:-1] in RUST_WORDS:
                head = head[:-1]
            if peek() == "(":
                take()
                out = head + "(" + ", ".join(items(")")) + ")"
            else:
                out = head
        if peek() == ":":
            take()
            out += ": " + term()
        return out

    actions = [term()]
    while peek() == "|":
        take()
        actions.append(term())
    return "|".join(sorted(actions))


def read_aut(text):
    lines = text.splitlines()
    states = int(lines[0].rstrip(") ").split(",")[-1])
    edges = []
    for line in lines[1:]:
        if line.strip():
            source, rest = line.strip()[1:-1].split(",", 1)
            label, target = rest.rsplit(",", 1)
            edges.append((int(source), canonical(label.strip().strip('"')), int(target)))
    return states, edges


def write_aut(path, states, edges):
    path.write_text(f"des (0,{len(edges)},{states})\n" + "".join(f'({s},"{a}",{t})\n' for s, a, t in edges))


def saturate(states, edges):
    """Strong bisimilarity of the result is the comparison of a `% weak` model."""
    silent = [[] for _ in range(states)]
    for s, a, t in edges:
        if a == "tau":
            silent[s].append(t)
    reached = []
    for s in range(states):
        seen, todo = {s}, [s]
        while todo:
            for t in silent[todo.pop()]:
                if t not in seen:
                    seen.add(t)
                    todo.append(t)
        reached.append(seen)
    out = {(s, "tau", t) for s in range(states) for t in reached[s]}
    out |= {(s, a, u) for s, a, t in edges if a != "tau" for u in reached[t]}
    return states, sorted(out)


# ---------------------------------------------------------------- the walker

WALKER = r"""
use rt::steps::{Cursor, Steps};
use std::collections::{HashMap, HashSet};
use std::fmt::{Debug, Write};

/// How a state is told from another. All that knows about the insides of a state is here.
/// As it is written, two states are one only if they are equal. With `pools`, the members of
/// each pool of instances (a list that is a field of `State` itself, never a list that is data)
/// are put in order first.
fn key<P: Debug>(state: &P, pools: bool) -> String {
    let text = format!("{state:?}");
    if !pools {
        return text;
    }
    let mut out = String::new();
    let (mut depth, mut pool, mut start) = (0, false, 0);
    let mut members: Vec<String> = vec![];
    let mut last = ' ';
    for (i, c) in text.char_indices() {
        let opens = matches!(c, '(' | '[' | '{');
        let closes = matches!(c, ')' | ']' | '}');
        if pool && depth == 2 && (c == ',' || c == ']') {
            members.push(text[start..i].trim().to_string());
            start = i + 1;
            if c == ']' {
                members.retain(|m| !m.is_empty());
                members.sort();
                out += &members.join(", ");
                out.push(']');
                members.clear();
                pool = false;
                depth -= 1;
            }
            continue;
        }
        if opens {
            if c == '[' && depth == 1 && last == ':' {
                pool = true;
                start = i + 1;
                out.push(c);
            }
            depth += 1;
        }
        if closes {
            depth -= 1;
        }
        if !pool {
            out.push(c);
        }
        if c != ' ' {
            last = c;
        }
    }
    out
}

/// The key without the order in which freed numbers will be given out again, which hangs on the
/// order in which the participants of a step were met.
fn unordered(mut text: String) -> String {
    while let Some(from) = text.find("free: [") {
        let to = from + text[from..].find(']').unwrap();
        text.replace_range(from..=to, "free");
    }
    text
}

fn walk<P: Steps + Clone + Debug>(initial: P, bound: usize, pools: bool) -> Result<String, (i32, String)>
where
    P::Action: Debug,
{
    let fault = |f: rt::Fault| (4, format!("fault {f:?}"));
    let mut states = vec![initial];
    let mut known = HashMap::new();
    known.insert(key(&states[0], pools), 0usize);
    let (mut edges, mut count, mut at, mut ended) = (String::new(), 0usize, 0usize, vec![]);
    while at < states.len() {
        let mut state = states[at].clone();
        let before = key(&state, false);
        let mut labels = vec![];
        let taken = state
            .choose(None, &mut |label, _| {
                labels.push(text(label));
                false
            })
            .map_err(fault)?;
        if taken || key(&state, false) != before {
            return Err((4, "a refused search changed the state".into()));
        }
        if state.terminated() {
            if !labels.is_empty() {
                return Err((4, format!("terminated, and yet it can step: {labels:?}")));
            }
            ended.push(at);
        }
        let mut searched = HashSet::new();
        for (position, label) in labels.iter().enumerate() {
            let mut next = states[at].clone();
            let (mut seen, mut same) = (0, false);
            let taken = next
                .choose(None, &mut |found, _| {
                    seen += 1;
                    let this = seen - 1 == position;
                    if this {
                        same = text(found) == *label;
                    }
                    this
                })
                .map_err(fault)?;
            if !taken || !same {
                return Err((4, "the same search gave other alternatives".into()));
            }
            let reached = key(&next, pools);
            searched.insert((label.clone(), unordered(reached.clone())));
            let id = *known.entry(reached).or_insert(states.len());
            if id == states.len() {
                if states.len() >= bound {
                    return Err((3, "bound".into()));
                }
                states.push(next);
            }
            writeln!(edges, "({at},\"{label}\",{id})").unwrap();
            count += 1;
            if count > 20 * bound {
                return Err((3, "bound".into()));
            }
        }
        // A loop that takes the steps one at a time, in rounds, meets the same ones.
        let mut cursor = Cursor::default();
        let mut round = HashSet::new();
        let (mut label, mut origins) = (vec![], vec![]);
        for taken in 0.. {
            let mut next = states[at].clone();
            if !next.next(&mut cursor, None, &mut label, &mut origins).map_err(fault)? {
                // A `sum` of many values is gone through in several rounds, each of which goes further.
                if cursor.is_whole() {
                    break;
                }
                cursor.renew();
                continue;
            }
            // The same participants are met in few orders, and not in each.
            if taken > 10 * labels.len() + 1000 {
                return Err((4, "a round of the loop meets the same steps again".into()));
            }
            round.insert((text(&label), unordered(key(&next, pools))));
        }
        if round != searched {
            let lost: Vec<_> = searched.difference(&round).map(|x| &x.0).collect();
            let more: Vec<_> = round.difference(&searched).map(|x| &x.0).collect();
            return Err((4, format!("a round of the loop is not the search: it misses {lost:?} and adds {more:?}")));
        }
        at += 1;
    }
    let sink = states.len();
    for s in &ended {
        writeln!(edges, "({s},\"Terminate\",{sink})").unwrap();
    }
    let total = sink + usize::from(!ended.is_empty());
    Ok(format!("des (0,{},{total})\n{edges}", count + ended.len()))
}

fn text<A: Debug>(label: &[A]) -> String {
    if label.is_empty() {
        "tau".into()
    } else {
        label.iter().map(|a| format!("{a:?}")).collect::<Vec<_>>().join("|")
    }
}
"""


# The optimisations that are left out.
WITHOUT = []
# Whether it was asked to take a model that is the same only up to independent silent steps.
WEAK = False
# Whether the programs are made with `--joint`: silent steps are then offered together too, as in mCRL2.
JOINED = False


def main_rs(folders):
    mods = "".join(f'#[path = "{folder}/program.rs"]\nmod {folder.name};\n' for folder in folders)
    arms = "".join(
        f'        "{f.name}" => {f.name}::State::initial().map_err(|e| (4, format!("fault {{e:?}}")))'
        ".and_then(|s| walk(s, bound, pools)),\n"
        for f in folders
    )
    return (
        mods
        + WALKER
        + """
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let bound: usize = args[2].parse().unwrap();
    let pools = args.len() > 3;
    let found = match args[1].as_str() {
"""
        + arms
        + """        _ => unreachable!(),
    };
    match found {
        Ok(aut) => print!("{aut}"),
        Err((code, why)) => {
            eprintln!("{why}");
            std::process::exit(code)
        }
    }
}
"""
    )


# ---------------------------------------------------------------- comparing

class Case:
    def __init__(self, name, model, spec=None, mirrored=None, weak=False, file=None, root=None):
        self.name, self.model, self.spec = name, model, spec or model
        # Where `model` is, when it is a file of somebody: the compiler reads it there, from this root.
        self.file, self.root = file, root
        # The same as `spec` with the operands of each parallel composition the other way round.
        self.mirrored = mirrored
        # Of a random model: its tree, from which the steps can be worked out by the definition of the operators.
        self.tree = None
        # Whether it may also be the same only up to independent silent steps: when it was asked, never because it is so.
        self.weak = weak
        self.joint = JOINED
        self.verdict, self.detail, self.states = None, "", 0

    def say(self, verdict, detail=""):
        self.verdict, self.detail = verdict, detail.strip()


GOOD = ("same", "weakly same")


class Unusable(Exception):
    """A tool that is not there or does not work: nothing is known of any model."""


def run(command, seconds, **kw):
    return children.run(command, seconds, **kw)


def tool(name):
    found = shutil.which(name) or shutil.which(name, path=str(Path.home() / ".local/bin"))
    if not found:
        raise Unusable(f"{name} is not installed")
    return found


def build():
    for folder in [ROOT, ROOT / "rt"]:
        made = run(["cargo", "build", "--offline", "--quiet", "--target-dir", folder / "target"], None, cwd=folder)
        sys.stderr.write(made.stderr)
        if made.returncode:
            raise Unusable(f"cargo could not build {folder.name}")
    return ROOT / "target/debug/compiler"


def rustc(folder, name, members, library, check_only=False):
    source = folder / f"{name}.rs"
    source.write_text(main_rs(members))
    output = ["--emit=metadata", "-o", folder / f"{name}.rmeta"] if check_only else ["-o", folder / name]
    return run(["rustc", "--edition=2021", "-A", "warnings", "-C", "debuginfo=0", "--crate-name", name,
                "--extern", f"rt={library}", source, *output], 600)


def compare(compiler, cases, bound, tmp, library=None, jobs=JOBS):
    """Set the verdict of every case."""
    library = library or ROOT / "rt/target/debug/librt.rlib"
    tmp.mkdir(parents=True, exist_ok=True)

    def generate(numbered):
        number, case = numbered
        folder = tmp / f"m{number}"
        folder.mkdir()
        case.folder = folder
        (folder / "main.mcrl2").write_text(case.model)
        (folder / "spec.mcrl2").write_text(case.spec)
        result = run([compiler, "rust", "--program", *(x for w in WITHOUT for x in ("--without", w)), *(["--joint"] if case.joint else []),
                      *(["--source-root", case.root, case.file, folder] if case.file else ["main.mcrl2", "."])], 60, cwd=folder)
        if result is None:
            case.say("failed", "the compiler did not finish")
        elif result.returncode == 0:
            return
        elif result.returncode < 0 or "panicked" in result.stderr:
            case.say("failed", "the compiler panicked: " + result.stderr[-600:])
        else:
            case.say("refused", result.stdout + result.stderr)

    def reference(case, options=(), text=None):
        (case.folder / "spec.mcrl2").write_text(text or case.spec)
        lps = case.folder / "spec.lps"
        made = run([tool("mcrl22lps"), *options, case.folder / "spec.mcrl2", lps], 5)
        if made is None:
            # The usual method can grow without end on a recursion through several processes.
            made = run([tool("mcrl22lps"), *options, "-lstack", case.folder / "spec.mcrl2", lps], 30)
        if made is None or made.returncode:
            return case.say("invalid", "mcrl22lps: " + (made.stderr[-600:] if made else "too long"))
        out = case.folder / "spec.aut"
        made = run([tool("lps2lts"), f"-l{bound}", lps, out], 60)
        if made is None:
            return case.say("inconclusive", "lps2lts took too long")
        if made.returncode:
            return case.say("invalid", "lps2lts: " + made.stderr[-600:])
        case.reference = read_aut(out.read_text())
        if case.reference[0] >= bound:
            case.say("inconclusive", "bound reached by lps2lts")

    with ThreadPoolExecutor(jobs) as pool:
        list(pool.map(generate, enumerate(cases)))
        ready = [c for c in cases if not c.verdict]
        list(pool.map(reference, ready))
        ready = [c for c in ready if not c.verdict]

        # The modules go into a few crates; one that rustc rejects is found and left out.
        chunks = [ready[i::jobs] for i in range(jobs) if ready[i::jobs]]

        def compile_chunk(numbered):
            number, chunk = numbered
            result = rustc(tmp, f"walk{number}", [c.folder for c in chunk], library)
            if result is None or result.returncode:
                for c in chunk:
                    alone = rustc(tmp, f"one_{c.folder.name}", [c.folder], library, check_only=True)
                    if alone is None or alone.returncode:
                        c.say("failed", "rustc: " + (alone.stderr[:900] if alone else "too long"))
                chunk = [c for c in chunk if not c.verdict]
                if chunk:
                    result = rustc(tmp, f"walk{number}", [c.folder for c in chunk], library)
                    if result is None or result.returncode:
                        for c in chunk:
                            c.say("failed", "rustc: " + (result.stderr[:900] if result else "too long"))
            for c in chunk:
                c.binary = tmp / f"walk{number}"

        list(pool.map(compile_chunk, enumerate(chunks)))

        def walk_and_compare(case):
            walked = run([case.binary, case.folder.name, bound], 60)
            if walked is None or walked.returncode == 3:
                walked = run([case.binary, case.folder.name, bound, "pools"], 60)
            if walked is None:
                return case.say("inconclusive", "the program was not walked whole in 60 seconds")
            if walked.returncode == 3:
                return case.say("inconclusive", "bound reached by the program")
            if walked.returncode:
                return case.say("failed", walked.stderr[-600:])
            found = read_aut(walked.stdout)
            case.states = found[0]
            judge(case, found)
            if case.verdict == "different":
                settle(case, found)

        def settle(case, found):
            # mcrl22lps can lose steps: its alphabet reduction (-z), its elimination of deadlocks (-g), and its linearisation of
            # communications in nested parallel compositions. Where another way of asking it for the same model agrees with the
            # program, it is not known whose the difference is: this makes no program right.
            first = case.detail
            others = [(["-z"], case.spec), (["-z", "-g"], case.spec)]
            if case.mirrored:
                others += [([], case.mirrored), (["-z", "-g"], case.mirrored)]
            silent = 0

            def agrees(how):
                nonlocal silent
                if not case.verdict:
                    judge(case, found)
                silent += case.verdict not in (*GOOD, "different")
                if case.verdict in GOOD:
                    case.say("disputed", f"mCRL2 as it is gives other steps than the program ({first}), and the same ones {how}")
                    return True

            for options, text in others:
                case.verdict = None
                reference(case, options, text)
                if agrees("with " + " ".join(options) if options else "with the operands the other way round"):
                    return
            if case.tree and (found_by_hand := by_definition(case, reference, bound)):
                case.verdict, case.reference = None, found_by_hand
                if agrees("when its operators are applied to its processes by their definition"):
                    return
            case.say("different", first + "; no other way of asking gives the steps of the program"
                     + (f" ({silent} gave no answer)" if silent else ""))

        def judge(case, found):
            verdict = related(case, [("found", "expected", found, case.reference, "bisim")])
            if verdict[0] == "different" and case.weak:
                verdict = related(case, [("found", "expected", found, case.reference, "weak-bisim"),
                                         ("found_delay", "expected_delay", saturate(*found), saturate(*case.reference), "bisim")])
                verdict = ("weakly same" if verdict[0] == "same" else verdict[0], verdict[1])
            case.say(*verdict)

        def related(case, pairs):
            for left, right, a, b, relation in pairs:
                write_aut(case.folder / f"{left}.aut", *a)
                write_aut(case.folder / f"{right}.aut", *b)
                result = run([tool("ltscompare"), f"-e{relation}", case.folder / f"{left}.aut",
                              case.folder / f"{right}.aut"], 120)
                if result is None:
                    return "inconclusive", "ltscompare took too long"
                answer = result.stdout.split()[-1:]
                if result.returncode or answer not in (["true"], ["false"]):
                    return "failed", "ltscompare: " + result.stderr[-600:]
                if answer == ["false"]:
                    mine = sorted({e[1] for e in a[1]})
                    theirs = sorted({e[1] for e in b[1]})
                    return "different", (f"{relation}: program {a[0]} states, labels {mine[:12]}; "
                                         f"mCRL2 {b[0]} states, labels {theirs[:12]}")
            return "same", ""

        list(pool.map(walk_and_compare, [c for c in ready if not c.verdict]))


# ---------------------------------------------------------------- the kept models

def kept(names=()):
    cases = []
    for path in sorted(MODELS.glob("*.mcrl2")):
        if path.name.endswith(".spec.mcrl2") or (names and path.stem not in names):
            continue
        spec = path.with_suffix("").with_suffix(".spec.mcrl2")
        model = path.read_text()
        cases.append(Case(path.stem, model, spec.read_text() if spec.exists() else None, weak=WEAK))
    return cases


def whole(compiler, path, root):
    """The text of a model as the compiler has it: what it says, and None when it does not take the files."""
    made = run([compiler, "rust", "--program", "--text", "--source-root", root, path], 60)
    if made is None:
        raise Unusable("the compiler did not finish reading")
    if made.returncode == 0:
        return made.stdout, None
    return None, made.stdout + made.stderr


def check_file(path, spec, root, bound, tmp):
    case = Case(path.stem, "")
    try:
        compiler = build()
        texts = [whole(compiler, p, root or p.resolve().parent) for p in (path, spec) if p]
        if refused := next((said for text, said in texts if text is None), None):
            case.say("refused", refused)
        else:
            case = Case(path.stem, texts[0][0], texts[-1][0], weak=WEAK, file=path.resolve(), root=(root or path.resolve().parent).resolve())
            compare(compiler, [case], bound, tmp)
    except (Unusable, OSError, ValueError, LookupError) as e:
        case.say("failed", f"{type(e).__name__}: {e}")
    if case.verdict == "different" and not WEAK and re.search(r"\b(hide|tau)\b", case.model + case.spec):
        case.detail += "\nThis is step for step. --weak asks the other question: whether they are the same up to independent silent steps."
    print(f"{path.name}: {case.verdict}" + (f", {case.states} states" + (", made with --joint" if JOINED else "") if case.verdict in GOOD else f"\n{case.detail[:2000]}"))
    return 0 if case.verdict in GOOD else 1 if case.verdict == "different" else 2


def check_kept(compiler, names, bound, demand_all, tmp):
    cases = kept(names)
    compare(compiler, cases, bound, tmp)
    bad, tally = 0, {}
    for case in cases:
        verdict = case.verdict
        if not demand_all and verdict == "refused" and case.name in EXPECTED_REFUSED \
                and EXPECTED_REFUSED[case.name] in case.detail:
            verdict = "refused as expected"
        elif not demand_all and verdict == "different" and case.name in KNOWN and not JOINED:
            verdict = "different, a known defect"
            print(f"{case.name}: {verdict}: {KNOWN[case.name]}")
        elif not demand_all and verdict == "disputed" and DISPUTED.get(case.name, "\n") in case.detail:
            verdict = "disputed as expected"
        elif verdict == "refused" and WITHOUT and not demand_all:
            verdict = "refused without " + ", ".join(WITHOUT)
        elif verdict not in GOOD:
            bad += 1
            print(f"{case.name}: {verdict}\n    {case.detail[:900]}")
        elif case.name in EXPECTED_REFUSED or case.name in KNOWN and not JOINED or case.name in DISPUTED:
            print(f"{case.name}: agrees now, take it out of the table")
        tally[verdict] = tally.get(verdict, 0) + 1
    print(f"{len(cases)} models: " + ", ".join(f"{n} {v}" for v, n in sorted(tally.items())))
    if not WEAK and not JOINED and (beside := [c for c in kept(names) if c.name in KNOWN]):
        for case in beside:
            case.weak = True
        compare(compiler, beside, bound, tmp / "weak")
        for case in beside:
            if case.verdict not in GOOD:
                bad += 1
                print(f"{case.name}, up to independent silent steps: {case.verdict}\n    {case.detail[:900]}")
        print(f"asked beside, up to independent silent steps, {len(beside)} known defects: {sum(c.verdict == 'weakly same' for c in beside)} weakly same")
    return bad


# ---------------------------------------------------------------- random models
#
# A model is (processes, tree, family). A process is a list of alternatives
# (sum, guard, actions, next); `next` is ("call", j, expression), ("end",),
# ("delta",) or ("then", alternative). The tree is ("call", j, n), ("born",),
# ("par", left, right) or (operator, entries, below). `family`, if present, is
# (kind, bodies, operator): what the creator at ("born",) makes, twice. "one": a
# process. "several": two beside each other. "composite": two under an operator.
# "nested": a creator that makes two processes itself. With "equal" all members are
# made with the same value. ("client", k) and ("server",) exchange values in one
# step: the server is told which `k` by the client, the client `s` by the server.
# ("births", side) makes two of one side while the program runs.

DATA = ["a", "b", "c", "d"]
PLAIN = ["x", "y", "z"]


def random_alternative(rng, procs, depth, has_v=False, me=None):
    summed = not has_v and rng.random() < 0.25
    has_v = has_v or summed
    names = ["n"] + (["v"] if has_v else [])
    guard = None
    if summed:
        guard = "v < %d" % rng.choice([1, 2, 3, 3])
        if rng.random() < 0.3:
            guard += " && v != " + rng.choice(["n", "0", "1"])
    elif rng.random() < 0.3:
        guard = rng.choice(["n < 1", "n < 2", "n == 0", "n != 1", "n > 0"])
    actions = []
    if rng.random() > 0.08:
        for _ in range(rng.choice([1, 1, 1, 2])):
            if rng.random() < 0.7:
                actions.append((rng.choice(DATA), rng.choice(names + names + ["0", "1", "2"])))
            else:
                actions.append((rng.choice(PLAIN), None))
    step = rng.random()
    if step < 0.55:
        target = me if me is not None else rng.randrange(procs)
        after = ("call", target, rng.choice(names + ["0", "1", "(n + 1) mod 3"]))
    elif step < 0.72 and depth < 2:
        after = ("then", random_alternative(rng, procs, depth + 1, has_v, me))
    elif step < 0.88:
        after = ("end",)
    else:
        after = ("delta",)
    return (summed, guard, tuple(actions), after)


def random_operator(rng, below):
    kind = rng.choice(["allow", "allow", "comm", "comm", "comm", "hide", "block", "rename"])
    if kind == "allow":
        entries = [(n,) for n in DATA + PLAIN if rng.random() < 0.55]
        for _ in range(rng.randrange(3)):
            entries.append(tuple(sorted(rng.choice(DATA + PLAIN) for _ in range(2))))
        entries = list(dict.fromkeys(entries)) or [("a",)]
    elif kind == "comm":
        names = list(rng.choice([DATA, DATA, PLAIN]))
        rng.shuffle(names)
        target = names.pop()
        entries = []
        size = 3 if len(names) >= 3 and rng.random() < 0.2 else 2
        first = names[:size]
        if rng.random() < 0.15:
            first = [first[0]] * 2
        entries.append((tuple(first), target))
        rest = names[size:]
        if len(rest) >= 2 and rng.random() < 0.4:
            entries.append((tuple(rest[:2]), target))
    elif kind == "rename":
        names = list(rng.choice([DATA, PLAIN]))
        rng.shuffle(names)
        entries = [(names[0], names[1])]
    else:
        entries = rng.sample(DATA + PLAIN, rng.choice([1, 1, 2]))
    return (kind, entries, below)


def random_model(rng):
    count = rng.choice([1, 2, 2, 3])
    procs = [[random_alternative(rng, count, 0) for _ in range(rng.choice([1, 2, 2, 3]))] for _ in range(count)]
    leaves = [("call", rng.randrange(count), rng.randrange(3)) for _ in range(rng.choice([1, 2, 2, 3]))]
    if rng.random() < 0.08:
        # Enough of one kind that the program finds them by an index.
        leaves = [leaves[0]] * 5 if count == 1 else leaves
    family = None
    if rng.random() < 0.3:
        kind = rng.choice(["one", "several", "composite", "nested"])
        bodies = []
        for _ in range(2 if kind in ("several", "composite") else 1):
            body = []
            while len(body) < rng.choice([1, 2]):
                alternative = random_alternative(rng, 1, 0, me=0)
                if visible(alternative):
                    body.append(alternative)
            bodies.append(body)
        operator = None
        if kind == "composite":
            # Not `allow`, which would stop the births of the version with all members there.
            operator = random_operator(rng, None)
            while operator[0] == "allow":
                operator = random_operator(rng, None)
        family = (kind, bodies, operator, rng.random() < 0.4)
        leaves[0] = ("born",)
    while len(leaves) > 1:
        i = rng.randrange(len(leaves) - 1)
        node = ("par", leaves[i], leaves[i + 1])
        if rng.random() < 0.3:
            node = random_operator(rng, node)
        leaves[i:i + 2] = [node]
    tree = leaves[0]
    for _ in range(rng.choice([0, 1, 1, 2, 2, 3])):
        tree = random_operator(rng, tree)
    if family is not None:
        entries = [(n,) for n in DATA + PLAIN + ["birth", "sub"] if n in ("birth", "sub") or rng.random() < 0.8]
        entries += [("a", "a"), ("a", "birth"), ("a", "b")]
        tree = ("allow", entries, tree)
    if rng.random() < 0.35:
        exchange = random_exchange(rng)
        if rng.random() < 0.4:
            tree = ("par", tree, exchange)
        else:
            tree = exchange
    return (procs, tree, family)


ACTION_OF = {"client": "call", "server": "answer"}


def random_side(rng, role, depth):
    """One side of an exchange, under operators of its own that leave the values it lacks to
    somebody outside."""
    one = (role, rng.randrange(2) if role == "client" else rng.choice([1, 1, 2]))
    if rng.random() < 0.2:
        one = ("births", role)
    elif rng.random() < 0.3:
        one = ("par", one, one if rng.random() < 0.5 else (role, rng.randrange(1, 3)))
    act = ACTION_OF[role]
    for level in range(depth):
        if level:
            beside = ("call", 0, rng.randrange(3)) if rng.random() < 0.3 else random_side(rng, role, 0)
            one = ("par", one, beside)
        if rng.random() < 0.8:
            entries = [(act,), (act, act), ("birth",), (act, "birth")]
            entries += [(n,) for n in DATA + PLAIN if rng.random() < 0.7]
            one = ("allow", entries, one)
        else:
            one = rng.choice([("rename", [("x", "y")], one), ("block", ["z"], one), ("hide", ["z"], one)])
    return one


def random_exchange(rng):
    roles = ["client", "server"] + rng.choice([[], [], ["client"], ["server"]])
    rng.shuffle(roles)
    sides = [random_side(rng, role, rng.choice([0, 1, 1, 2])) for role in roles]
    while len(sides) > 1:
        sides[-2:] = [("par", sides[-2], sides[-1])]
    exchange = ("block", ["call", "answer"], ("comm", [(("call", "answer"), "reply")], sides[0]))
    if rng.random() < 0.7:
        allowed = [("reply",), ("reply", "reply"), ("birth",), ("birth", "reply")]
        allowed += [(n,) for n in DATA + PLAIN + ["sub"] if rng.random() < 0.7]
        exchange = ("allow", allowed, exchange)
    return exchange


def visible(alternative):
    after = alternative[3]
    return bool(alternative[2]) and (after[0] != "then" or visible(after[1]))


def render_alternative(alternative, name):
    summed, guard, actions, after = alternative
    label = "|".join(f"{a}({v})" if v is not None else a for a, v in actions) or "tau"
    if after[0] == "call":
        label += f" . {name(after[1])}({after[2]})"
    elif after[0] == "delta":
        label += " . delta"
    elif after[0] == "then":
        label += f" . ({render_alternative(after[1], name)})"
    if guard:
        label = f"({guard}) -> {label}"
    if summed:
        label = f"sum v: Nat . {label}"
    return f"({label})"


def apply(kind, entries, inside):
    if kind == "allow":
        names = ", ".join(" | ".join(e) for e in entries)
    elif kind == "comm":
        names = ", ".join(" | ".join(f) + " -> " + to for f, to in entries)
    elif kind == "rename":
        names = ", ".join(f"{f} -> {t}" for f, t in entries)
    else:
        names = ", ".join(entries)
    return f"{kind}({{{names}}}, {inside})"


def render_family(family, spec):
    """The definitions of a family, and the term that stands where its creator is."""
    kind, bodies, operator, equal = family
    defs = []
    for name, body in zip(["C", "E"], bodies):
        text = " + ".join(render_alternative(a, lambda i, name=name: name) for a in body) or "delta"
        defs.append(f"{name}(n: Nat) = {text};")
    key = "0" if equal else "k"
    made = {"one": f"C({key})", "several": f"C({key}) || E({key})", "composite": f"G({key})",
            "nested": f"H({key}, 0)"}[kind]
    if not spec:
        defs.append(f"F(k: Nat) = (k < 2) -> birth(k) . ({made} || F(k + 1));")
        if kind == "composite":
            defs.append(f"G(n: Nat) = {apply(operator[0], operator[1], 'C(n) || E(n)')};")
        if kind == "nested":
            defs.append("H(g: Nat, j: Nat) = (j < 2) -> sub(g) . (C(g) || H(g, j + 1));")
        return defs, "F(0)"
    defs.append("F = mk(0) . mk(1) . delta;")
    defs.append(f"BornC(n: Nat) = born(n) . C({'0' if equal else 'n'});")
    births = "mk | born -> birth"
    if kind == "one":
        members = [f"BornC({k})" for k in range(2)]
    elif kind in ("several", "composite"):
        defs.append(f"BornE(n: Nat) = bornB(n) . E({'0' if equal else 'n'});")
        births = "mk | born | bornB -> birth"
        members = [f"BornC({k}) || BornE({k})" for k in range(2)]
        if kind == "composite":
            members = [apply(operator[0], operator[1], m) for m in members]
    else:
        defs.append("BornH(n: Nat, g: Nat) = bornh(n) . mkl(g) . mkl(g) . delta;")
        births = "mk | bornh -> birth, mkl | born -> sub"
        of = ["0", "0"] if equal else ["0", "1"]
        members = [f"BornH({k}, {g}) || BornC({g}) || BornC({g})" for k, g in enumerate(of)]
    return defs, f"comm({{{births}}}, F || {' || '.join(members)})"


def render(model, spec=False, mirror=False):
    procs, tree, family = model
    out = "act a, b, c, d: Nat; x, y, z; birth, sub, mk, born, bornB, bornh, mkl, mkc, bornc: Nat; call, answer, reply: Nat # Nat;\nproc "
    for j, alternatives in enumerate(procs):
        body = " + ".join(render_alternative(a, lambda i: f"P{i}") for a in alternatives) or "delta"
        out += f"P{j}(n: Nat) = {body};\n     "
    born, exchange = False, set()

    def side(role, k):
        if role == "client":
            exchange.add("Client(n: Nat) = sum s: Nat . call(n, s) . a(s) . Client(n);")
            return f"Client({k})"
        again = f" + sum k: Nat . answer(k, k) . Server{k}" if k > 1 else ""
        exchange.add(f"Server{k} = sum k: Nat . answer(k, (k + 1) mod 3) . Server{k}{again};")
        return f"Server{k}"

    def term(t):
        nonlocal born
        if t[0] == "call":
            return f"P{t[1]}({t[2]})"
        if t[0] == "born":
            born = True
            return render_family(family, spec)[1]
        if t[0] == "par":
            left, right = (t[2], t[1]) if mirror else (t[1], t[2])
            return f"({term(left)} || {term(right)})"
        if t[0] in ("client", "server"):
            return side(*t)
        if t[0] == "births":
            role = t[1]
            made = side(role, "k" if role == "client" else 1)
            if not spec:
                exchange.add(f"F{role}(k: Nat) = (k < 2) -> birth(k) . ({made} || F{role}(k + 1));")
                return f"F{role}(0)"
            exchange.add(f"M{role} = mkc(0) . mkc(1) . delta;")
            exchange.add(f"B{role}(k: Nat) = bornc(k) . {made};")
            return f"comm({{mkc | bornc -> birth}}, M{role} || B{role}(0) || B{role}(1))"
        return apply(t[0], t[1], term(t[2]))

    init = term(tree)
    # Definitions that only the exchange uses are known once the term is written.
    out += "".join(d + "\n     " for d in sorted(exchange))
    if born:
        out += "".join(d + "\n     " for d in render_family(family, spec)[0])
    return out.rstrip() + f"\ninit {init};\n"


def case_of(name, model):
    case = Case(name, render(model), render(model, spec=True), render(model, spec=True, mirror=True), weak=WEAK)
    case.tree = model
    return case


def by_definition(case, reference, bound):
    """The steps of a model whose operators are applied here, and only its processes are asked of mCRL2. None when this cannot be.

    mcrl22lps 202607.0 loses the step b(1)|c(1)|d(0) of comm({b|c|d -> a}, d(0) || b(1) || c(1)), and keeps b(1)|c(0)|d(1) of
    the same with those data."""
    procs, tree, family = case.tree

    def of_term(t):
        if t[0] == "par":
            left, right = of_term(t[1]), of_term(t[2])
            return left and right and beside(left, right)
        if t[0] in ("allow", "comm", "rename", "hide", "block"):
            inside = of_term(t[2])
            return inside and (inside[0], [(s, a, e) for s, label, e in inside[1]
                                           if (a := under(t[0], t[1], label)) is not None])
        case.verdict = None
        reference(case, ["-z", "-g"], render((procs, t, family), spec=True))
        return None if case.verdict else case.reference

    def beside(left, right):
        steps = []
        for states, edges in (left, right):
            steps.append([[] for _ in range(states)])
            for s, a, e in edges:
                steps[-1][s].append((a, e))
        number, todo, edges = {(0, 0): 0}, [(0, 0)], []
        for l, r in todo:
            ways = [(a, (e, r)) for a, e in steps[0][l] if a != "Terminate"]
            ways += [(a, (l, e)) for a, e in steps[1][r] if a != "Terminate"]
            for a, e in steps[0][l]:
                for b, f in steps[1][r]:
                    if (a == "Terminate") == (b == "Terminate"):
                        ways.append((a if a == "Terminate" else word(actions(a) + actions(b)), (e, f)))
            for a, to in ways:
                if to not in number:
                    number[to] = len(number)
                    todo.append(to)
                edges.append((number[(l, r)], a, number[to]))
            if len(number) >= bound:
                return None
        return len(number), edges

    return of_term(tree)


def actions(label):
    return [] if label == "tau" else label.split("|")


def word(parts):
    return canonical("|".join(parts)) if parts else "tau"


def under(kind, entries, label):
    """What an operator makes of a label; None: the step cannot be taken."""
    if label == "Terminate":
        return label
    parts = actions(label)
    names = sorted(a.split("(")[0] for a in parts)
    if kind == "allow":
        return label if not parts or names in [sorted(e) for e in entries] else None
    if kind == "block":
        return None if set(names) & set(entries) else label
    if kind == "hide":
        return word([a for a in parts if a.split("(")[0] not in entries])
    if kind == "rename":
        return word([dict(entries).get(a.split("(")[0], a.split("(")[0]) + a[len(a.split("(")[0]):] for a in parts])
    made = []
    for lefts, to in entries:
        for data in sorted({a[len(a.split("(")[0]):] for a in parts}):
            while all(parts.count(n + data) >= list(lefts).count(n) for n in lefts):
                for n in lefts:
                    parts.remove(n + data)
                made.append(to + data)
    return word(parts + made)


def smaller(model):
    """Models one step simpler."""
    procs, tree, family = model

    def alternatives(alts):
        for i, (summed, guard, actions, after) in enumerate(alts):
            def put(new, i=i):
                return alts[:i] + [new] + alts[i + 1:]
            yield alts[:i] + alts[i + 1:]
            if after[0] != "end":
                yield put((summed, guard, actions, ("end",)))
            if after[0] == "then":
                yield put((summed, guard, actions, after[1][3]))
                for inner in alternatives([after[1]]):
                    if inner:
                        yield put((summed, guard, actions, ("then", inner[0])))
            if guard and not summed:
                yield put((summed, None, actions, after))
            for k in range(len(actions)):
                yield put((summed, guard, actions[:k] + actions[k + 1:], after))

    def trees(t):
        if t[0] == "par":
            yield t[1]
            yield t[2]
            yield from (("par", x, t[2]) for x in trees(t[1]))
            yield from (("par", t[1], x) for x in trees(t[2]))
        elif t[0] not in ("call", "born", "client", "server", "births"):
            kind, entries, below = t
            yield below
            if len(entries) > 1:
                yield from ((kind, entries[:i] + entries[i + 1:], below) for i in range(len(entries)))
            yield from ((kind, entries, x) for x in trees(below))

    yield from ((procs, t, family) for t in trees(tree))
    for j, alts in enumerate(procs):
        yield from ((procs[:j] + [new] + procs[j + 1:], tree, family) for new in alternatives(alts))
    if family:
        kind, bodies, operator, equal = family
        if kind != "one":
            yield (procs, tree, ("one", bodies[:1], None, equal))
        for i, body in enumerate(bodies):
            for new in alternatives(body):
                if all(map(visible, new)):
                    yield (procs, tree, (kind, bodies[:i] + [new] + bodies[i + 1:], operator, equal))


FAILURES = ("different", "failed", "invalid", "inconclusive", "disputed")


def check_random(compiler, number, seed, bound, tmp):
    rng = random.Random(seed)
    models = [random_model(rng) for _ in range(number)]
    cases = [case_of(f"seed{seed}_{i}", m) for i, m in enumerate(models)]
    compare(compiler, cases, bound, tmp / "all")
    tally = {}
    for case in cases:
        tally[case.verdict] = tally.get(case.verdict, 0) + 1
    print(f"{number} random models, seed {seed}: " + ", ".join(f"{n} {v}" for v, n in sorted(tally.items())))
    reasons = {}
    for case in cases:
        if case.verdict == "refused":
            why = next((line for line in case.detail.splitlines() if "refused:" in line), case.detail[:100])
            why = why.split("refused:")[-1].strip()
            reasons[why] = reasons.get(why, 0) + 1
    for why, n in sorted(reasons.items(), key=lambda r: -r[1]):
        print(f"    refused {n}: {why}")
    failures = [(m, c) for m, c in zip(models, cases) if c.verdict in FAILURES]
    seen = set()
    deadline = time.monotonic() + 90
    for round_, (model, case) in enumerate(failures):
        # One shrunk example for each way of failing is enough to work on.
        sort = (case.verdict, case.detail[:30])
        if sort in seen or len(seen) >= 4:
            continue
        seen.add(sort)
        if case.verdict in ("disputed", "inconclusive"):
            # A smaller one would tell no more, and to look for it takes as long as each took to tell nothing.
            print(f"\n{case.name}: {case.verdict}: {case.detail[:600]}\n{case.model}")
            continue
        tries = 0
        print(f"\n{case.name}: {case.verdict}: {case.detail[:600]}\n{case.model}shrinking", flush=True)
        while tries < 60 and time.monotonic() < deadline:
            candidates = list(smaller(model))
            for i in range(0, len(candidates), 2 * JOBS):
                tries += 1
                batch = [case_of(f"s{k}", m) for k, m in enumerate(candidates[i:i + 2 * JOBS])]
                compare(compiler, batch, bound, tmp / f"shrink{round_}_{tries}")
                hit = next((k for k, c in enumerate(batch) if c.verdict == case.verdict
                            and c.detail[:6] == case.detail[:6]), None)
                if hit is not None:
                    model, case = candidates[i + hit], batch[hit]
                    break
            else:
                break
        print(f"smallest found, {case.verdict}: {case.detail[:900]}\n{case.model}", flush=True)
    return len(failures)


# ---------------------------------------------------------------- mutants
#
# Each is a file of the compiler, a text in it, and what stands there instead.

PROGRAM = "crates/rust/src/print/program/"
MUTANTS = {
    "what is hidden and can meet nobody is said once at most": (PROGRAM + "join.rs", "(self.is_idle(k, shape, f) || bag", "(f.alone.is_empty() || bag"),
    "--joint: of silent steps that are alike two of one kind are not put together": (PROGRAM + "join.rs", "take_while(|d| **d != c)", "filter(|_| true)"),
    "--joint: a silent step is added though it had to meet": (PROGRAM + "join.rs", "f.alone.iter().filter(|a| self.matters(k, shape, **a)).map(|(i, a)| (*i, *a, t))", "f.alone.iter().filter(|_| false).map(|(i, a)| (*i, *a, t))"),
    "--joint: silent steps of the parts are not put together": (PROGRAM + "join.rs", "let alts = self.quiet(k, shape, &s, false)?;", "let alts: Vec<Alt> = vec![];"),
    "who does not know a value is never told it first": (PROGRAM + "join.rs", "self.sure.dares = true;\n            let dared", "let dared"),
    "a sum on the way is cut to 64 bits": ("crates/core_lang/src/room.rs", "a.max(b) + 1,", "*a.max(b),"),
    "what a scope says besides is not hidden": (PROGRAM + "join.rs", "(bag, &self.hidden(k, shape, s.from, *n, bag))", "(bag, &BTreeSet::new())"),
    "a hidden word is looked for once only": (PROGRAM + "join.rs", "others.extend(std::iter::repeat_n(a, fits));", "let _ = fits;"),
    "where all values but a few are meant, nobody is asked": (PROGRAM + "join.rs", "later.insert(many);", "let _ = many;"),
    "a field is read of a value of another shape": ("crates/core_lang/src/walk.rs", "built(e).is_some() && !never_stops(e)", "false && !never_stops(e)"),
    "a round forgets what it held back": ("rt/src/steps.rs", "self.held |= std::mem::replace(&mut self.before, false);", "self.before = false;"),
    "a guard is dropped": (PROGRAM + "soup.rs", "guards.push(if *so { e } else { not(&e) });", "let _ = (e, so);"),
    "operators applied in the other order": (PROGRAM + "soup.rs", "for (rule, span) in rules {",
                                             "for (rule, span) in rules.into_iter().rev() {"),
    "a . b is made a|b": (
        PROGRAM + "soup.rs", "let (table, found) = steps::offers(self.core, proc);",
        """let (table, mut found) = steps::offers(self.core, proc);
        for i in 0..found.len() {
            let steps::Next::Go(k, values) = &found[i].next else { continue };
            if !values.is_empty() {
                continue;
            }
            let after: Vec<usize> = (0..found.len()).filter(|&j| found[j].at == *k && found[j].path.is_empty()).collect();
            if let [j] = after[..] {
                let next = match &found[j].next {
                    steps::Next::End => steps::Next::End,
                    steps::Next::Go(k, v) => steps::Next::Go(*k, v.clone()),
                    _ => continue,
                };
                let more = found[j].actions.clone();
                found[i].actions.extend(more);
                found[i].next = next;
            }
        }"""),
    "block lets through": (PROGRAM + "soup.rs", "Some(To::Blocked) => return Ok(None),",
                           "Some(To::Blocked) => says.push((*a, v)),"),
    "hide does not hide": (PROGRAM + "soup.rs", "Some(To::Hidden) => hidden.extend(v),",
                           "Some(To::Hidden) => says.push((*a, v)),"),
    "allow lets through": (PROGRAM + "want.rs", "if have.is_empty() || bags.contains(&have) {", "if true {"),
    "allow forgets what is hidden": (PROGRAM + "want.rs", ".filter(|_| !s.free.is_empty())", ".filter(|_| false)"),
    "a part acts alone beside a comm it must take": (PROGRAM + "want.rs", "return None;\n                }",
                                                     "continue;\n                }"),
    "comm forgets the case of unequal data": (PROGRAM + "join.rs", "Some(differ.into_iter().map(|same| self.are_not(&s.tuples, &same)).collect())", "Some(differ.into_iter().take(0).map(|same| self.are_not(&s.tuples, &same)).collect())"),
    "comm joins unequal data": (PROGRAM + "join.rs", "guards.push(equal(e, self.core.read(v, e.span)));",
                                "let _ = equal;"),
    "words count as alike when they are not": (PROGRAM + "join.rs", "(t == u || self.are_same(k, s, t, u))", "(t == u || t != u)"),
    "one more has to follow than must": (PROGRAM + "emit.rs", "a.needs - 1", "a.needs"),
    "who chooses a value forgets a condition": (PROGRAM + "join.rs", "turn != Turn::First || has(g)", "turn == Turn::Whole && has(g)"),
    "a member of another scope takes part": (PROGRAM + "emit.rs", '"m.home != h || "', '""'),
    "one process takes part twice": (PROGRAM + "emit.rs", "m.birth, {again})", "m.birth, false && {again})"),
    "who cannot go on is forgotten": (PROGRAM + "emit.rs", "self.it.homes.holds_none() && self.it.stuck == 0",
                                      "self.it.homes.holds_none()"),
    "terminated is never said": (PROGRAM + "emit.rs", "self.it.homes.holds_none() && self.it.stuck == 0", "false"),
    "an empty scope stays": ("rt/src/soup.rs", "if h.holds > 0 || k == 0 {", "if h.holds > 0 || k < u32::MAX {"),
    "an index misses its first": ("rt/src/soup.rs", "self.by.range((key.clone(), from)..=(key, u32::MAX))",
                                  "self.by.range((key.clone(), from + 1)..=(key, u32::MAX))"),
    "a round skips what is beside the last": ("rt/src/steps.rs", "Some(last) if key < *last => return false,",
                                              "Some(last) if key <= *last => return false,"),
}
WORKERS = 4


def check_mutants(names, bound, tmp):
    """Each mutant has its own copy of the compiler and of the runtime, so several are tried at once."""
    mutants = list(MUTANTS.items())
    for name, (file, old, _) in mutants:
        assert old in (ROOT / file).read_text(), f"{name}: the text to change is not in {file}"

    def work(worker):
        source = tmp / f"source{worker}"
        shutil.copytree(ROOT, source, ignore=shutil.ignore_patterns("target", "tests", "scripts"))
        target = ROOT / f"target/mutants/{worker}"
        out = []
        for name, (file, old, new) in mutants[worker::WORKERS]:
            path = source / file
            true = path.read_text()
            path.write_text(true.replace(old, new, 1))
            made = run(["cargo", "build", "--offline", "--quiet", "--bin", "compiler", "--target-dir", target],
                       600, cwd=source)
            of_runtime = made and made.returncode == 0 and file.startswith("rt/")
            if of_runtime:
                made = run(["cargo", "build", "--offline", "--quiet", "--target-dir", target / "rt"], 600,
                           cwd=source / "rt")
            path.write_text(true)
            if not made or made.returncode:
                out.append((name, None, made.stderr[-1500:] if made else "too long"))
                continue
            library = (target / "rt" if of_runtime else ROOT / "rt/target") / "debug/librt.rlib"
            cases = [c for c in kept(names) if c.name not in EXPECTED_REFUSED]
            for case in cases:
                # Without the mutation it is not the same step for step: a mutant is noticed where not even this is left.
                case.joint = name.startswith("--joint")
                case.weak = case.name in KNOWN and not case.joint
            folder = tmp / f"w{worker}_{len(out)}"
            compare(target / "debug/compiler", cases, bound, folder, library, max(1, JOBS // WORKERS))
            wrong = [c.name for c in cases if c.verdict in ("different", "failed")]
            # The compiler as it is refuses none of these, so a refusal tells the mutant too; and it is told apart.
            out.append((name, wrong or [f"{c.name}: refused" for c in cases if c.verdict == "refused"], ""))
        return out

    with ThreadPoolExecutor(WORKERS) as pool:
        results = {r[0]: r for part in pool.map(work, range(WORKERS)) for r in part}
    missed = broken = 0
    for name, _ in mutants:
        _, noticed, why = results[name]
        if noticed is None:
            broken += 1
            print(f"{name}: the mutant does not build\n{why}")
            continue
        missed += not noticed
        print(f"{name}: " + (f"noticed by {len(noticed)} ({', '.join(noticed[:4])})" if noticed else "NOT NOTICED"))
    print(f"{len(mutants)} mutants: {len(mutants) - missed - broken} noticed, {missed} not noticed, {broken} not built")
    return missed + broken


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("names", nargs="*", help="only these kept models")
    parser.add_argument("--all", action="store_true", help="refusals and known defects fail too")
    parser.add_argument("--random", type=int, metavar="N")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--mutants", action="store_true")
    parser.add_argument("--without", action="append", default=[], metavar="OPTIMISATION", help="see PROGRAM.md; refusals are then no failure")
    parser.add_argument("--max-states", type=int, default=20000)
    parser.add_argument("--keep", type=Path, help="leave the generated files in this new directory")
    parser.add_argument("--file", type=Path)
    parser.add_argument("--source-root", type=Path, help="with --file: the folder that the includes may not leave; else that of the model")
    parser.add_argument("--weak", action="store_true", help="take also what is the same only up to independent silent steps, and say which it is")
    parser.add_argument("--joint", action="store_true", help="of programs made with `--joint`, which offer silent steps together too")
    parser.add_argument("--spec", type=Path, help="with --file: the model that mCRL2 reads, where it cannot linearise FILE")
    options = parser.parse_args()
    children.end_with_us()
    sys.stdout.reconfigure(line_buffering=True)
    WITHOUT.extend(options.without)
    global WEAK, JOINED
    WEAK, JOINED = options.weak, options.joint
    with TemporaryDirectory() as temporary:
        tmp = options.keep or Path(temporary)
        tmp.mkdir(parents=True, exist_ok=True)
        tmp = tmp.resolve()
        if options.file:
            sys.exit(check_file(options.file, options.spec, options.source_root, options.max_states, tmp))
        compiler = build()
        if options.mutants:
            bad = check_mutants(options.names, options.max_states, tmp)
        elif options.random:
            bad = check_random(compiler, options.random, options.seed, options.max_states, tmp)
        else:
            bad = check_kept(compiler, options.names, options.max_states, options.all, tmp)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
