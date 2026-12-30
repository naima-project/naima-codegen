"""The command line, `naima-codegen` (docs/spec.md §3.6.9).

    naima-codegen generate [--check | --front-end] [--project DIR]
    naima-codegen check-refinement [--properties | --no-model] [--project DIR] [group...]
    naima-codegen check-program [--against SPEC] [--source-root DIR] [--max-states N] [--weak] [--joint] MODEL

generate: linearise the model with the pinned toolset, refuse what is outside
the accepted subset listing every refusal with its code, then write the code of
each backend the project chooses (Rust, Python, TypeScript) and the
refinement's systems under the generated directory (§3.1.2). --check regenerates and compares with what is there
(§3.15.3); --front-end only judges the model (§3.1-§3.6, §3.14.1).

check-refinement: the checks that the refinement stays inside the model
(§3.9), on the systems `generate` wrote under <generated>/model/systems. For
each group (default: every group), linearise and explore the three systems
(mcrl22lps, lps2lts), then on their finite state spaces:

- §3.9.2 trace inclusion: ltscompare --preorder=weak-trace-ac refined model, the
  observers' labels hidden as tau (the weak preorder ignores their steps) (--no-model skips it: the model system, Core
  without the step structure, can be too large to explore);
- §3.9.3 non-blocking: no state of the probe system with both a probe_enabled
  and a probe_quiet transition; the states where a deferred summand is deferred
  are counted and reported;
- §3.9.5 every step ends: no cycle of output transitions in the refined system;
- §3.9.6 one summand per label: no probe_ambiguous transition, no input taken
  with probe_ambiguous_in;
- §3.9.7 receptive: no input taken with probe_refused;
- the observers (o_*) of the model's observers.mcrl2 never fire on the refined system.

With --properties it runs §3.9.4 instead (lps2pbes, pbessolve): every property
item under [project] properties whose model is <model>/systems/<group>.mcrl2,
on the group's refined system. Prints one line per check; exit status 1 when
any fails. Long on large models: run detached with a log.

check-program: compile MODEL, a whole mCRL2 program, with the compiler of compiler/
(compiler/PROGRAM.md), walk every state that the compiled program reaches, and compare its
steps with those that mCRL2 gives (lps2lts, ltscompare). SPEC is what mCRL2 reads instead,
where it cannot linearise MODEL: a program that creates processes, written with all of them
there from the start. Both are read, with their includes, as the compiler reads them: from
DIR, or else from the folder of each. The first line of output is `<file>: <verdict>`. Exit
status 0 when it is `same` (strongly bisimilar), 1 when it is `different`, 2 when nothing can be told:
`refused`, `inconclusive` (more than N states, too long), `disputed` (mCRL2 asked in another way
gives the steps of the program, asked as usual it does not), `invalid`, `failed` (a tool).
--weak asks whether they are the same up to independent silent steps: then `weakly same`, which is
not `same`, exits 0 too. --joint makes the program with `--joint`, which offers silent steps together
with others too, and says so after the verdict. Needs cargo.

The project is the directory DIR (default: the current directory); its
codegen.toml says where the model and the outputs are (§3.6.9).
"""

from __future__ import annotations

import sys
import tempfile
import tomllib
from pathlib import Path

from .errors import GeneratorError

USAGE = """usage: naima-codegen generate [--check | --front-end] [--project DIR]
       naima-codegen check-refinement [--properties | --no-model] [--project DIR] [group...]
       naima-codegen check-program [--against SPEC] [--source-root DIR] [--max-states N] [--weak] [--joint] MODEL"""


def _project_arg(argv: list) -> tuple[Path, list] | None:
    out, root, k = [], Path("."), 0
    while k < len(argv):
        a = argv[k]
        if a == "--project":
            if k + 1 >= len(argv):
                return None
            root, k = Path(argv[k + 1]), k + 2
            continue
        if a.startswith("--project="):
            root = Path(a.split("=", 1)[1])
        else:
            out.append(a)
        k += 1
    return root, out


def _refused(cmd: str, e: GeneratorError) -> int:
    print("naima-codegen %s: refused, %d problems" % (cmd, len(e.diagnostics)), file=sys.stderr)
    for d in e.diagnostics:
        print(d, file=sys.stderr)
    return 1


def generate(root: Path, argv: list) -> int:
    from . import outputs
    from .frontend import run
    from .project import load
    from .toolchain import Toolchain

    if argv not in ([], ["--check"], ["--front-end"]):
        print(USAGE, file=sys.stderr)
        return 2
    try:
        proj = load(root)
        model = run(proj)
        if argv == ["--front-end"]:
            lps = model.lps
            print("naima-codegen generate: accepted: %d parameters, %d summands (%d input, %d output), %d user maps"
                  % (len(lps.params), len(lps.summands), sum(1 for k in model.summand_kind.values() if k == "input"),
                     sum(1 for k in model.summand_kind.values() if k == "output"), len(model.user_maps)))
            return 0
        files = outputs.build(proj, model, Toolchain().version())
    except GeneratorError as e:
        return _refused("generate", e)
    if argv == ["--check"]:
        d = outputs.diff(proj, files)
        if d:
            print("naima-codegen generate --check: %s; run naima-codegen generate" % d, file=sys.stderr)
            return 1
        print("naima-codegen generate --check: %s/ is up to date" % proj.generated)
        return 0
    outputs.write(proj, files)
    print("naima-codegen generate: wrote %d files under %s/" % (len(files), proj.generated))
    return 0


def check_refinement(root: Path, argv: list) -> int:
    from .checks import check, verify_properties
    from .project import load

    if any(a.startswith("-") and a not in ("--properties", "--no-model") for a in argv):
        print(USAGE, file=sys.stderr)
        return 2
    try:
        proj = load(root)
    except GeneratorError as e:
        return _refused("check-refinement", e)
    sysdir = proj.gen_dir / "model" / "systems"
    props = "--properties" in argv
    model = "--no-model" not in argv
    argv = [a for a in argv if a not in ("--properties", "--no-model")]
    groups = argv or sorted({p.name.rsplit("-", 1)[0] for p in sysdir.glob("*-probe.mcrl2")})
    if not groups:
        print("check-refinement: no systems under %s; run naima-codegen generate" % sysdir, flush=True)
        return 1
    ok = True
    with tempfile.TemporaryDirectory(prefix="naima-refinement-") as d:
        for g in groups:
            try:
                say = lambda *a: print(*a, flush=True)  # noqa: E731
                ok &= verify_properties(proj, g, Path(d), say) if props else check(proj, g, Path(d), say, model)
            except RuntimeError as e:
                print("%s: %s" % (g, e), flush=True)
                ok = False
    print("check-refinement: %s" % ("every check holds" if ok else "FAILED"))
    return 0 if ok else 1


def check_program(argv: list) -> int:
    import shutil
    import subprocess

    asked = [flag for flag in ("--weak", "--joint") if flag in argv]
    argv = [a for a in argv if a not in asked]
    options, files, k = {"--against": None, "--source-root": None, "--max-states": "20000"}, [], 0
    while k < len(argv):
        name, eq, value = argv[k].partition("=")
        if name in options:
            if not eq:
                k += 1
                value = argv[k] if k < len(argv) else ""
            options[name] = value
        else:
            files.append(argv[k])
        k += 1
    if len(files) != 1 or files[0].startswith("-") or "" in options.values() or not options["--max-states"].isdigit():
        print(USAGE, file=sys.stderr)
        return 2
    missing = [t for t in ("cargo", "mcrl22lps", "lps2lts", "ltscompare") if shutil.which(t) is None]
    absent = [f for f in (files[0], options["--against"]) if f is not None and not Path(f).is_file()]
    if options["--source-root"] is not None and not Path(options["--source-root"]).is_dir():
        absent.append(options["--source-root"])
    if missing or absent:
        said = ["%s is not on PATH" % t for t in missing] + ["%s is not there" % f for f in absent]
        print("naima-codegen check-program: " + "; ".join(said), file=sys.stderr)
        return 2
    script = Path(__file__).resolve().parent.parent / "compiler" / "scripts" / "program_against_mcrl2.py"
    more = [w for flag, name in (("--spec", "--against"), ("--source-root", "--source-root")) if options[name] for w in (flag, options[name])]
    command = [sys.executable, "-B", "-X", "utf8", str(script), "--max-states", options["--max-states"], "--file", files[0], *more, *asked]
    code = subprocess.run(command).returncode
    return code if code in (0, 1) else 2  # one that was ended by a signal has told nothing


def _version() -> str:
    """`naima-codegen <version>`, and the commit of the git checkout it runs from when it is one."""
    import subprocess

    here = Path(__file__).resolve().parent.parent
    version = tomllib.loads((here / "pyproject.toml").read_text(encoding="utf-8"))["project"]["version"]
    try:
        head = subprocess.run(
            ["git", "-C", str(here), "rev-parse", "HEAD"], capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=10
        ).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        head = ""
    return f"naima-codegen {version} ({head})" if len(head) == 40 else f"naima-codegen {version}"


def main(argv: list | None = None) -> int:
    argv = sys.argv[1:] if argv is None else argv
    for stream in (sys.stdout, sys.stderr):  # UTF-8 whatever the locale: the check lines hold §
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8")
    if argv[:1] in (["-h"], ["--help"]):
        print(__doc__.strip())
        return 0
    if argv[:1] == ["--version"]:
        print(_version())
        return 0
    if argv[:1] == ["check-program"]:
        return check_program(argv[1:])
    parsed = _project_arg(argv[1:]) if argv else None
    if parsed is None or argv[0] not in ("generate", "check-refinement"):
        print(USAGE, file=sys.stderr)
        return 2
    root, rest = parsed
    return generate(root, rest) if argv[0] == "generate" else check_refinement(root, rest)
