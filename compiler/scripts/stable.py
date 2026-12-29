"""Put a verified compiler, with the runtime of the same commit, where consumers find it.

    stable.py FOLDER [CHECK ...]

The commit that is checked out is taken as it was committed and built. What consumers will get is put together first, and it
is that which goes through the checks (every accept_*.py, unless some are named): its own release binary, by
COMPILER_UNDER_TEST, and its own copy of the runtime. Only then FOLDER/<commit> appears, whole, and FOLDER/stable.json is
replaced in one move: who reads it finds the earlier version or this one, and what an earlier version points to stays.

Where FOLDER/<commit> is there already, it is not made again, for somebody may be using it: it is itself compared with the
commit and put through the checks, as it is there. A check that fails, or a file that is not what it must be, changes nothing."""
import hashlib
import io
import json
import os
import shutil
import sys
import tarfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
EXE = "compiler.exe" if os.name == "nt" else "compiler"
PAPERS = ("PROGRAM.md", "WIT.md", "manifest.schema.json")


def digests(folder):
    """Of each file its hash; what cargo builds is not looked at."""
    files = (p for p in sorted(folder.rglob("*")) if not p.is_dir() and "target" not in p.relative_to(folder).parts)
    return {p.relative_to(folder).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}


def one(files):
    return hashlib.sha256("".join(f"{sha}  {name}\n" for name, sha in sorted(files.items())).encode()).hexdigest()


def differing(have, want):
    return sorted(n for n in have.keys() | want.keys() if have.get(n) != want.get(n))


def main(folder, checks):
    commit = run(["git", "rev-parse", "HEAD"], cwd=ROOT, check=True, capture_output=True, text=True).stdout.strip()
    folder.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=folder) as tmp:
        tar = run(["git", "archive", "HEAD", "."], cwd=ROOT, check=True, capture_output=True).stdout
        tree = Path(tmp) / "tree"
        tarfile.open(fileobj=io.BytesIO(tar)).extractall(tree, filter="data")
        committed = {f"rt/{n}": sha for n, sha in digests(tree / "rt").items()} | {n: digests(tree)[n] for n in PAPERS}
        run(["cargo", "build", "--offline", "--quiet", "--release"], cwd=tree, check=True)
        ready = Path(tmp) / "ready"
        (ready / "bin").mkdir(parents=True)
        shutil.copy2(tree / "target/release" / EXE, ready / "bin" / EXE)
        shutil.copytree(tree / "rt", ready / "rt", ignore=shutil.ignore_patterns("target"))
        for name in PAPERS:
            shutil.copy2(tree / name, ready / name)

        place = folder / commit[:12]
        there = place.exists()
        delivered = place if there else ready
        files = digests(delivered)
        wrong = differing({n: sha for n, sha in files.items() if n != f"bin/{EXE}"}, committed)
        if f"bin/{EXE}" not in files or wrong:
            sys.exit(f"{delivered} is not what commit {commit[:12]} holds: {', '.join(wrong[:9]) or f'no bin/{EXE}'}. Nothing was changed.")
        said = folder / "stable.json"
        before = json.loads(said.read_text(encoding="utf-8")) if said.exists() else {}
        if there and before.get("commit") == commit and before.get("compiler_sha256") != files[f"bin/{EXE}"]:
            sys.exit(f"{place / 'bin' / EXE} is not the one that {said} tells of. Nothing was changed.")

        # The checks run where the runtime is the delivered one, and run the delivered binary.
        shutil.rmtree(tree / "rt")
        shutil.copytree(delivered / "rt", tree / "rt", ignore=shutil.ignore_patterns("target"))
        binary, used = (delivered / "bin" / EXE).resolve(), Path(tmp) / "used"
        env = {**os.environ, "COMPILER_UNDER_TEST": str(binary), "COMPILER_UNDER_TEST_USED": str(used)}
        run(["cargo", "build", "--offline", "--quiet"], cwd=tree / "rt", check=True)
        scripts = [tree / "scripts" / f"{c}.py" for c in checks] or sorted((tree / "scripts").glob("accept_*.py"))
        with ThreadPoolExecutor(3) as pool:
            ran = list(pool.map(lambda s: (s.stem, run([sys.executable, "-B", s], capture_output=True, text=True, timeout=600, env=env)), scripts))
        for name, r in ran:
            print(f"{name}: {'ok' if r.returncode == 0 else 'FAILED'}: {(r.stdout.strip().splitlines() or [''])[-1]}")
        for name, r in ran:
            if r.returncode:
                sys.exit(f"{name} failed. Nothing was changed.\n{r.stderr[-2000:]}")
        if not used.exists() or set(used.read_text(encoding="utf-8").split("\n")) != {str(binary), ""}:
            sys.exit("no check ran the binary that is delivered. Nothing was changed.")
        if not there:
            ready.rename(place)
        if changed := differing(digests(place), files):
            sys.exit(f"{place} changed while it was checked: {', '.join(changed[:9])}. {said} was not changed.")
        told = {
            "commit": commit,
            "abi": 1,
            "compiler": f"{place.name}/bin/{EXE}",
            "compiler_sha256": files[f"bin/{EXE}"],
            "rt": f"{place.name}/rt",
            # Of the lines `<sha256>  <path from rt>`, in the order of the paths, `target` left out.
            "rt_sha256": one({n[3:]: sha for n, sha in files.items() if n.startswith("rt/")}),
            "checks": {name: (r.stdout.strip().splitlines() or [""])[-1] for name, r in ran},
        }
        new = Path(tmp) / "stable.json"
        new.write_text(json.dumps(told, indent=1) + "\n", encoding="utf-8")
        os.replace(new, said)
    print(f"stable: {said} is {commit[:12]}")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    main(Path(sys.argv[1]).resolve(), sys.argv[2:])
