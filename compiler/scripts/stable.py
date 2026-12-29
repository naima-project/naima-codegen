"""Put a verified compiler, with the runtime of the same commit, where consumers find it.

    stable.py FOLDER [CHECK ...]

The commit that is checked out is taken as it was committed, built, and put through the checks (every accept_*.py, unless
some are named). Only then FOLDER/<commit> appears, whole, and FOLDER/stable.json is replaced in one move: who reads it finds
the earlier version or this one, and what an earlier version points to stays. A check that fails changes nothing."""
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


def main(folder, checks):
    commit = run(["git", "rev-parse", "HEAD"], cwd=ROOT, check=True, capture_output=True, text=True).stdout.strip()
    folder.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=folder) as tmp:
        tar = run(["git", "archive", "HEAD", "."], cwd=ROOT, check=True, capture_output=True).stdout
        tarfile.open(fileobj=io.BytesIO(tar)).extractall(tmp, filter="data")
        tree = Path(tmp)
        for part in (tree, tree / "rt"):
            run(["cargo", "build", "--offline", "--quiet"], cwd=part, check=True)
        run(["cargo", "build", "--offline", "--quiet", "--release"], cwd=tree, check=True)
        scripts = [tree / "scripts" / f"{c}.py" for c in checks] or sorted((tree / "scripts").glob("accept_*.py"))
        with ThreadPoolExecutor(3) as pool:
            ran = list(pool.map(lambda s: (s.stem, run([sys.executable, s], capture_output=True, text=True, timeout=600)), scripts))
        for name, r in ran:
            print(f"{name}: {'ok' if r.returncode == 0 else 'FAILED'}: {(r.stdout.strip().splitlines() or [''])[-1]}")
            if r.returncode:
                sys.exit(r.stderr[-2000:])
        place = folder / commit[:12]
        ready = tree / "ready"
        (ready / "bin").mkdir(parents=True)
        shutil.copy2(tree / "target/release" / EXE, ready / "bin" / EXE)
        shutil.copytree(tree / "rt", ready / "rt", ignore=shutil.ignore_patterns("target"))
        for name in ("PROGRAM.md", "WIT.md", "manifest.schema.json"):
            shutil.copy2(tree / name, ready / name)
        if not place.exists():
            ready.rename(place)
        told = {
            "commit": commit,
            "abi": 1,
            "compiler": f"{place.name}/bin/{EXE}",
            "compiler_sha256": hashlib.sha256((place / "bin" / EXE).read_bytes()).hexdigest(),
            "rt": f"{place.name}/rt",
            "checks": {name: r.stdout.strip().splitlines()[-1] for name, r in ran},
        }
        new = tree / "stable.json"
        new.write_text(json.dumps(told, indent=1) + "\n")
        os.replace(new, folder / "stable.json")
    print(f"stable: {folder / 'stable.json'} is {commit[:12]}")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    main(Path(sys.argv[1]).resolve(), sys.argv[2:])
