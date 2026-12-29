"""Which compiler the checks run: the one that COMPILER_UNDER_TEST names, for example one that is about to be delivered, or
else that of this tree, built now. The runtime is that of this tree."""
import os
from pathlib import Path
from subprocess import run

ROOT = Path(__file__).resolve().parents[1]


def cargo_build(folder, *flags):
    run(["cargo", "build", "--offline", "--quiet", "--target-dir", folder / "target", *flags], cwd=folder, check=True)


def compiler(release=False):
    given = os.environ.get("COMPILER_UNDER_TEST")
    if not given:
        cargo_build(ROOT, *(["--release"] if release else []))
        return ROOT / "target" / ("release" if release else "debug") / ("compiler.exe" if os.name == "nt" else "compiler")
    path = Path(given).resolve(strict=True)
    # Who delivers it wants to know that it was run.
    if told := os.environ.get("COMPILER_UNDER_TEST_USED"):
        with open(told, "a", encoding="utf-8") as out:
            out.write(f"{path}\n")
    return path
