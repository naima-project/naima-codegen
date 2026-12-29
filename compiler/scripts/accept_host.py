"""The loop of a composed program: its tests, its build for the browser, and its model with what the model must satisfy."""
from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory

RT = Path(__file__).resolve().parents[1] / "rt"
FORMULAS = ["heard", "effect", "once", "order"]
# The mutant begins again from the first source each time instead of going by age.
SOUND, MUTANT = "chosen(q) = first(current(q));", "chosen(q) = byplace(q);"
TOOLS = ["mcrl22lps", "lps2pbes", "pbes2bool"]


def holds(tmp, lps, formula):
    pbes = tmp / f"{formula}.pbes"
    run(["lps2pbes", "-f", RT / "model" / f"{formula}.mcf", lps, pbes], check=True, timeout=60)
    answer = run(["pbes2bool", pbes], check=True, capture_output=True, text=True, timeout=60).stdout.strip()
    assert answer in ("true", "false"), answer
    return answer == "true"


def linear(tmp, name, text):
    (tmp / f"{name}.mcrl2").write_text(text)
    run(["mcrl22lps", tmp / f"{name}.mcrl2", tmp / f"{name}.lps"], check=True, timeout=60)
    return tmp / f"{name}.lps"


def main(tmp):
    run(["cargo", "test", "--offline", "--quiet"], cwd=RT, check=True)
    run(["cargo", "build", "--offline", "--quiet", "--target", "wasm32-unknown-unknown"], cwd=RT, check=True)
    missing = [tool for tool in TOOLS if not which(tool)]
    if missing:
        print(f"accept_host: model NOT checked, mCRL2 is missing ({', '.join(missing)})")
        return
    model = (RT / "model/host.mcrl2").read_text()
    assert model.count(SOUND) == 1
    sound = linear(tmp, "host", model)
    for formula in FORMULAS:
        assert holds(tmp, sound, formula), formula
    assert not holds(tmp, linear(tmp, "mutant", model.replace(SOUND, MUTANT)), "heard"), "the mutant passes"
    print("accept_host: tests, wasm build, model and mutant passed")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        main(Path(folder))
