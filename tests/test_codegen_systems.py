"""The systems the checks of §3.9 run on (naima_codegen/systems.py, docs/spec.md §3.9.7,
§3.17) linearise whatever the environment names its actions and the id sorts their
constructors: three defects found on 11 Dec 2026, when the probe systems of fourteen
models of a project did not parse, so their checks had never run.

- the environment names the result of `c_x | e_x` otherwise than `x` (as `x_`): the
  probe system allowed `x|probe_refused`, an undefined action, and probe.mcf read `x`;
- two id sorts with one first letter (Prv, Per) both got the constants P0, P1, ...;
- an environment parameter named as an id sort's constructor (`ins` with
  `sort Ins = struct ins(ix: Nat)`) clashed with the map the constructor becomes;
- an input the environment never synchronises (no `c_x | e_x` in its comm) was
  probed as `x|probe_refused`, an undefined action.
An environment naming an event with a reserved word (`-> end`) is refused (G6).
"""

import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LOCKBUG = ROOT / "tests" / "fixtures" / "lockbug"
sys.path.insert(0, str(ROOT))

from naima_codegen import cli, systems  # noqa: E402
from naima_codegen.toolchain import Toolchain  # noqa: E402

PIN = "202607.0"


def _linearises(test, text: str, d: Path, name: str) -> Path:
    src, lps = d / (name + ".mcrl2"), d / (name + ".lps")
    src.write_text(text, encoding="utf-8")
    p = subprocess.run(["mcrl22lps", str(src), str(lps)], capture_output=True, text=True)
    test.assertEqual(p.returncode, 0, "%s does not linearise: %s" % (name, p.stderr.strip()[:400]))
    return lps


class CommNames(unittest.TestCase):
    def test_the_environment_s_names(self):
        env = "comm({ c_pick | e_pick -> pick,\n c_ask | e_ask -> ask_, c_end|e_end->end_x })"
        self.assertEqual(systems.comm_names(env), {"pick": "pick", "ask": "ask_", "end": "end_x"})

    def test_two_sorts_with_one_first_letter_get_their_names(self):
        ids = systems.IdBounds(["Hub", "Prv", "Per"], {"Hub": {"bound": 1}, "Prv": {"bound": 1}, "Per": {"bound": 1}})
        self.assertEqual([p for _, p, _, _ in ids.sorts], ["H", "Prv", "Per"])
        given = systems.IdBounds(["Prv", "Per"], {"Per": {"prefix": "Q"}})
        self.assertEqual([p for _, p, _, _ in given.sorts], ["P", "Q"])


_CORE = """sort Prv = struct prv(pn: Nat);
sort Per = struct per(ix: Nat);
act  c_go: Prv # Per;
proc Core(n: Nat) =
    sum p: Prv, q: Per . (n < 1 && ix(q) == 0) -> c_go(p, q) . Core(n = n + 1)
  + delta;
"""

_ENV = """act e_go, go_: Prv # Per;
map I_k: Inst -> Nat;
proc Env(per: Inst, ix: Nat) =
    sum p: Prv, q: Per . (I_k(per) > ix) -> e_go(p, q) . Env()
  + (I_k(per) > 5) -> e_go(prv(0), per(0)) . Env();
proc CoreStart = Core(0);
act c_pick, e_pick, pick: Inst;
proc CoreSel = sum i: Inst . c_pick(i) . CoreStart;
     EnvSel = sum i: Inst . e_pick(i) . Env(i, 0);
     System =
  allow({ pick, go_
%@obs-allow
        },
  comm({ c_pick | e_pick -> pick,
         c_go | e_go -> go_ },
    CoreSel || EnvSel));
"""

_INSTANCE = "% @prvs 2\n% @pers 1\neqn I_k(@I) = 1;\n"


class Systems(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if Toolchain().version() != PIN:
            raise unittest.SkipTest("the pinned mCRL2 toolset %s is not installed" % PIN)

    def test_clashing_sorts_and_names_linearise(self):
        text = systems.assemble(_CORE, _ENV, [("one", _INSTANCE)], systems.IdBounds(["Prv", "Per"]))
        self.assertIn("sort Prv = struct Prv0 | Prv1;", text)
        self.assertIn("sort Per = struct Per0;", text)
        self.assertIn("proc Env(per: Inst, ix: Nat)", text)  # the environment's own names are kept
        with tempfile.TemporaryDirectory() as d:
            _linearises(self, text, Path(d), "one")

    def _lockbug(self, d: str, edit) -> Path:
        root = Path(d)
        shutil.copytree(LOCKBUG / "model", root / "model")
        shutil.copyfile(LOCKBUG / "codegen.toml", root / "codegen.toml")
        env = root / "model" / "env.mcrl2"
        env.write_text(edit(env.read_text(encoding="utf-8")), encoding="utf-8")
        return root

    def _systems_and_probe_mcf_hold_up(self, root: Path) -> Path:
        self.assertEqual(cli.main(["generate", "--project", str(root)]), 0)
        gen = root / "generated" / "model"
        for kind in ("model", "refined", "probe"):
            lps = _linearises(self, (gen / "systems" / ("small-%s.mcrl2" % kind)).read_text(encoding="utf-8"), root, kind)
        p = subprocess.run(["lps2pbes", "-f", str(gen / "probe.mcf"), str(lps), str(root / "probe.pbes")],
                           capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, "probe.mcf does not type-check on the probe system: " + p.stderr[:400])
        return gen

    def test_a_probe_system_with_renamed_events_linearises_and_probe_mcf_reads_it(self):
        def edit(t):
            for x in ("ask", "release", "grant"):
                t = t.replace("-> %s," % x, "-> %s_," % x).replace("-> %s }" % x, "-> %s_ }" % x)
            t = t.replace("ask, release, grant: Client;", "ask_, release_, grant_: Client;")
            return t.replace("allow({ pick, ask, release, grant", "allow({ pick, ask_, release_, grant_")

        with tempfile.TemporaryDirectory(prefix="naima-codegen-renamed-") as d:
            root = self._lockbug(d, edit)
            gen = self._systems_and_probe_mcf_hold_up(root)
            self.assertIn("ask_(x0)|probe_refused", (gen / "probe.mcf").read_text(encoding="utf-8"))
            from naima_codegen.checks import output_labels
            from naima_codegen.project import load

            self.assertEqual(output_labels(load(root)), {"grant_"})  # §3.9.5 reads the outputs under these names

    def test_an_event_the_environment_never_sends_is_not_probed(self):
        def edit(t):
            return t.replace("         c_release | e_release -> release,\n", "").replace("pick, ask, release, grant", "pick, ask, grant")

        with tempfile.TemporaryDirectory(prefix="naima-codegen-unsent-") as d:
            gen = self._systems_and_probe_mcf_hold_up(self._lockbug(d, edit))
            self.assertNotIn("release", (gen / "probe.mcf").read_text(encoding="utf-8").split("Non-blocking", 1)[1])

    def test_an_environment_without_corestart_is_refused(self):
        with tempfile.TemporaryDirectory(prefix="naima-codegen-nostart-") as d:
            root = self._lockbug(d, lambda t: t.replace("proc CoreStart =\n  Core(lambda c: Client . IDLE, [], true);\n", ""))
            self.assertNotEqual(cli.main(["generate", "--project", str(root)]), 0)

    def test_an_event_named_with_a_reserved_word_is_refused(self):
        def edit(t):
            return t.replace("-> grant }", "-> end }").replace("ask, release, grant: Client;", "ask, release, end: Client;")

        with tempfile.TemporaryDirectory(prefix="naima-codegen-reserved-") as d:
            root = self._lockbug(d, edit)
            self.assertNotEqual(cli.main(["generate", "--project", str(root)]), 0)


if __name__ == "__main__":
    unittest.main()
