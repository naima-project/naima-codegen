"""Black-box native composition checks. No application, network or external packages."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SENSOR = """act emit, log, display, sample, logged, shown: Nat;
proc Source = emit(7) . Source;
     Journal = sum n: Nat . log(n) . logged(n) . Journal;
     Panel = sum n: Nat . display(n) . shown(n) . Panel;
init allow({sample, logged, shown},
       comm({emit | log | display -> sample},
         Source || Journal || Panel));
"""
FAMILY = """act birth, ack: Nat;
proc F = sum n:Nat . birth(n) . (Child(n) || F);
Child(n:Nat) = ack(n) . delta;
init allow({birth,ack|ack}, F);"""


def main(tmp):
    for folder in [ROOT, ROOT / "rt"]:
        run(["cargo", "build", "--offline", "--quiet", "--target-dir", folder / "target"],
            cwd=folder, check=True)
    compiler = ROOT / "target/debug/compiler"
    modules, bodies = [], []

    def generate(name, model, *flags, files=None, refuse=False):
        folder = tmp / name
        folder.mkdir(exist_ok=True)
        for file, text in {**(files or {}), "main.mcrl2": model}.items():
            path = folder / file
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        result = run([compiler, "rust", "--program", *flags, "main.mcrl2", "."],
                     cwd=folder, capture_output=True, text=True)
        output = folder / "program.rs"
        if refuse:
            assert result.returncode > 0 and not output.exists(), name
            assert "panicked" not in result.stderr, result.stderr
            return result.stdout + result.stderr
        else:
            assert result.returncode == 0, (name, result.stderr, result.stdout)
            return output.read_bytes()

    def case(name, model, body, *flags, **kwargs):
        code = generate(name, model, *flags, **kwargs)
        modules.append(f'#[path="{name}/program.rs"] mod {name};')
        bodies.append("{ use " + name + "::*; let mut s = State::initial().unwrap();\n" + body + "\n}")
        return code

    case("sensor", SENSOR, """
        for log_first in [true,false] {
            let mut count = 0;
            assert!(!s.select(|l,at| {
                assert_eq!(l, [Action::sample(7)]);
                assert_eq!(at.len(),3);
                count += 1; false
            }).unwrap());
            assert_eq!(count,1);
            assert!(s.select(|_,_|true).unwrap());
            let mut choices = Vec::new();
            s.select(|l,_| { choices.push(l[0].clone()); false }).unwrap();
            assert_eq!(choices.len(),2);
            let mut pair = [Action::logged(7),Action::shown(7)];
            if !log_first { pair.reverse(); }
            for a in pair {
                assert!(choices.contains(&a));
                assert!(s.select(|l,_|l == [a.clone()]).unwrap());
            }
        }
    """)
    case("conflict", SENSOR.replace("sum n: Nat . display(n) . shown(n)", "display(8) . shown(8)"),
         "assert!(!s.select(|_,_|true).unwrap());")
    case("pair", FAMILY, """
        use rt::process::{Rotation,Progress};
        let mut r = Rotation::default();
        for _ in 0..2 {
            assert_eq!(r.advance(&mut s,Some(&Action::birth(8)), |_|{}).unwrap(),Progress::Received);
        }
        assert_eq!(r.advance(&mut s,None,|l|assert_eq!(l,[Action::ack(8),Action::ack(8)])).unwrap(),
                   Progress::Internal);
        assert_eq!(r.advance(&mut s,None,|_|panic!()).unwrap(),Progress::Waiting);
    """, "--input", "birth")
    case("independent", "act a:Nat; proc P(n:Nat)=a(n).P(n+1); init P(1)||P(3);", """
        assert!(s.select(|l,_|matches!(l,[Action::a(1)])).unwrap());
        assert!(s.select(|l,_|matches!(l,[Action::a(2),Action::a(3)])).unwrap());
    """)
    case("hidden", "act a,b; init block({b},hide({b},rename({a->b},a)));",
         "assert!(s.select(|l,_|l.is_empty()).unwrap()); assert!(s.terminated());")
    case("stopped", "act a; init hide({a},block({a},a));",
         "assert!(!s.select(|_,_|true).unwrap()); assert!(!s.terminated());")
    case("mismatch", "act l,r,c:Nat; init comm({l|r->c},l(2)||r(3));", """
        let mut count=0;
        s.select(|l,_| { assert!(!l.contains(&Action::c(2))); count+=1; false }).unwrap();
        assert_eq!(count,3);
    """)
    case("repeated", "act a,b,c:Nat; init comm({a|b->c},a(1)|a(2)|b(2)|b(1));", """
        let mut count=0;
        s.select(|l,_| { assert_eq!(l,[Action::c(1),Action::c(2)]); count+=1; false }).unwrap();
        assert_eq!(count,1);
    """)
    case("rollback", """act a,b,c:Nat;
        proc P(n:Nat)=a(n).P(n div Nat2Pos(n));
             Q(n:Nat)=b(n).Q(n+1);
        init allow({c},comm({a|b->c},Q(0)||P(0)));""", """
        assert!(!s.select(|_,_|false).unwrap());
        for _ in 0..2 {
            assert!(s.select(|l,_|matches!(l,[Action::c(0)])).is_err());
        }
    """)
    case("finite", "act a:Bool; init sum b:Bool . a(b);", """
        let mut labels=Vec::new();
        s.select(|l,_| {labels.push(l[0].clone());false}).unwrap();
        labels.sort();
        assert_eq!(labels,[Action::a(false),Action::a(true)]);
    """)
    includes = "%include sub/a\n%include sub/b\ninit a.b;"
    files = {"sub/a": "%include b\nact a;\n", "sub/b": "act b;\n"}
    code = case("imports", includes, """
        assert!(s.select(|l,_|matches!(l,[Action::a])).unwrap());
        assert!(!s.terminated());
        assert!(s.select(|l,_|matches!(l,[Action::b])).unwrap());
        assert!(s.terminated());
    """, files=files)
    assert code == generate("repeat", includes, files=files)
    diagnostic = generate("position", "act a;\n%include more\ninit absent;", files={"more": "act b;\n"}, refuse=True)
    assert "main.mcrl2:3:" in diagnostic, diagnostic
    case("inline", "act a,b;\ninit\n%include part\n.b;",
         "assert!(s.select(|l,_|matches!(l,[Action::a])).unwrap());", files={"part": "a"})
    generate("cycle", "%include main.mcrl2\ninit delta;", refuse=True)
    generate("escape", "%include ../imports/sub/a\ninit a;", refuse=True)
    # The answer would end the choice between P and the other word.
    generate("choosing", "act see, go: Nat; proc P(a: Nat) = see(a) . P(a) + go(a) . P(a + 1); R(a: Nat) = P(a) + go(7) . R(a); init allow({see, go}, go(0) . R(0));", "--ask", "see", refuse=True)
    generate("infinite", "act a:Nat; init sum n:Nat . a(n);", refuse=True)
    src = "\n".join(modules + ["fn main(){"] + bodies + ["}"])
    (tmp / "main.rs").write_text(src)
    run(["rustc", "--edition=2021", "--extern", f"rt={ROOT}/rt/target/debug/librt.rlib",
         "main.rs", "-o", "check"], cwd=tmp, check=True)
    run([tmp / "check"], check=True)
    print(f"{len(bodies)} executable models, reproducibility and rejection checks passed")


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        main(Path(directory))
