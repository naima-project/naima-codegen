//! Names, sorts, CORE and its interpreter. That the interpreter says what mCRL2 says is asked by
//! `scripts/walk_against_mcrl2.py` of these same cases; here, without the tools, that each does what its first line says.
use core_lang::tree::Core;
use text::with_stack;
use meaning::machine::{Heard, Running};
use meaning::value::{Int, Value, show};
use meaning::walk::{walk, words};
use types::world::{load, Model, With};
use std::path::{Path, PathBuf};

fn here(p: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests").join(p)
}

/// A model written in the test, as if it were a file.
fn model<T>(text: &str, go: impl FnOnce(&Model) -> T) -> T {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let f = std::env::temp_dir().join(format!("compiler-core-{}-{n}.mcrl2", std::process::id()));
    std::fs::write(&f, text).unwrap();
    let w = load(&f, With::Bounds, None).unwrap();
    std::fs::remove_file(&f).unwrap();
    go(&w)
}

fn said(w: &Model) -> String {
    w.messages.iter().map(|m| m.show(&w.source).to_string()).collect()
}

fn cases(f: &str) -> Vec<(String, String)> {
    let text = std::fs::read_to_string(here(f)).unwrap();
    text.split("---\n").map(|c| (c.lines().next().unwrap_or("").to_string(), c.to_string())).collect()
}

fn good() -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(here("core")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "mcrl2")).collect();
    v.sort();
    v.push(here("role"));
    v
}

#[test]
fn each_construct_has_a_case_that_is_walked_to_its_end() {
    with_stack(|| {
        let mut all = String::new();
        for p in good() {
            let w = load(&p, With::Bounds, None).unwrap();
            assert!(w.messages.is_empty(), "{}", said(&w));
            let once = |c: &Core| walk(c, None).map(|r| (r.stops.is_empty(), r.aut(c))).unwrap();
            let (ends, aut) = once(&w.core);
            assert!(ends, "{} stops", p.display());
            assert_eq!(aut, once(&load(&p, With::Bounds, None).unwrap().core).1, "{}: the same bytes twice", p.display());
            all += &format!("{:?}", w.core);
        }
        // What CORE is made of, by the names of `core::tree`. The table in CORE.md has the same.
        let terms = "Var Bool Num List Set Con Field Made Call Op Cast If Let Some Such Map At Put";
        let ops = "Equal Less AtMost Not And Or Add Take Times Div Mod Max Min Size In Union Minus Meet First Last Join Head Tail End Front Nth Pick";
        let patterns = "Var Is Con First";
        let processes = "Stop Word Call Then Choice Sum If Both Under";
        let rules = "Block Hide Allow Rename Comm";
        let told = "Fact Ignored";
        let mut missing = vec![];
        let mut need = |before: &str, names: &str, after: &str| missing.extend(names.split(' ').map(|n| format!("{before}{n}{after}")).filter(|n| !all.contains(n)));
        need("kind: ", terms, "(");
        need("kind: Op(", ops, ",");
        need("[", patterns, "(");
        need("Under(", rules, "(");
        need("kind: ", told, "(");
        for n in processes.split(' ') {
            if !all.contains(&format!("kind: {n}(")) && !all.contains(&format!("kind: {n} ")) && !all.contains(&format!("kind: {n}}}")) {
                missing.push(n.into());
            }
        }
        assert!(missing.is_empty(), "no case for {missing:?}");
    });
}

#[test]
fn wrong_models_are_told_where_and_why() {
    with_stack(|| {
        for (first, text) in cases("core/wrong.txt") {
            let (kind, rest) = first[2..].split_once(' ').unwrap();
            let (place, what) = rest.split_once(": ").unwrap();
            let kind = if kind == "refused" { kind } else { "fault" };
            model(&text, |w| assert!(said(w).contains(&format!(".mcrl2:{place}: {kind}: {what}")), "{first}\n{}", said(w)));
        }
    });
}

#[test]
fn a_program_that_cannot_go_on_says_where() {
    with_stack(|| {
        for (first, text) in cases("core/stops.txt") {
            let what = first["% stops: ".len()..].split(" | ").next().unwrap();
            model(&text, |w| {
                assert!(w.messages.is_empty(), "{first}\n{}", said(w));
                let r = walk(&w.core, None).unwrap();
                assert!(r.stops.keys().any(|s| s.what == what && s.at.1 > s.at.0), "{first}\n{:?}", r.stops);
            });
        }
    });
}

#[test]
fn what_is_given_from_outside_is_one_list() {
    let w = load(&here("role"), With::Alone, None).unwrap();
    assert!(w.messages.is_empty(), "{}", said(&w));
    assert_eq!(w.core.given(), ["sort Who", "map porter: Who"]);
    let w = load(&here("role"), With::Bounds, None).unwrap();
    assert!(w.core.given().is_empty());
}

fn num(n: u128) -> Value {
    Value::Num(Int::new(false, n))
}

#[test]
fn a_role_hears_says_and_answers() {
    with_stack(|| {
        let w = load(&here("role"), With::Bounds, Some("Door({porter}, {}, 0)")).unwrap();
        let c = &w.core;
        let value = |t: &str| {
            let at = |s: usize| c.sorts[s].cons.iter().flatten().position(|k| k.name == t).map(|k| Value::Con(s, k, vec![].into()));
            (0..c.sorts.len()).find_map(at).unwrap()
        };
        let (mut m, first) = Running::new(c, false).unwrap();
        assert!(first.is_empty(), "nobody asked, so it says nothing: {first:?}");
        let mut hear = |word: &str, v: &[&str]| match m.hear(word, &v.iter().map(|t| value(t)).collect::<Vec<_>>()) {
            Ok(Heard::Said(v)) => v.iter().map(|x| words(c, x)).collect::<Vec<_>>().join(" "),
            Ok(o) => format!("{o:?}"),
            Err(e) => e.what,
        };
        assert_eq!(hear("knocks", &["ann"]), "opens(ann)");
        assert_eq!(hear("knocks", &["bob"]), "rings(bob)");
        assert_eq!(hear("knocks", &["bob"]), "", "it rings once");
        assert_eq!(hear("answer", &["bob", "yes"]), "opens(bob)");
        assert_eq!(hear("answer", &["bob", "no"]), "Ignored");
        assert_eq!(hear("answer", &["bob", "yes"]), "Untaken", "nobody wrote that this is no harm");
        assert_eq!(m.hear("counts", &[num(7)]), Ok(Heard::Ignored));
        let ask = |v: &[Option<Value>]| m.ask("inside", v).unwrap().iter().map(|v| v.iter().map(|x| show(c, x)).collect::<Vec<_>>().join(" ")).collect::<Vec<_>>();
        assert_eq!(ask(&[Some(value("eve")), None]), ["eve false"]);
        assert_eq!(ask(&[None, Some(Value::Bool(true))]), ["ann true", "bob true"]);
    });
}

fn run(says: &str, text: &str, go: impl Fn(&mut Running) -> String) -> String {
    model(text, |w| {
        assert!(w.messages.is_empty(), "{}", said(w));
        let mut core = types::model(&w.source, &w.file, false).core;
        core.procs.iter_mut().for_each(|p| p.says = Some(says.split(' ').map(String::from).collect()));
        match Running::new(&core, false) {
            Ok((mut m, first)) => first.iter().map(|x| words(&core, x) + " ").collect::<String>() + &go(&mut m),
            Err(e) => e.what,
        }
    })
}
#[test]
fn choices_of_a_running_machine() {
    let hear = |m: &mut Running| format!("{:?}", m.hear("h", &[]).map_err(|e| e.what));
    let many = "act h, a, b; proc P(n: Nat) = (n == 0) -> b . P(1) + (n == 0) -> a . P(2) + h . P(n); init P(0);";
    assert_eq!(run("a b", many, hear), "b Ok(Said([]))", "the first in the text");
    let least = "act s: Bool; proc P(n: Nat) = sum x: Bool . (n == 0) -> s(x) . P(1); init P(0);";
    assert_eq!(run("s", least, |_| String::new()), "s(false) ", "the least of the values");
    let two = "act h, a, b; proc P(n: Nat) = h . P(1) + h . P(2) + (n == 7) -> a . P(n); init P(0);";
    assert!(run("a b", two, hear).contains("2 steps take `h`, and they lead to different states"));
    let same = "act h, a, b; proc P(n: Nat) = h . P(1) + h . P(1); init P(0);";
    assert_eq!(run("a b", same, hear), "Ok(Said([]))");
    let never = "act a, b; proc P(n: Nat) = a . P((n + 1) mod 2); init P(0);";
    assert!(run("a b", never, |_| String::new()).contains("never rests"));
    // A fault while it speaks undoes the word heard.
    let half = "act h, a: Nat; h; proc P(n: Nat) = h . P(n + 1) + (n > 0) -> a(Int2Nat(2 - n * 3)) . P(0); init P(0);";
    let twice = |m: &mut Running| format!("{} {}", hear(m), hear(m));
    assert_eq!(run("a", half, twice), "Err(\"-1 is not a `Nat`\") Err(\"-1 is not a `Nat`\")");
}

#[test]
fn whole_numbers() {
    let n = |k: i64| Int::new(k < 0, k.unsigned_abs() as u128);
    for a in -9..=9 {
        for b in -9..=9 {
            assert_eq!(n(a).plus(n(b)), Some(n(a + b)));
            assert_eq!(n(a).times(n(b)), Some(n(a * b)));
            assert_eq!(n(a).cmp(&n(b)), a.cmp(&b));
            if b > 0 {
                assert_eq!((n(a).over(b as u128), n(a).left(b as u128)), (n(a.div_euclid(b)), n(a.rem_euclid(b))));
            }
        }
    }
    assert_eq!(Int::new(false, u128::MAX).plus(Int::new(false, 1)), None);
}

#[test]
fn every_place_has_a_name_of_its_own() {
    let text = "act a, b: Nat; c; proc P1(n: Nat) = a(n) . b(n + 1) . P1(n) + c . a(0) . P1(0); P1_2 = c . a(0) . P1(0); init P1(0);";
    for p in 0..2 {
        model(text, |w| {
            let t = steps::table(&w.core, p, None);
            let names: std::collections::BTreeSet<&String> = t.places.iter().map(|p| &p.name).collect();
            assert!(t.places.len() > 2 && names.len() == t.places.len(), "{:?}", t.places.iter().map(|p| &p.name).collect::<Vec<_>>());
        });
    }
}
