//! The parser of the wiring and of the files beside the models.
use compiler::commands::read::folders;
use syntax::file::{read, Form};
use text::with_stack;
use text::source::{Kind, Source};
use std::path::PathBuf;

fn said(form: Form, text: &str) -> Vec<String> {
    let s = Source::new("w", text);
    let r = read(&s, form);
    assert!(!r.messages.is_empty() || r.same, "written again, it reads otherwise:\n{}", r.again);
    r.messages.iter().map(|m| m.show(&s).to_string()).collect()
}

fn again(form: Form, text: &str) -> String {
    let m = said(form, text);
    assert!(m.is_empty(), "{}", m.concat());
    read(&Source::new("w", text), form).again
}

/// Read, and written as itself.
fn exact(form: Form, text: &str) {
    assert_eq!(again(form, text), format!("{text}\n"));
}

#[test]
fn each_line_is_read_and_written_again() {
    for l in [
        "models ..",
        "prompt",
        "sort Seen = struct never | at(hour: Nat, lamp.Level)?is_at",
        "alias lamp.Level = Nat",
        "rust Bytes = Vec<u8>",
        "rust Clock = std::sync::Arc<dyn Fn() -> std::time::Instant + Send + Sync> opaque",
        "rust Said = crate::Letter: thanks(n) = Thanks{page: n} | asks(t, _) = Asks{title: t, long: false}",
        "event opens",
        "event comes(n: Nat, x: lamp.Level)",
        "table row[n: Nat, m: Nat]: List(Nat)",
        "table now: Nat = 0",
        "table left[n: Nat]: Nat = 9",
        "prim tag(n: Name): Nat",
        "fun later(a: Nat, b: Nat): Bool = a > b",
        "question lit(n: Nat): Bool = lamp[n].level != 0",
        "ask reads(mut f: File, n: Nat): Bytes else unread(n)",
        "ask lays(b: Bytes)",
        "lamp = shop/night-lamp.Lamp",
        "lamp[n: Nat, m: Nat] = ../lamp.Lamp",
        "log = ../log",
        "engine[d: Dev] = sync",
        "reads(_, n) = b ->",
        "door.opens(n), window.opens(n, _) -> lamp[n].lights; out",
        "opens -> lamp[*].dims(each n) when (!dark); then rests",
        "opens -> row[1, 2] = none for (a, _) in row when (a == 1); now += 1; lamp[1] = new(2, {}); lamp[2] = new",
    ] {
        exact(Form::Wiring, l);
    }
}

#[test]
fn terms_group() {
    for (a, b) in [
        ("a || b && c == d + e * f", "a || (b && (c == (d + (e * f))))"),
        ("#[x for x in s when x > 1] != 0", "(#[x for x in s when (x > 1)]) != 0"),
        ("[] if a == b else c |> d ++ e", "[] if (a == b) else c |> (d ++ e)"),
        ("let (a, b) = c in a + b", "let (a, b) = c in a + b"),
        ("let x = (y in s) in x", "let x = (y in s) in x"),
        ("by x: x + 1", "by x: x + 1"),
        ("made (a, b)", "made (a, b)"),
        ("made(a, b)", "made(a, b)"),
        ("own f(x)? or none", "own (f(x)? or none)"),
        ("*a as usize", "(*a) as usize"),
        ("[0; 16]", "[0; 16]"),
        ("x.0.y[1](2)!", "x.0.y[1](2)!"),
        ("{x: 1}", ""),
    ] {
        let line = |t: &str| format!("fun f: Nat = {t}");
        if b.is_empty() {
            assert!(!said(Form::Wiring, &line(a)).is_empty(), "{a}");
        } else {
            assert_eq!(again(Form::Wiring, &line(a)), format!("{}\n", line(b)));
        }
    }
}

#[test]
fn lines_continue_over_blanks_and_comments() {
    let one = again(Form::Wiring, "opens -> lamp.lights;   % first\n\n% between\n  lamp.dims\n");
    assert_eq!(one, "opens -> lamp.lights; lamp.dims\n");
    assert_eq!(again(Form::Wiring, "fun a: Text = \"% no comment\"\n").trim(), "fun a: Text = \"% no comment\"");
}

#[test]
fn the_modifiers_are_of_their_own_target() {
    assert_eq!(again(Form::Wiring, "a -> b if c; d for x in s when e"), "a -> b when c; d for x in s when e\n");
}

#[test]
fn a_word_of_the_grammar_can_be_a_name() {
    for l in ["time(t) -> now = t", "given -> out", "view = view.View", "hold[n].lets -> out", "fails(k) -> out", "ask(k) -> out"] {
        exact(Form::Wiring, l);
    }
}

#[test]
fn faults_of_a_wiring() {
    for (text, place, what) in [
        ("lamp lamp.Lamp", "1:1", "no line begins with `lamp`"),
        ("tabel row[n: Nat]: Nat", "1:1", "no line begins with `tabel`"),
        ("now = 1 + 2", "1:9", "here the end of the line is expected"),
        ("event a(n: Nat) = 1", "1:7", "`a` is declared with a value"),
        ("opens lamp.lights", "1:1", "no line begins with `opens`"),
        ("opens(n) lamp.lights", "1:10", "here `->` and who hears it is expected, and there is `lamp`"),
        ("opens -> lamp.lights lamp.dims", "1:22", "here the end of the line is expected, and there is `lamp`"),
        ("opens -> lamp.lights for x s", "1:28", "here `in` and where it is looked for is expected"),
        ("fun f: Nat", "1:11", "here `=` and what the `fun` answers is expected, and there is the end of the file"),
        ("table row[n: Nat]", "1:18", "here `:` and the type is expected"),
        ("event opens(n: Nat", "1:19", "here `,` or `)` is expected, and there is the end of the file"),
        ("event a\nevent b(\nevent c", "2:9", "here a name is expected, and there is the end of the line"),
        ("rust T = \"x", "1:10", "a text that does not end on its line"),
        ("sort S = struct end", "1:17", "`end` is a word of mCRL2 and can name nothing"),
        ("%! ignored\n", "1:1", "a `%!` line before something it cannot speak of"),
    ] {
        let m = said(Form::Wiring, text);
        assert!(m.first().is_some_and(|m| m.starts_with(&format!("w:{place}: fault: {what}"))), "{text}\n{m:#?}");
    }
    for (text, write) in [("fun f(n: Nat): Nat = n div 2", "`a / b`"), ("fun f(n: Nat): Bool = (n + 1) mod 2 == 0", "`Int2Nat(a - a / b * b)`")] {
        let r = read(&Source::new("w", text), Form::Wiring);
        assert!(r.messages.len() == 1 && r.messages[0].kind == Kind::Refused && r.messages[0].write.contains(write), "{text}");
    }
    let s = Source::new("w", "question first: Nat = x for x in row");
    let r = read(&s, Form::Wiring);
    assert!(r.messages.len() == 1 && r.messages[0].kind == Kind::Refused && r.messages[0].what.contains("which one is not said"));
}

/// A line that the language had is refused, and the line says how it is written now.
#[test]
fn what_is_no_longer_written() {
    for (text, today) in [
        ("prim tag(n: Name): Nat = crate::tag_of", "in its module `given`"),
        ("given now: Nat", "`table x: T`, and the event that brings it"),
        ("change put(l: List(Nat), x: Nat)", "`x = f(x, ..)`"),
        ("hold files[n: Nat]: Box<dyn Store>", "`rust T = PATH opaque`"),
        ("effect now reads(n: Nat): Bytes by read(n)? else unread(n)", "`ask n(..): T else event(..)`"),
        ("in door.opens(n) -> lamp[n].lights", "`event w(x: S)`"),
        ("born lamp[n] -> out", "the row that makes the machine"),
        ("include more.txt", "a wiring inside this one"),
        ("pure", "it changed nothing"),
        ("driven lamp", "that the program steps itself"),
        ("foreign crate::Bound as Edge = Below(1)", "`rust S = PATH: pattern = term | ..`"),
        ("under feature: prompt", "another function for the same `ask`"),
        ("pub open -> u8", "an `event` that is told"),
        ("trait Store", "the program that tells the events"),
        ("lamp = lamp.Lamp given(1)", "the event that brings it"),
        ("opens -> wake lamp", "an `ask` whose answer comes when it is time"),
    ] {
        let s = Source::new("w", text);
        let m = read(&s, Form::Wiring).messages;
        assert!(m.len() == 1 && m[0].kind == Kind::Refused && m[0].what.contains("no longer") && m[0].write.contains(today), "{text}\n{:?}", m.iter().map(|m| m.show(&s).to_string()).collect::<Vec<_>>());
    }
}

/// What a line says and nothing would read is refused where it stands.
#[test]
fn nothing_is_passed_over() {
    for (text, place, what) in [
        ("event a(n: Nat): Bool", "1:18", "an `event` brings no answer"),
        ("event a: Bool when b", "1:10", "an `event` brings no answer"),
        ("output a(n: Nat): Bool", "1:19", "an `output` brings no answer"),
        ("fun f(n: Nat = 1): Nat = n", "1:16", "`n` has a value for when it is"),
        ("table t[n: Nat = 1]: Nat", "1:18", "`n` has a value for when it is"),
    ] {
        let s = Source::new("w", text);
        let m: Vec<String> = read(&s, Form::Wiring).messages.iter().map(|m| m.show(&s).to_string()).collect();
        assert!(m.len() == 1 && m[0].starts_with(&format!("w:{place}: refused: ")) && m[0].contains(what), "{text}\n{m:?}");
    }
}

#[test]
fn the_files_beside() {
    for l in ["Lamp: shows rests", "Kettle:", "open Lamp({}, lambda n: Nat . {}, [])", "asks level next", "change put", "begin Lamp press"] {
        exact(Form::Faces, l);
    }
    assert!(said(Form::Faces, "opne Lamp(1)")[0].contains("here `Process:` with the words it says, or `open`"));
    for l in [
        "use type Port, name from ../logic/ports.ts",
        "type Row = { readonly a: number; b: string | null }",
        "type Rows = readonly Row[]",
        "option Err Way",
        "map name = .title",
        "map less = (a, b) => a < b",
        "store LampStore of Lamp, Wall(port: Port, dim: boolean = false)",
        "view title: string | null = (lamp.tag == lit) ? (lamp.level) : (null)",
        "hear press(n: number) = press(n, port.now())",
        "shows(l) -> port.show?(l!) then shown(it) else failed(why); forget rests; port?.dim() lacking dimmed",
    ] {
        exact(Form::Store, l);
    }
    assert!(said(Form::Store, "shows -> a then b then c")[0].contains("a second `then`"));
    for l in [
        "use parts::shell::{Shop, Door as Gate}",
        "module wire private | use crate::m::* | const SIZE: u8 = 1 | under any(test, feature = \"x\"): file seeds = ../../seeds.rs",
        "machines parts",
        "error Error | Wrong(&'static str) = \"wrong: {}\" | Io from std::io::Error",
        "from other::Error = Wrong(\"elsewhere: {}\")",
        "tests one two",
    ] {
        exact(Form::Package, l);
    }
}

#[test]
fn folders_are_read_in_one_order_with_the_same_words() {
    let here = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/shop");
    let once = || with_stack(|| folders(std::slice::from_ref(&here), true).map(|r| (r.text, r.faults)).unwrap_or_else(|e| (e.to_string(), 99)));
    let (text, faults) = once();
    assert_eq!((text.clone(), faults), once());
    let text = text.replace(&format!("{}/", here.display()), "");
    assert!(text.starts_with("NOT READ    broken/spec.mcrl2 model\nbroken/spec.mcrl2:4:1: fault: `proc` is a word of mCRL2"), "{text}");
    assert!(text.contains("understood  lamp/faces.txt faces\nunderstood  lamp/spec.mcrl2 model\n"), "{text}");
    assert!(text.contains("wiring.txt:4:8: fault: no file `gone/wiring.txt`"), "{text}");
    assert!(text.contains("understood  more/wiring.txt wiring"), "a wiring inside is read: {text}");
    assert!(text.contains("not ours    notes.md"), "{text}");
    assert_eq!(faults, 2);
}

#[cfg(unix)]
#[test]
fn a_link_that_goes_round_is_followed_once() {
    let d = std::env::temp_dir().join(format!("compiler-link-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(d.join("a")).unwrap();
    std::fs::write(d.join("a/spec.mcrl2"), "act a;").unwrap();
    std::os::unix::fs::symlink("../a", d.join("a/round")).unwrap();
    std::os::unix::fs::symlink("a", d.join("b")).unwrap();
    let text = with_stack(|| folders(std::slice::from_ref(&d), false)).map(|r| r.text).unwrap_or_default();
    std::fs::remove_dir_all(&d).unwrap();
    assert_eq!(text.matches("understood  /").count(), 1, "{text}");
}
