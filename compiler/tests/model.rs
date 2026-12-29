//! The parser of the models: right inputs, wrong ones, and the words said of them.
use syntax::model::{note, parse, print, refuse};
use text::with_stack;
use text::source::{Message, Source};

fn faults(text: &str) -> Vec<String> {
    let s = Source::new("m.mcrl2", text);
    parse::file(&s).1.iter().map(|m| m.show(&s).to_string()).collect()
}

/// The text again, with every bracket; and that it reads as the same tree.
fn again(text: &str) -> String {
    let s = Source::new("m.mcrl2", text);
    let (tree, m) = parse::file(&s);
    assert!(m.is_empty(), "{}", m.iter().map(|m| m.show(&s).to_string()).collect::<String>());
    let out = print::file(&tree);
    let (other, m) = parse::file(&Source::new("again", out.clone()));
    assert!(m.is_empty() && other == tree, "not the same tree:\n{out}");
    out
}

fn term(text: &str) -> String {
    let out = again(&format!("eqn f = {text};"));
    out.trim().trim_start_matches("eqn\n  f = ").trim_end_matches(';').to_string()
}

fn process(text: &str) -> String {
    let out = again(&format!("init {text};"));
    out.trim().trim_start_matches("init\n    ").trim_end_matches(';').split_whitespace().collect::<Vec<_>>().join(" ")
}

const LAMP: &str = "% A lamp with a memory.
sort Level = Nat;
     Lamp = struct off | lit(level: Level, struct warm | cold)?is_lit;
     A, B;
cons nil_: A;
map  next: Lamp # Level -> Lamp;
     seen: Nat -> FSet(Level);
     most, least: Level;
var  l, m: Level, k: Lamp;
     n: Nat;
eqn  next(off, l) = lit(l, warm);
     m > 0 -> next(lit(m, cold), l) = off;
     seen = lambda n: Nat . {};
     seen[1 -> {2}][2 -> {m: Level | m < 3 && m in seen(1)}](1) = {};
     most = k whr k = 3, n = 4 end;
act  press, rest;
     shows: Lamp # Nat;
proc Wall(lamp: Lamp, hour, day: Nat) =
       sum l: Level . (l < most) -> press . shows(next(lamp, l), hour) . Wall(lamp = next(lamp, l))
         <> rest . Wall()
     + (lamp == off) -> (rest + tau) . Wall(off, 0, day)
     + delta;
init hide({rest}, allow({shows, press | rest}, comm({press | rest -> shows}, Wall(off, 0, 0) || Wall(off, 0, 1))));
";

#[test]
fn a_whole_model() {
    let out = again(LAMP);
    assert!(out.contains("sort Lamp = struct off | lit(level: Level, struct warm | cold)?is_lit;"), "{out}");
    assert!(out.contains("  (m > 0) -> next(lit(m, cold), l) = off;") || out.contains("  m > 0 -> next(lit(m, cold), l) = off;"), "{out}");
    assert!(out.contains("  + ((lamp == off) -> ((rest + tau) . Wall(off, 0, day)))"), "{out}");
    assert_eq!(out, again(&out), "what is printed prints as itself");
}

#[test]
fn signs_group_as_in_the_tools() {
    for (a, b) in [
        ("a - b + c", "a - b + c"),
        ("a - (b + c)", "a - (b + c)"),
        ("a + b * c", "a + (b * c)"),
        ("a |> b |> c", "a |> b |> c"),
        ("a |> b ++ c <| d", "a |> ((b ++ c) <| d)"),
        ("a || b && c == d in s", "a || (b && (c == (d in s)))"),
        ("a => b => c", "a => b => c"),
        ("#a + 1", "(#a) + 1"),
        ("!a == b", "(!a) == b"),
        ("f(x)(y)[1 -> 2]", "f(x)(y)[1 -> 2]"),
        ("exists x: S . a && b", "exists x: S . (a && b)"),
        // Not what the eye sees: a sign before the quantifier cuts it short.
        ("!exists x: S . a && b", "(!(exists x: S . a)) && b"),
        ("a && exists x: S . b || c", "(a && (exists x: S . b)) || c"),
        ("a && exists x: S . b && c", "a && (exists x: S . (b && c))"),
        ("{1: 2, 3: 1}", "{1: 2, 3: 1}"),
        ("{x: List(S) | #x > 1}", "{x: List(S) | (#x) > 1}"),
        ("{:}", "{:}"),
    ] {
        assert_eq!(term(a), b, "{a}");
    }
}

#[test]
fn processes_group_as_in_the_tools() {
    for (a, b) in [
        ("a . b + c", "(a . b) + c"),
        ("sum x: S . a . b + c", "(sum x: S . (a . b)) + c"),
        ("a . sum x: S . b(x) . c", "a . (sum x: S . (b(x) . c))"),
        ("a || b + c", "(a || b) + c"),
        ("a | b . c", "(a | b) . c"),
        ("a @ 1 . b", "(a @ (1)) . b"),
        ("c -> a . b <> d . e + f", "((c) -> (a . b) <> (d . e)) + f"),
        ("c -> a + b <> d", "(c) -> (a + b) <> d"),
        ("c -> d -> a <> b", "(c) -> ((d) -> a <> b)"),
        ("(x == y) -> P(x = 1)", "(x == y) -> P(x = 1)"),
        ("!f(x)(y) -> P()", "((!f(x)(y))) -> P()"),
        ("sum f: S -> T . c(f) -> a", "sum f: S -> T . ((c(f)) -> a)"),
    ] {
        let got = process(a);
        assert_eq!(got.replace(['+', ' '], "").replace(['(', ')'], ""), b.replace(['+', ' '], "").replace(['(', ')'], ""), "{a}");
        assert_eq!(process(&got), got, "{a}");
        assert_eq!(process(b), got, "{a} is not {b}");
    }
}

#[test]
fn faults_say_where_why_and_what_to_write() {
    for (text, place, what, write) in [
        ("act a;\nproc P = a\n     Q = a;", "3:6", "here `;` after the declaration is expected, and there is `Q`", "`;` at the end of line 2"),
        ("sort S = struct c(in: Nat);", "1:19", "`in` is a word of mCRL2 and can name nothing", "another name, as `in_`"),
        ("map f: List(A # B);", "1:13", "a product of sorts stands alone", "struct pair(A, B)"),
        ("proc P(x: S) = x != 1 -> a;", "1:18", "here the rest of the process after `x` is expected, and there is `!=`", "stands in brackets: `(..) -> p`"),
        ("proc P(x: S) = (x != 1 -> a);", "1:19", "", "(..) -> p"),
        ("eqn f[1 -> 2, 3 -> 4] = f;", "1:13", "here `]` is expected, and there is `,`", "`f[a -> x][b -> y]`"),
        ("eqn f = 007;", "1:9", "a number does not begin with 0", ""),
        ("eqn f = (1;", "1:11", "here `)` after what is in brackets is expected, and there is `;`", ""),
        ("eqn f = p == exists x: S . q == r;", "1:30", "here a bracket is expected, and there is `==`", "mCRL2 refuses it"),
        ("init a | (true) -> b | c;", "1:22", "here a bracket is expected, and there is `|`", "two ways"),
        ("init comm({a -> b}, P);", "1:12", "a communication of one action", "`rename`"),
        ("act a;\ninit a; init a;", "2:14", "a second `init`", ""),
        ("act caf\u{e9};", "1:8", "the character `\u{e9}` is not in the language", "names are made of"),
        ("a;", "1:1", "here a section is expected, and there is `a`", "begin with one of sort"),
        ("map f: Nat", "1:11", "here `;` after the declaration is expected, and there is the end of the file", ""),
        ("%! ignored: late\n", "1:1", "a `%!` line before something it cannot speak of", ""),
        ("act a; %! ignored\n", "1:8", "a `%!` line after other text", "a line of its own"),
        ("%! igored\nact a;", "1:1", "`%! igored` says nothing to the compiler", "ignored, fact"),
    ] {
        let f = faults(text);
        assert!(f.first().is_some_and(|m| m.starts_with(&format!("m.mcrl2:{place}: fault: ")) && m.contains(what) && m.contains(write)), "{text}\n{f:#?}");
    }
}

#[test]
fn one_fault_does_not_hide_the_next() {
    let f = faults("sort act = Nat;\n     A;\n     B = struct in | b;\nmap f: ;\nact a;\ninit a b;");
    let places: Vec<&str> = f.iter().map(|m| &m[8..m.find(": fault").unwrap_or(8)]).collect();
    assert_eq!(places, ["1:6", "3:17", "4:8", "6:8"], "{f:#?}");
}

#[test]
fn a_message_in_full() {
    assert_eq!(faults("act a;\ninit a . ;"), ["m.mcrl2:2:10: fault: here a process is expected, and there is `;`\n    init a . ;\n             ^\n"]);
}

#[test]
fn read_and_refused_by_name() {
    let text = "glob g: Nat;\ncons c: A;\nmap b: Bag(Real);\neqn b = {1: 2};\nmap h: Nat; eqn h = 1 / 2;
init rename({a -> b}, block({a}, dist x: Bool[1] . a | b @ 1 << a ||_ b));";
    let s = Source::new("m", text);
    let (tree, m) = parse::file(&s);
    assert!(m.is_empty());
    let all: Vec<Message> = refuse::file(&tree, true);
    let said = all.iter().map(|m| m.what.as_str()).collect::<Vec<_>>().join("\n");
    for w in ["`glob`", "`cons`", "`Real`", "a bag", "`/`", "`rename`", "`block`", "`dist`", "`a | b`", "`@`", "`<<`", "`||_`"] {
        assert!(said.contains(w), "{w} is not refused:\n{said}");
    }
    assert!(all.iter().all(|m| !m.write.is_empty()), "each says a way to write it");
    let world = refuse::file(&tree, false);
    assert!(!world.iter().any(|m| ["`rename`", "`block`", "`a | b`"].iter().any(|w| m.what.contains(w))), "a world may use these: {world:?}");
    assert_eq!(world.len() + 3, all.len());
    let whr = faults("eqn f = a + b whr b = 1 end * c;");
    assert!(whr[0].contains("refused: `whr .. end` between two signs"), "{whr:?}");
}

#[test]
fn notes_stay_with_what_they_speak_of() {
    let text = "%! pure\nmap f: Nat;\nproc P =\n  %! ignored: it came late\n  a . P\n  %! ignored\n  + b . P + (\n  %! fact x\n  c . d) . P;\nvar x: Nat;\neqn\n%! carried by g\n  f = 1;\n  f = 2;\n";
    let s = Source::new("m", text);
    let (tree, m) = parse::file(&s);
    assert!(m.is_empty(), "{:?}", m);
    let out = again(text);
    for w in ["%! pure\nmap f", "%! ignored: it came late\n    (a . P)", "%! ignored\n  + (b . P)", "%! fact x\n", "%! carried by g\n  f = 1"] {
        assert!(out.contains(w), "{w}\n---\n{out}");
    }
    assert_eq!(tree.parts.len(), 3);
}

#[test]
fn notes_have_one_shape_and_a_reason() {
    let said = |line: &str| {
        let s = Source::new("m", format!("act a;\n{line}\nproc P = a . P;"));
        let (tree, m) = parse::file(&s);
        assert!(m.is_empty(), "{m:?}");
        note::file(&s, &tree).iter().map(|m| m.show(&s).to_string()).collect::<String>()
    };
    for good in [
        "%! ignored a -- it may come late",
        "%! ignored a(x, no) when !(x in seen) -- it may come late",
        "%! fact small: forall n: Nat . n in seen => n < 3 -- counted up to 3",
        "%! carried tree: tree == made(seen) -- kept beside it",
        "%! pure hash -- the same for the same bytes",
        "%! order before -- by time and then by name",
    ] {
        assert_eq!(said(good), "", "{good}");
    }
    for (bad, place, what, write) in [
        ("%! ignored a", "2:1", "without its reason", "`%! ignored word(pattern) when condition -- reason`"),
        ("%! pure hash -- ", "2:1", "whose reason is empty", "`%! pure name -- reason`"),
        ("%! fact small -- so", "2:15", "here `:` and what always holds is expected", ""),
        ("%! fact small: n < -- so", "2:", "here a term is expected", ""),
        ("%! pure hash(x) -- so", "2:13", "here the reason, after `--`, is expected, and there is `(`", "`%! pure name -- reason`"),
        ("%! ignored a when -- so", "2:", "here a term is expected", ""),
    ] {
        let s = said(bad);
        assert!(s.starts_with(&format!("m:{place}")) && s.contains(what) && s.contains(write), "{bad}\n{s}");
    }
}

#[test]
fn as_long_and_as_deep_as_the_author_likes() {
    with_stack(|| {
        let n = 100_000;
        let wide = format!("eqn f = {}1;\ninit {}a;", "1 + ".repeat(n), "a . b + ".repeat(n));
        assert!(faults(&wide).is_empty());
        let deep = format!("eqn f = {}1{};\ninit {}a{};", "(".repeat(n), ")".repeat(n), "(".repeat(n), ")".repeat(n));
        assert!(faults(&deep).is_empty());
        let deeper = format!("eqn f = {}1{};", "(".repeat(400_000), ")".repeat(400_000));
        assert!(faults(&deeper)[0].contains("deep: more than the stack"));
    });
}
