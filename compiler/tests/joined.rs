//! Wirings with their roles: what is refused, and what the interpreter does with one that holds together.
use compiler::commands::{join, play, whole};

fn on<T: Send + 'static>(command: fn(&[String]) -> T, words: &'static [&'static str]) -> T {
    text::with_stack(move || command(&words.iter().map(|w| w.to_string()).collect::<Vec<_>>()))
}

/// In these files a line that ends with `%= text` has a message with this text, and the others have none.
#[test]
fn every_message_where_it_is_wanted() {
    for (path, words) in [
        ("tests/joined/names.txt", &["tests/joined/names.txt"] as &[&str]),
        ("tests/joined/whole.txt", &["tests/joined/whole.txt"]),
        ("tests/joined/roles.txt", &["tests/joined/roles.txt"]),
        ("tests/joined/inside.txt", &["tests/joined/inside.txt"]),
        ("tests/joined/within.txt", &["tests/joined/within.txt"]),
        ("tests/joined/types.txt", &["tests/joined/types.txt"]),
        ("tests/joined/opaque.txt", &["tests/joined/opaque.txt"]),
        ("tests/joined/promises.txt", &["tests/joined/promises.txt"]),
        ("tests/joined/twice.txt", &["tests/joined/twice.txt"]),
        ("tests/joined/mute.txt", &["tests/joined/mute.txt"]),
        ("tests/joined/given.txt", &["tests/joined/given.txt"]),
        ("tests/joined/terms.txt", &["tests/joined/terms.txt"]),
        ("tests/joined/unused.txt", &["tests/joined/unused.txt"]),
        ("tests/joined/remembers.txt", &["tests/joined/remembers.txt"]),
        ("tests/joined/to_rest.txt", &["tests/joined/to_rest.txt"]),
    ] {
        let (out, _) = on(join::run, words).unwrap();
        let said: Vec<(usize, &str)> = out.lines().filter_map(|l| l.strip_prefix(path)?.strip_prefix(':')?.split_once(':')).map(|(n, l)| (n.parse().unwrap(), l)).collect();
        let text = std::fs::read_to_string(path).unwrap();
        for (k, line) in text.lines().enumerate() {
            let here: Vec<&str> = said.iter().filter(|s| s.0 == k + 1).map(|s| s.1).collect();
            match line.split_once("%= ") {
                Some((_, wanted)) => assert!(here.len() == 1 && here[0].contains(wanted), "{path}:{}: wanted {wanted:?}, and it is {here:?}", k + 1),
                None => assert!(here.is_empty(), "{path}:{}: {here:?}", k + 1),
            }
        }
    }
}

/// What should not be, each with the fewest events that show it: words that nothing takes, a machine that is not there, and a row
/// that is not there.
#[test]
fn what_is_wrong_is_shown_by_a_run() {
    let shown = |words| {
        let (out, code) = on(play::run, words).unwrap();
        assert_eq!(code, 1);
        out.lines().skip_while(|l| !l.starts_with("wrong")).map(|l| l.trim().replace("wrong   ", "")).collect::<Vec<_>>()
    };
    let kitchen = ["nobody is there to hear `pot.stirs`", "after: ends(k2)", "nothing takes `pot.stirs`", "after: fresh(k1) . ends(k1)"];
    assert_eq!(shown(&["tests/kitchen/wiring.txt"]), kitchen);
    let shelf = [
        "nothing takes `door.opens`", "after: goes_out . goes_out",
        "nothing takes `door.shuts`", "after: comes_in",
        "stops at tests/shelf/wiring.txt:66:64: `count` has no row for this key", "after: looks(k1, d1)",
    ];
    assert_eq!(shown(&["tests/shelf/wiring.txt"]), shelf);
}

/// The machines that have heard something speak in order, each once the queue is empty; `then` waits for all of them.
#[test]
fn a_run_in_the_order_of_the_queue() {
    let (out, _) = on(play::run, &["--trace", "--runs", "20", "tests/kitchen/wiring.txt"]).unwrap();
    let orders = out.split("comes(").find_map(|r| r.strip_prefix("orders(k1, d2))\t")).expect("a run with this event");
    let told: Vec<&str> = orders.trim_end().split('\t').filter(|m| !m.starts_with("names") && !m.starts_with("runs")).collect();
    let wanted = [
        "puts_off(closes(d2))", "says(bell, ding(d2))", "says(bell, dong(d2))", "out(dong_(d2))", "out(heard(d2, {}))", "speaks(cook(k1))",
        "says(cook(k1), serves(d2))", "out(dish(k1, d2))", "resumes(closes(d2))", "out(closed(d2))", "rests",
    ];
    assert_eq!(told, wanted, "{orders}");
}

/// A wiring that stands inside another does there what it does alone.
#[test]
fn a_wiring_inside_is_its_lines() {
    let alone = on(play::run, &["--trace", "--runs", "50", "tests/kitchen/wiring.txt"]).unwrap().0;
    let inside = on(play::run, &["--trace", "--runs", "50", "tests/house/kitchen/wiring.txt"]).unwrap().0;
    assert_eq!(alone, inside.replace("x.", ""));
    assert!(inside.contains("x.finds"));
}

/// Each reader comes to rest after its own `then`, and after its shelf; its list is whole, and goes out before the other comes to rest. A `then` that was
/// put off before its own comes first, and one put off after waits.
#[test]
fn a_wiring_inside_comes_to_rest_when_nothing_of_it_is_under_way() {
    let (out, _) = on(play::run, &["--trace", "--runs", "5", "tests/printed/to_rest/wiring.txt"]).unwrap();
    let opens = out.split("comes(").find(|r| r.starts_with("opens(")).expect("a run with this event");
    let outs: Vec<&str> = opens.split('\t').filter_map(|m| m.trim().strip_prefix("out(")?.split('(').next()).collect();
    assert_eq!(outs, ["reader.shelf.seen", "reader.shelf.seen", "shuts", "brought", "brought", "reader.shelf.seen", "brought"], "{opens}");
}

/// `prompt` is of the wiring that says it: a cook of the other hears both before it serves, in the same queue.
#[test]
fn prompt_is_of_its_own_wiring() {
    let (out, _) = on(play::run, &["--trace", "--runs", "50", "tests/mixed/wiring.txt"]).unwrap();
    let both = out.split("comes(").find_map(|r| r.strip_prefix("both(k1))\t")).expect("a run with this event");
    let told: Vec<&str> = both.split('\t').filter(|m| m.starts_with("says(") || m.starts_with("runs(word(")).collect();
    let wanted = [
        "runs(word(quick.cook(k1), asks(d1)))", "says(quick.cook(k1), serves(d1))", "runs(word(quick.cook(k1), asks(d2)))",
        "runs(word(slow.cook(k1), asks(d1)))", "runs(word(slow.cook(k1), asks(d2)))",
        "says(quick.cook(k1), serves(d2))", "says(slow.cook(k1), serves(d1))", "says(slow.cook(k1), serves(d2))",
    ];
    assert_eq!(told, wanted, "{both}");
}

/// The example of the language is a wiring that holds together, and in its runs nothing is lost and nothing stops.
#[test]
fn the_example_is_true() {
    let example = std::fs::read_to_string("tests/example/wiring.txt").unwrap();
    assert!(std::fs::read_to_string("WIRING.md").unwrap().contains(&example), "the example of WIRING.md is another");
    let (out, code) = on(join::run, &["tests/example/wiring.txt"]).unwrap();
    assert!(code == 0 && !out.contains("perhaps"), "{out}");
    let (out, code) = on(play::run, &["tests/example/wiring.txt"]).unwrap();
    assert!(code == 0 && !out.contains("never"), "{out}");
}

/// The outside of a trial keeps its promises, which are told to who reads; and one that lets nothing come is a fault.
#[test]
fn promises_are_kept_and_shown() {
    let (told, _) = on(join::run, &["tests/promised/wiring.txt"]).unwrap();
    assert_eq!(told.matches("\npromise ").count(), 5, "{told}");
    assert_eq!(told.matches("costly").count(), 1, "{told}");
    let (out, code) = on(play::run, &["tests/promised/wiring.txt"]).unwrap();
    assert!(code == 0 && !out.contains("never"), "{out}");
    let (out, code) = on(play::run, &["tests/promised/never/wiring.txt"]).unwrap();
    assert!(code == 1 && out.contains("no run ever keeps the promise of `goes`"), "{out}");
}

/// What stands around a wiring is outside for it: its rows are bound by what the events inside promise, and a careless one is told.
#[test]
fn rows_around_a_wiring_keep_its_promises() {
    let (out, code) = on(play::run, &["tests/around/wiring.txt"]).unwrap();
    assert!(code == 0, "{out}");
    let (out, code) = on(play::run, &["tests/around/careless/wiring.txt"]).unwrap();
    for event in ["door.opens", "door.shuts"] {
        assert!(code == 1 && out.contains(&format!("the outside broke its promise: `{event}`")), "{out}");
    }
}

/// One role in two wirings, whose sorts hold other things in each: right, whichever is named first.
#[test]
fn a_role_of_two_wirings_has_the_sorts_of_each() {
    for path in [&["tests/twice/garden_first/wiring.txt"], &["tests/twice/larder_first/wiring.txt"]] {
        let (out, code) = on(play::run, path).unwrap();
        assert!(code == 0 && !out.contains("never"), "{out}");
    }
}

#[test]
fn a_map_of_the_outside_that_would_not_be_used_is_told() {
    let (out, code) = on(play::run, &["--outside", "tests/house/outside.mcrl2", "tests/house/log/wiring.txt"]).unwrap();
    assert!(code == 1 && out.contains("`weight` has other sorts in the wiring"), "{out}");
}

#[test]
fn a_machine_that_only_a_row_opens_speaks() {
    let (out, code) = on(play::run, &["tests/made/wiring.txt"]).unwrap();
    assert!(code == 0 && !out.contains("never"), "{out}");
}

#[test]
fn a_wiring_is_one_model_where_its_values_have_an_end_and_all_is_said() {
    let folder: &'static str = std::env::temp_dir().join(format!("whole-{}", std::process::id())).display().to_string().leak();
    let made = |path: &'static str| on(whole::run, vec![path, folder].leak()).unwrap().0;
    assert!(made("tests/kitchen/wiring.txt").starts_with("made"));
    assert!(made("tests/house/wiring.txt").contains("nobody says what `weight` is"));
    assert!(made("tests/twice/garden/wiring.txt").contains("the values of `Nat` have no end"));
    std::fs::remove_dir_all(folder).unwrap();
}
