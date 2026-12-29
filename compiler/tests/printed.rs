//! The programs to try, as text: `scripts/rust_against_interpreter.py` compiles and runs them.
use compiler::commands::{check, join, rust};

/// A program that is made to be asked answers: it once named the function that does, and did not call it, and rustc was content.
#[test]
fn a_program_to_try_answers() {
    let folder = std::env::temp_dir().join(format!("printed-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let words = ["--trial".to_string(), "tests/kitchen/cook".into(), folder.display().to_string()];
    let code = text::with_stack(move || rust::run(&words)).unwrap().1;
    let printed = std::fs::read_to_string(folder.join("Cook.rs")).unwrap();
    std::fs::remove_dir_all(&folder).unwrap();
    assert!(code == 0 && printed.contains("rt::serve::serve::<Cook>()"));
}

/// Only a `prim` is asked of the module `given`. A `fun` whose term was not understood was asked of it too, and nobody said so.
#[test]
fn only_a_prim_is_given() {
    let folder = std::env::temp_dir().join(format!("given-{}", std::process::id()));
    let words = ["tests/given/wiring.txt".to_string(), folder.display().to_string()];
    let code = text::with_stack(move || rust::run(&words)).unwrap().1;
    let printed = std::fs::read_to_string(folder.join("wiring.rs")).unwrap();
    std::fs::remove_dir_all(&folder).unwrap();
    assert!(code == 0 && printed.contains("rt::div::<u64>(given::room(), 32u64,"));
    assert!(printed.split("given::").skip(1).all(|rest| rest.starts_with("room(")));
}

/// Who makes the program is told what may stop it, in the words of `join`.
#[test]
fn what_may_stop_a_run_is_told_with_the_program() {
    let folder = std::env::temp_dir().join(format!("told-{}", std::process::id()));
    let given = ["--outside", "tests/shelf/given.mcrl2", "tests/shelf/wiring.txt"].map(String::from);
    let printed = [&["--trial".to_string()][..], &given[..], &[folder.display().to_string()][..]].concat();
    let (joined, made) = text::with_stack(move || (join::run(&given).unwrap().0, rust::run(&printed).unwrap().0));
    std::fs::remove_dir_all(&folder).unwrap();
    let perhaps = |o: &str| o.split_once("perhaps ").map(|x| x.1.to_string());
    assert!(perhaps(&joined).is_some_and(|p| made.contains(&p)), "{joined}\n{made}");
}

/// A value that is a key, and goes on to the next place too, is given to the place; the key is one copy of it. It was given to the
/// key, and rustc refused the program.
#[test]
fn a_key_that_goes_on_is_copied_once() {
    let folder = std::env::temp_dir().join(format!("goes-on-{}", std::process::id()));
    let words = ["tests/printed/goes_on".to_string(), folder.display().to_string()];
    let code = text::with_stack(move || rust::run(&words)).unwrap().1;
    let printed = std::fs::read_to_string(folder.join("Orders.rs")).unwrap();
    std::fs::remove_dir_all(&folder).unwrap();
    assert!(code == 0 && printed.contains("let next = one.clone();") && printed.contains("begun.set(next, true,"), "{printed}");
}

/// The print names what a step works out first `next`: not where a map of the model has that name, or it could not be called after.
#[test]
fn a_map_is_not_hidden_by_a_name_of_the_print() {
    let folder = std::env::temp_dir().join(format!("hidden-{}", std::process::id()));
    let words = ["tests/printed/hidden".to_string(), folder.display().to_string()];
    let code = text::with_stack(move || rust::run(&words)).unwrap().1;
    let printed = std::fs::read_to_string(folder.join("Turns.rs")).unwrap();
    std::fs::remove_dir_all(&folder).unwrap();
    assert!(code == 0 && printed.contains("fn next(") && printed.contains("let next_2 =") && !printed.contains("let next ="), "{printed}");
}

/// What the print refuses is told by `check` of the role and by `join` of the wiring, with the same words and at the same places.
#[test]
fn what_cannot_be_printed_is_told_before() {
    let folder = std::env::temp_dir().join(format!("endless-{}", std::process::id())).display().to_string();
    let role = "tests/printed/endless/visit".to_string();
    let wiring = "tests/printed/endless/wiring.txt".to_string();
    let said = text::with_stack(move || [check::run(&[role.clone()]), join::run(&[wiring.clone()]), rust::run(&[role, folder.clone()]), rust::run(&[wiring, folder])].map(|r| r.unwrap()));
    for (out, code) in said {
        let places: Vec<&str> = out.lines().filter_map(|l| l.strip_prefix("tests/printed/endless/visit/spec.mcrl2:")).collect();
        let wanted = ["6:28", "6:41"].map(|p| format!("{p}: refused: `n` can be any `Name`: no condition here says of which finite set it is"));
        assert!(code == 3 && places == wanted, "{out}");
    }
}

/// The module that is printed of this wiring for the program.
fn printed(name: &'static str) -> String {
    let folder = std::env::temp_dir().join(format!("{name}-{}", std::process::id()));
    let words = [format!("tests/printed/{name}/wiring.txt"), folder.display().to_string()];
    let (said, code) = text::with_stack(move || rust::run(&words)).unwrap();
    assert_eq!(code, 0, "{said}");
    let printed = std::fs::read_to_string(folder.join("wiring.rs")).unwrap();
    std::fs::remove_dir_all(&folder).unwrap();
    printed
}

/// Two forms may have a field of one name and two sorts: each is a function. There was one, with the type of the first, and rustc
/// refused it.
#[test]
fn a_field_of_two_sorts_is_two_functions() {
    let printed = printed("two_fields");
    assert!(printed.contains("pub fn s(&self, at: u32) -> rt::Ran<&Span>") && printed.contains("pub fn s_2(&self, at: u32) -> rt::Ran<&Raw>"), "{printed}");
    assert!(printed.contains("(a).s_2("), "{printed}");
}

/// What gathers with `for` and is given to a role is a function beside its maps; what reads a table is still one of the world.
#[test]
fn what_gathers_is_printed_for_a_role() {
    let printed = printed("gathers");
    assert!(printed.contains("\npub fn bad(") && printed.contains("\npub fn good(") && printed.contains("\npub fn all_good("), "{printed}");
    assert!(printed.contains("    pub fn rest(&self, ") && !printed.contains("given::"), "{printed}");
}

/// A text of the wiring is in the print, and nobody has to give it.
#[test]
fn a_text_is_printed() {
    let printed = printed("text");
    assert!(printed.contains("rt::Of(String::from(\"kept\"))") && printed.contains("\"50% è {t}/kept-outs\"") && !printed.contains("given::"), "{printed}");
}

/// The text of a value is worked out by `rt`, and nobody has to give it; only those that a term uses are printed.
#[test]
fn the_text_of_a_value_is_printed() {
    let printed = printed("as_text");
    assert!(printed.contains("rt::Of(rt::text(a1))") && printed.contains("rt::Of(rt::text(&a1.to_vec()))"), "{printed}");
    assert!(printed.matches("pub fn text_of_").count() == 3 && !printed.contains("given::text"), "{printed}");
}

/// What stands for another character in a text is that one in the print.
#[test]
fn a_text_with_ends_of_line_and_quotes_is_printed() {
    let printed = printed("escapes");
    for text in [r#""M-SEARCH * HTTP/1.1\r\nMAN: \"ssdp:discover\"\r\n\r\n""#, r#""C:\\kept\t100%\n""#, r#""\"""#] {
        assert!(printed.contains(&format!("rt::Of(String::from({text}))")), "{printed}");
    }
}

/// A number of the program as a `Nat`, and back where it fits; and a text of one sort as one of another.
#[test]
fn a_number_goes_to_a_nat_and_back() {
    let printed = printed("as_sort");
    assert!(printed.contains("u64::from(a1.0)") && printed.contains("a1.try_into().ok().map(rt::Of).into_iter().collect()"), "{printed}");
    assert!(printed.contains("Ok(Device_as_Text(d, ") && printed.contains("Ok(Blk_as_Key(b, ") && !printed.contains("given::"), "{printed}");
}

/// Bytes of the wiring are in the print, each in the type of its sort.
#[test]
fn bytes_are_printed() {
    let printed = printed("bytes");
    for value in ["rt::Of(vec![0x00, 0x00])", "rt::Of(vec![])", "rt::Of(std::sync::Arc::new(vec![0x4e, 0x42, 0xff]))", "rt::Of([0xde, 0xad, 0xbe, 0xef])"] {
        assert!(printed.contains(value), "{value}\n{printed}");
    }
}

/// A list that a function gets as its own is taken out of the machine first.
#[test]
fn a_list_is_given_away() {
    let printed = printed("owned");
    let taken = "let pieces = if let Place::Partly { pieces, .. } = &mut self.at { std::mem::take(pieces) } else { vec![] };";
    assert!(printed.matches(taken).count() == 2 && printed.contains("{ let mut all = pieces; all.push(r); all }"), "{printed}");
    assert!(printed.contains("given::joined_all(&one, so_far, pieces)"), "{printed}");
}

/// `words.within` is that of `words`, where a wiring two levels up has a `within` of its own, and where a value has that name. It was
/// taken for the other, and refused.
#[test]
fn a_name_with_its_wiring_is_that_one() {
    let printed = printed("named");
    assert!(printed.contains("given::store_within(&given::store_within(") && printed.contains("Out::counted(given::within("), "{printed}");
}

/// `Look`, said where a role makes one, is that one: another `Look`, of a wiring two levels inside, does not take its place.
#[test]
fn a_sort_of_a_role_is_that_one() {
    let printed = printed("looks");
    assert!(printed.contains("pub enum Look { same, another }") && printed.contains("pub enum keeper_Look { there(u64), nowhere }"), "{printed}");
}

/// A role is given `Incoming`, which a wiring inside its own declares: that one still where all of it is taken in, and the sort has
/// another name there. Nobody said what it was, and the lines and the role had two.
#[test]
fn a_sort_from_inside_goes_with_its_role() {
    let printed = printed("from_inside");
    assert!(printed.contains("engine_Incoming") && !printed.contains("enum Incoming"), "{printed}");
}

/// `comes_to_rest` of a wiring inside: what is of it, or of one inside it, is told with its keys. That a row around it puts off an event of it is
/// not of it; that it does so itself is.
#[test]
fn a_wiring_inside_comes_to_rest() {
    let printed = printed("to_rest");
    assert!(printed.contains("Event::inside(Inside(InsideWord::reader_shelf_looks(k1, _))) => vec![Event::reader_shelf_comes_to_rest(k1.clone()), Event::reader_comes_to_rest(k1.clone())],"), "{printed}");
    assert!(printed.contains("Event::reader_shelf_comes_to_rest(k1) => vec![Event::reader_comes_to_rest(k1.clone())],"), "{printed}");
    assert!(printed.contains("then.puts_off(Event::inside(Inside(InsideWord::reader_shelf_looks(Side::left, w1))), true);"), "{printed}");
}

/// `Self` is the type itself, for a struct; a name alone is a constructor of an enum, also where it is that of the type.
#[test]
fn a_struct_is_written_by_itself() {
    let printed = printed("a_struct");
    assert!(printed.contains("=> crate::Joined(rt::fits(") && printed.contains("crate::Joined(w0, w1) => Joined::joined_by("), "{printed}");
    assert!(printed.contains("crate::Look::Look(w0) => Look::look(") && !printed.contains("Joined::Joined"), "{printed}");
}

/// What a wiring inside says goes out of the whole where no row hears it, and not where a row hears it and wants nothing.
#[test]
fn what_a_row_hears_does_not_go_out() {
    assert!(printed("unheard").contains("pub enum Out { log_wrote(u64) }"));
}

/// One wiring taken in twice has one function for its ask, unless an `alias` makes a sort of it another in one of the two.
#[test]
fn an_alias_makes_another_ask() {
    let printed = printed("apart");
    assert!(printed.contains("fn near_reads(&mut self") && printed.contains("fn far_reader_reads(&mut self"), "{printed}");
}

/// `file.twice` is that of `file`, also where that is one with the `twice` of a wiring taken in before, and has no wiring before its name for a
/// while. The one furthest out was taken for it, and nobody was told.
#[test]
fn a_function_met_again_is_that_one() {
    let printed = printed("same_again");
    assert!(printed.contains("InsideWord::shelf_desk_says(shelf_twice(w1)?, desk_twice(w1)?)"), "{printed}");
}

/// A role makes the sort that a wiring beside it declares: they are one also where nothing further out has that name alone. They were two.
#[test]
fn a_sort_of_a_role_is_found_from_further_out() {
    let printed = printed("further_out");
    assert!(printed.contains("pub enum log_Found { whole, nothing }") && printed.contains("Word::met(w1)") && !printed.contains("enum Found"), "{printed}");
}

/// Two roles of one wiring make a sort in the same way: it is one, also where a wiring inside has another by that name. They were two there.
#[test]
fn a_sort_of_two_roles_is_one_whatever_is_beside() {
    let printed = printed("free_or_not");
    assert!(printed.contains("pub enum lamp_Turn { first, again }") && printed.matches("{ first, again }").count() == 1 && printed.contains("pub enum Turn { any }"), "{printed}");
}

/// The log says `size` alone, of a wiring inside it: that one still where further out it has another name. Nothing was found there, or only
/// the constructor of the log by that name.
#[test]
fn a_name_alone_may_be_from_inside() {
    let printed = printed("from_deeper");
    assert!(printed.contains("Found::size_(given::shelf_size(&w1))"), "{printed}");
}

/// What a `question` asks of a machine by its situation: `Door`, nothing but a call of `Shut`, is that one, with what it gives it.
#[test]
fn a_question_asks_in_which_situation() {
    let printed = printed("situations");
    assert!(printed.contains("Ok(matches!(&it.at, hatch::Place::Door | hatch::Place::Shut { .. }))"), "{printed}");
    assert!(printed.contains("hatch::Place::Door => Ok(Why::nobody),") && printed.contains("door::Place::Open { times: value } => Ok(*value),"), "{printed}");
}

/// `compiler words` and `compiler rust --words`: the same places and one number.
#[test]
fn the_code_around_has_the_words_of_the_program() {
    let (ts, rust, faults) = text::with_stack(|| {
        let j = wiring::load_apart("tests/printed/border/wiring.txt".as_ref(), None).unwrap();
        let ((ts, refused), (rust, faults)) = (words::typescript(&j.wiring), ::rust::with_words(&j.wiring, &j.source));
        (ts, rust, j.messages.len() + refused.len() + faults.len())
    });
    assert_eq!(faults, 0);
    let number = |p: &str| p.lines().find(|l| l.contains("export const WORDS") || l.contains("pub const WORDS")).and_then(|l| Some(l.split("0x").nth(1)?[..16].to_string()));
    assert!(number(&ts).is_some() && number(&ts) == number(&rust), "{ts}");
    assert!(ts.contains("turns(n: Id, w: Way, by: bigint): void {") && ts.contains("export type Small = ReadonlyArray<number>;") && ts.contains("  | { readonly is: \"shown\"; readonly n: Id; readonly t: Text }"), "{ts}");
    assert!(rust.contains("pub struct Inside(InsideWord);") && rust.contains("enum InsideWord { fades(Id) }") && rust.contains("then.names(Event::inside(Inside(InsideWord::fades(w1.clone()))), false);"), "{rust}");
    assert!(ts.contains("$put_set($o, all, ($o, $x) => $put_Id($o, $x));"), "{ts}");
    assert!(!ts.contains("fades") && rust.contains("0 => Event::turns(rt::Form::get(b)?, rt::Form::get(b)?, rt::no_zero(rt::Form::get(b)?)?),"), "{rust}");
}

/// `through`: the desk runs here, with the words, the places and the number that the lamp's program has.
#[test]
fn what_goes_through_is_the_other_side_of_far() {
    let (here, there) = (printed("through"), printed("far"));
    let number = |p: &str| p.lines().find(|l| l.starts_with("pub const WORDS")).map(String::from);
    assert!(number(&here).is_some() && number(&here) == number(&there), "{here}");
    assert!(here.contains("pub enum desk_Told { presses(u64, bool), holds(u64), shows(Vec<Version>, Tree) }"), "{here}");
    assert!(here.contains("pub enum desk_Said { lit(u64, Found, rt::Set<u64>), dark, unread(Raw) }") && here.contains("1 => desk_Said::dark,"), "{here}");
}

/// `far`: of the desk only the words that cross are here, with their form; not its table, its machine, or a word that no row hears.
#[test]
fn a_far_wiring_is_its_words() {
    let printed = printed("far");
    assert!(printed.contains("pub enum desk_Told { lit(u64, Seen, rt::Set<u64>), dark }"), "{printed}");
    assert!(printed.contains("pub enum desk_Said { presses(u64, bool), holds(u64), shows(Vec<Version>, Tree), unread(Raw) }"), "{printed}");
    assert!(printed.contains("pub const WORDS: u64 = 0xbcf242f4492f1dca;") && printed.contains("given::semver_Version_get(b)?"), "{printed}");
    assert!(!printed.contains("level") && !printed.contains("Pad") && !printed.contains("bright"), "{printed}");
}

/// What is gathered inside a `let` is given its names; what was made to find the sort of one is not printed.
#[test]
fn a_name_of_a_let_is_known_in_what_is_gathered() {
    let printed = printed("let_inside");
    assert!(printed.contains("let least = rt::times::<u64>(a2, 2u64,") && printed.matches("fn each_").count() == 7, "{printed}");
}

/// Two wirings by one name, one of them inside another: the sort of the one was taken for that of the other.
#[test]
fn a_sort_is_of_its_own_wiring_where_another_has_its_name() {
    let printed = printed("one_place");
    assert!(printed.contains("shelf_files_At"), "{printed}");
}

/// Two words by one name in one wiring are told where the second is declared, with the line of the first.
#[test]
fn two_words_by_one_name_are_told() {
    let words = ["tests/printed/one_word/wiring.txt".to_string()];
    let (said, code) = text::with_stack(move || join::run(&words)).unwrap();
    assert!(code == 0 && said.contains("warning tests/printed/one_word/wiring.txt:8:5: `read_of` is a `fun` here, and a `question` in line 7"), "{said}");
}

/// Bytes of a fixed length are bytes of any; back there is one, or none where they are not as many.
#[test]
fn bytes_of_a_length_are_read_as_bytes_and_back() {
    let printed = printed("as_bytes");
    assert!(printed.contains("Ok(rt::Of(a1.0.to_vec()))") && printed.contains("<[u8; 32]>::try_from(a1.0.as_slice()).ok()"), "{printed}");
}

/// A text in pieces is the one that is written without them, and so are bytes.
#[test]
fn a_text_in_pieces_is_one() {
    let printed = printed("pieces");
    let whole = r##"String::from("#!/bin/sh\nexec \"$0.real\" --long 100% --more\n")"##;
    assert!(printed.matches(whole).count() == 2 && printed.contains("vec![0x00, 0xff, 0x01]"), "{printed}");
}

/// The name of a form is that of the model, also where Rust has the word.
#[test]
fn the_name_of_a_form_is_the_one_of_the_model() {
    let printed = printed("form_name");
    assert!(printed.contains("::type_ { .. } => \"type\"") && printed.contains("::stands { .. } => \"stands\""), "{printed}");
}
