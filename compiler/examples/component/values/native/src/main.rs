//! The script on the program itself, with `rt::host::Host`: what the component must do too.
mod given;
#[path = "../../generated/program.rs"]
mod program;

use program::{Action, State, AT};
use rt::host::{Host, Turn};

fn int(x: &rt::Int) -> String {
    format!("{}{}", if x.below() { "-" } else { "" }, x.size())
}

fn ints(x: &rt::Set<rt::Int>) -> String {
    format!("[{}]", x.iter().map(int).collect::<Vec<_>>().join(", "))
}

fn show(a: &Action) -> Option<String> {
    Some(match a {
        Action::nums(a, b) => format!("nums({}, {})", int(a), int(b)),
        Action::trees(t) => format!("trees({})", rt::text(t)),
        Action::tabs(m, x) => format!("tabs({}, {})", rt::text(m), int(x)),
        Action::bags(s, n) => format!("bags({}, {n})", ints(s)),
        Action::picked(n) => format!("picked({n})"),
        Action::bye => "bye".into(),
        _ => return None,
    })
}

fn turn(host: &mut Host<State>) -> String {
    match host.turn() {
        Ok(Turn::Step(step)) => format!("step [{}]", step.label.iter().filter_map(show).collect::<Vec<_>>().join(", ")),
        Ok(Turn::Waiting) => "waiting []".into(),
        Ok(Turn::Deadlock) => "deadlock []".into(),
        Ok(Turn::Terminated) => "terminated []".into(),
        Ok(Turn::Unheard(_)) => unreachable!("there is no question"),
        Err(f) => {
            let (file, line, column) = AT[f.at as usize];
            format!("fault {file}:{line}:{column} {:?}", f.what)
        }
    }
}

fn number(n: &str) -> rt::Int {
    rt::Int::new(n.starts_with('-'), n.trim_start_matches('-').parse().unwrap())
}

fn text<T: rt::Val>(mut s: &str) -> T {
    T::get(&mut s).expect("a value")
}

fn input(word: &str, rest: &str) -> Action {
    match word {
        "num" => Action::num(number(rest)),
        "tree" => Action::tree(text(rest)),
        "tab" => Action::tab(text(rest)),
        "bag" => Action::bag(rest.split(',').filter(|n| *n != "-").map(number).collect()),
        "ask" => Action::ask(rest.parse().unwrap()),
        "quit" => Action::quit,
        other => panic!("no input: {other}"),
    }
}

fn main() {
    let script = std::fs::read_to_string(std::env::args().nth(1).expect("a script")).unwrap();
    let mut host = None;
    for line in script.lines().filter(|l| !l.is_empty() && !l.starts_with('#')) {
        let (word, rest) = line.split_once(' ').unwrap_or((line, ""));
        let told = match word {
            "new" => {
                host = Some(Host::new(State::initial().unwrap()));
                "new".into()
            }
            "advance" => turn(host.as_mut().unwrap()),
            _ => {
                let host = host.as_mut().unwrap();
                host.offer(input(word, rest));
                turn(host)
            }
        };
        println!("{line} => {told}");
    }
}
