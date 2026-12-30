//! The script on the program itself, with `rt::host::Host`: what the component must do too.
mod given;
#[path = "../../generated/program.rs"]
mod program;

use program::{Action, Reading, State, AT};
use rt::host::{Host, Turn};

fn fault(f: rt::Fault) -> String {
    let (file, line, column) = AT[f.at as usize];
    format!("fault {file}:{line}:{column} {:?}", f.what)
}

fn int(x: rt::Int) -> String {
    format!("{}{}", if x.below() { "-" } else { "" }, x.size())
}

fn show(a: &Action) -> Option<String> {
    Some(match a {
        Action::total(who, t, change, tags, l) => format!("total({}, {t}, {}, {:?}, {l:?})", who.0, int(*change), tags.iter().collect::<Vec<_>>()),
        Action::idle(colour, past) => format!("idle({colour:?}, {})", rt::text(past)),
        Action::bye(n) => format!("bye({n})"),
        Action::put(..) | Action::leave(..) => return None,
        other => unreachable!("{other:?} is in no outer label"),
    })
}

fn turn(host: &mut Host<State>) -> String {
    match host.turn() {
        Ok(Turn::Step(step)) => format!("step [{}]", step.label.iter().filter_map(show).collect::<Vec<_>>().join(", ")),
        Ok(Turn::Waiting) => "waiting []".into(),
        Ok(Turn::Deadlock) => "deadlock []".into(),
        Ok(Turn::Terminated) => "terminated []".into(),
        Ok(Turn::Unheard(_)) => unreachable!("there is no question"),
        Err(f) => fault(f),
    }
}

fn input(words: &[&str]) -> Action {
    match words {
        ["leave", n] => Action::leave(n.parse().unwrap()),
        ["nothing"] => Action::put(Reading::nothing),
        ["put", who, value, change, tags] => {
            let change: i128 = change.parse().unwrap();
            let tags = tags.split(',').filter(|t| *t != "-").map(|t| t.parse().unwrap()).collect();
            let who = given::Who::named(who.as_bytes()).unwrap();
            Action::put(Reading::reading(who, value.parse().unwrap(), rt::Int::new(change < 0, change.unsigned_abs()), tags))
        }
        other => panic!("no input: {other:?}"),
    }
}

fn main() {
    let script = std::fs::read_to_string(std::env::args().nth(1).expect("a script")).unwrap();
    let mut host = None;
    for line in script.lines().filter(|l| !l.is_empty() && !l.starts_with('#')) {
        let words: Vec<&str> = line.split_whitespace().collect();
        let told = match words[..] {
            ["new"] => {
                host = Some(Host::new(State::initial().unwrap()));
                "new".into()
            }
            ["advance"] => turn(host.as_mut().unwrap()),
            _ => {
                let host = host.as_mut().unwrap();
                host.offer(input(&words));
                turn(host)
            }
        };
        println!("{line} => {told}");
    }
}
