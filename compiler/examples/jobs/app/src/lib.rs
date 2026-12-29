//! What the two shells share: the program, the host, and how a committed step is written. No rule is here.
#[path = "../../generated/program.rs"]
pub mod program;
#[cfg(target_arch = "wasm32")]
mod wasm;

pub use program::{Action, Phase, State};

/// A label as words, `None` when the step is silent.
pub fn words(label: &[Action]) -> Option<String> {
    let one = |a: &Action| match a {
        Action::born(k, what) => format!("born {k} {what}"),
        Action::queued(k, p) => format!("queued {k} {p}"),
        Action::start(k, a) => format!("start {k} {a}"),
        Action::ended(k, a, o) => format!("ended {k} {a} {}", &format!("{o:?}")[2..]),
        Action::left(k) => format!("left {k}"),
        Action::closed(k, v) => format!("closed {k} {}", phase(v)),
        Action::add(p, what) => format!("add {p} {what}"),
        Action::cancel(k) => format!("cancel {k}"),
        Action::finished(k, a, ok) => format!("finished {k} {a} {}", u8::from(*ok)),
        Action::tick => "tick".into(),
        other => format!("{other:?}"),
    };
    (!label.is_empty()).then(|| label.iter().map(one).collect::<Vec<_>>().join(" | "))
}

pub fn phase(v: &Phase) -> String {
    format!("{v:?}")[2..].into()
}

/// An input, from the words that `words` writes for it.
pub fn input(line: &str) -> Option<Action> {
    let mut it = line.split_whitespace();
    let name = it.next()?;
    let n: Vec<u64> = it.map(|w| w.parse().ok()).collect::<Option<_>>()?;
    Some(match (name, &n[..]) {
        ("add", &[p, what]) => Action::add(p, what),
        ("cancel", &[k]) => Action::cancel(k),
        ("finished", &[k, a, ok]) => Action::finished(k, a, ok != 0),
        ("tick", []) => Action::tick,
        _ => return None,
    })
}
