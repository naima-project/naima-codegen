//! What happens, for people and for the tools of mCRL2: written as the actions of `queue/queue.mcrl2`.
use crate::{Comes, Done, Event, Moment, Open, Who};
use meaning::value::{show, Value};
use wiring::tree::Wiring;

/// `names(word(cook(k1), asks(d1)))`
pub fn shown(w: &Wiring, m: &Moment) -> String {
    match m {
        Moment::Names(e) => call("names", &[event(w, e)]),
        Moment::PutsOff(e) => call("puts_off", &[event(w, e)]),
        Moment::Runs(e) => call("runs", &[event(w, e)]),
        Moment::Resumes(e) => call("resumes", &[event(w, e)]),
        Moment::Out(o, v) => call("out", &[call(&w.outputs[*o].name, &values(w, v))]),
        Moment::Asks(a, v) => call("asks", &[ask(w, &(*a, v.clone()))]),
        Moment::Ends(a, v, e) => call("ends", &[ask(w, &(*a, v.clone())), event(w, e)]),
        Moment::Speaks(m) => call("speaks", &[who(w, m)]),
        Moment::Says(e) => call("says", &who_and_word(w, e)),
        Moment::Loses(e, _) => call("loses", &who_and_word(w, e)),
        Moment::Passes(e) => call("passes", &[event(w, e)]),
    }
}

pub fn event(w: &Wiring, e: &Event) -> String {
    match e {
        Event::Plain(i, v) => call(&w.events[*i].name, &values(w, v)),
        Event::Word(..) => call("word", &who_and_word(w, e)),
    }
}

/// `opens(k1)`, `reads(k1) = d2`, `reads(k1) fails`
pub fn comes(w: &Wiring, c: &Comes) -> String {
    match c {
        Comes::Tells(e, v) => event(w, &Event::Plain(*e, v.clone())),
        Comes::Ends(a, Done::Answers(Some(v))) => format!("{} = {}", ask(w, a), show(&w.core, v)),
        Comes::Ends(a, Done::Answers(None)) => ask(w, a),
        Comes::Ends(a, _) => ask(w, a) + " fails",
    }
}
fn ask(w: &Wiring, (a, v): &Open) -> String {
    call(&w.asks[*a].word.name, &values(w, v))
}

fn who_and_word(w: &Wiring, e: &Event) -> Vec<String> {
    match e {
        Event::Word(m, a, v) => vec![who(w, m), call(&w.acts(m.0)[*a].name, &values(w, v))],
        Event::Plain(..) => vec![event(w, e)],
    }
}
fn who(w: &Wiring, (m, keys): &Who) -> String {
    call(&w.machines[*m].name, &values(w, keys))
}
fn values(w: &Wiring, v: &[Value]) -> Vec<String> {
    v.iter().map(|v| show(&w.core, v)).collect()
}
fn call(name: &str, with: &[String]) -> String {
    if with.is_empty() { name.into() } else { format!("{name}({})", with.join(", ")) }
}
