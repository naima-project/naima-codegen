//! From a wiring to one specification of mCRL2: its machines, its tables and its rows as equations, beside `queue/queue.mcrl2`, which
//! has the order in which things happen. So the tools of mCRL2 prove formulas about the wiring as it runs, with words that wait.
//! The machines are made from the table of steps, as the Rust is.
mod come;
mod machine;
mod names;
mod print;
mod row;
mod search;
mod sort;
mod world;

pub use come::Come;
pub use names::rename;

use print::Print;
use text::source::Message;
use wiring::tree::Wiring;

const QUEUE: &str = include_str!("../../../queue/queue.mcrl2");

const HEAD: &str = "% A wiring as one model, made by the compiler: do not change it here. The queue is at the end, as it was proved.
% Where the program stops with a fault, a term here has no value, and the tools say so. That a row around a wiring keeps what
% an event of it promises is not looked at here.
";

/// The specification, and why there is none, if there are faults. `w` has the names that `rename` gives.
pub fn printed(w: &Wiring, come: &Come) -> (String, Vec<Message>) {
    let mut p = Print::new(w);
    // The order that is proved has no place for it yet.
    for e in w.comes_to_rest.keys().map(|e| &w.events[*e]) {
        p.refused(e.span, format!("that a wiring has come to rest, `{}`, is not in the model of the queue", e.name), "a wiring where no row hears it");
    }
    p.sorts();
    p.world();
    p.maps();
    (0..w.machines.len()).for_each(|m| p.machine(m));
    p.rows();
    p.come(come);
    let Print { text, messages, .. } = p;
    (format!("{HEAD}{text}\n{QUEUE}"), messages)
}
