//! The browser's end: numbers in, text out. One input is offered and the program runs until it waits.
use std::cell::RefCell;

use rt::host::{Host, Stop};

use crate::{phase, words, Action, State};

struct World {
    host: Host<State>,
    jobs: Vec<u64>,
    text: String,
}

thread_local!(static WORLD: RefCell<Option<World>> = const { RefCell::new(None) });

/// `kind`: 0 add(a: priority, b: what), 1 cancel(a: job), 2 finished(a: job, b: attempt, c: ok), 3 tick. Returns the length of
/// the text at `jobs_text`: a line for each step, then `? line ..` and `? status job phase` with the answers of the model.
#[no_mangle]
pub extern "C" fn jobs_feed(kind: u32, a: u32, b: u32, c: u32) -> usize {
    let (a, b) = (u64::from(a), u64::from(b));
    let input = match kind {
        0 => Action::add(a, b),
        1 => Action::cancel(a),
        2 => Action::finished(a, b, c != 0),
        _ => Action::tick,
    };
    WORLD.with(|w| {
        let mut w = w.borrow_mut();
        let w = w.get_or_insert_with(|| World { host: Host::new(State::initial().expect("a fault")), jobs: vec![], text: String::new() });
        w.text.clear();
        w.host.offer(input);
        let World { host, jobs, text } = w;
        loop {
            let stop = host.run(100, |step| {
                jobs.extend(step.label.iter().filter_map(|a| match a {
                    Action::born(k, _) => Some(*k),
                    _ => None,
                }));
                if let Some(line) = words(step.label) {
                    *text += &line;
                    text.push('\n');
                }
            });
            match stop.expect("a fault") {
                Stop::Budget => continue,
                _ => break,
            }
        }
        let state = w.host.program();
        if let Some(line) = state.line().expect("a fault") {
            w.text += "? line";
            line.iter().for_each(|k| w.text += &format!(" {k}"));
            w.text.push('\n');
        }
        for k in &w.jobs {
            if let Some(v) = state.status(k).expect("a fault") {
                w.text += &format!("? status {k} {}\n", phase(&v));
            }
        }
        w.text.len()
    })
}

#[no_mangle]
pub extern "C" fn jobs_text() -> *const u8 {
    WORLD.with(|w| w.borrow().as_ref().map_or(std::ptr::null(), |w| w.text.as_ptr()))
}
