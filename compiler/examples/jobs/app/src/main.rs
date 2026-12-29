//! The command line: jobs on threads. `--demo` runs a scripted day and ends; `--replay` reads inputs from stdin, one to a line,
//! and prints the steps; without them, type `add PRIORITY KIND`, `cancel JOB`, `quit`.
use std::collections::HashMap;
use std::io::BufRead;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::sync::Arc;
use std::thread;
use std::time::Duration;

use jobs::{input, words, Action, State};
use rt::host::{native, Host};

/// The work of a job: count the words of its text, slowly. The first `bad` tries fail.
struct Kind {
    name: &'static str,
    ms: u64,
    bad: u64,
}
const KINDS: [Kind; 4] = [
    Kind { name: "quick", ms: 20, bad: 0 },
    Kind { name: "flaky", ms: 30, bad: 1 },
    Kind { name: "stuck", ms: 2000, bad: 0 },
    Kind { name: "long", ms: 150, bad: 0 },
];
const TEXT: &str = "a job is heard when the model can hear it and waits until then";
const TICK: Duration = Duration::from_millis(50);

fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("--replay") => replay(),
        Some("--demo") => live(true),
        None => live(false),
        _ => {
            eprintln!("usage: jobs [--demo | --replay]");
            std::process::exit(2)
        }
    }
}

fn replay() {
    let mut host = Host::new(State::initial().expect("a fault"));
    for line in std::io::stdin().lock().lines() {
        let line = line.expect("stdin");
        host.offer(input(&line).expect("an input"));
        while host.run(100, |step| words(step.label).iter().for_each(|w| println!("{w}"))).expect("a fault") == rt::host::Stop::Budget {}
    }
}

fn live(demo: bool) {
    let mut host = Host::new(State::initial().expect("a fault"));
    let (mailbox, mut inbox) = native::mailbox::<Action>();
    let over = Arc::new(AtomicBool::new(false));
    let (ticker, stop) = (mailbox.clone(), over.clone());
    thread::spawn(move || {
        while !stop.load(SeqCst) && ticker.offer_from(0, Action::tick).is_ok() {
            thread::sleep(TICK);
        }
    });
    // The demo's user: four jobs, and one cancellation when the long one runs.
    let mut left = if demo { 4 } else { u64::MAX };
    if demo {
        for (priority, what) in [(1, 0), (3, 1), (2, 2), (1, 3)] {
            mailbox.offer_from(1, Action::add(priority, what)).expect("the loop");
        }
        drop(mailbox);
    } else {
        let stop = over.clone();
        thread::spawn(move || {
            for line in std::io::stdin().lock().lines().map_while(Result::ok) {
                match input(&line) {
                    Some(a @ (Action::add(..) | Action::cancel(_))) => drop(mailbox.offer_from(1, a)),
                    _ if line.trim() == "quit" => break,
                    _ => println!("add PRIORITY KIND(0-3) | cancel JOB | quit"),
                }
            }
            stop.store(true, SeqCst);
        });
    }
    // What the shell keeps: the work of each job, and how to tell a thread to give up.
    let mut what_of = HashMap::new();
    let mut running: HashMap<(u64, u64), Arc<AtomicBool>> = HashMap::new();
    native::run(&mut host, &mut inbox, |step, mailbox, _| {
        if let Some(line) = words(step.label).filter(|w| w != "tick") {
            println!("{line}");
        }
        for action in step.label {
            match *action {
                Action::born(k, what) => drop(what_of.insert(k, what as usize % KINDS.len())),
                Action::start(k, a) => {
                    let kind = &KINDS[what_of[&k]];
                    let abort = Arc::new(AtomicBool::new(false));
                    running.insert((k, a), abort.clone());
                    if demo && kind.name == "long" {
                        drop(mailbox.offer_from(1, Action::cancel(k)));
                    }
                    let mailbox = mailbox.clone();
                    thread::spawn(move || {
                        let mut spent = 0;
                        while spent < kind.ms && !abort.load(SeqCst) {
                            thread::sleep(Duration::from_millis(5));
                            spent += 5;
                        }
                        let count = TEXT.split_whitespace().count();
                        let ok = a > kind.bad && !abort.load(SeqCst);
                        println!("  work {k} {a} ({}): {count} words, {}", kind.name, if ok { "ok" } else { "failed" });
                        drop(mailbox.offer(Action::finished(k, a, ok)));
                    });
                }
                Action::ended(k, a, _) => {
                    if let Some(abort) = running.remove(&(k, a)) {
                        abort.store(true, SeqCst);
                    }
                }
                Action::closed(..) => {
                    left -= 1;
                    if left == 0 {
                        over.store(true, SeqCst);
                    }
                }
                _ => {}
            }
        }
    })
    .expect("a fault");
    println!("end: {} inputs not heard", host.waiting());
}
