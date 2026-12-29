//! `whole`: a wiring with its machines and its queue as one specification of mCRL2.
use super::{code, join, play, shown};
use crate::args::Args;
use crate::{cannot_read, Answer};
use running::{shown as said, Comes, Moment, Story};
use std::path::Path;
use std::rc::Rc;
use wiring::tree::Wiring;
use whole::Come;

pub fn run(words: &[String]) -> Answer {
    let args = Args::of(words, &[], &["--outside", "--most", "--open", "--runs", "--long"]).ok_or(None)?;
    let [path, folder] = args.paths[..] else { return Err(None) };
    let mut j = wiring::load(path.as_ref(), args.value("--outside").map(|p| p.as_ref())).map_err(cannot_read)?;
    if !j.messages.is_empty() {
        return Ok((join::report(&j), code(&j.messages)));
    }
    whole::rename(&mut j.wiring);
    let runs = args.number("--runs", 0).ok_or(None)?;
    if runs > 0 {
        j.wiring.make_up_sorts();
    }
    let number = |f: &str| args.value(f).map(|n| n.parse().map_err(|_| None)).transpose();
    let (most, open) = (number("--most")?, number("--open")?);
    let w = Rc::new(j.wiring);
    let (text, messages) = whole::printed(&w, &if runs > 0 { Come::Run { events: vec![], ends: vec![] } } else { Come::All { events: w.from_outside(), most, open } });
    if !messages.is_empty() {
        return Ok((shown(&messages, &j.source), code(&messages)));
    }
    let cannot = |e: std::io::Error| Some(format!("{folder}: {e}"));
    let folder: &Path = folder.as_ref();
    std::fs::create_dir_all(folder).map_err(cannot)?;
    if runs == 0 {
        std::fs::write(folder.join("whole.mcrl2"), text).map_err(cannot)?;
        return Ok((format!("made    {}\n", folder.join("whole.mcrl2").display()), 0));
    }
    for seed in 1..=runs as u64 {
        let story = Story::made_up(&w, seed, args.number("--long", play::LONG).ok_or(None)?);
        std::fs::write(folder.join(format!("{seed}.mcrl2")), whole::printed(&w, &of_run(&w, &story)).0).map_err(cannot)?;
        std::fs::write(folder.join(format!("{seed}.txt")), play::trace(&w, &story, true)).map_err(cannot)?;
    }
    Ok((format!("made    {runs} runs in {}, each with a world where nothing else comes: scripts/whole_against_interpreter.py\n", folder.display()), 0))
}

/// What came in this run, and how what it asked has ended.
fn of_run(w: &Wiring, s: &Story) -> Come {
    let (mut events, mut ends) = (vec![], vec![]);
    let mut seen = |n: usize, v: &[Moment]| {
        for m in v {
            if let Moment::Ends(a, with, e) = m {
                let of = |m: &Moment| said(w, m);
                let ask = of(&Moment::Asks(*a, with.clone()));
                let event = of(&Moment::Runs(e.clone()));
                ends.push((n, inside(&ask, "asks("), inside(&event, "runs(")));
            }
        }
    };
    if let Ok(b) = &s.begun {
        seen(0, &b.seen);
    }
    // Where the program stops the model has no value: there the run ends, as its trace does.
    for (c, r) in s.events.iter().zip(&s.then) {
        let Ok(after) = r else { break };
        if let Comes::Tells(..) = c {
            events.push(running::told(w, &vec![c.clone()]));
        }
        seen(events.len(), &after.seen);
    }
    Come::Run { events, ends }
}

/// `x` of `asks(x)`
fn inside(text: &str, action: &str) -> String {
    text.strip_prefix(action).and_then(|t| t.strip_suffix(')')).unwrap_or(text).into()
}
