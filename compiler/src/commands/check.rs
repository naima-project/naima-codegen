//! `check`: whether each model is typed and can be printed, and what it is given from outside.
use super::{code, shown, told_perhaps, with, FAULT, REFUSED};
use crate::args::Args;
use crate::path::programs;
use crate::{cannot_read, Answer};
use rust::Given;
use std::io::Result;
use std::path::Path;
use types::world::{load, machines, Model, With};

pub fn run(words: &[String]) -> Answer {
    let args = Args::of(words, &["--alone"], &[]).filter(|a| !a.paths.is_empty()).ok_or(None)?;
    let (mut o, mut all) = (String::new(), 0);
    for p in &args.paths {
        let m = load(p.as_ref(), with(args.has("--alone"), With::Bounds), None).map_err(cannot_read)?;
        if !m.messages.is_empty() || args.has("--alone") {
            o += &one(p, &m, code(&m.messages), &shown(&m.messages, &m.source));
            all = worse(all, code(&m.messages));
            continue;
        }
        let (refused, why) = unprinted(p.as_ref()).map_err(cannot_read)?;
        o += &one(p, &m, refused, &why);
        o += &twice(p.as_ref()).map_err(cannot_read)?;
        all = worse(all, refused);
    }
    Ok((o, all))
}

/// A fault before a refusal, and that before nothing.
pub fn worse(a: u8, b: u8) -> u8 {
    if a == FAULT || b == FAULT { FAULT } else { a.max(b) }
}

/// The words that two steps of a machine hear in one place, and may both take. It is told, and refuses nothing.
fn twice(path: &Path) -> Result<String> {
    let mut o = String::new();
    for m in machines(path, With::Given)?.iter().filter(|m| m.messages.is_empty()) {
        let table = steps::machine(&m.machine);
        if table.messages.is_empty() {
            o += &told_perhaps(&prove::heard_twice(&table), &m.source);
        }
    }
    Ok(o)
}

/// What the print of its machines refuses: a role that is typed must be one that can be printed.
fn unprinted(path: &Path) -> Result<(u8, String)> {
    let all = programs(path, With::Given, Given::Module)?;
    Ok(all.iter().fold((0, String::new()), |(c, o), p| (worse(c, code(&p.messages)), o + &shown(&p.messages, &p.source))))
}

fn one(path: &str, m: &Model, code: u8, why: &str) -> String {
    let verdict = match code {
        FAULT => "fault",
        REFUSED => "refused",
        _ => "typed",
    };
    let mut o = format!("{verdict:<8}{path}\n{why}");
    if m.messages.is_empty() {
        m.core.given().iter().for_each(|g| o += &format!("    given {g}\n"));
    }
    o
}
