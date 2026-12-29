//! `core`: the models with every name and sort resolved.
use super::check::worse;
use super::{code, shown, with};
use crate::args::Args;
use crate::{cannot_read, Answer};
use types::world::{load, With};

pub fn run(words: &[String]) -> Answer {
    let args = Args::of(words, &["--alone"], &[]).filter(|a| !a.paths.is_empty()).ok_or(None)?;
    let (mut o, mut all) = (String::new(), 0);
    for p in &args.paths {
        let m = load(p.as_ref(), with(args.has("--alone"), With::Bounds), None).map_err(cannot_read)?;
        o += &if m.messages.is_empty() { m.core.text() } else { shown(&m.messages, &m.source) };
        all = worse(all, code(&m.messages));
    }
    Ok((o, all))
}
