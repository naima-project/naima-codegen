//! `words`: one file of TypeScript for the code around the program of a wiring, with the types and the bytes of what crosses.
use super::{code, shown};
use crate::args::Args;
use crate::{cannot_read, Answer};
use std::path::Path;
use wiring::load_apart;

pub fn run(words: &[String]) -> Answer {
    let args = Args::of(words, &[], &["--outside"]).ok_or(None)?;
    let [wiring, folder] = args.paths[..] else { return Err(None) };
    let mut j = load_apart(wiring.as_ref(), args.value("--outside").map(|p| p.as_ref())).map_err(cannot_read)?;
    if j.messages.is_empty() {
        j.messages = j.wiring.border_refused();
    }
    if j.messages.is_empty() {
        let printed = words::typescript(&j.wiring);
        j.messages = printed.1;
        if j.messages.is_empty() {
            let file = Path::new(folder).join("words.ts");
            std::fs::create_dir_all(folder).and_then(|()| std::fs::write(&file, printed.0)).map_err(|e| Some(format!("{}: {e}", file.display())))?;
            return Ok((format!("made    {}\n", file.display()), 0));
        }
    }
    Ok((shown(&j.messages, &j.source), code(&j.messages)))
}
