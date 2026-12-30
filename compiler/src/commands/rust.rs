//! `rust`: a module of Rust for each machine, or one for a wiring, written in a folder; and what may stop a run of
//! the wiring, as `join` tells it.
use super::{is_wiring, shown, told_perhaps, told_warnings, REFUSED};
use crate::args::Args;
use crate::path::{joined, programs};
use crate::{cannot_read, Answer};
use rust::Given;
use std::path::Path;
use types::world::With;

pub fn run(words: &[String]) -> Answer {
    if words.iter().any(|w| w == "--program") {
        let args = Args::of(words, &["--program", "--text", "--joint", "--component"], &["--source-root", "--input", "--ask", "--wit", "--without"]).ok_or(None)?;
        return super::program::run(args);
    }
    let args = Args::of(words, &["--trial", "--bounds", "--words"], &["--outside"]).ok_or(None)?;
    let [role, folder] = args.paths[..] else { return Err(None) };
    if args.has("--words") && (args.has("--trial") || !is_wiring(role)) {
        return Err(None);
    }
    let with = if args.has("--bounds") { With::Bounds } else { With::Given };
    let given = if args.has("--trial") { Given::Invented } else { Given::Module };
    let all = if is_wiring(role) { joined(role.as_ref(), args.value("--outside").map(|p| p.as_ref()), given, args.has("--words")).map(|p| vec![p]) } else { programs(role.as_ref(), with, given) };
    let (mut o, mut code) = (String::new(), 0);
    for p in all.map_err(cannot_read)? {
        o += &shown(&p.messages, &p.source);
        o += &told_warnings(&p.warnings, &p.source);
        o += &told_perhaps(&p.perhaps, &p.source);
        match p.rust {
            None => code = REFUSED,
            Some(rust) => {
                let file = Path::new(folder).join(format!("{}.rs", p.name));
                std::fs::create_dir_all(folder).and_then(|()| std::fs::write(&file, rust)).map_err(|e| Some(format!("{}: {e}", file.display())))?;
                o += &format!("made    {}\n", file.display());
            }
        }
    }
    Ok((o, code))
}
