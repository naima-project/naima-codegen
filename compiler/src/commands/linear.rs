//! `linear`: the table of each machine printed back as one linear process of mCRL2, beside the model that it was made of.
use super::{shown, FAULT, REFUSED};
use crate::args::Args;
use crate::{cannot_read, Answer};
use std::io::Result;
use std::path::Path;
use syntax::model::print;
use syntax::model::tree::{File, PartKind};
use types::world::{machines, With};

pub fn run(words: &[String]) -> Answer {
    let args = Args::of(words, &[], &[]).ok_or(None)?;
    let [role, folder] = args.paths[..] else { return Err(None) };
    std::fs::create_dir_all(folder).map_err(|e| Some(format!("{folder}: {e}")))?;
    let (mut o, mut code) = (String::new(), 0);
    for m in machines(role.as_ref(), With::Bounds).map_err(cannot_read)? {
        if !m.messages.is_empty() {
            return Ok((o + &shown(&m.messages, &m.source), FAULT));
        }
        let (table, name) = (steps::machine(&m.machine), m.machine.name());
        o += &shown(&table.messages, &m.source);
        match table.linear() {
            _ if !table.messages.is_empty() => code = REFUSED,
            None => o += &format!("no      {name}: nobody says what it begins with\n"),
            Some(process) => {
                both(folder.as_ref(), name, m.file, &process).map_err(|e| Some(format!("{folder}: {e}")))?;
                o += &format!("made    {name}\n");
            }
        }
    }
    Ok((o, code))
}

/// `Machine.mcrl2`, as the author has it in its world, and `Machine.table.mcrl2`: the same sorts, maps and actions, and the
/// process of the table.
fn both(folder: &Path, name: &str, mut author: File, process: &str) -> Result<()> {
    std::fs::write(folder.join(format!("{name}.mcrl2")), print::file(&author))?;
    author.parts.retain(|p| !matches!(p.kind, PartKind::Proc(..) | PartKind::Init(_)));
    std::fs::write(folder.join(format!("{name}.table.mcrl2")), print::file(&author) + process)
}
