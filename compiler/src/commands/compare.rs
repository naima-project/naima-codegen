//! `compare`: the program of each machine, or of a wiring, beside the interpreter.
use super::{code, is_wiring, join, play, shown, REFUSED};
use crate::args::Args;
use crate::path::make_up_sorts;
use crate::Answer;
use std::io::Result;
use std::path::Path;
use std::rc::Rc;
use text::source::Message;
use trial::How;
use types::world::{machines, With};

pub fn run(words: &[String]) -> Answer {
    let args = Args::of(words, &["--bounds"], &["--most", "--runs", "--long", "--outside"]).ok_or(None)?;
    let [role, programs] = args.paths[..] else { return Err(None) };
    let (most, runs) = (args.number("--most", usize::MAX).ok_or(None)?, args.number("--runs", 0).ok_or(None)?);
    if is_wiring(role) {
        return with_wiring(role.as_ref(), args.value("--outside").map(|p| p.as_ref()), programs.as_ref(), (runs, args.number("--long", play::LONG).ok_or(None)?)).map_err(|e| Some(e.to_string()));
    }
    let how = if args.has("--bounds") { How::States(most) } else { How::Runs(runs) };
    let (o, same) = role_with(role.as_ref(), programs.as_ref(), how).map_err(|e| Some(e.to_string()))?;
    Ok((o, !same as u8))
}

/// The program is the file made of the wiring, and compiled: `wiring.rs.bin`.
fn with_wiring(path: &Path, outside: Option<&Path>, programs: &Path, (runs, long): (usize, usize)) -> Result<(String, u8)> {
    let mut j = wiring::load(path, outside)?;
    if !j.messages.is_empty() {
        return Ok((join::report(&j), code(&j.messages)));
    }
    if let Some(f) = j.wiring.far.iter().chain(&j.wiring.through).next() {
        let what = "the print is of one program, and the interpreter runs this one and the other as one";
        return Ok((shown(&[Message::refused(f.span, what, "a wiring with no `far` and no `through`")], &j.source), REFUSED));
    }
    j.wiring.make_up_sorts();
    let name = path.file_stem().unwrap_or_default().to_string_lossy();
    Ok(match trial::wiring(&Rc::new(j.wiring), &j.source, &programs.join(format!("{name}.rs.bin")), runs, long)? {
        Ok(what) => (format!("same    {name}: {what}\n"), 0),
        Err(what) => (format!("DIFFER  {name}: {what}\n"), 1),
    })
}

/// All machines of a role; the report, and whether all is the same.
fn role_with(path: &Path, programs: &Path, how: How) -> Result<(String, bool)> {
    let (mut o, mut same) = (String::new(), true);
    let with = if matches!(how, How::States(_)) { With::Bounds } else { With::Given };
    for mut m in machines(path, with)? {
        if !m.messages.is_empty() {
            return Ok((format!("no      {} does not type-check\n", path.display()), true));
        }
        make_up_sorts(&mut m.machine, with);
        let name = m.machine.name();
        if m.machine.start.is_none() {
            o += &format!("no      {name}: nobody says what it begins with\n");
            continue;
        }
        let table = steps::machine(&m.machine);
        match trial::machine(&m.machine, &m.source, &table, &programs.join(format!("{name}.rs.bin")), how)? {
            Ok(what) => o += &format!("same    {name}: {what}\n"),
            Err(what) => {
                same = false;
                o += &format!("DIFFER  {name}: {what}\n");
            }
        }
    }
    if o.is_empty() {
        o = "no      no machine in it\n".into();
    }
    Ok((o, same))
}
