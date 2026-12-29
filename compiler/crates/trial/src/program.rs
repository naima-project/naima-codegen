//! A program that runs beside us and is asked line by line: a line for each question, a line for each answer.
use std::collections::HashMap;
use std::io::{BufRead, BufReader, BufWriter, Error, Result, Write};
use std::path::Path;
use std::process::{Child, ChildStdin, ChildStdout, Command, ExitStatus, Stdio};

/// How many questions are sent before the answers are read.
const TOGETHER: usize = 64;

#[cfg(unix)]
fn is_killed(s: ExitStatus) -> bool {
    const KILLED: i32 = 9;
    std::os::unix::process::ExitStatusExt::signal(&s) == Some(KILLED)
}
/// Nothing there tells it from any other end.
#[cfg(not(unix))]
fn is_killed(_: ExitStatus) -> bool {
    false
}

pub struct Program {
    child: Child,
    to: Option<BufWriter<ChildStdin>>,
    from: BufReader<ChildStdout>,
    /// The places of its faults that were asked for already.
    places: HashMap<String, String>,
}

impl Program {
    pub fn new(path: &Path) -> Result<Program> {
        let named = |e: Error| Error::new(e.kind(), format!("{}: {e}", path.display()));
        let mut child = Command::new(path).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().map_err(named)?;
        let (Some(to), Some(from)) = (child.stdin.take(), child.stdout.take()) else { return Err(Error::other("no pipe")) };
        Ok(Program { child, to: Some(BufWriter::with_capacity(1 << 16, to)), from: BufReader::new(from), places: HashMap::new() })
    }

    pub fn ask(&mut self, lines: &[String]) -> Result<Vec<String>> {
        let mut out = vec![];
        for lines in lines.chunks(TOGETHER) {
            if self.send(lines).is_err() {
                return Err(self.ended_at(&lines[0]));
            }
            for l in lines {
                let mut s = String::new();
                if self.from.read_line(&mut s)? == 0 {
                    return Err(self.ended_at(l));
                }
                out.push(s.trim_end().to_string());
            }
        }
        Ok(out)
    }
    pub fn one(&mut self, l: String) -> Result<String> {
        Ok(self.ask(&[l])?.remove(0))
    }

    fn send(&mut self, lines: &[String]) -> Result<()> {
        let to = self.to.as_mut().ok_or_else(|| Error::other("closed"))?;
        lines.iter().try_for_each(|l| writeln!(to, "{l}"))?;
        writeln!(to, ".")?;
        to.flush()
    }
    /// Why it answers no more. One stopped from outside has said nothing of the model.
    fn ended_at(&mut self, line: &str) -> Error {
        match self.child.wait() {
            Err(e) => e,
            Ok(s) if is_killed(s) => Error::other("not finished: memory"),
            Ok(_) => Error::other(format!("the program ended at `{line}`")),
        }
    }

    /// The place in the model of the fault `!row what`.
    pub fn place(&mut self, fault: &str) -> Result<String> {
        let row = fault[1..].split(' ').next().unwrap_or("").to_string();
        if let Some(p) = self.places.get(&row) {
            return Ok(p.clone());
        }
        let p = self.one(format!("at {row}"))?;
        self.places.insert(row, p.clone());
        Ok(p)
    }
}

impl Drop for Program {
    fn drop(&mut self) {
        // With nobody to ask, it ends.
        self.to = None;
        let _ = self.child.wait();
    }
}
