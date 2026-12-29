//! `print`: a file written again from its tree.
use super::{code, shown, FAULT};
use crate::Answer;
use syntax::file::{read, Form};
use text::source::Source;

pub fn run(words: &[String]) -> Answer {
    let [path] = words else { return Err(None) };
    let text = std::fs::read_to_string(path).map_err(|e| Some(format!("{path}: {e}")))?;
    let source = Source::new(path.clone(), text);
    let r = read(&source, Form::of(path.as_ref()).unwrap_or(Form::Wiring));
    let code = code(&r.messages);
    if code == FAULT || r.again.is_empty() && code != 0 {
        return Ok((shown(&r.messages, &source), code));
    }
    Ok((r.again, 0))
}
