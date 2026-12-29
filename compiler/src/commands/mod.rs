//! One command in each file.
mod again;
pub mod check;
pub mod compare;
pub mod core;
pub mod join;
pub mod linear;
pub mod measure;
pub mod play;
pub mod print;
pub mod prove;
pub mod read;
mod program;
pub mod rust;
mod sha256;
pub mod step;
pub mod walk;
pub mod whole;
pub mod words;

use text::source::{Kind, Message, Source};
use types::world::With;

/// The messages, one after the other.
fn shown(messages: &[Message], source: &Source) -> String {
    messages.iter().map(|m| m.show(source).to_string()).collect()
}

/// What may stop a run of a wiring: it is told, and refuses nothing.
fn told_perhaps(perhaps: &[Message], source: &Source) -> String {
    perhaps.iter().map(|m| format!("perhaps {}", m.show(source).to_string().replacen(": refused", "", 1))).collect()
}

/// What is wrong and refuses nothing yet.
fn told_warnings(warnings: &[Message], source: &Source) -> String {
    warnings.iter().map(|m| format!("warning {}", m.show(source).to_string().replacen(": refused", "", 1))).collect()
}

const FAULT: u8 = 1;
const REFUSED: u8 = 3;

/// 0 with no message, else whether one is a fault or it is only refused.
fn code(messages: &[Message]) -> u8 {
    if messages.is_empty() {
        0
    } else if messages.iter().any(|m| m.kind == Kind::Fault) {
        FAULT
    } else {
        REFUSED
    }
}

/// A wiring is a file of text; a role is a folder, or a model.
fn is_wiring(path: &str) -> bool {
    path.ends_with(".txt")
}

/// What a role is read with: nothing with the flag `--alone`.
fn with(alone: bool, other: With) -> With {
    if alone { With::Alone } else { other }
}
