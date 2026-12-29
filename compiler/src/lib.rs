//! A compiler from process models, and the wiring that joins them, to programs.
mod args;
pub mod commands;
pub mod path;

/// What a command says, and the code that it ends with; or why it cannot be done, where `None` is that it was called wrong.
pub type Answer = Result<(String, u8), Option<String>>;

/// A file or a folder that cannot be read.
fn cannot_read(e: std::io::Error) -> Option<String> {
    Some(format!("cannot read: {e}"))
}
