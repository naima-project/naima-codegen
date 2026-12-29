//! From a model as written to CORE: every name found, every sort known, every cast in its place.
//!
//! The rules are those of mCRL2, so that what passes here passes there. A thing that mCRL2 has and CORE does not is
//! `refused`; what mCRL2 itself does not take is a `fault`.
mod equation;
pub mod names;
mod note;
mod process;
mod sorts;
pub mod terms;
pub mod world;

use core_lang::tree::Core;
use syntax::model::tree::File;
use text::source::{Message, Source};

pub struct Typed {
    pub core: Core,
    pub messages: Vec<Message>,
}

/// `plain`: no name of the model has a meaning of its own; else an alias `Wide` of `Nat` is 128 bits.
pub fn model(source: &Source, file: &File, plain: bool) -> Typed {
    let mut n = names::Names::default();
    n.plain = plain;
    n.declare(file);
    process::declare(&mut n, file);
    equation::equations(&mut n, source, file);
    process::bodies(&mut n, source, file);
    let mut messages = n.messages;
    messages.sort_by_key(|m| (m.span.start, m.span.end));
    Typed { core: n.core, messages }
}
