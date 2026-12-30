//! What the component is given: the sort, with its bytes, and the functions, which the host has.
include!("../../who.rs");

pub use super::component::functions::*;

impl super::component::Encoded for Who {
    fn encode(&self) -> Vec<u8> {
        self.0.clone().into_bytes()
    }
    fn decode(bytes: &[u8]) -> Option<Who> {
        Who::named(bytes)
    }
}
