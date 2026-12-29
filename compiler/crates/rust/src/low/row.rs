//! From the rows of a wiring to what is done.
use super::{nest, where_, Do, Low};
use core_lang::tree::*;
use wiring::tree::{Mod, Row};

impl Low<'_> {
    /// The row, where what `came` fits its patterns: each target in turn, which reads the tables only then.
    pub fn row(&mut self, r: &Row, came: &[Id]) -> Vec<Do> {
        let mut all: Vec<Do> = r.targets.iter().flat_map(|t| self.mods(&t.mods, vec![Do::Does(t.does.clone())])).collect();
        all.push(Do::Heard);
        self.fits(&r.with, came, None, r.span, all)
    }

    /// `then` for each choice of the names of `for`, where every `when` holds.
    pub fn mods(&mut self, mods: &[Mod], then: Vec<Do>) -> Vec<Do> {
        let Some((first, rest)) = mods.split_first() else { return then };
        let inside = self.mods(rest, then);
        match first {
            Mod::When(c) => nest(vec![where_(c.clone())], inside),
            Mod::For(p, all) => {
                let (Sort::List(of) | Sort::Set(of, _)) = &all.sort else { unreachable!("`for` goes through a list or a set") };
                let x = self.came(&[(**of).clone()])[0];
                vec![Do::Each(x, all.clone(), self.fits(std::slice::from_ref(p), &[x], None, all.span, inside))]
            }
        }
    }
}
