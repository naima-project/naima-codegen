//! A sort that holds itself, directly or through others, has no size in Rust: where a field closes such a circle it is a `Box`.
use super::Module;
use core_lang::tree::*;
use std::collections::BTreeSet;

/// A field: of which sort, of which constructor, and which of its fields.
pub type Place = (Id, usize, usize);

impl Module<'_> {
    pub fn is_boxed(&self, s: Id, k: usize, j: usize) -> bool {
        self.boxed().contains(&(s, k, j))
    }
    /// Whether some field of this constructor is one.
    pub fn has_boxed(&self, s: Id, k: usize) -> bool {
        self.boxed().range((s, k, 0)..=(s, k, usize::MAX)).next().is_some()
    }
    /// The fields that lead back to a sort that is being gone through, in the order of the sorts, constructors and fields: each
    /// circle has one of these. Asked only when the types of the program are known, which are not gone into.
    fn boxed(&self) -> &BTreeSet<Place> {
        self.boxed.get_or_init(|| {
            let (mut over, mut out) = (vec![None; self.core.sorts.len()], BTreeSet::new());
            (0..self.core.sorts.len()).for_each(|i| self.go_through(i, &mut over, &mut out));
            out
        })
    }
    /// `over`: by sort, `true` while it is gone through and `false` after.
    fn go_through(&self, i: Id, over: &mut [Option<bool>], out: &mut BTreeSet<Place>) {
        if over[i].is_some() || self.typed.contains(&i) {
            return;
        }
        over[i] = Some(true);
        for (k, c) in self.core.sorts[i].cons.iter().flatten().enumerate() {
            for (j, f) in c.fields.iter().enumerate() {
                if let Some(to) = held_inline(&f.1) {
                    self.go_through(to, over, out);
                    if over[to] == Some(true) {
                        out.insert((i, k, j));
                    }
                }
            }
        }
        over[i] = Some(false);
    }
}

/// The sort whose value is a part of one of this sort: not one of a list or a set, or a row of a map, which stand elsewhere.
/// A map has in itself the value that it has at all other keys.
fn held_inline(s: &Sort) -> Option<Id> {
    match s {
        Sort::Name(i) => Some(*i),
        Sort::Map(_, v) => held_inline(v),
        _ => None,
    }
}
