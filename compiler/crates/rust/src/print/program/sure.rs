//! Values of which it is known only when the program runs whether they are few. Of `sum k: Nat . (f(k) == 0) -> say(k)` the
//! rows of `f` are gone through; unless `f` is 0 where it has no row, for then every other `k` is meant too. There it is the
//! partner who tells `k`, if any does, and the condition only judges it.
//!
//! So such an offer is asked in two halves: where its values are few, by itself; and where they are not, after somebody who
//! tells them. What has no such partner has steps without end, and stops the program where it is so; where it is not, the few
//! are all there are, and whoever hears them is told.
use core_lang::tree::*;
use core_lang::walk::free;
use std::collections::BTreeSet;
use steps::plan::Find;

/// When an offer is taken of which the values may have no end.
#[derive(Default, Clone, Copy, PartialEq, Eq)]
pub enum Takes {
    /// Not yet: somebody may tell the value.
    #[default]
    Never,
    /// When everybody else is found. Until then it takes part, and waits.
    Last,
    Always,
}

#[derive(Default)]
pub struct Sure {
    pub takes: Takes,
    /// Whether an offer may be taken before those who hear its value, for nobody tells it. Only when no other order is found.
    pub dares: bool,
    /// Whether an offer was not taken for that, since this was last asked; and whether the last one was not.
    pub met: bool,
    pub bare: bool,
    /// Each condition that makes the values of an offer endless.
    pub fars: Vec<E>,
}

impl Sure {
    /// The number of what makes these finds endless, where these variables are enough to tell.
    pub fn far(&mut self, finds: &[Find], has: &BTreeSet<Id>) -> Option<usize> {
        let all = unsure(finds);
        let is_told = |x: &(Id, E, bool)| x.2 && free(&x.1).iter().all(|i| has.contains(i));
        if !all.iter().all(is_told) {
            return None;
        }
        let far = all.into_iter().map(|x| x.1).reduce(|a, b| expr(a.span, Sort::Bool, Kind::Op(Op::Or, vec![a, b])))?;
        Some(self.fars.iter().position(|e| *e == far).unwrap_or_else(|| {
            self.fars.push(far);
            self.fars.len() - 1
        }))
    }
}

/// The variables that a condition gives a few values only if something is false, which is told only when it runs; what that is;
/// and whether they are looked for in any case.
pub fn unsure(finds: &[Find]) -> Vec<(Id, E, bool)> {
    let of = |f: &Find| match f {
        Find::Near(i, _, far) if !matches!(far.kind, Kind::Bool(false)) => vec![(*i, far.clone(), true)],
        Find::Either(all) => all.iter().flat_map(|v| unsure(v)).map(|x| (x.0, x.1, false)).collect(),
        _ => vec![],
    };
    finds.iter().flat_map(of).collect()
}

/// It is known already that no other value is meant.
pub fn is_near(f: &mut Find) {
    if let Find::Near(_, _, far) = f {
        *far = expr(far.span, Sort::Bool, Kind::Bool(false));
    }
}
