//! From patterns to what is done: each value taken apart as its pattern says.
use super::{nest, where_, Do, Low};
use core_lang::tree::*;
use text::source::Span;

impl Low<'_> {
    /// One equation: `args` are the names of the values the map is given. `alone`: no other fits where it does.
    pub fn equation(&mut self, c: &Case, args: &[Id], alone: bool) -> Vec<Do> {
        let says = if alone { Do::Gives(c.result.clone()) } else { Do::Says(c.span, c.result.clone()) };
        self.fits(&c.with, args, c.when.as_ref(), c.span, vec![says])
    }

    /// `then`, where each value fits its pattern and `when` holds.
    pub fn fits(&mut self, with: &[Pattern], args: &[Id], when: Option<&E>, span: Span, then: Vec<Do>) -> Vec<Do> {
        // What is still to be taken apart, the next one last.
        let mut todo: Vec<(&Pattern, E)> = with.iter().zip(args).rev().map(|(p, i)| (p, self.var(*i, span))).collect();
        let mut doors = vec![];
        while let Some((p, v)) = todo.pop() {
            match p {
                Pattern::Var(i) => doors.push(Do::Let(*i, v)),
                Pattern::Is(e) => doors.push(where_(equal(e, v))),
                Pattern::Con(s, k, ps) => {
                    let parts: Vec<(&Pattern, Id)> = ps.iter().zip(self.core.fields(*s, *k)).map(|(p, s)| (p, self.named(p, s))).collect();
                    doors.push(Do::Open(v, *s, *k, parts.iter().map(|x| x.1).collect(), vec![]));
                    self.later(&mut todo, parts, span);
                }
                Pattern::First(a, b) => {
                    let Sort::List(s) = &v.sort else { unreachable!("a list is taken apart") };
                    let (x, l) = (self.named(a, (**s).clone()), self.named(b, v.sort.clone()));
                    doors.push(Do::First(v, x, l, vec![]));
                    self.later(&mut todo, vec![(a, x), (b, l)], span);
                }
            }
        }
        doors.extend(when.map(|w| where_(w.clone())));
        nest(doors, then)
    }

    /// A variable has its name already; what is made of parts is taken apart next, in order.
    fn later<'p>(&self, todo: &mut Vec<(&'p Pattern, E)>, parts: Vec<(&'p Pattern, Id)>, span: Span) {
        let more = parts.into_iter().rev().filter(|(p, _)| !matches!(p, Pattern::Var(_)));
        todo.extend(more.map(|(p, i)| (p, self.var(i, span))));
    }

    fn named(&mut self, p: &Pattern, s: Sort) -> Id {
        if let Pattern::Var(i) = p { *i } else { self.fresh(s) }
    }
}
