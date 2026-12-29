//! A term that reads a key, seen from far away: at which few keys it may be something of its own, and what it is at every other
//! key. So `m(k) == x && k != n` is `m(k) == x` at the rows of `m` and at `n`, and everywhere else what `m` has there is `x` or not.
//!
//! In what is told here, a map read with no key, `m()`, is what `m` has where it has no row.
use crate::tree::*;
use crate::walk::{bound, free, inside, reaches, with_inside};

/// Keys that may be told from the others.
#[derive(Clone, Debug)]
pub enum Near {
    /// This one: it is compared with it.
    Is(E),
    /// The elements of this list or set.
    In(E),
    /// The rows of this map: from each, the parts at these places.
    Rows(E, Vec<usize>),
}

/// The term as it is at every key but the near ones; none where a key is used in another way than to be compared, looked for
/// or read at. `open` are variables that have no value yet, beside the keys: no near key is told by them.
pub fn elsewhere(core: &Core, keys: &[Id], open: &[Id], e: &E) -> (Vec<Near>, Option<E>) {
    let mut s = Seen { core, keys, open, within: vec![], near: vec![] };
    let far = s.term(e);
    (s.near, far)
}

/// What bounds a variable that has a sort without end: the near keys, and that the conditions can hold elsewhere, for some
/// values of the variables that are open beside it. When it is false no other value can be meant.
pub fn bounded(core: &Core, i: Id, open: &[Id], that: &[E]) -> Option<(Vec<Near>, E)> {
    let open: Vec<Id> = open.iter().copied().filter(|j| *j != i).collect();
    let (mut near, mut far) = (vec![], None);
    for e in that.iter().filter(|e| free(e).contains(&i)) {
        let (n, Some(f)) = elsewhere(core, &[i], &open, e) else { continue };
        near.extend(n);
        far = Some(match far {
            Some(g) => both(&g, &f),
            None => f,
        });
    }
    let far = far.filter(|f| !near.is_empty() && !is(f, true))?;
    let mut others = free(&far);
    others.retain(|j| open.contains(j));
    others.sort();
    others.dedup();
    let far = if others.is_empty() { far } else { expr(far.span, Sort::Bool, Kind::Some(others, far)) };
    Some((near, far))
}

struct Seen<'c> {
    core: &'c Core,
    keys: &'c [Id],
    open: &'c [Id],
    /// The variables bound between the whole term and where we are.
    within: Vec<Id>,
    near: Vec<Near>,
}

impl Seen<'_> {
    fn term(&mut self, e: &E) -> Option<E> {
        if !free(e).iter().any(|i| self.keys.contains(i)) {
            return Some(e.clone());
        }
        match &e.kind {
            // The key itself is the value: nothing is told of it elsewhere.
            Kind::Var(_) => None,
            Kind::Op(op @ (Op::And | Op::Or), v) => self.either(e, *op, &v[0], &v[1]),
            Kind::Op(Op::Not, v) => self.term(&v[0]).map(|a| if let Kind::Bool(b) = a.kind { truth(e, !b) } else { not(&a) }),
            Kind::If(c, a, b) => match self.term(c)? {
                c if is(&c, true) => self.term(a),
                c if is(&c, false) => self.term(b),
                c => Some(with_inside(e, vec![c, self.term(a)?, self.term(b)?])),
            },
            Kind::Op(Op::Equal, v) if self.is_key(&v[0]) && self.known(&v[1]) => self.far_from(Near::Is(v[1].clone()), e),
            Kind::Op(Op::Equal, v) if self.is_key(&v[1]) && self.known(&v[0]) => self.far_from(Near::Is(v[0].clone()), e),
            Kind::Op(Op::In, v) if self.is_key(&v[0]) && self.known(&v[1]) => self.far_from(Near::In(v[1].clone()), e),
            Kind::At(m, k) => match (&m.kind, self.places(k)) {
                (Kind::Map(v, b), _) => self.term(&put(b, v, k)),
                (_, Some(p)) if self.known(m) => {
                    self.near.push(Near::Rows(m.clone(), p));
                    Some(expr(e.span, e.sort.clone(), Kind::At(m.clone(), vec![])))
                }
                _ => self.parts(e),
            },
            Kind::Call(f, v) => self.parts(e).or_else(|| self.unfolded(*f, v)),
            _ => self.parts(e),
        }
    }

    fn far_from(&mut self, n: Near, e: &E) -> Option<E> {
        self.near.push(n);
        Some(truth(e, false))
    }

    /// One side can be enough.
    fn either(&mut self, e: &E, op: Op, a: &E, b: &E) -> Option<E> {
        let enough = op == Op::Or;
        match (self.term(a), self.term(b)) {
            (Some(a), _) if is(&a, enough) => Some(a),
            (_, Some(b)) if is(&b, enough) => Some(b),
            (Some(a), Some(b)) if is(&a, !enough) => Some(b),
            (Some(a), Some(b)) if is(&b, !enough) => Some(a),
            (Some(a), Some(b)) => Some(with_inside(e, vec![a, b])),
            _ => None,
        }
    }

    fn parts(&mut self, e: &E) -> Option<E> {
        let before = self.within.len();
        self.within.extend(bound(e));
        let v: Option<Vec<E>> = inside(e).into_iter().map(|e| self.term(e)).collect();
        self.within.truncate(before);
        v.map(|v| with_inside(e, v))
    }

    /// A map of one equation, that is for every value, is what it says; not one that comes back to itself.
    fn unfolded(&mut self, f: Id, args: &[E]) -> Option<E> {
        let [c] = &self.core.funs[f].cases.as_ref()?[..] else { return None };
        if c.when.is_some() || reaches(self.core, f, f) {
            return None;
        }
        let name = |p: &Pattern| if let Pattern::Var(i) = p { Some(*i) } else { None };
        let names: Vec<Id> = c.with.iter().map(name).collect::<Option<_>>()?;
        self.term(&put(&c.result, &names, args))
    }

    fn is_key(&self, e: &E) -> bool {
        matches!((&e.kind, self.keys), (Kind::Var(i), [k]) if i == k)
    }
    /// Told outside of the term: nothing in it is the key, is open, or gets its value inside.
    fn known(&self, e: &E) -> bool {
        !free(e).iter().any(|i| self.keys.contains(i) || self.open.contains(i) || self.within.contains(i))
    }
    /// Where the keys stand among the arguments, each once; the others are what they are.
    fn places(&self, k: &[E]) -> Option<Vec<usize>> {
        let at = |i: &Id| k.iter().position(|e| matches!(e.kind, Kind::Var(j) if j == *i));
        let p: Vec<usize> = self.keys.iter().map(at).collect::<Option<_>>()?;
        k.iter().enumerate().all(|(j, e)| p.contains(&j) || !free(e).iter().any(|i| self.keys.contains(i))).then_some(p)
    }
}

/// The term with these for its variables. Every binder has a variable of its own, so nothing is caught.
fn put(e: &E, names: &[Id], args: &[E]) -> E {
    if let Kind::Var(i) = &e.kind {
        return names.iter().position(|j| j == i).map_or_else(|| e.clone(), |k| args[k].clone());
    }
    with_inside(e, inside(e).into_iter().map(|e| put(e, names, args)).collect())
}

fn is(e: &E, b: bool) -> bool {
    matches!(e.kind, Kind::Bool(c) if b == c)
}
fn truth(e: &E, b: bool) -> E {
    expr(e.span, Sort::Bool, Kind::Bool(b))
}
/// `a && b`.
fn both(a: &E, b: &E) -> E {
    if is(a, false) || is(b, true) {
        a.clone()
    } else if is(b, false) || is(a, true) {
        b.clone()
    } else {
        and(a.clone(), b.clone())
    }
}
