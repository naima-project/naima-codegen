//! Signs as Rust.
use super::body::Body;
use super::list_of;
use super::sort::copied;
use core_lang::tree::{Low as Range, *};
use core_lang::walk::{built, free, is_opened, uncast};

/// The element, of a set written with one.
pub fn one_in(e: &E) -> Option<&E> {
    match &uncast(e).kind {
        Kind::Set(x) if x.len() == 1 => Some(&x[0]),
        _ => None,
    }
}
/// A variable, a number, or made of these.
fn is_plain(e: &E) -> bool {
    match &e.kind {
        Kind::Var(_) | Kind::Bool(_) | Kind::Num(_) => true,
        Kind::Con(_, _, v) => v.iter().all(is_plain),
        _ => false,
    }
}

impl Body<'_, '_> {
    pub fn sign(&mut self, e: &E, op: Op, v: &[E]) -> String {
        let at = self.m.at(e.span);
        match op {
            Op::Not => format!("!{}", self.own(&v[0])),
            Op::And => format!("({} && {})", self.own(&v[0]), self.own(&v[1])),
            Op::Or => format!("({} || {})", self.own(&v[0]), self.own(&v[1])),
            Op::Equal => self.equal(v, at),
            Op::Less => self.less(v, at),
            Op::AtMost => self.at_most(v, at),
            Op::Add => self.number("add", e, v, at),
            Op::Times => self.number("times", e, v, at),
            Op::Max => self.number("most", e, v, at),
            Op::Min => self.number("fewest", e, v, at),
            Op::Take => self.number_above_0("take", e, v, at),
            Op::Div => self.number_above_0("div", e, v, at),
            Op::Mod => self.number_above_0("left", e, v, at),
            Op::Size => format!("(({}).len() as {})", self.seen(&v[0]), self.m.sort(&e.sort)),
            Op::In => self.among(v, at),
            Op::Union => self.of_sets(("union", "with_one"), "add", v),
            Op::Minus => self.of_sets(("minus", "without"), "take_out", v),
            Op::Meet => format!("rt::meet({})", self.both(v)),
            Op::Join => format!("rt::join({}, {})", self.seen(&v[0]), self.seen(&v[1])),
            Op::First => format!("rt::put_first({}, {})", self.own(&v[0]), self.seen(&v[1])),
            Op::Last => format!("rt::put_last({}, {})", self.seen(&v[0]), self.own(&v[1])),
            Op::Head => self.one_of("first", v, at),
            Op::Tail => self.one_of("rest", v, at),
            Op::End => self.one_of("end", v, at),
            Op::Front => self.one_of("front", v, at),
            Op::Pick => self.one_of("least", v, at),
            Op::Nth => {
                let t = format!("rt::nth({}, {} as u128, {at})", self.seen(&v[0]), self.own(&v[1]));
                self.tried(t)
            }
        }
    }

    fn both(&mut self, v: &[E]) -> String {
        format!("{}, {}", self.lend(&v[0]), self.lend(&v[1]))
    }

    /// A set made just now is changed; one that has a name is left as it is, and another is made.
    fn of_sets(&mut self, (new, by_one): (&str, &str), change: &str, v: &[E]) -> String {
        let one = one_in(&v[1]);
        let is_new = self.is_new(&v[0]);
        let set = if is_new { self.own(&v[0]) } else { self.lend(&v[0]) };
        // Only what goes in is needed as a value.
        let one = one.map(|x| if change == "add" { self.own(x) } else { self.reference(x) });
        match (one, is_new) {
            (Some(x), true) => format!("rt::{change}_one({set}, {x})"),
            (Some(x), false) => format!("rt::{by_one}({set}, {x})"),
            (None, true) => format!("rt::{change}_all({set}, {})", self.lend(&v[1])),
            (None, false) => format!("rt::{new}({set}, {})", self.lend(&v[1])),
        }
    }
    /// A reference, to a number too.
    pub fn reference(&mut self, e: &E) -> String {
        if copied(&e.sort) { format!("&{}", self.own(e)) } else { self.lend(e) }
    }
    /// Whether the value is made where it stands, and nobody else has it.
    pub fn is_new(&self, e: &E) -> bool {
        match &e.kind {
            Kind::Var(_) | Kind::Field(..) => false,
            Kind::Call(f, _) => !self.m.lends(*f),
            Kind::Cast(a) | Kind::Let(_, _, a) => self.is_new(a),
            Kind::If(_, a, b) => self.is_new(a) && self.is_new(b),
            _ => true,
        }
    }

    /// Two maps are asked at every key; all else is compared as Rust does.
    fn equal(&mut self, v: &[E], at: usize) -> String {
        if v.iter().any(is_opened) {
            let read = v.iter().flat_map(free).collect::<Vec<_>>();
            return self.before(read, |b| b.opened(&v[0], &v[1], at));
        }
        if self.m.has_map(&v[0].sort) {
            let t = format!("rt::Val::same({}, {at})", self.both(v));
            return self.tried(t);
        }
        if matches!(&v[1].kind, Kind::List(x) | Kind::Set(x) if x.is_empty()) {
            return match &uncast(&v[0]).kind {
                Kind::Op(Op::Minus, w) => format!("({}).is_subset({})", self.lend(&w[0]), self.lend(&w[1])),
                Kind::Op(Op::Meet, w) => format!("({}).is_disjoint({})", self.lend(&w[0]), self.lend(&w[1])),
                _ => format!("({}).is_empty()", self.seen(&v[0])),
            };
        }
        if let Some(t) = self.is_made_so(&v[0], &v[1]).or_else(|| self.is_made_so(&v[1], &v[0])) {
            return t;
        }
        format!("({} == {})", self.seen(&v[0]), self.seen(&v[1]))
    }
    /// Two terms of which one is written with a constructor, of parts that can stop: the constructor first, and then the parts.
    fn opened(&mut self, a: &E, b: &E, at: usize) -> String {
        match (built(a), built(b)) {
            (Some((j, _)), Some((k, _))) if j != k => "false".into(),
            (Some((_, v)), Some((_, w))) => {
                let each: Vec<String> = v.iter().zip(&w).map(|(a, b)| self.opened(a, b, at)).collect();
                if each.is_empty() { "true".into() } else { format!("({})", each.join(" && ")) }
            }
            (None, Some(_)) => {
                let a = self.seen(a);
                self.is_built(&a, b, at)
            }
            (Some(_), None) => self.opened(b, a, at),
            (None, None) => self.equal(&[a.clone(), b.clone()], at),
        }
    }
    /// `a` is a reference, of a list perhaps to a part of one.
    fn is_built(&mut self, a: &str, e: &E, at: usize) -> String {
        let Some((k, v)) = built(e) else {
            if copied(&e.sort) {
                return format!("*{a} == {}", self.own(e));
            }
            if !self.m.has_map(&e.sort) {
                return format!("{a} == {}", self.seen(e));
            }
            let a = if matches!(e.sort, Sort::List(_)) { format!("&({a}).to_vec()") } else { a.to_string() };
            let t = format!("rt::Val::same({a}, {}, {at})", self.lend(e));
            return self.tried(t);
        };
        let names: Vec<String> = v.iter().map(|_| self.unused("y")).collect();
        let (a, made) = match &e.kind {
            Kind::Con(s, k, _) => (a.to_string(), format!("{}{}", self.m.constructor(*s, *k), list_of(&names))),
            _ if k == 0 => return format!("({a}).is_empty()"),
            _ => (format!("&({a})[..]"), format!("[{}, {} @ ..]", names[0], names[1])),
        };
        let one = |(j, (n, x)): (usize, (&String, &E))| {
            let is_boxed = matches!(&e.kind, Kind::Con(s, k, _) if self.m.is_boxed(*s, *k, j));
            self.is_built(&if is_boxed { format!("&**{n}") } else { n.clone() }, x, at)
        };
        let same: Vec<String> = names.iter().zip(&v).enumerate().map(one).collect();
        if same.is_empty() { format!("matches!({a}, {made})") } else { format!("matches!({a}, {made} if {})", same.join(" && ")) }
    }

    /// Compared with what a constructor makes of values that have a name: part by part, and nothing is made.
    fn is_made_so(&mut self, a: &E, b: &E) -> Option<String> {
        let Kind::Con(s, k, v) = &uncast(b).kind else { return None };
        // A pattern does not look into a `Box`.
        if v.iter().all(|e| copied(&e.sort)) || !v.iter().all(is_plain) || self.opens_a_box(uncast(b)) {
            return None;
        }
        let a = self.seen(a);
        let mut same = vec![];
        let made = self.parts(*s, *k, v, &mut same);
        Some(if same.is_empty() { format!("matches!({a}, {made})") } else { format!("matches!({a}, {made} if {})", same.join(" && ")) })
    }
    fn opens_a_box(&self, e: &E) -> bool {
        matches!(&e.kind, Kind::Con(s, k, v) if self.m.has_boxed(*s, *k) || v.iter().any(|e| self.opens_a_box(e)))
    }
    /// The constructor as a pattern, and what each of its parts must be.
    fn parts(&mut self, s: Id, k: usize, v: &[E], same: &mut Vec<String>) -> String {
        let mut names = vec![];
        for e in v {
            if let Kind::Con(s, k, v) = &e.kind {
                names.push(self.parts(*s, *k, v, same));
                continue;
            }
            let n = self.unused("y");
            same.push(format!("{n} == {}", if copied(&e.sort) { format!("&{}", self.own(e)) } else { self.seen(e) }));
            names.push(n);
        }
        format!("{}{}", self.m.constructor(s, k), list_of(&names))
    }

    /// Of sets `<` is "part of, and not all", which is not the order of Rust.
    fn less(&mut self, v: &[E], at: usize) -> String {
        if !self.m.has_set(&v[0].sort) {
            return format!("({} < {})", self.given(&v[0]), self.given(&v[1]));
        }
        let t = format!("rt::Val::less({}, {at})", self.both(v));
        self.tried(t)
    }
    fn at_most(&mut self, v: &[E], at: usize) -> String {
        if !self.m.has_set(&v[0].sort) {
            return format!("({} <= {})", self.given(&v[0]), self.given(&v[1]));
        }
        if matches!(v[0].sort, Sort::Set(..)) {
            return format!("({}).is_subset({})", self.lend(&v[0]), self.lend(&v[1]));
        }
        let two = self.both(v);
        let (less, same) = (self.tried(format!("rt::Val::less({two}, {at})")), self.tried(format!("rt::Val::same({two}, {at})")));
        format!("({less} || {same})")
    }

    fn among(&mut self, v: &[E], at: usize) -> String {
        let (x, of) = (self.lend(&v[0]), self.seen(&v[1]));
        if matches!(v[1].sort, Sort::List(_)) && self.m.has_map(&v[0].sort) {
            return self.tried(format!("rt::among({x}, {of}, {at})"));
        }
        format!("({of}).contains({x})")
    }

    fn one_of(&mut self, f: &str, v: &[E], at: usize) -> String {
        let t = format!("rt::{f}({}, {at})", self.seen(&v[0]));
        self.tried(t)
    }

    /// Two numbers, worked out in the sort of the result.
    fn number(&mut self, f: &str, e: &E, v: &[E], at: usize) -> String {
        debug_assert!(v.iter().all(|x| copied(&x.sort)));
        let t = format!("rt::{f}::<{}>({}, {}, {at})", self.m.sort(&e.sort), self.own(&v[0]), self.own(&v[1]));
        self.tried(t)
    }
    /// The same, where two numbers above 0 can give 0.
    fn number_above_0(&mut self, f: &str, e: &E, v: &[E], at: usize) -> String {
        let t = self.number(f, e, v, at);
        if !matches!(&e.sort, Sort::Num(n) if n.low == Range::Pos) {
            return t;
        }
        self.tried(format!("rt::above_0::<{}>({t}, {at})", self.m.sort(&e.sort)))
    }
}
