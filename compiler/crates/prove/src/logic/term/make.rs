//! Terms made of terms: what is plain is worked out at once, so that a statement known to be true is `YES`.
use super::*;

impl Terms<'_> {
    pub fn num(&mut self, n: i128, s: Sort) -> Term {
        self.add(Node::Num(Int::new(n < 0, n.unsigned_abs())), s)
    }
    pub fn not(&mut self, a: Term) -> Term {
        self.sign(Op::Not, vec![a], Sort::Bool)
    }
    pub fn and(&mut self, v: Vec<Term>) -> Term {
        v.into_iter().fold(YES, |a, b| self.both(Op::And, a, b))
    }
    pub fn or(&mut self, v: Vec<Term>) -> Term {
        v.into_iter().fold(NO, |a, b| self.both(Op::Or, a, b))
    }
    pub fn equal(&mut self, a: Term, b: Term) -> Term {
        self.both(Op::Equal, a, b)
    }
    pub fn among(&mut self, x: Term, s: Term) -> Term {
        self.both(Op::In, x, s)
    }
    pub fn at_most(&mut self, a: Term, b: Term) -> Term {
        self.both(Op::AtMost, a, b)
    }
    pub fn less(&mut self, a: Term, b: Term) -> Term {
        self.both(Op::Less, a, b)
    }
    fn both(&mut self, op: Op, a: Term, b: Term) -> Term {
        self.sign(op, vec![a, b], Sort::Bool)
    }
    /// Whether it is made by one of these constructors.
    pub fn made_by(&mut self, by: Vec<usize>, x: Term) -> Term {
        self.app(Form::Made(by), vec![x], Sort::Bool)
    }
    pub fn choose(&mut self, q: Term, a: Term, b: Term, s: Sort) -> Term {
        self.app(Form::If, vec![q, a, b], s)
    }
    pub fn at(&mut self, map: Term, k: &[Term], s: Sort) -> Term {
        self.app(Form::At, [&[map], k].concat(), s)
    }
    pub fn plain(&mut self, map: Term) -> Term {
        self.app(Form::Plain, vec![map], Sort::Bool)
    }
    pub fn size_of(&mut self, x: Term, s: Sort) -> Term {
        self.sign(Op::Size, vec![x], s)
    }
    /// Whether the number that `op` works out of these is in this range; `YES` where that is plain.
    pub fn stays(&mut self, op: Op, v: &[Term], to: Low) -> Term {
        let least = v.iter().filter_map(|a| self.low(*a)).min().unwrap_or(Low::Int);
        match (op, to) {
            (_, Low::Int) => YES,
            (Op::Take, Low::Nat) => self.at_most(v[1], v[0]),
            (Op::Take, _) => self.less(v[1], v[0]),
            _ if least >= to => YES,
            _ => {
                let n = self.sign(op, v.to_vec(), INT);
                self.above(n, &INT, to)
            }
        }
    }
    /// Whether a number is in this range, seen as one of the sort `of`.
    pub fn above(&mut self, n: Term, of: &Sort, to: Low) -> Term {
        let first = self.num((to == Low::Pos) as i128, of.clone());
        self.at_most(first, n)
    }
    /// The keys with a row of a map that has one key.
    pub fn rows(&mut self, map: Term) -> Term {
        let Sort::Map(k, _) = self.sort[map].clone() else { return map };
        self.app(Form::Rows, vec![map], Sort::Set(Box::new(k[0].clone()), true))
    }
    /// The empty list, or the empty set.
    pub fn nil(&mut self, s: &Sort) -> Term {
        let form = if matches!(s, Sort::Set(..)) { Form::Set } else { Form::Nil };
        self.app(form, vec![], s.clone())
    }
    /// What is in a list or in a set, as a set.
    pub fn elements(&mut self, t: Term) -> Term {
        match self.sort[t].clone() {
            Sort::List(e) => self.app(Form::Elements, vec![t], Sort::Set(e, true)),
            _ => t,
        }
    }
    /// A field of a value, as CORE writes it: with the place it has in every constructor that has a field of that name.
    pub fn field(&mut self, e: Term, k: usize, j: usize) -> Term {
        let core = self.core;
        let Sort::Name(s) = self.sort[e] else { return e };
        let cons = core.sorts[s].cons.as_deref().unwrap_or(&[]);
        let (name, sort) = &cons[k].fields[j];
        let place = |(k, c): (usize, &Con)| c.fields.iter().position(|f| f.0 == *name).map(|j| (k, j));
        let at = if name.is_some() { cons.iter().enumerate().filter_map(place).collect() } else { vec![(k, j)] };
        self.app(Form::Field(at), vec![e], sort.clone())
    }

    pub fn app(&mut self, f: Form, v: Vec<Term>, s: Sort) -> Term {
        let plain = match (&f, &v[..]) {
            (Form::Field(at), [e]) => self.plain_field(at, *e),
            (Form::Made(by), [e]) => self.con(*e).map(|(k, _)| by.contains(&k) as Term),
            (Form::If, [YES, a, _]) | (Form::If, [NO, _, a]) => Some(*a),
            (Form::If, [_, a, b]) if a == b => Some(*a),
            (Form::Cast, [a]) => self.plain_cast(*a, &s),
            _ => None,
        };
        plain.unwrap_or_else(|| self.add(Node::App(f, v), s))
    }

    fn con(&self, t: Term) -> Option<(usize, &[Term])> {
        if matches!(self.node[t], Node::App(Form::Con(..), _)) { self.made_of(t) } else { None }
    }
    fn plain_field(&self, at: &[(usize, usize)], e: Term) -> Option<Term> {
        let (k, v) = self.con(e)?;
        at.iter().find(|x| x.0 == k).map(|x| v[x.1])
    }
    fn plain_cast(&mut self, a: Term, s: &Sort) -> Option<Term> {
        if self.sort[a] == *s {
            return Some(a);
        }
        match (self.number(a), s) {
            (Some(n), Sort::Num(k)) if n.is(*k) => Some(self.add(Node::Num(n), s.clone())),
            _ => None,
        }
    }

    /// A sign on these.
    pub fn sign(&mut self, op: Op, v: Vec<Term>, s: Sort) -> Term {
        let plain = match (op, &v[..]) {
            (Op::Not, [a]) => self.plain_not(*a),
            (Op::And, [a, b]) => plain_and(*a, *b, YES, NO),
            (Op::Or, [a, b]) => plain_and(*a, *b, NO, YES),
            (Op::Equal, [a, b]) => self.plain_equal(*a, *b),
            (Op::Less | Op::AtMost, [a, b]) => self.plain_less(op, *a, *b),
            (Op::Add | Op::Take | Op::Times, [a, b]) => self.plain_number(op, *a, *b, &s),
            (Op::In, [_, c]) if self.is_empty_set(*c) || matches!(&self.node[*c], Node::App(Form::Nil, _)) => Some(NO),
            (Op::Head | Op::Tail, [l]) => match &self.node[*l] {
                Node::App(Form::Op(Op::First), w) => Some(w[(op == Op::Tail) as usize]),
                _ => None,
            },
            (Op::Union, [a, b]) if self.is_empty_set(*a) => Some(*b),
            (Op::Union, [a, b]) if self.is_empty_set(*b) || a == b => Some(*a),
            _ => None,
        };
        plain.unwrap_or_else(|| self.add(Node::App(Form::Op(op), v), s))
    }

    fn is_empty_set(&self, t: Term) -> bool {
        matches!(&self.node[t], Node::App(Form::Set, w) if w.is_empty())
    }
    fn plain_not(&self, a: Term) -> Option<Term> {
        match &self.node[a] {
            Node::Bool(b) => Some(!b as Term),
            Node::App(Form::Op(Op::Not), w) => Some(w[0]),
            _ => None,
        }
    }
    fn plain_equal(&mut self, a: Term, b: Term) -> Option<Term> {
        if a == b {
            return Some(YES);
        }
        match (&self.node[a], &self.node[b]) {
            (Node::Num(a), Node::Num(b)) => Some((a == b) as Term),
            (Node::Bool(_), Node::Bool(_)) => Some(NO),
            (Node::Bool(x), _) => Some(if *x { b } else { self.not(b) }),
            (_, Node::Bool(x)) => Some(if *x { a } else { self.not(a) }),
            (Node::App(Form::Con(_, j), _), Node::App(Form::Con(_, k), _)) if j != k => Some(NO),
            // Written in one order only.
            _ if a > b => Some(self.add(Node::App(Form::Op(Op::Equal), vec![b, a]), Sort::Bool)),
            _ => None,
        }
    }
    fn plain_less(&self, op: Op, a: Term, b: Term) -> Option<Term> {
        if a == b {
            return Some((op == Op::AtMost) as Term);
        }
        let (a, b) = (self.number(a)?, self.number(b)?);
        Some((if op == Op::Less { a < b } else { a <= b }) as Term)
    }
    fn plain_number(&mut self, op: Op, a: Term, b: Term, s: &Sort) -> Option<Term> {
        let (a, b) = (self.number(a)?, self.number(b)?);
        let n = match op {
            Op::Add => a.plus(b),
            Op::Take => a.plus(b.minus()),
            _ => a.times(b),
        }?;
        Some(self.add(Node::Num(n), s.clone()))
    }

    /// Any two in a set of tuples with the same value in field `j` are the same: `!exists x, y . x in s && y in s && ..`.
    pub fn one_for_each(&mut self, set: Term, of: &Sort, j: usize) -> Term {
        let Sort::Name(s) = of else { return YES };
        let Some([con]) = self.core.sorts[*s].cons.as_deref() else { return YES };
        if let Some(t) = self.keyed.get(&(set, j)) {
            return *t;
        }
        let at = Default::default();
        let ids = [self.var("one", of), self.var("other", of), self.var("set", &self.sort[set].clone())];
        let [x, y] = [ids[0], ids[1]].map(|i| expr(at, of.clone(), Kind::Var(i)));
        let all = expr(at, self.sort[set].clone(), Kind::Var(ids[2]));
        let (n, f) = &con.fields[j];
        let field = |x: &E| expr(at, f.clone(), Kind::Field(vec![(0, j)], x.clone(), n.clone().unwrap_or_default()));
        let among = |x: &E| expr(at, Sort::Bool, Kind::Op(Op::In, vec![x.clone(), all.clone()]));
        let differ = not(&equal(&x, y.clone()));
        let body = and(and(among(&x), among(&y)), and(equal(&field(&x), field(&y)), differ));
        let some = expr(at, Sort::Bool, Kind::Some(ids[..2].to_vec(), body));
        let t = self.of(&some, &Env::from([(ids[2], set)]));
        let t = self.not(t);
        self.keyed.insert((set, j), t);
        t
    }
}

/// Of two statements joined by `&&`, where `unit` is true and `zero` is false; `||` has them the other way round.
fn plain_and(a: Term, b: Term, unit: Term, zero: Term) -> Option<Term> {
    if a == unit {
        Some(b)
    } else if b == unit {
        Some(a)
    } else if a == zero || b == zero {
        Some(zero)
    } else {
        None
    }
}
