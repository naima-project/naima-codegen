//! A term read as the interpreter does, from the left, with what holds at each place: what every operation in it needs.
use super::*;
use core_lang::walk::{built, is_opened, finite, inside};
use std::collections::HashMap;

impl Needs<'_> {
    /// Adds what the term needs; `way.when` is given back as it came.
    pub fn read(&mut self, e: &E, env: &Env, way: &mut Way) {
        let deep = way.when.len();
        match &e.kind {
            Kind::Op(op @ (Op::And | Op::Or), v) => {
                self.read(&v[0], env, way);
                self.read_when(&v[0], *op == Op::And, &v[1], env, way);
            }
            Kind::If(c, a, b) => {
                self.read(c, env, way);
                self.read_when(c, true, a, env, way);
                way.when.truncate(deep);
                self.read_when(c, false, b, env, way);
            }
            Kind::Let(i, a, b) => {
                self.read(a, env, way);
                let mut env = env.clone();
                env.insert(*i, self.t.of(a, &env));
                self.read(b, &env, way);
            }
            Kind::Some(v, b) | Kind::Map(v, b) => self.read_for_every(v, b, env, way),
            Kind::Such(i, b) => self.read_for_every(&[*i], b, env, way),
            Kind::Op(Op::Equal, v) if v.iter().any(is_opened) => self.read_equal(&v[0], &v[1], env, way),
            _ => {
                inside(e).into_iter().for_each(|e| self.read(e, env, way));
                let v = self.t.of_parts(e, env);
                self.read_itself(e, v, way);
            }
        }
        way.when.truncate(deep);
    }

    /// The parts of what is written with a constructor are read only where the other side has that constructor.
    fn read_equal(&mut self, a: &E, b: &E, env: &Env, way: &mut Way) {
        match (built(a), built(b)) {
            (Some((j, v)), Some((k, w))) => {
                if j == k {
                    v.iter().zip(&w).for_each(|(a, b)| self.read_equal(a, b, env, way));
                }
            }
            (None, None) => [a, b].into_iter().for_each(|e| self.read(e, env, way)),
            (x, _) => {
                let (a, e) = if x.is_none() { (a, b) } else { (b, a) };
                self.read(a, env, way);
                let a = self.t.of(a, env);
                self.read_built(a, e, env, way);
            }
        }
    }
    fn read_built(&mut self, a: Term, e: &E, env: &Env, way: &mut Way) {
        let Some((k, v)) = built(e) else { return self.read(e, env, way) };
        let deep = way.when.len();
        let list = matches!(e.sort, Sort::List(_));
        way.when.push(if list {
            let nil = self.t.nil(&e.sort);
            let none = self.t.equal(a, nil);
            if k == 0 { none } else { self.t.not(none) }
        } else {
            self.t.made_by(vec![k], a)
        });
        for (j, e) in v.iter().enumerate() {
            let part = match (list, j) {
                (true, 0) => self.t.app(Form::Op(Op::Head), vec![a], e.sort.clone()),
                (true, _) => self.t.app(Form::Op(Op::Tail), vec![a], e.sort.clone()),
                (false, j) => self.t.app(Form::Field(vec![(k, j)]), vec![a], e.sort.clone()),
            };
            self.read_built(part, e, env, way);
        }
        way.when.truncate(deep);
    }

    pub fn read_all(&mut self, v: &[E], env: &Env, way: &mut Way) {
        v.iter().for_each(|e| self.read(e, env, way));
    }
    /// `e`, where `c` is true, or false.
    fn read_when(&mut self, c: &E, is: bool, e: &E, env: &Env, way: &mut Way) {
        let c = self.t.of(c, env);
        way.when.push(if is { c } else { self.t.not(c) });
        self.read(e, env, way);
    }
    fn read_for_every(&mut self, v: &[Id], b: &E, env: &Env, way: &mut Way) {
        let mut env = env.clone();
        for i in v {
            let (n, s) = &self.t.core.vars[*i];
            env.insert(*i, self.t.free(n, s));
        }
        self.read(b, &env, way);
    }

    /// The operation itself, on these values.
    fn read_itself(&mut self, e: &E, v: Vec<Term>, way: &mut Way) {
        let need = match &e.kind {
            Kind::Call(f, _) => return self.read_call(*f, v, e.span, way),
            Kind::Field(at, a, name) => self.need_of_field(at, &a.sort, name, v),
            Kind::Cast(a) => {
                let goal = self.fits_in(&a.sort, &e.sort, v[0]);
                Some((Check::Partial, self.no_number(&e.sort), goal))
            }
            Kind::Op(op, _) => self.need_of_sign(*op, &e.sort, &v),
            Kind::At(m, k) => self.need_of_row(&m.sort, k.len(), &v),
            _ => None,
        };
        if let Some((check, what, goal)) = need.filter(|n| n.2 != YES) {
            way.needs.push(Need { check, span: e.span, what, when: way.when.clone(), goal, by: vec![] });
        }
    }

    /// What the map needs, of these values.
    fn read_call(&mut self, f: Id, v: Vec<Term>, span: Span, way: &mut Way) {
        if let Some(c) = &mut self.calls {
            c.push(Called { fun: f, values: v.clone(), when: way.when.clone(), span });
        }
        let (names, needs) = self.of[f].clone();
        let with: HashMap<Term, Term> = names.into_iter().zip(v).collect();
        for n in needs {
            let mut seen = with.clone();
            let mut when = way.when.clone();
            when.extend(n.when.iter().map(|t| self.t.put(*t, &mut seen)));
            let goal = self.t.put(n.goal, &mut seen);
            if goal != YES {
                way.needs.push(Need { when, goal, by: [&[span], &n.by[..]].concat(), ..n });
            }
        }
    }

    fn need_of_field(&mut self, at: &[(usize, usize)], of: &Sort, name: &str, v: Vec<Term>) -> Option<(Check, String, Term)> {
        let Sort::Name(s) = of else { return None };
        if at.len() >= self.t.core.sorts[*s].cons.as_ref().map_or(0, |c| c.len()) {
            return None;
        }
        let goal = self.t.made_by(at.iter().map(|x| x.0).collect(), v[0]);
        Some((Check::Partial, format!("there may be no `{name}`"), goal))
    }

    fn need_of_sign(&mut self, op: Op, to: &Sort, v: &[Term]) -> Option<(Check, String, Term)> {
        let of = self.t.sort[v[0]].clone();
        let (what, goal) = match (op, to) {
            (Op::Div | Op::Mod, Sort::Num(_)) => {
                let zero = self.t.num(0, self.t.sort[v[1]].clone());
                let goal = if self.t.low(v[1]) == Some(Low::Pos) { YES } else { self.t.less(zero, v[1]) };
                ("it may be divided by 0".into(), goal)
            }
            (Op::Add | Op::Take | Op::Times, Sort::Num(n)) => (self.no_number(to), self.t.stays(op, v, n.low)),
            (Op::Head | Op::Tail | Op::End | Op::Front | Op::Pick, _) => {
                let nil = self.t.nil(&of);
                let none = self.t.equal(v[0], nil);
                (format!("`{}` of what may be empty", format!("{op:?}").to_lowercase()), self.t.not(none))
            }
            (Op::Nth, _) => {
                let n = self.t.size_of(v[0], NAT);
                ("a place that may be after the end of the list".into(), self.t.less(v[1], n))
            }
            _ => return None,
        };
        Some((Check::Partial, what, goal))
    }

    /// Only of a map with one key that has no end, and that says neither true or false nor a set: these are read as they are.
    fn need_of_row(&mut self, of: &Sort, keys: usize, v: &[Term]) -> Option<(Check, String, Term)> {
        let Sort::Map(k, r) = of else { return None };
        if matches!(**r, Sort::Bool | Sort::Set(..)) || k.iter().all(|k| finite(self.t.core, k)) || keys != 1 {
            return None;
        }
        let rows = self.t.app(Form::Rows, vec![v[0]], Sort::Set(Box::new(k[0].clone()), true));
        let row = self.t.among(v[1], rows);
        let plain = self.t.plain(v[0]);
        Some((Check::Row, "a row that may not be there is read as if it were one".into(), self.t.or(vec![plain, row])))
    }

    fn no_number(&self, s: &Sort) -> String {
        format!("a number that may be no `{}`", self.t.core.sort(s))
    }
    fn fits_in(&mut self, from: &Sort, to: &Sort, a: Term) -> Term {
        match (from, to) {
            (Sort::Num(x), Sort::Num(y)) if x.low < y.low => self.t.above(a, from, y.low),
            (Sort::List(x) | Sort::Set(x, _), Sort::List(y) | Sort::Set(y, _)) => {
                // A collection of numbers: nobody looks at each of them.
                if **x == Sort::Any || self.fits_in(x, y, NO) == YES { YES } else { NO }
            }
            _ => YES,
        }
    }
}
