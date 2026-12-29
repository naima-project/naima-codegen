//! From CORE to terms: a term with what its variables are, a pattern with the value it is set beside.
use super::*;
use core_lang::walk::{free, inside};

impl Terms<'_> {
    /// A term of CORE where the variables are these.
    pub fn of(&mut self, e: &E, env: &Env) -> Term {
        let s = e.sort.clone();
        match &e.kind {
            Kind::Var(i) => env.get(i).copied().unwrap_or_else(|| self.unbound(*i, s)),
            Kind::Bool(b) => *b as Term,
            Kind::Num(n) => self.add(Node::Num(Int::new(false, *n)), s),
            Kind::List(_) => self.list(e, env),
            Kind::Set(_) => self.set(e, env),
            Kind::Con(i, k, _) => self.form(Form::Con(*i, *k), e, env),
            Kind::Field(at, ..) => self.form(Form::Field(at.clone()), e, env),
            Kind::Made(by, ..) => self.form(Form::Made(by.clone()), e, env),
            Kind::Call(f, _) => self.form(Form::Fun(*f), e, env),
            Kind::Cast(_) => self.form(Form::Cast, e, env),
            Kind::If(..) => self.form(Form::If, e, env),
            Kind::At(..) => self.form(Form::At, e, env),
            Kind::Put(..) => self.form(Form::Put, e, env),
            Kind::Op(op, _) => {
                let v = self.of_parts(e, env);
                self.sign(*op, v, s)
            }
            Kind::Let(i, a, b) => {
                let a = self.of(a, env);
                self.of(b, &with(env, *i, a))
            }
            Kind::Some(v, b) => self.bind(Binder::Some, v, b, env, s),
            Kind::Such(i, b) => self.bind(Binder::Such, &[*i], b, env, s),
            Kind::Map(v, b) => self.bind(Binder::Map, v, b, env, s),
        }
    }

    pub fn of_all(&mut self, v: &[E], env: &Env) -> Vec<Term> {
        v.iter().map(|e| self.of(e, env)).collect()
    }
    /// What is right inside, in the order of the text.
    pub fn of_parts(&mut self, e: &E, env: &Env) -> Vec<Term> {
        inside(e).into_iter().map(|e| self.of(e, env)).collect()
    }
    fn form(&mut self, f: Form, e: &E, env: &Env) -> Term {
        let v = self.of_parts(e, env);
        self.app(f, v, e.sort.clone())
    }
    /// A name that nobody bound: any value, the same wherever it is read.
    fn unbound(&mut self, i: Id, s: Sort) -> Term {
        let n = self.var_of(i).0.clone();
        self.add(Node::Free(usize::MAX - i, n), s)
    }
    fn list(&mut self, e: &E, env: &Env) -> Term {
        let v = self.of_parts(e, env);
        let nil = self.nil(&e.sort);
        v.into_iter().rev().fold(nil, |l, x| self.sign(Op::First, vec![x, l], e.sort.clone()))
    }
    fn set(&mut self, e: &E, env: &Env) -> Term {
        let mut v = self.of_parts(e, env);
        v.sort();
        v.dedup();
        self.app(Form::Set, v, e.sort.clone())
    }

    fn bind(&mut self, by: Binder, vars: &[Id], b: &E, env: &Env, s: Sort) -> Term {
        let free = self.free_in.entry(Body(b.clone())).or_insert_with(|| {
            let mut v = free(b);
            v.sort();
            v.dedup();
            v
        });
        let with = free.iter().filter(|i| !vars.contains(i)).filter_map(|i| env.get(i).map(|t| (*i, *t))).collect();
        self.add(Node::Bind(by, vars.to_vec(), Body(b.clone()), with), s)
    }
    /// The body of a `Bind` with these values.
    pub fn open(&mut self, t: Term, v: &[Term]) -> Term {
        let Node::Bind(_, vars, b, with) = self.node[t].clone() else { return t };
        let env: Env = with.into_iter().chain(vars.into_iter().zip(v.iter().copied())).collect();
        self.of(&b.0, &env)
    }

    /// The same term with other terms in it; `seen` begins with what is put for what.
    pub fn put(&mut self, t: Term, seen: &mut HashMap<Term, Term>) -> Term {
        if let Some(u) = seen.get(&t) {
            return *u;
        }
        let s = self.sort[t].clone();
        let new = match self.node[t].clone() {
            Node::App(f, v) => {
                let w: Vec<Term> = v.iter().map(|x| self.put(*x, seen)).collect();
                match f {
                    _ if v == w => t,
                    Form::Op(op) => self.sign(op, w, s),
                    f => self.app(f, w, s),
                }
            }
            Node::Bind(by, vars, b, with) => {
                let with = with.into_iter().map(|(i, x)| (i, self.put(x, seen))).collect();
                self.add(Node::Bind(by, vars, b, with), s)
            }
            _ => t,
        };
        seen.insert(t, new);
        new
    }

    /// When a value fits a pattern; what its variables are goes in `env`.
    pub fn fits(&mut self, p: &Pattern, a: Term, env: &mut Env) -> Term {
        match p {
            Pattern::Var(i) => {
                env.insert(*i, a);
                YES
            }
            Pattern::Is(e) => {
                let e = self.of(e, &Env::new());
                self.equal(a, e)
            }
            Pattern::Con(s, k, v) => {
                let one = self.core.sorts[*s].cons.as_ref().is_some_and(|c| c.len() == 1);
                let mut all = vec![if one { YES } else { self.made_by(vec![*k], a) }];
                for (j, p) in v.iter().enumerate() {
                    let x = self.field(a, *k, j);
                    all.push(self.fits(p, x, env));
                }
                self.and(all)
            }
            Pattern::First(x, l) => {
                let s = self.sort[a].clone();
                let Sort::List(e) = &s else { return NO };
                let nil = self.nil(&s);
                let none = self.equal(a, nil);
                let some = self.not(none);
                let (head, tail) = (self.sign(Op::Head, vec![a], (**e).clone()), self.sign(Op::Tail, vec![a], s.clone()));
                let (x, l) = (self.fits(x, head, env), self.fits(l, tail, env));
                self.and(vec![some, x, l])
            }
        }
    }
    /// When these values fit an equation, part by part, but for its condition.
    pub fn fits_all(&mut self, with: &[Pattern], v: &[Term], env: &mut Env) -> Vec<Term> {
        with.iter().zip(v).map(|(p, a)| self.fits(p, *a, env)).collect()
    }
}

fn with(env: &Env, i: Id, t: Term) -> Env {
    let mut env = env.clone();
    env.insert(i, t);
    env
}
