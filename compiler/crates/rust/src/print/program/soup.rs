//! A program as a soup: kinds of sequential processes, kinds of scopes that hold them, and what is there at the beginning.
//!
//! `||` is associative and commutative, so a scope, which is what stands under a chain of operators, holds a bag of processes
//! and of other scopes. A process whose step leads to several puts them in its own scope. How many there are of a kind is
//! known when the program runs; the kinds, and what each can offer, are known here. Actions are numbers from here on: one for
//! each name with its sorts.
use super::Check;
use core_lang::tree::*;
use core_lang::walk::{conjuncts, free, inside, with_inside};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use steps::{Item, Next};
use text::source::{Message, Span};

/// What becomes of an action on its way out. No row: it stays as it is.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum To {
    Is(Id),
    Hidden,
    Blocked,
}
pub type Relabel = BTreeMap<Id, To>;

pub enum Oper {
    Relabel(Relabel),
    /// Bags of names; the empty one is always allowed.
    Allow(BTreeSet<Vec<Id>>),
    /// What meets, sorted, and what it becomes.
    Comm(Vec<(Vec<Id>, Id)>),
}

/// What was written: a rule that takes actions away or gives them another name, and which.
#[derive(Clone)]
pub struct Written {
    pub rule: &'static str,
    pub span: Span,
    pub takes: BTreeSet<Id>,
}
/// A communication as it was written, and which of the groups of its operator are its: one for each sorts that it can have.
pub struct Meeting {
    pub from: Vec<String>,
    pub to: String,
    pub span: Span,
    pub groups: Vec<usize>,
}
/// Where an operator comes from: the rules that it is, the outermost first; and what meets in a `comm`.
pub struct Origin {
    pub rules: Vec<Written>,
    pub meetings: Vec<Meeting>,
}

/// The outermost operator first; the last one is no relabelling, for that is done in the parts already.
pub struct Scope {
    pub ops: Vec<Oper>,
    /// Of each operator.
    pub origins: Vec<Origin>,
    pub parts: BTreeSet<Part>,
    pub span: Span,
    /// Whether there is never more than one.
    pub one: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Part {
    Leaf(Id),
    Scope(Id),
}

/// A kind of sequential process in a kind of scope.
pub struct Leaf {
    pub scope: Id,
    pub relabel: Relabel,
    /// The rules that `relabel` is made of, the outermost first.
    pub rules: Vec<Written>,
    /// The words of its steps before `relabel`, also of those that it blocks.
    pub bare: BTreeSet<Vec<Id>>,
    pub name: String,
    pub span: Span,
    /// Of the first place: which of the arguments each of its variables is.
    pub begins: Vec<usize>,
    pub places: Vec<Vec<Id>>,
    pub offers: Vec<Offer>,
    /// How many there can be, where that is known.
    pub most: Option<usize>,
}

/// A step that one process can take, if the others agree. Its terms read the variables of the place and those of `open`.
pub struct Offer {
    pub at: usize,
    pub span: Span,
    pub open: Vec<Id>,
    pub guards: Vec<E>,
    pub says: Vec<(Id, Vec<E>)>,
    /// The values of what is hidden: worked out all the same, for one may be a fault.
    pub hidden: Vec<E>,
    pub after: After,
    /// Whether it leaves its process as it was, or as the one that it went on as with no word.
    pub still: bool,
}

pub enum After {
    End,
    Go(usize, Vec<E>),
    Plant(Plant),
}

/// Processes that begin, with the values that they begin with.
#[derive(Clone)]
pub enum Plant {
    Leaf(Id, Vec<E>),
    Scope(Id, Box<Plant>),
    Both(Box<Plant>, Box<Plant>),
    If(E, Box<Plant>, Box<Plant>),
    Let(Id, E, Box<Plant>),
}

pub struct Soup {
    pub scopes: Vec<Scope>,
    pub leaves: Vec<Leaf>,
    pub begins: Plant,
    pub root: Id,
    /// By action: the first one with the same name.
    pub name: Vec<Id>,
    /// By action: how it is written.
    pub acts: Vec<String>,
}

type Env = Vec<(Id, E)>;

/// A term with these for its variables. No variable of a model is bound twice, so nothing is captured.
pub fn close(e: &E, env: &[(Id, E)]) -> E {
    if env.is_empty() {
        return e.clone();
    }
    if let Kind::Var(i) = e.kind {
        return env.iter().rev().find(|x| x.0 == i).map_or_else(|| e.clone(), |x| x.1.clone());
    }
    with_inside(e, inside(e).into_iter().map(|x| close(x, env)).collect())
}

struct Maker<'c> {
    core: &'c mut Core,
    name: Vec<Id>,
    scopes: Vec<Scope>,
    leaves: Vec<Leaf>,
    of_scope: BTreeMap<(*const Proc, Relabel), Id>,
    of_leaf: BTreeMap<(Id, *const Proc, Relabel), Id>,
    /// What `body` found.
    bodies: BTreeMap<Id, Option<(Vec<Id>, E)>>,
    /// The leaves whose offers are not known yet.
    todo: Vec<(Id, Id)>,
    /// The compositions that are being opened: one that comes back with no action between has no end.
    over: Vec<Id>,
    /// The rules around what is planted now that no operator of its scope is made of.
    around: Vec<Written>,
    /// Keeps every process alive whose address is a key above.
    kept: Vec<Rc<Proc>>,
}

pub fn soup(core: &mut Core, init: &Rc<Proc>) -> Check<Soup> {
    let name = (0..core.acts.len()).map(|a| core.acts.iter().position(|b| b.name == core.acts[a].name).unwrap_or(a)).collect();
    let root = Scope { ops: vec![], origins: vec![], parts: BTreeSet::new(), span: init.span, one: true };
    let mut m = Maker { core, name, scopes: vec![root], leaves: vec![], of_scope: BTreeMap::new(), of_leaf: BTreeMap::new(), bodies: BTreeMap::new(), todo: vec![], over: vec![], around: vec![], kept: vec![] };
    let mut begins = m.plant(init, 0, &Relabel::new(), &vec![])?;
    while let Some((leaf, proc)) = m.todo.pop() {
        m.offers(leaf, proc)?;
    }
    // The scope around all is needed only where something stands beside another.
    let mut root = 0;
    if let ([Part::Scope(k)], Plant::Scope(j, _)) = (&m.scopes[0].parts.iter().copied().collect::<Vec<_>>()[..], &begins) {
        if k == j && !m.scopes.iter().skip(1).any(|s| s.parts.contains(&Part::Scope(*k))) {
            root = *k;
            let Plant::Scope(_, inner) = begins else { unreachable!("just seen") };
            begins = *inner;
        }
    }
    let mut soup = Soup { scopes: m.scopes, leaves: m.leaves, begins, root, name: m.name, acts: m.core.acts.iter().map(|a| a.name.clone()).collect() };
    soup.count();
    Ok(soup)
}

impl Maker<'_> {
    fn plant(&mut self, p: &Rc<Proc>, scope: Id, relabel: &Relabel, env: &Env) -> Check<Plant> {
        Ok(match &p.kind {
            ProcKind::Both(a, b) => Plant::Both(Box::new(self.plant(a, scope, relabel, env)?), Box::new(self.plant(b, scope, relabel, env)?)),
            ProcKind::Under(..) => self.under(p, scope, relabel, env)?,
            ProcKind::If(c, a, b) if steps::forks(self.core, p) => {
                Plant::If(close(c, env), Box::new(self.plant(a, scope, relabel, env)?), Box::new(self.plant(b, scope, relabel, env)?))
            }
            ProcKind::Call(i, args) => self.call(p.span, *i, args, scope, relabel, env)?,
            _ => {
                let vars: Vec<Id> = p.reads().into_iter().collect();
                let args = self.core.read_all(&vars, p.span).iter().map(|e| close(e, env)).collect();
                let leaf = self.leaf(p, "Inline", vars, scope, relabel);
                Plant::Leaf(leaf, args)
            }
        })
    }

    fn call(&mut self, span: Span, i: Id, args: &[E], scope: Id, relabel: &Relabel, env: &Env) -> Check<Plant> {
        let def = self.core.procs[i].clone();
        let args: Vec<E> = args.iter().map(|e| close(e, env)).collect();
        if !steps::forks(self.core, &def.body) && !matches!(def.body.kind, ProcKind::Call(..)) {
            return Ok(Plant::Leaf(self.leaf(&def.body, &def.name, def.params, scope, relabel), args));
        }
        if self.over.contains(&i) {
            return Err(Message::refused(span, format!("`{}` is made of itself, with no action on the way", def.name), "an action before it"));
        }
        self.over.push(i);
        // A value that takes work has a name, so that it is worked out once.
        let (mut own, mut lets) = (vec![], vec![]);
        for (v, e) in def.params.iter().zip(args) {
            let e = if matches!(e.kind, Kind::Var(_) | Kind::Num(_) | Kind::Bool(_)) {
                e
            } else {
                let x = self.fresh(*v);
                lets.push((x, e));
                self.core.read(x, span)
            };
            own.push((*v, e));
        }
        let inner = self.plant(&def.body, scope, relabel, &own);
        self.over.pop();
        Ok(lets.into_iter().rev().fold(inner?, |p, (x, e)| Plant::Let(x, e, Box::new(p))))
    }

    /// Another variable like this one.
    fn fresh(&mut self, v: Id) -> Id {
        self.core.vars.push(self.core.vars[v].clone());
        self.core.vars.len() - 1
    }

    fn leaf(&mut self, body: &Rc<Proc>, name: &str, params: Vec<Id>, scope: Id, relabel: &Relabel) -> Id {
        let key = (scope, Rc::as_ptr(body), relabel.clone());
        if let Some(k) = self.of_leaf.get(&key) {
            return *k;
        }
        self.kept.push(body.clone());
        let k = self.leaves.len();
        self.of_leaf.insert(key, k);
        self.scopes[scope].parts.insert(Part::Leaf(k));
        let proc = self.core.procs.len();
        self.core.procs.push(ProcDef { name: name.into(), span: body.span, params, body: body.clone(), says: None, told: vec![] });
        self.leaves.push(Leaf { scope, relabel: relabel.clone(), rules: self.around.clone(), bare: BTreeSet::new(), name: name.into(), span: body.span, begins: vec![], places: vec![], offers: vec![], most: None });
        self.todo.push((k, proc));
        k
    }

    // Operators.

    fn under(&mut self, p: &Rc<Proc>, scope: Id, around: &Relabel, env: &Env) -> Check<Plant> {
        let (mut rules, mut body) = (vec![], p);
        while let ProcKind::Under(rule, inner) = &body.kind {
            rules.push((rule, body.span));
            body = inner;
        }
        // Relabellings that follow one another are one.
        let (mut ops, mut last) = (vec![], around.clone());
        let (mut origins, mut near) = (vec![], self.around.clone());
        for (rule, span) in rules {
            let written = |rule, takes| Written { rule, span, takes };
            let (op, origin) = match rule {
                Rule::Allow(bags) => {
                    let origin = Origin { rules: vec![written("allow", BTreeSet::new())], meetings: vec![] };
                    (Oper::Allow(bags.iter().map(|b| self.bag(b)).collect()), origin)
                }
                Rule::Comm(groups) => {
                    let (groups, meetings) = self.groups(groups, span)?;
                    (Oper::Comm(groups), Origin { rules: vec![written("comm", BTreeSet::new())], meetings })
                }
                Rule::Block(_) | Rule::Hide(_) | Rule::Rename(_) => {
                    let one = self.relabel(rule, span)?;
                    let name = match rule {
                        Rule::Block(_) => "block",
                        Rule::Hide(_) => "hide",
                        _ => "rename",
                    };
                    near.push(written(name, one.keys().copied().collect()));
                    last = then(&one, &last);
                    continue;
                }
            };
            if !last.is_empty() {
                ops.push(Oper::Relabel(std::mem::take(&mut last)));
                origins.push(Origin { rules: std::mem::take(&mut near), meetings: vec![] });
            }
            near.clear();
            ops.push(op);
            origins.push(origin);
        }
        if ops.is_empty() {
            let outer = std::mem::replace(&mut self.around, near);
            let made = self.plant(body, scope, &last, env);
            self.around = outer;
            return made;
        }
        let key = (Rc::as_ptr(p), around.clone());
        let known = self.of_scope.get(&key).copied();
        let k = known.unwrap_or(self.scopes.len());
        if known.is_none() {
            self.kept.push(p.clone());
            self.of_scope.insert(key, k);
            self.scopes.push(Scope { ops, origins, parts: BTreeSet::new(), span: p.span, one: false });
        }
        self.scopes[scope].parts.insert(Part::Scope(k));
        let outer = std::mem::replace(&mut self.around, near);
        let inner = self.plant(body, k, &last, env);
        self.around = outer;
        Ok(Plant::Scope(k, Box::new(inner?)))
    }

    /// A name that no action has stands in no label, so it is left out.
    fn named(&self, n: &str) -> impl Iterator<Item = Id> + '_ {
        let n = n.to_string();
        (0..self.core.acts.len()).filter(move |a| self.core.acts[*a].name == n)
    }
    /// A bag with a name that nobody can say is never met.
    fn bag(&self, names: &[String]) -> Vec<Id> {
        let mut bag: Vec<Id> = names.iter().map(|n| self.named(n).next().unwrap_or(Id::MAX)).collect();
        bag.sort_unstable();
        bag
    }
    fn alike(&self, n: &str, a: Id, span: Span) -> Check<Id> {
        let found = self.named(n).find(|b| self.core.acts[*b].sorts == self.core.acts[a].sorts);
        found.ok_or_else(|| Message::fault(span, format!("no action `{n}` has the sorts of `{}`", self.core.acts[a].name), "its declaration"))
    }
    fn relabel(&self, rule: &Rule, span: Span) -> Check<Relabel> {
        let mut out = Relabel::new();
        match rule {
            Rule::Hide(v) => out.extend(v.iter().flat_map(|n| self.named(n)).map(|a| (a, To::Hidden))),
            Rule::Block(v) => out.extend(v.iter().flat_map(|n| self.named(n)).map(|a| (a, To::Blocked))),
            Rule::Rename(v) => {
                for (from, to) in v {
                    for a in self.named(from) {
                        out.insert(a, To::Is(self.alike(to, a, span)?));
                    }
                }
            }
            Rule::Allow(_) | Rule::Comm(_) => {}
        }
        Ok(out)
    }
    fn groups(&self, groups: &[(Vec<String>, String, Span)], span: Span) -> Check<(Vec<(Vec<Id>, Id)>, Vec<Meeting>)> {
        let (mut out, mut used, mut meetings) = (vec![], BTreeSet::new(), vec![]);
        for (from, to, at) in groups {
            let first = out.len();
            if from.iter().collect::<BTreeSet<_>>().into_iter().any(|a| !used.insert(a)) {
                return Err(Message::refused(span, "an action that meets others in two ways", "each action on the left of one `->`"));
            }
            for one in self.named(&from[0]).collect::<Vec<_>>() {
                let all: Option<Vec<Id>> = from.iter().map(|n| self.alike(n, one, span).ok()).collect();
                if let Some(mut all) = all {
                    all.sort_unstable();
                    out.push((all, self.alike(to, one, span)?));
                }
            }
            meetings.push(Meeting { from: from.clone(), to: to.clone(), span: *at, groups: (first..out.len()).collect() });
        }
        Ok((out, meetings))
    }

    // Leaves.

    fn offers(&mut self, k: Id, proc: Id) -> Check<()> {
        let (table, found) = steps::offers(self.core, proc);
        if let Some(m) = table.messages.first() {
            return Err(m.clone());
        }
        let places: Vec<Vec<Id>> = table.places.iter().map(|p| p.vars.clone()).collect();
        let whole: Vec<Option<Id>> = table.places.iter().map(|p| p.of).collect();
        let params = &self.core.procs[proc].params;
        let place = |v: &Id| params.iter().position(|p| p == v);
        let begins: Option<Vec<usize>> = places[0].iter().map(place).collect();
        let Some(begins) = begins else {
            return Err(Message::refused(self.leaves[k].span, "a variable with no value at the beginning", "a parameter, or a `sum`"));
        };
        let relabel = self.leaves[k].relabel.clone();
        self.leaves[k].bare = found.iter().map(|o| super::want::sorted(o.actions.iter().map(|a| a.0).collect())).collect();
        self.around.clone_from(&self.leaves[k].rules);
        let mut offers = vec![];
        for o in found {
            offers.extend(self.offer(o, k, &places, &whole, &relabel)?);
        }
        (self.leaves[k].begins, self.leaves[k].places, self.leaves[k].offers) = (begins, places, offers);
        Ok(())
    }

    /// What was found on the way to the word, as one search; nothing where the word is blocked.
    fn offer(&mut self, o: steps::Offer, leaf: Id, places: &[Vec<Id>], whole: &[Option<Id>], relabel: &Relabel) -> Check<Option<Offer>> {
        let (mut env, mut open, mut guards): (Env, Vec<Id>, Vec<E>) = (vec![], vec![], vec![]);
        let mut as_one = None;
        for (n, item) in o.path.iter().enumerate() {
            match item {
                Item::When(e, so) => {
                    let e = close(e, &env);
                    guards.push(if *so { e } else { not(&e) });
                }
                Item::Let(params, values) => {
                    let values: Vec<E> = values.iter().map(|e| close(e, &env)).collect();
                    let own: Env = params.iter().copied().zip(values).collect();
                    env.extend(own.clone());
                    if let Some((i, _)) = o.as_one.filter(|x| x.1 == n) {
                        as_one = Some((i, own));
                    }
                }
                Item::Choose { vars, that, span, .. } => {
                    for v in vars {
                        // An inner `sum` hides the variable of an outer one, or of the place.
                        let x = if places[o.at].contains(v) || env.iter().any(|e| e.0 == *v) { self.fresh(*v) } else { *v };
                        open.push(x);
                        env.push((*v, self.core.read(x, *span)));
                    }
                    guards.extend(that.iter().map(|e| close(e, &env)));
                }
            }
        }
        let (mut says, mut hidden) = (vec![], vec![]);
        for (a, v) in &o.actions {
            let v: Vec<E> = v.iter().map(|e| close(e, &env)).collect();
            match relabel.get(a) {
                Some(To::Blocked) => return Ok(None),
                Some(To::Hidden) => hidden.extend(v),
                Some(To::Is(b)) => says.push((*b, v)),
                None => says.push((*a, v)),
            }
        }
        let after = match &o.next {
            Next::End => After::End,
            Next::Go(k, v) => After::Go(*k, v.iter().map(|e| close(e, &env)).collect()),
            Next::Fork(p) => {
                let scope = self.leaves[leaf].scope;
                After::Plant(self.plant(p, scope, relabel, &env)?)
            }
        };
        let still = matches!(&after, After::Go(k, v) if *k == o.at && v.iter().zip(&places[o.at]).all(|(e, i)| matches!(e.kind, Kind::Var(j) if j == *i)));
        let is_that = |(i, own): &(Id, Env)| match &after {
            After::Go(k, v) => whole[*k] == Some(*i) && v.iter().zip(&places[*k]).all(|(e, j)| own.iter().any(|x| x.0 == *j && x.1 == *e)),
            _ => false,
        };
        let still = still || as_one.as_ref().is_some_and(is_that);
        // Only what is searched for is worth a look inside the functions.
        let reads = |e: &E| free(e).iter().any(|i| open.contains(i));
        let mut look = |e: E| if reads(&e) { self.opened(&e) } else { e };
        let guards: Vec<E> = guards.into_iter().map(&mut look).collect();
        let says = says.into_iter().map(|(a, v)| (a, v.into_iter().map(&mut look).collect())).collect();
        let mut offer = Offer { at: o.at, span: o.span, open, guards: guards.iter().flat_map(conjuncts).collect(), says, hidden, after, still };
        offer.settle(&places[o.at]);
        offer.forget();
        Ok(Some(offer))
    }

    /// The same term, where a function that only gives a name to a value or to a condition is written out: so that what it is
    /// made of can be solved for.
    fn opened(&mut self, e: &E) -> E {
        let made = |k: &Kind| matches!(k, Kind::Var(_) | Kind::Con(..) | Kind::Cast(_) | Kind::Field(..) | Kind::Op(Op::And | Op::Equal | Op::In, _));
        if !made(&e.kind) && !matches!(e.kind, Kind::Call(..)) {
            return e.clone();
        }
        let v: Vec<E> = inside(e).into_iter().map(|x| self.opened(x)).collect();
        if let Kind::Field(by, _, _) = &e.kind {
            if let Kind::Con(_, k, fields) = &v[0].kind {
                if let Some((_, n)) = by.iter().find(|x| x.0 == *k) {
                    return fields[*n].clone();
                }
            }
        }
        if let Kind::Call(f, _) = e.kind {
            if let Some((params, body)) = self.body(f).filter(|(_, b)| made(&b.kind)) {
                let read = free(&body);
                let is_short = |e: &E| matches!(e.kind, Kind::Var(_) | Kind::Num(_) | Kind::Bool(_));
                if params.iter().zip(&v).all(|(p, e)| is_short(e) || read.iter().filter(|i| *i == p).count() < 2) {
                    return close(&body, &params.into_iter().zip(v).collect::<Env>());
                }
            }
        }
        with_inside(e, v)
    }
    /// A function of one equation, without patterns and conditions, that does not need itself; opened too.
    fn body(&mut self, f: Id) -> Option<(Vec<Id>, E)> {
        if let Some(known) = self.bodies.get(&f) {
            return known.clone();
        }
        self.bodies.insert(f, None);
        let Some([Case { with, when: None, result, .. }]) = self.core.funs[f].cases.as_deref() else { return None };
        let params: Option<Vec<Id>> = with.iter().map(|p| if let Pattern::Var(i) = p { Some(*i) } else { None }).collect();
        let result = result.clone();
        let made = params.map(|p| (p, self.opened(&result))).filter(|(_, e)| size(e) <= 100);
        self.bodies.insert(f, made.clone());
        made
    }
}

fn size(e: &E) -> usize {
    1 + inside(e).into_iter().map(size).sum::<usize>()
}

impl Offer {
    /// `sum n: S . (n == e) -> ..`, where the place knows `e`, is no search: `e` stands for `n`.
    fn settle(&mut self, place: &[Id]) {
        let known = |e: &E| free(e).iter().all(|i| place.contains(i));
        let given = |e: &E, open: &[Id]| {
            let Kind::Op(Op::Equal, v) = &e.kind else { return None };
            [(&v[0], &v[1]), (&v[1], &v[0])].into_iter().find_map(|(a, b)| match a.kind {
                Kind::Var(i) if open.contains(&i) && a.sort == b.sort && known(b) && matches!(b.kind, Kind::Var(_) | Kind::Num(_) | Kind::Bool(_) | Kind::Con(..)) => Some((i, b.clone())),
                _ => None,
            })
        };
        while let Some((k, (i, e))) = self.guards.iter().enumerate().find_map(|(k, g)| Some((k, given(g, &self.open)?))) {
            self.guards.remove(k);
            self.open.retain(|j| *j != i);
            let env = [(i, e)];
            let all = |v: &mut Vec<E>| v.iter_mut().for_each(|e| *e = close(e, &env));
            all(&mut self.guards);
            all(&mut self.hidden);
            self.says.iter_mut().for_each(|s| all(&mut s.1));
            match &mut self.after {
                After::End => {}
                After::Go(_, v) => all(v),
                After::Plant(p) => p.close(&env),
            }
        }
    }
}

impl Offer {
    /// A value that is asked for only by conditions which ask for nothing else that is searched: that there is one is enough,
    /// and not one step for each.
    fn forget(&mut self) {
        let of = |v: &[E]| v.iter().flat_map(free).collect::<BTreeSet<Id>>();
        let mut used = of(&self.hidden);
        self.says.iter().for_each(|s| used.extend(of(&s.1)));
        used.extend(match &self.after {
            After::End => BTreeSet::new(),
            After::Go(_, v) => of(v),
            After::Plant(p) => p.reads(),
        });
        while let Some(g) = self.guards.iter().map(free).find(|v| v.iter().any(|i| used.contains(i)) && v.iter().any(|i| self.open.contains(i) && !used.contains(i))) {
            used.extend(g);
        }
        let (kept, idle): (Vec<Id>, Vec<Id>) = self.open.iter().partition(|i| used.contains(i));
        if idle.is_empty() {
            return;
        }
        let (asks, mut guards): (Vec<E>, Vec<E>) = self.guards.drain(..).partition(|g| free(g).iter().any(|i| idle.contains(i)));
        if let Some(all) = asks.into_iter().reduce(and) {
            guards.push(expr(all.span, Sort::Bool, Kind::Some(free(&all).into_iter().filter(|i| idle.contains(i)).collect::<BTreeSet<_>>().into_iter().collect(), all)));
        }
        (self.open, self.guards) = (kept, guards);
    }
}

impl Plant {
    fn close(&mut self, env: &[(Id, E)]) {
        match self {
            Plant::Leaf(_, v) => v.iter_mut().for_each(|e| *e = close(e, env)),
            Plant::Scope(_, p) => p.close(env),
            Plant::Both(a, b) => {
                a.close(env);
                b.close(env);
            }
            Plant::If(e, a, b) => {
                *e = close(e, env);
                a.close(env);
                b.close(env);
            }
            Plant::Let(_, e, p) => {
                *e = close(e, env);
                p.close(env);
            }
        }
    }
    /// The variables that it reads.
    pub fn reads(&self) -> BTreeSet<Id> {
        match self {
            Plant::Leaf(_, v) => v.iter().flat_map(free).collect(),
            Plant::Scope(_, p) => p.reads(),
            Plant::Both(a, b) => a.reads().union(&b.reads()).copied().collect(),
            Plant::If(e, a, b) => free(e).into_iter().chain(a.reads()).chain(b.reads()).collect(),
            Plant::Let(i, e, p) => free(e).into_iter().chain(p.reads().into_iter().filter(|j| j != i)).collect(),
        }
    }
    /// The most that it plants of each kind.
    pub fn plants(&self) -> BTreeMap<Part, usize> {
        match self {
            Plant::Leaf(k, _) => BTreeMap::from([(Part::Leaf(*k), 1)]),
            Plant::Scope(k, p) => {
                let mut all = p.plants();
                *all.entry(Part::Scope(*k)).or_default() += 1;
                all
            }
            Plant::Both(a, b) => {
                let mut all = a.plants();
                b.plants().into_iter().for_each(|(k, n)| *all.entry(k).or_default() += n);
                all
            }
            Plant::If(_, a, b) => {
                let mut all = a.plants();
                for (k, n) in b.plants() {
                    let e = all.entry(k).or_default();
                    *e = n.max(*e);
                }
                all
            }
            Plant::Let(_, _, p) => p.plants(),
        }
    }
}

/// One relabelling after the other.
fn then(first: &Relabel, next: &Relabel) -> Relabel {
    let mut out = next.clone();
    for (a, to) in first {
        let to = match to {
            To::Is(b) => next.get(b).copied().unwrap_or(To::Is(*b)),
            other => *other,
        };
        if to == To::Is(*a) { out.remove(a) } else { out.insert(*a, to) };
    }
    out
}

impl Soup {
    /// Of which kinds there can never be more than there are at the beginning.
    fn count(&mut self) {
        let begins = self.begins.plants();
        let mut grows = BTreeSet::new();
        for (k, l) in self.leaves.iter().enumerate() {
            for o in &l.offers {
                let After::Plant(p) = &o.after else { continue };
                // One that goes on as one of its own kind stands for itself.
                grows.extend(p.plants().into_iter().filter(|(part, n)| *part != Part::Leaf(k) || *n > 1).map(|x| x.0));
            }
        }
        for (k, l) in self.leaves.iter_mut().enumerate() {
            let k = Part::Leaf(k);
            l.most = (!grows.contains(&k)).then(|| begins.get(&k).copied().unwrap_or(0));
        }
        for (k, s) in self.scopes.iter_mut().enumerate() {
            let p = Part::Scope(k);
            s.one = k == self.root || !grows.contains(&p) && begins.get(&p) == Some(&1);
        }
    }
}
