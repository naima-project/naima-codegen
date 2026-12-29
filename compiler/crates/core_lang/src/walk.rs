//! What is seen by walking a tree of CORE: its parts, its variables, the maps it calls, the conditions it is made of.
use crate::tree::*;
use std::collections::BTreeSet;
use std::rc::Rc;

/// The terms just inside a term.
pub fn inside(e: &E) -> Vec<&E> {
    match &e.kind {
        Kind::Var(_) | Kind::Bool(_) | Kind::Num(_) => vec![],
        Kind::List(v) | Kind::Set(v) | Kind::Con(_, _, v) | Kind::Call(_, v) | Kind::Op(_, v) => v.iter().collect(),
        Kind::Field(_, a, _) | Kind::Made(_, a, _) | Kind::Cast(a) | Kind::Some(_, a) | Kind::Such(_, a) | Kind::Map(_, a) => vec![a],
        Kind::If(a, b, c) => vec![a, b, c],
        Kind::Let(_, a, b) => vec![a, b],
        Kind::At(m, k) => [m].into_iter().chain(k).collect(),
        Kind::Put(m, k, x) => [m].into_iter().chain(k).chain([x]).collect(),
    }
}

/// The same term with these for the terms just inside, in the order of `inside`.
pub fn with_inside(e: &E, v: Vec<E>) -> E {
    let mut v = v.into_iter();
    let mut one = || v.next().expect("as many as there were");
    let kind = match &e.kind {
        k @ (Kind::Var(_) | Kind::Bool(_) | Kind::Num(_)) => k.clone(),
        Kind::Field(at, _, n) => Kind::Field(at.clone(), one(), n.clone()),
        Kind::Made(by, _, n) => Kind::Made(by.clone(), one(), n.clone()),
        Kind::Cast(_) => Kind::Cast(one()),
        Kind::Some(i, _) => Kind::Some(i.clone(), one()),
        Kind::Such(i, _) => Kind::Such(*i, one()),
        Kind::Map(i, _) => Kind::Map(i.clone(), one()),
        Kind::If(..) => Kind::If(one(), one(), one()),
        Kind::Let(i, ..) => Kind::Let(*i, one(), one()),
        Kind::At(_, k) => Kind::At(one(), k.iter().map(|_| one()).collect()),
        Kind::Put(_, k, _) => Kind::Put(one(), k.iter().map(|_| one()).collect(), one()),
        Kind::List(_) => Kind::List(v.collect()),
        Kind::Set(_) => Kind::Set(v.collect()),
        Kind::Con(s, k, _) => Kind::Con(*s, *k, v.collect()),
        Kind::Call(f, _) => Kind::Call(*f, v.collect()),
        Kind::Op(op, _) => Kind::Op(*op, v.collect()),
    };
    expr(e.span, e.sort.clone(), kind)
}

/// The variables that a term gives a meaning to.
pub fn bound(e: &E) -> &[Id] {
    match &e.kind {
        Kind::Some(v, _) | Kind::Map(v, _) => v,
        Kind::Such(i, _) | Kind::Let(i, ..) => std::slice::from_ref(i),
        _ => &[],
    }
}

/// The variables that a term reads and does not bind, each as often as it is read.
pub fn free(e: &E) -> Vec<Id> {
    if let Kind::Var(i) = e.kind {
        return vec![i];
    }
    let own = bound(e);
    inside(e).into_iter().flat_map(free).filter(|i| !own.contains(i)).collect()
}

/// The variables that a pattern gives a value to.
pub fn named(p: &Pattern) -> Vec<Id> {
    match p {
        Pattern::Var(i) => vec![*i],
        Pattern::Is(_) => vec![],
        Pattern::Con(_, _, v) => v.iter().flat_map(named).collect(),
        Pattern::First(a, b) => [named(a), named(b)].concat(),
    }
}

/// The variables that the `%!` lines of a process read in its state.
pub fn told_reads(told: &[Told]) -> Vec<Id> {
    let reads = |t: &Told| match &t.kind {
        ToldKind::Fact(_, e) => free(e),
        ToldKind::Ignored(_, with, when) => {
            let own: Vec<Id> = with.iter().flatten().flat_map(named).collect();
            when.iter().flat_map(free).filter(|i| !own.contains(i)).collect()
        }
        _ => vec![],
    };
    told.iter().flat_map(reads).collect()
}

/// The maps that a term calls.
pub fn calls(e: &E, out: &mut BTreeSet<Id>) {
    if let Kind::Call(f, _) = &e.kind {
        out.insert(*f);
    }
    inside(e).into_iter().for_each(|e| calls(e, out));
}

/// Whether a map can call this other, by whatever way.
pub fn reaches(core: &Core, f: Id, to: Id) -> bool {
    let (mut seen, mut todo) = (BTreeSet::new(), vec![f]);
    while let Some(g) = todo.pop() {
        let mut next = BTreeSet::new();
        core.funs[g].cases.iter().flatten().for_each(|c| c.when.iter().chain([&c.result]).for_each(|e| calls(e, &mut next)));
        if next.contains(&to) {
            return true;
        }
        todo.extend(next.into_iter().filter(|h| seen.insert(*h)));
    }
    false
}

/// Which maps can come back to themselves.
pub fn recursive(core: &Core) -> Vec<bool> {
    (0..core.funs.len()).map(|f| reaches(core, f, f)).collect()
}

/// A term without the casts around it.
pub fn uncast(e: &E) -> &E {
    if let Kind::Cast(a) = &e.kind { uncast(a) } else { e }
}

/// `a && b && c`, one by one; and `!(a || !b)`, which is `!a && b`.
pub fn conjuncts(e: &E) -> Vec<E> {
    match &e.kind {
        Kind::Op(Op::And, v) => v.iter().flat_map(conjuncts).collect(),
        Kind::Op(Op::Not, v) => match &v[0].kind {
            Kind::Op(Op::Not, w) => conjuncts(&w[0]),
            Kind::Op(Op::Or, w) => w.iter().flat_map(|e| conjuncts(&not(e))).collect(),
            _ => vec![e.clone()],
        },
        _ => vec![e.clone()],
    }
}

/// Whether a sort has an end, and somebody says its values.
pub fn finite(core: &Core, s: &Sort) -> bool {
    fn go(core: &Core, s: &Sort, over: &mut Vec<Id>) -> bool {
        match s {
            Sort::Any | Sort::Bool => true,
            Sort::Num(_) | Sort::List(_) => false,
            Sort::Set(e, _) => go(core, e, over),
            Sort::Map(a, r) => a.iter().all(|s| go(core, s, over)) && go(core, r, over),
            Sort::Name(i) => {
                if over.contains(i) {
                    return false;
                }
                over.push(*i);
                let r = core.sorts[*i].cons.as_ref().is_some_and(|v| v.iter().flat_map(|c| &c.fields).all(|f| go(core, &f.1, over)));
                over.pop();
                r
            }
        }
    }
    go(core, s, &mut vec![])
}

impl Proc {
    /// The processes that this one is made of, in the order of the text; what a call calls is not among them.
    pub fn parts(&self) -> Vec<&Rc<Proc>> {
        match &self.kind {
            ProcKind::Stop | ProcKind::Word(_) | ProcKind::Call(..) => vec![],
            ProcKind::Then(a, b) | ProcKind::Both(a, b) | ProcKind::If(_, a, b) => vec![a, b],
            ProcKind::Choice(v) => v.iter().collect(),
            ProcKind::Sum(_, p) | ProcKind::Under(_, p) => vec![p],
        }
    }
    /// The variables that it reads and does not bind.
    pub fn reads(&self) -> BTreeSet<Id> {
        let mut all: BTreeSet<Id> = self.parts().into_iter().flat_map(|p| p.reads()).collect();
        all.extend(self.terms().into_iter().flat_map(free));
        if let ProcKind::Sum(vars, _) = &self.kind {
            all.retain(|i| !vars.contains(i));
        }
        all
    }
    /// The terms that stand in this process itself.
    pub fn terms(&self) -> Vec<&E> {
        match &self.kind {
            ProcKind::Word(w) => w.iter().flat_map(|(_, v)| v).collect(),
            ProcKind::Call(_, v) => v.iter().collect(),
            ProcKind::If(c, ..) => vec![c],
            _ => vec![],
        }
    }
}

/// The variables and the conditions that `p` begins with, `sum x: S . c -> ..`, and what is under them.
pub fn choice(p: &Rc<Proc>) -> (Vec<Id>, Vec<E>, &Rc<Proc>) {
    let (mut vars, mut that, mut q) = (vec![], vec![], p);
    loop {
        match &q.kind {
            ProcKind::Sum(v, p) => {
                vars.extend(v);
                q = p;
            }
            ProcKind::If(c, p, other) if matches!(other.kind, ProcKind::Stop) => {
                that.push(c.clone());
                q = p;
            }
            _ => return (vars, that, q),
        }
    }
}

/// `P(x, y)` inside `P`, which is `home` and whose parameters are `x` and `y`.
pub fn goes_on_as_it_was(core: &Core, p: &Proc, home: Id) -> bool {
    let ProcKind::Call(i, v) = &p.kind else { return false };
    *i == home && core.procs[*i].params.iter().zip(v).all(|(i, e)| matches!(e.kind, Kind::Var(j) if j == *i))
}

/// Of variables, constructors and collections of them alone.
pub fn never_stops(e: &E) -> bool {
    matches!(e.kind, Kind::Var(_) | Kind::Bool(_) | Kind::Num(_) | Kind::Con(..) | Kind::List(_) | Kind::Set(_)) && inside(e).into_iter().all(never_stops)
}

/// The constructor that the term is written with, by its number, and its parts; of a list, 0 for `[]` and 1 for `x |> l`.
pub fn built(e: &E) -> Option<(usize, Vec<E>)> {
    match &e.kind {
        Kind::Con(_, k, v) => Some((*k, v.clone())),
        Kind::List(v) => Some(match &v[..] {
            [] => (0, vec![]),
            [x, l @ ..] => (1, vec![x.clone(), expr(e.span, e.sort.clone(), Kind::List(l.to_vec()))]),
        }),
        Kind::Op(Op::First, v) => Some((1, v.clone())),
        _ => None,
    }
}
/// Written with a constructor, of parts that may not be there. Two values of other constructors differ, whatever their parts are:
/// so `w == moved(place(w))` is false of a `w` that has no `place`. Compared with such a term the constructor comes first, and the
/// parts are worked out only when it is the same.
pub fn is_opened(e: &E) -> bool {
    built(e).is_some() && !never_stops(e)
}

/// Whether a term can be read backwards, from its value to its variables: variables that are open, under constructors, in a list,
/// beside things that are known.
pub fn reads_back(e: &E, open: &[Id], known: &dyn Fn(&E) -> bool) -> bool {
    match &e.kind {
        Kind::Var(i) => open.contains(i),
        Kind::Con(_, _, v) | Kind::List(v) | Kind::Op(Op::First, v) => v.iter().any(|e| reads_back(e, open, known)) && v.iter().all(|e| known(e) || reads_back(e, open, known)),
        Kind::Cast(a) => reads_back(a, open, known),
        _ => false,
    }
}

/// The parameters of all processes of a role that have the name and the sort of this one: each process keeps under it what a
/// reader from outside knows by that name.
pub fn alike(core: &Core, i: Id) -> Vec<Id> {
    let mut all: Vec<Id> = core.procs.iter().flat_map(|p| &p.params).copied().filter(|j| core.vars[*j] == core.vars[i]).collect();
    all.sort_unstable();
    all.dedup();
    all
}

/// `proc P = Q;`, both with no parameters and no facts, is another name for `Q`: the two get one body, so a machine at `P` is at
/// the same place as one at `Q`. Not where a word that somebody says leads straight back to one of them: whether such a word is
/// only an answer is told by the name of the process.
pub fn one_body(core: &mut Core) {
    let says: BTreeSet<&String> = core.procs.iter().flat_map(|p| p.says.iter().flatten()).collect();
    let is_plain = |p: &ProcDef| p.params.is_empty() && !p.told.iter().any(|t| matches!(t.kind, ToldKind::Fact(..)));
    let named = |i: Id| match core.procs[i].body.kind {
        ProcKind::Call(j, _) if is_plain(&core.procs[i]) && is_plain(&core.procs[j]) => Some(j),
        _ => None,
    };
    let mut bodies = vec![];
    for i in 0..core.procs.len() {
        let mut names = vec![i];
        while let Some(j) = named(names[names.len() - 1]).filter(|j| !names.contains(j)) {
            names.push(j);
        }
        let last = names[names.len() - 1];
        let body = &core.procs[last].body;
        if names.len() > 1 && named(last).is_none() && !says_and_goes_to(core, body, &names, &says) {
            bodies.push((i, body.clone()));
        }
    }
    bodies.into_iter().for_each(|(i, body)| core.procs[i].body = body);
}
/// Whether a word of these stands right before a call of one of these processes.
fn says_and_goes_to(core: &Core, p: &Proc, to: &[Id], says: &BTreeSet<&String>) -> bool {
    let here = match &p.kind {
        ProcKind::Then(a, b) => matches!(b.kind, ProcKind::Call(i, _) if to.contains(&i)) && has_a_word(core, a, says),
        _ => false,
    };
    here || p.parts().into_iter().any(|p| says_and_goes_to(core, p, to, says))
}
fn has_a_word(core: &Core, p: &Proc, says: &BTreeSet<&String>) -> bool {
    let here = matches!(&p.kind, ProcKind::Word(w) if w.iter().any(|(a, _)| says.contains(&core.acts[*a].name)));
    here || p.parts().into_iter().any(|p| has_a_word(core, p, says))
}
