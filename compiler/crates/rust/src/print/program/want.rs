//! What a scope can show, and what its parts must say for it: the operators read backwards, from a label to the words that
//! make it. Data are not known here, only names; what depends on data is left as a condition.
//!
//! A silent step of a part has no share in a label, so it is not put together with another step: the two can be made one after
//! the other, in either order, and lead where the joint step leads. Where that is wanted too, `Joins::more` adds it. Everything
//! else that a scope can do is here.
use super::soup::{Oper, Part, Relabel, Soup, To};
use super::Check;
use std::collections::{BTreeMap, BTreeSet};
use text::source::{Message, Span};

type Id = usize;
pub type Bag = Vec<Id>;

/// Words that must be said together. Those of one tuple have the same values.
#[derive(Clone, Default, Debug)]
pub struct Shape {
    /// An action and its tuple. The first tuples are those of the label, in its order.
    pub words: Vec<(Id, usize)>,
    /// Of each tuple: an action with its sorts.
    pub tuples: Vec<Id>,
    /// What passes a `comm` without meeting: the operator, the action, its tuple.
    pub alone: Vec<(usize, Id, usize)>,
    /// What else may be said, for nobody sees it.
    pub free: Vec<Free>,
    /// Of `free`: those before this one are not taken, for they were tried first.
    pub from: usize,
    /// The communications that it is made with: the operator, and which of its groups.
    pub made: Vec<(usize, usize)>,
}

/// Words of one tuple that end up hidden.
#[derive(Clone, Default, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Free {
    pub words: Bag,
    pub alone: Vec<(usize, Id)>,
    pub made: Vec<(usize, usize)>,
}

impl Shape {
    /// The shape with these words too.
    pub fn with(&self, f: &Free) -> Shape {
        let mut s = self.clone();
        let t = s.tuples.len();
        s.tuples.push(f.words[0]);
        s.words.extend(f.words.iter().map(|a| (*a, t)));
        s.alone.extend(f.alone.iter().map(|(k, a)| (*k, *a, t)));
        s.made.extend(&f.made);
        s
    }
}

/// Work that grows faster than the text of the model is refused, never cut short.
pub struct Budget(pub usize);
impl Budget {
    pub fn spend(&mut self, at: Span) -> Check<()> {
        self.0 = self.0.checked_sub(1).ok_or_else(|| {
            Message::refused(at, "more joint actions than can be told one by one", "an `allow` with those that are meant")
        })?;
        Ok(())
    }
}

pub struct Wants<'s> {
    soup: &'s Soup,
    /// The actions that can stand just inside each operator of a scope; and those that leave it.
    inside: Vec<Vec<BTreeSet<Id>>>,
    shown: Vec<BTreeSet<Id>>,
    /// Of each kind of process, the offers that say each of its actions.
    pub offers: Vec<BTreeMap<Id, Vec<usize>>>,
    says: Vec<BTreeSet<Id>>,
    /// Of each scope, the parts that can say an action.
    parts: Vec<BTreeMap<Id, Vec<Part>>>,
}

impl<'s> Wants<'s> {
    pub fn new(soup: &'s Soup) -> Wants<'s> {
        let of = |l: &super::soup::Leaf| {
            let mut all: BTreeMap<Id, Vec<usize>> = BTreeMap::new();
            for (j, o) in l.offers.iter().enumerate() {
                o.says.iter().map(|s| s.0).collect::<BTreeSet<_>>().into_iter().for_each(|a| all.entry(a).or_default().push(j));
            }
            all
        };
        let offers: Vec<_> = soup.leaves.iter().map(of).collect();
        let says = offers.iter().map(|o| o.keys().copied().collect()).collect();
        let mut w = Wants { soup, offers, says, parts: vec![], inside: soup.scopes.iter().map(|s| vec![BTreeSet::new(); s.ops.len()]).collect(), shown: vec![BTreeSet::new(); soup.scopes.len()] };
        // A scope may hold others of its own kind.
        loop {
            let mut grows = false;
            for k in 0..soup.scopes.len() {
                let mut acts: BTreeSet<Id> = soup.scopes[k].parts.iter().flat_map(|p| w.alphabet(*p)).copied().collect();
                for (j, op) in soup.scopes[k].ops.iter().enumerate().rev() {
                    w.inside[k][j].clone_from(&acts);
                    acts = w.through(op, acts);
                }
                grows |= acts != w.shown[k];
                w.shown[k] = acts;
            }
            if !grows {
                break;
            }
        }
        for scope in &soup.scopes {
            let mut all: BTreeMap<Id, Vec<Part>> = BTreeMap::new();
            for p in &scope.parts {
                w.alphabet(*p).iter().for_each(|a| all.entry(*a).or_default().push(*p));
            }
            w.parts.push(all);
        }
        w
    }

    /// The parts of a scope that can say it, in their order.
    pub fn who(&self, scope: Id, act: Id) -> &[Part] {
        self.parts[scope].get(&act).map_or(&[], |v| v)
    }
    pub fn alphabet(&self, p: Part) -> &BTreeSet<Id> {
        match p {
            Part::Leaf(k) => &self.says[k],
            Part::Scope(k) => &self.shown[k],
        }
    }

    fn through(&self, op: &Oper, acts: BTreeSet<Id>) -> BTreeSet<Id> {
        match op {
            Oper::Relabel(r) => acts.into_iter().filter_map(|a| shows(r, a)).collect(),
            Oper::Allow(bags) => {
                let named: BTreeSet<Id> = bags.iter().flatten().copied().collect();
                acts.into_iter().filter(|a| named.contains(&self.soup.name[*a])).collect()
            }
            Oper::Comm(groups) => {
                let made: Vec<Id> = groups.iter().filter(|g| g.0.iter().all(|a| acts.contains(a))).map(|g| g.1).collect();
                acts.into_iter().chain(made).collect()
            }
        }
    }

    fn names(&self, words: impl IntoIterator<Item = Id>) -> Bag {
        let mut v: Bag = words.into_iter().map(|a| self.soup.name[a]).collect();
        v.sort_unstable();
        v
    }

    // From the parts to the labels.

    pub fn has_allow(&self, scope: Id) -> bool {
        self.soup.scopes[scope].ops.iter().any(|o| matches!(o, Oper::Allow(_)))
    }

    /// Every label that a scope might have, and perhaps some that it has not; `[]` for a silent step is always among them.
    pub fn labels(&self, scope: Id, budget: &mut Budget) -> Check<BTreeSet<Bag>> {
        let s = &self.soup.scopes[scope];
        let outer = s.ops.iter().position(|o| matches!(o, Oper::Allow(_)));
        let mut bags = match outer {
            Some(k) => {
                let Oper::Allow(bags) = &s.ops[k] else { unreachable!("just found") };
                let mut out = BTreeSet::from([vec![]]);
                for b in bags {
                    let each: Vec<Vec<Id>> = b.iter().map(|n| self.inside[scope][k].iter().copied().filter(|a| self.soup.name[*a] == *n).collect()).collect();
                    for mut bag in product(&each) {
                        budget.spend(s.span)?;
                        bag.sort_unstable();
                        out.insert(bag);
                    }
                }
                out
            }
            None => self.together(scope, budget)?,
        };
        for op in s.ops[..outer.unwrap_or(s.ops.len())].iter().rev() {
            let mut out = BTreeSet::new();
            for b in bags {
                match op {
                    Oper::Relabel(r) => {
                        if !b.iter().any(|a| r.get(a) == Some(&To::Blocked)) {
                            let mut b: Bag = b.into_iter().filter_map(|a| shows(r, a)).collect();
                            b.sort_unstable();
                            out.insert(b);
                        }
                    }
                    Oper::Comm(groups) => meets(b, groups, &mut out, budget, s.span)?,
                    Oper::Allow(_) => unreachable!("only what is around the outermost one"),
                }
            }
            bags = out;
        }
        bags.insert(vec![]);
        Ok(bags)
    }

    /// How often at most a scope says an action in one step of which no part is a step by itself, and whether that is sure. Where
    /// nothing says how many processes there are it is not: then it is as often as one of each kind does.
    pub fn most(&self, scope: Id, act: Id) -> (usize, bool) {
        let (mut seen, mut todo) = (BTreeSet::from([scope]), vec![scope]);
        while let Some(k) = todo.pop() {
            todo.extend(self.soup.scopes[k].parts.iter().filter_map(|p| if let Part::Scope(j) = p { Some(*j) } else { None }).filter(|j| seen.insert(*j)));
        }
        let parts = || seen.iter().flat_map(|k| &self.soup.scopes[*k].parts);
        let says_one = |p: &Part| !matches!(p, Part::Leaf(l) if self.soup.leaves[*l].offers.iter().any(|o| o.says.len() > 1));
        // Nobody meets, or all that meet once say nothing else.
        if !seen.iter().any(|k| self.soup.scopes[*k].ops.iter().any(|o| matches!(o, Oper::Comm(_)))) {
            let each = |l: &Id| self.soup.leaves[*l].offers.iter().map(|o| o.says.len()).max().unwrap_or(0);
            return (parts().filter_map(|p| if let Part::Leaf(l) = p { Some(each(l)) } else { None }).max().unwrap_or(1).max(1), true);
        }
        if parts().all(says_one) {
            return (1, true);
        }
        match self.count(scope, 0, act, true, &mut vec![]) {
            Some(n) => (n, true),
            None => (self.count(scope, 0, act, false, &mut vec![]).unwrap_or(1), false),
        }
    }
    /// How many of an action there are just outside this operator of a scope, at most; `None` where there is no bound. If not
    /// `is_sure`, of a kind of which there can be any number there is one, and a scope in one of its own kind is not there.
    fn count(&self, scope: Id, k: usize, act: Id, is_sure: bool, on: &mut Vec<Id>) -> Option<usize> {
        let mut inner = |a: Id| self.count(scope, k + 1, a, is_sure, on);
        match self.soup.scopes[scope].ops.get(k) {
            Some(op) if !self.inside[scope][k].contains(&act) && !matches!(op, Oper::Relabel(_) | Oper::Comm(_)) => Some(0),
            Some(Oper::Allow(_)) => inner(act),
            Some(Oper::Relabel(r)) => self.inside[scope][k].iter().filter(|a| shows(r, **a) == Some(act)).map(|a| inner(*a)).sum(),
            Some(Oper::Comm(groups)) => {
                let mut all = if self.inside[scope][k].contains(&act) { inner(act)? } else { 0 };
                for (from, _) in groups.iter().filter(|g| g.1 == act && g.0.iter().all(|a| self.inside[scope][k].contains(a))) {
                    // As often as the one that is there least.
                    all += from.iter().filter_map(|a| inner(*a)).min()?;
                }
                Some(all)
            }
            None if on.contains(&scope) => (!is_sure).then_some(0),
            None => {
                on.push(scope);
                let one = |p: &Part, on: &mut Vec<Id>| match p {
                    Part::Leaf(l) => {
                        let leaf = &self.soup.leaves[*l];
                        let each = leaf.offers.iter().map(|o| o.says.iter().filter(|s| s.0 == act).count()).max().unwrap_or(0);
                        if each == 0 { Some(0) } else { Some(each * if is_sure { leaf.most? } else { leaf.most.unwrap_or(1) }) }
                    }
                    Part::Scope(j) if !self.shown[*j].contains(&act) => Some(0),
                    Part::Scope(j) if is_sure && !self.soup.scopes[*j].one => None,
                    Part::Scope(j) => self.count(*j, 0, act, is_sure, on),
                };
                let all = self.soup.scopes[scope].parts.iter().map(|p| one(p, on)).sum();
                on.pop();
                all
            }
        }
    }

    /// Every bag that the parts can say at one time, where nothing says which are meant.
    fn together(&self, scope: Id, budget: &mut Budget) -> Check<BTreeSet<Bag>> {
        let s = &self.soup.scopes[scope];
        let mut all = BTreeSet::from([vec![]]);
        for p in &s.parts {
            let (one, most): (BTreeSet<Bag>, Option<usize>) = match p {
                Part::Leaf(k) => (self.soup.leaves[*k].offers.iter().map(|o| sorted(o.says.iter().map(|s| s.0).collect())).collect(), self.soup.leaves[*k].most),
                Part::Scope(k) if self.soup.scopes[*k].one => (self.labels(*k, budget)?, Some(1)),
                Part::Scope(_) => (BTreeSet::new(), None),
            };
            let Some(most) = most else {
                return Err(Message::refused(s.span, "no bound on how many processes act at the same time", "an `allow` around them, with the joint actions that are meant"));
            };
            for _ in 0..most {
                let mut more = all.clone();
                for (a, b) in all.iter().flat_map(|a| one.iter().map(move |b| (a, b))) {
                    budget.spend(s.span)?;
                    more.insert(sorted([&a[..], b].concat()));
                }
                all = more;
            }
        }
        Ok(all)
    }

    // From a label to the words.

    /// All the ways in which the parts of a scope can make this label. For the silent one, `words` may be empty: then the step
    /// is a silent one of a part, or begins with any of `free`. What is `hidden` may be said besides.
    pub fn shapes(&self, scope: Id, label: &[Id], hidden: &BTreeSet<Id>, budget: &mut Budget) -> Check<Vec<Shape>> {
        let first = Shape { words: label.iter().copied().zip(0..).collect(), tuples: label.to_vec(), free: hidden.iter().map(|a| Free { words: vec![*a], ..Free::default() }).collect(), ..Shape::default() };
        let (mut all, s) = (vec![first], &self.soup.scopes[scope]);
        for (k, op) in s.ops.iter().enumerate() {
            let here = &self.inside[scope][k];
            let mut out = vec![];
            for shape in all {
                budget.spend(s.span)?;
                match op {
                    Oper::Allow(bags) => self.allowed(shape, bags, budget, s.span, &mut out)?,
                    Oper::Relabel(r) => out.extend(self.relabelled(&shape, r, here)),
                    Oper::Comm(groups) => apart(&shape, k, groups, here, budget, s.span, &mut out)?,
                }
            }
            all = out;
        }
        Ok(all)
    }

    fn allowed(&self, s: Shape, bags: &BTreeSet<Bag>, budget: &mut Budget, at: Span, out: &mut Vec<Shape>) -> Check<()> {
        let have = self.names(s.words.iter().map(|w| w.0));
        if have.is_empty() || bags.contains(&have) {
            out.push(Shape { free: vec![], ..s.clone() });
        }
        for bag in bags.iter().filter(|_| !s.free.is_empty()) {
            let Some(lacks) = less(bag, &have).filter(|v| !v.is_empty()) else { continue };
            self.filled(&s, &lacks, budget, at, out)?;
        }
        Ok(())
    }
    /// These names said too, by what is free.
    fn filled(&self, s: &Shape, lacks: &[Id], budget: &mut Budget, at: Span, out: &mut Vec<Shape>) -> Check<()> {
        let Some(first) = lacks.first() else {
            out.push(Shape { free: vec![], ..s.clone() });
            return Ok(());
        };
        for f in &s.free {
            let names = self.names(f.words.iter().copied());
            if let Some(rest) = names.contains(first).then(|| less(lacks, &names)).flatten() {
                budget.spend(at)?;
                self.filled(&s.with(f), &rest, budget, at, out)?;
            }
        }
        Ok(())
    }

    fn relabelled(&self, s: &Shape, r: &Relabel, here: &BTreeSet<Id>) -> Vec<Shape> {
        // What is called this outside.
        let before = |a: Id| -> Vec<Id> { here.iter().copied().filter(|b| shows(r, *b) == Some(a)).collect() };
        let each: Vec<Vec<Id>> = s.words.iter().map(|w| before(w.0)).collect();
        let mut free: BTreeSet<Free> = here.iter().filter(|a| r.get(a) == Some(&To::Hidden)).map(|a| Free { words: vec![*a], ..Free::default() }).collect();
        for f in &s.free {
            let each: Vec<Vec<Id>> = f.words.iter().map(|a| before(*a)).collect();
            free.extend(product(&each).into_iter().map(|words| Free { words, ..f.clone() }));
        }
        let with = |v: Vec<Id>| Shape { words: v.into_iter().zip(&s.words).map(|(a, w)| (a, w.1)).collect(), free: free.iter().cloned().collect(), ..s.clone() };
        product(&each).into_iter().map(with).collect()
    }
}

/// Each word stands alone, or was made by some that met.
fn apart(s: &Shape, k: usize, groups: &[(Bag, Id)], here: &BTreeSet<Id>, budget: &mut Budget, at: Span, out: &mut Vec<Shape>) -> Check<()> {
    let of = |a: Id| groups.iter().enumerate().filter(move |(_, g)| g.1 == a && g.0.iter().all(|b| here.contains(b)));
    let mut free = BTreeSet::new();
    let can_meet = |a: Id| groups.iter().any(|g| g.0.contains(&a) && g.0.iter().all(|b| here.contains(b)));
    for f in &s.free {
        let mut ways = vec![Free { words: vec![], ..f.clone() }];
        for a in &f.words {
            let mut next = vec![];
            for w in &ways {
                budget.spend(at)?;
                if here.contains(a) {
                    next.push(Free { words: [&w.words[..], &[*a]].concat(), alone: w.alone.iter().copied().chain(can_meet(*a).then_some((k, *a))).collect(), made: w.made.clone() });
                }
                next.extend(of(*a).map(|(j, g)| Free { words: [&w.words[..], &g.0].concat(), alone: w.alone.clone(), made: [&w.made[..], &[(k, j)]].concat() }));
            }
            ways = next;
        }
        free.extend(ways);
    }
    let mut ways = vec![Shape { words: vec![], free: free.into_iter().collect(), ..s.clone() }];
    for (a, t) in &s.words {
        let mut next = vec![];
        for w in &ways {
            budget.spend(at)?;
            if here.contains(a) {
                let mut w = w.clone();
                w.words.push((*a, *t));
                w.alone.push((k, *a, *t));
                next.push(w);
            }
            for (j, g) in of(*a) {
                let mut w = w.clone();
                w.made.push((k, j));
                w.words.extend(g.0.iter().map(|b| (*b, *t)));
                next.push(w);
            }
        }
        ways = next;
    }
    out.extend(ways);
    Ok(())
}

/// What did not meet must not have been able to: of each of these sets of tuples, two at least differ. `None`: they cannot.
pub fn differ(soup: &Soup, scope: Id, s: &Shape, has_values: impl Fn(usize) -> bool) -> Option<BTreeSet<Vec<usize>>> {
    let mut out = BTreeSet::new();
    for (k, op) in soup.scopes[scope].ops.iter().enumerate() {
        let Oper::Comm(groups) = op else { continue };
        let alone: Vec<(Id, usize)> = s.alone.iter().filter(|a| a.0 == k).map(|a| (a.1, a.2)).collect();
        if alone.is_empty() {
            continue;
        }
        for (from, _) in groups {
            // Which of those that are alone could be these, each used once.
            let mut ways: Vec<Vec<usize>> = vec![vec![]];
            for a in from {
                ways = ways.into_iter().flat_map(|w| (0..alone.len()).filter(|i| alone[*i].0 == *a && !w.contains(i)).map(|i| [&w[..], &[i]].concat()).collect::<Vec<_>>()).collect();
            }
            for w in ways {
                let tuples: BTreeSet<usize> = w.into_iter().map(|i| alone[i].1).collect();
                if tuples.len() < 2 || !has_values(*tuples.first()?) {
                    return None;
                }
                out.insert(tuples.into_iter().collect());
            }
        }
    }
    Some(out)
}

/// One of each, in every way.
pub fn product(each: &[Vec<Id>]) -> Vec<Vec<Id>> {
    each.iter().fold(vec![vec![]], |all, one| all.iter().flat_map(|v: &Vec<Id>| one.iter().map(move |a| [&v[..], &[*a]].concat())).collect())
}
/// A sorted bag without another; `None` where that is no part of it.
pub fn less(bag: &[Id], other: &[Id]) -> Option<Bag> {
    let mut out = bag.to_vec();
    for a in other {
        out.remove(out.iter().position(|b| b == a)?);
    }
    Some(out)
}
pub fn sorted(mut b: Bag) -> Bag {
    b.sort_unstable();
    b
}
fn shows(r: &Relabel, a: Id) -> Option<Id> {
    match r.get(&a) {
        None => Some(a),
        Some(To::Is(b)) => Some(*b),
        Some(_) => None,
    }
}
/// The bag after some of these met: all that could, or fewer, for that is told by their values.
fn meets(bag: Bag, groups: &[(Bag, Id)], out: &mut BTreeSet<Bag>, budget: &mut Budget, at: Span) -> Check<()> {
    let mut all = BTreeMap::from([(bag, vec![])]);
    for (from, to) in groups {
        let mut next = BTreeMap::new();
        for (mut bag, mut made) in all {
            loop {
                budget.spend(at)?;
                let less = less(&bag, from);
                next.insert(bag, made.clone());
                let Some(rest) = less else { break };
                bag = rest;
                made.push(*to);
            }
        }
        all = next;
    }
    out.extend(all.into_iter().map(|(bag, made)| sorted([bag, made].concat())));
    Ok(())
}
