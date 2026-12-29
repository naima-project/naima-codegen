//! Communications that were written and that no step has. The program is right without them, for so is the model in mCRL2; but
//! who wrote them meant them, so it is told: who can say its part, and which operators do not let the rest through.
//!
//! That a communication never happens is read from the finished program: none of its alternatives is made with it. What is
//! looked for here is only the reason. Of what else is said in the same step not everything is looked at, so the reason can be
//! missing or not the only one; but each operator that is told does keep the communication from happening.
use super::soup::{After, Oper, Part, Plant, Soup, To, Written};
use super::want::{less, product, sorted, Bag};
use std::collections::{BTreeMap, BTreeSet};
use text::source::Span;

type Id = usize;

pub struct Never {
    pub at: Span,
    pub from: Vec<(String, bool)>,
    pub to: String,
    /// The operators that are in the way of its parts, or of what they make: each of them, also if the others were not there.
    pub removed: Vec<(&'static str, Span, Bag)>,
}

/// An operator, by where it is written: it can stand in several scopes.
type Cut = usize;
/// The operators that had to let something through, and what.
type Trail = Vec<(Cut, Bag)>;
type Cuts = Option<BTreeSet<Cut>>;

/// `used`: of each scope, the communications that some step has, by operator and group. `offers`: what somebody can ever do.
pub fn never(soup: &Soup, used: &BTreeSet<(Id, usize, usize)>, offers: &BTreeSet<(Id, usize)>) -> Vec<Never> {
    // A process that never begins is no place to look: what keeps it from it is what is wrong.
    let mut there: (BTreeSet<Id>, BTreeSet<Id>) = (BTreeSet::from([soup.root]), BTreeSet::new());
    let mut todo = vec![&soup.begins];
    while let Some(p) = todo.pop() {
        match p {
            Plant::Leaf(l, _) => {
                if there.1.insert(*l) {
                    let of = soup.leaves[*l].offers.iter().enumerate().filter(|(j, _)| offers.contains(&(*l, *j)));
                    todo.extend(of.filter_map(|(_, o)| if let After::Plant(p) = &o.after { Some(p) } else { None }));
                }
            }
            Plant::Scope(k, p) => {
                there.0.insert(*k);
                todo.push(p);
            }
            Plant::Both(a, b) | Plant::If(_, a, b) => todo.extend([&**a, &**b]),
            Plant::Let(_, _, p) => todo.push(p),
        }
    }
    // One text can stand in several scopes: it is told where it happens in none of them.
    let mut idle: BTreeMap<usize, Option<(Id, usize, usize)>> = BTreeMap::new();
    for k in there.0 {
        for (i, origin) in soup.scopes[k].origins.iter().enumerate() {
            for (n, m) in origin.meetings.iter().enumerate() {
                let one = idle.entry(m.span.start).or_insert(Some((k, i, n)));
                if m.groups.iter().any(|g| used.contains(&(k, i, *g))) {
                    *one = None;
                }
            }
        }
    }
    let mut look = Look { soup, off: Some(BTreeSet::new()), memo: BTreeMap::new(), left: 1_000_000 };
    idle.into_values().flatten().map(|(k, i, n)| look.reason(k, i, n)).collect()
}

struct Look<'s> {
    soup: &'s Soup,
    /// The operators that let everything through; `None`: all of them.
    off: Cuts,
    memo: BTreeMap<(Id, usize, Bag), Option<Trail>>,
    /// The work that is still allowed: a reason is not worth more.
    left: usize,
}

impl Look<'_> {
    fn reason(&mut self, k: Id, i: usize, n: usize) -> Never {
        let origin = &self.soup.scopes[k].origins[i];
        let Oper::Comm(groups) = &self.soup.scopes[k].ops[i] else { unreachable!("only a `comm` has communications") };
        let meeting = &origin.meetings[n];
        let groups: Vec<&(Bag, Id)> = meeting.groups.iter().map(|g| &groups[*g]).collect();
        // By name, whatever the sorts.
        let mut from: Vec<(String, bool)> = vec![];
        for name in &meeting.from {
            let first = self.soup.acts.iter().position(|a| a == name);
            let acts: BTreeSet<Id> = groups.iter().flat_map(|g| &g.0).copied().filter(|a| Some(self.soup.name[*a]) == first).collect();
            from.push((name.clone(), acts.into_iter().any(|a| self.can(Some(BTreeSet::new()), k, i, &[a], None).is_some())));
        }
        let mut removed = vec![];
        for (words, to) in groups {
            let Some(trail) = self.can(None, k, i, words, Some(*to)) else { continue };
            let mut off: BTreeSet<Cut> = trail.iter().map(|t| t.0).collect();
            let mut trail = trail;
            for one in off.clone() {
                let fewer: BTreeSet<Cut> = off.iter().copied().filter(|c| *c != one).collect();
                if let Some(t) = self.can(Some(fewer.clone()), k, i, words, Some(*to)) {
                    (off, trail) = (fewer, t);
                }
            }
            for (cut, bag) in trail {
                let one = self.told(cut, bag);
                if !removed.contains(&one) {
                    removed.push(one);
                }
            }
            break;
        }
        Never { at: meeting.span, from, to: meeting.to.clone(), removed }
    }

    fn told(&self, cut: Cut, bag: Bag) -> (&'static str, Span, Bag) {
        let of_scopes = self.soup.scopes.iter().flat_map(|s| &s.origins).flat_map(|o| &o.rules);
        let one = of_scopes.chain(self.soup.leaves.iter().flat_map(|l| &l.rules)).find(|r| r.span.start == cut).expect("it was met");
        (one.rule, one.span, bag)
    }

    /// Whether these can be said at one time just inside this operator, and what they become can leave the whole.
    fn can(&mut self, off: Cuts, k: Id, i: usize, words: &[Id], to: Option<Id>) -> Option<Trail> {
        (self.off, self.memo) = (off, BTreeMap::new());
        let mut trail = self.inside(k, i + 1, sorted(words.to_vec()))?;
        if let Some(to) = to {
            trail.extend(self.leaves(k, i, to, &mut BTreeSet::new())?);
        }
        Some(trail)
    }
    fn is_off(&self, c: Cut) -> bool {
        self.off.as_ref().is_none_or(|v| v.contains(&c))
    }

    /// What an action can be outside these rules, `None` for hidden, and which had to let it through for that.
    fn outside(&self, rules: &[Written], a: Id) -> Vec<(Option<Id>, Trail)> {
        let mut ways = vec![(Some(a), vec![])];
        for r in rules.iter().rev() {
            let mut next = vec![];
            for (now, trail) in ways {
                let Some((b, to)) = now.and_then(|b| Some((b, r.does.get(&b)?))) else {
                    next.push((now, trail));
                    continue;
                };
                match to {
                    To::Is(c) => next.push((Some(*c), trail.clone())),
                    To::Hidden => next.push((None, trail.clone())),
                    To::Blocked => {}
                }
                if self.is_off(r.span.start) && *to != To::Is(b) {
                    next.push((Some(b), [trail, vec![(r.span.start, vec![b])]].concat()));
                }
            }
            ways = next;
        }
        ways
    }

    /// Before the operators of a scope from this one on: whether the parts can say these, perhaps with more.
    fn inside(&mut self, k: Id, i: usize, d: Bag) -> Option<Trail> {
        if d.is_empty() {
            return Some(vec![]);
        }
        let key = (k, i, d);
        if let Some(known) = self.memo.get(&key) {
            return known.clone();
        }
        self.left = self.left.checked_sub(1)?;
        // One that needs itself for it cannot.
        self.memo.insert(key.clone(), None);
        let d = &key.2;
        let soup = self.soup;
        let found = match soup.scopes[k].ops.get(i) {
            None => self.among(k, d, &mut BTreeMap::new()),
            Some(Oper::Allow(bags)) => {
                let have = sorted(d.iter().map(|a| soup.name[*a]).collect());
                let more: Vec<Bag> = bags.iter().filter_map(|b| less(b, &have)).collect();
                let whole = more.iter().find_map(|more| {
                    let each: Vec<Bag> = more.iter().map(|n| (0..soup.name.len()).filter(|a| soup.name[*a] == *n).collect()).collect();
                    product(&each).into_iter().find_map(|m| self.inside(k, i + 1, sorted([&d[..], &m].concat())))
                });
                let cut = soup.scopes[k].origins[i].rules[0].span.start;
                whole.or_else(|| {
                    let mut t = if self.is_off(cut) { self.inside(k, i + 1, d.clone())? } else { return None };
                    t.push((cut, d.clone()));
                    Some(t)
                })
            }
            Some(Oper::Relabel(_)) => {
                let rules = &soup.scopes[k].origins[i].rules;
                let mut each = vec![];
                for w in d {
                    let from: BTreeSet<Id> = rules.iter().flat_map(|r| r.does.keys()).copied().chain([*w]).collect();
                    let mut ways: Vec<(Id, Trail)> = from.into_iter().flat_map(|a| self.outside(rules, a).into_iter().map(move |x| (a, x))).filter(|x| x.1.0 == Some(*w)).map(|(a, x)| (a, x.1)).collect();
                    ways.sort_by_key(|x| x.1.len());
                    each.push(ways);
                }
                let of: Vec<Bag> = each.iter().map(|v| (0..v.len()).collect()).collect();
                product(&of).into_iter().find_map(|v| {
                    let all = || v.iter().zip(&each).map(|(j, ways)| &ways[*j]);
                    let mut t = self.inside(k, i + 1, sorted(all().map(|x| x.0).collect()))?;
                    t.extend(all().flat_map(|x| x.1.clone()));
                    Some(t)
                })
            }
            Some(Oper::Comm(groups)) => {
                let mut ways: Vec<Bag> = vec![vec![]];
                for w in d {
                    let made: Vec<Bag> = std::iter::once(vec![*w]).chain(groups.iter().filter(|g| g.1 == *w).map(|g| g.0.clone())).collect();
                    ways = ways.iter().flat_map(|v| made.iter().map(move |m| [&v[..], m].concat())).collect();
                }
                ways.into_iter().find_map(|v| self.inside(k, i + 1, sorted(v)))
            }
        };
        self.memo.insert(key, found.clone());
        found
    }

    /// Each part says some of them, and no more often than there are of its kind.
    fn among(&mut self, k: Id, d: &[Id], taken: &mut BTreeMap<Part, usize>) -> Option<Trail> {
        let Some(w) = d.first() else { return Some(vec![]) };
        self.left = self.left.checked_sub(1)?;
        let soup = self.soup;
        for p in &soup.scopes[k].parts {
            let most = match p {
                Part::Leaf(l) => soup.leaves[*l].most,
                Part::Scope(j) => soup.scopes[*j].one.then_some(1),
            };
            let n = taken.get(p).copied().unwrap_or(0);
            if most.is_some_and(|m| n >= m) {
                continue;
            }
            // What it says of them, and what had to let that through.
            let mut ways: Vec<(Bag, Trail)> = vec![];
            match p {
                Part::Leaf(l) => {
                    for bare in &soup.leaves[*l].bare {
                        let mut all: Vec<(Bag, Trail)> = vec![(vec![], vec![])];
                        for a in bare {
                            let one = self.outside(&soup.leaves[*l].rules, *a);
                            all = all.iter().flat_map(|(says, t)| one.iter().map(move |(b, u)| (says.iter().copied().chain(*b).collect(), [&t[..], u].concat()))).collect();
                        }
                        ways.extend(all.into_iter().map(|(says, t)| (common(d, &says), t)).filter(|x| x.0.contains(w)));
                    }
                    ways.sort_by_key(|x| x.1.len());
                }
                Part::Scope(j) => {
                    // Every choice of the others, the first always.
                    for bits in 0..1usize << (d.len() - 1).min(16) {
                        let own: Bag = d.iter().enumerate().filter(|(i, _)| *i == 0 || bits >> (i - 1) & 1 == 1).map(|x| *x.1).collect();
                        if let Some(t) = self.inside(*j, 0, own.clone()) {
                            ways.push((own, t));
                        }
                    }
                }
            }
            for (own, trail) in ways {
                taken.insert(*p, n + 1);
                let rest = less(d, &own).expect("they are of these");
                let more = self.among(k, &rest, taken);
                taken.insert(*p, n);
                if let Some(more) = more {
                    return Some([trail, more].concat());
                }
            }
        }
        None
    }

    /// Whether a word that stands just outside this operator can leave the whole, or be hidden on its way.
    fn leaves(&mut self, k: Id, i: usize, w: Id, seen: &mut BTreeSet<(Id, usize, Id)>) -> Option<Trail> {
        self.left = self.left.checked_sub(1)?;
        if !seen.insert((k, i, w)) {
            return None;
        }
        let soup = self.soup;
        if i == 0 {
            if k == soup.root {
                return Some(vec![]);
            }
            let around = (0..soup.scopes.len()).filter(|j| soup.scopes[*j].parts.contains(&Part::Scope(k)));
            return around.into_iter().find_map(|j| self.leaves(j, soup.scopes[j].ops.len(), w, seen));
        }
        let rules = &soup.scopes[k].origins[i - 1].rules;
        match &soup.scopes[k].ops[i - 1] {
            Oper::Allow(bags) if bags.iter().any(|b| b.contains(&soup.name[w])) => self.leaves(k, i - 1, w, seen),
            Oper::Allow(_) => {
                let cut = rules[0].span.start;
                let mut t = if self.is_off(cut) { self.leaves(k, i - 1, w, seen)? } else { return None };
                t.push((cut, vec![w]));
                Some(t)
            }
            Oper::Relabel(_) => self.outside(rules, w).into_iter().find_map(|(b, trail)| {
                let more = if let Some(b) = b { self.leaves(k, i - 1, b, seen)? } else { vec![] };
                Some([trail, more].concat())
            }),
            Oper::Comm(groups) => std::iter::once(w).chain(groups.iter().filter(|g| g.0.contains(&w)).map(|g| g.1)).find_map(|v| self.leaves(k, i - 1, v, seen)),
        }
    }
}

/// What is in both, as often as it is in both.
fn common(a: &[Id], b: &[Id]) -> Bag {
    let mut left = b.to_vec();
    let mut is_there = |x: &Id| left.iter().position(|y| y == x).map(|k| left.remove(k)).is_some();
    a.iter().copied().filter(|x| is_there(x)).collect()
}
