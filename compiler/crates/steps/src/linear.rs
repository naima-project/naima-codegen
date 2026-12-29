//! From the table back to mCRL2, as one linear process: so that the tools can compare what the Rust is made from with what the
//! author wrote. All comes from the table, and the values of the variables from their finds, which is how the Rust has them.
use crate::plan::{Find, How};
use crate::table::*;
use core_lang::mcrl2::Names;
use core_lang::tree::*;
use std::collections::{BTreeMap, BTreeSet};

/// Where the process can be: the places of the table, and after them one for each word that is still to be said.
struct Linear<'t, 'c> {
    table: &'t Table<'c>,
    core: &'c Core,
    /// The words still to be said, each with what comes after; and how many places there are before them.
    after: Vec<&'t Then>,
    /// Every variable that some place remembers.
    remembers: Vec<Id>,
    /// By sort, the name of a value that nobody reads: it has no equation.
    unread: BTreeMap<Sort, String>,
}

/// What a step needs and says, with what stands for each variable.
struct Summand {
    vars: Vec<Id>,
    when: Vec<String>,
    word: String,
    names: Names,
}

impl Table<'_> {
    /// The process, its `init`, and the names that it needs; `None` where nobody says how it begins. The sorts, the maps and
    /// the actions are the author's.
    pub fn linear(&self) -> Option<String> {
        let start = self.start.as_ref()?;
        let remembers = self.remembered();
        let mut l = Linear { table: self, core: self.core, after: vec![], remembers, unread: BTreeMap::new() };
        let (params, names) = self.core.mcrl2_bound(&l.remembers, &Names::new());
        let mut all: Vec<String> = self.steps.iter().flat_map(|s| l.step(s, &names)).collect();
        let mut k = 0;
        while k < l.after.len() {
            all.extend(l.word_after(k, &names));
            k += 1;
        }
        let begin: BTreeMap<Id, String> = self.places[0].vars.iter().copied().zip(start.iter().map(|e| self.core.mcrl2(e, &Names::new()))).collect();
        let init = l.go(0, &begin);
        let unread: String = l.unread.iter().map(|(s, n)| format!("map {n}: {};\n", self.core.mcrl2_sort(s))).collect();
        let params = if params.is_empty() { String::new() } else { format!(", {params}") };
        let body = if all.is_empty() { "delta".into() } else { all.join("\n  + ") };
        Some(format!("{unread}proc Table'(place': Nat{params}) =\n    {body};\ninit {init};\n"))
    }

    /// What the places remember, and what is read after a word of several.
    fn remembered(&self) -> Vec<Id> {
        let mut all: BTreeSet<Id> = self.places.iter().flat_map(|p| p.vars.clone()).collect();
        self.steps.iter().for_each(|s| said_later(&s.then, &mut all));
        all.into_iter().collect()
    }
}

fn said_later(t: &Then, all: &mut BTreeSet<Id>) {
    match t {
        Then::Say(..) => all.extend(t.reads()),
        Then::If(_, a, b) => {
            said_later(a, all);
            said_later(b, all);
        }
        Then::Go(..) | Then::End => {}
    }
}

impl<'t> Linear<'t, '_> {
    /// A step: one summand for each of its ends.
    fn step(&mut self, s: &'t Step, names: &Names) -> Vec<String> {
        let mut one = Summand { vars: vec![], when: vec![format!("place' == {}", s.at)], word: String::new(), names: names.clone() };
        let mut came = BTreeMap::new();
        for i in &s.path {
            self.item(i, &mut one, &mut came);
        }
        // What came is what the find says, and not what the word says: a step that looks for something else is seen.
        let value = |(k, e): (usize, &E)| came.get(&k).unwrap_or(&self.core.mcrl2(e, &one.names)).clone();
        let v: Vec<String> = values(&s.word).iter().enumerate().map(value).collect();
        one.word = self.word(&s.word, v);
        self.ends(&s.then, one)
    }

    fn item(&self, i: &Item, one: &mut Summand, came: &mut BTreeMap<usize, String>) {
        match i {
            Item::Choose { vars, finds, .. } => {
                one.vars.extend(vars);
                one.names = self.core.mcrl2_bound(vars, &one.names).1;
                // A variable found hides one remembered: it has a name of its own.
                vars.iter().for_each(|i| one.names.entry(*i).or_default().push('\''));
                for f in finds {
                    if let Find::Came(k, e) = f {
                        came.insert(*k, self.core.mcrl2(e, &one.names));
                    }
                }
                one.when.push(self.found(finds, &one.names));
            }
            Item::When(c, is) => {
                let c = self.core.mcrl2(c, &one.names);
                one.when.push(if *is { c } else { format!("!({c})") });
            }
            Item::Let(vars, v) => {
                let v: Vec<String> = v.iter().map(|e| self.core.mcrl2(e, &one.names)).collect();
                one.names.extend(vars.iter().copied().zip(v));
            }
        }
    }

    /// That the variables have such values: what is found first is to the left.
    fn found(&self, finds: &[Find], names: &Names) -> String {
        let Some((f, rest)) = finds.split_first() else { return "true".into() };
        let of = |e: &E| self.core.mcrl2(e, names);
        let this = match f {
            Find::Test(c) => of(c),
            Find::Each { how, of: e, from } => format!("({} {} {})", of(e), sign(*how), of(from)),
            Find::Some(v) => {
                let (bound, names) = self.core.mcrl2_bound(v, names);
                return format!("(exists {bound} . {})", self.found(rest, &names));
            }
            Find::Either(v) => format!("({})", v.iter().map(|f| self.found(f, names)).collect::<Vec<_>>().join(" || ")),
            Find::Came(..) | Find::Asked(..) | Find::All(_) | Find::Near(..) | Find::Endless(_) => return self.found(rest, names),
        };
        if rest.is_empty() { this } else { format!("({this} && {})", self.found(rest, names)) }
    }

    fn word(&self, w: &Word, v: Vec<String>) -> String {
        let Some((a, _)) = w else { return "tau".into() };
        let name = &self.core.acts[*a].name;
        if v.is_empty() { name.clone() } else { format!("{name}({})", v.join(", ")) }
    }

    /// A word that is said after another, in its own place.
    fn word_after(&mut self, k: usize, names: &Names) -> Vec<String> {
        let Then::Say(_, w, then) = self.after[k] else { return vec![] };
        let v = values(w).iter().map(|e| self.core.mcrl2(e, names)).collect();
        let place = self.table.places.len() + k;
        self.ends(then, Summand { vars: vec![], when: vec![format!("place' == {place}")], word: self.word(w, v), names: names.clone() })
    }

    /// Everything that can come after the word, each under what it is so.
    fn ends(&mut self, t: &'t Then, one: Summand) -> Vec<String> {
        let next = match t {
            Then::If(c, a, b) => {
                let c = self.core.mcrl2(c, &one.names);
                let with = |c: String| Summand { vars: one.vars.clone(), when: [&one.when[..], &[c]].concat(), word: one.word.clone(), names: one.names.clone() };
                return [self.ends(a, with(c.clone())), self.ends(b, with(format!("!({c})")))].concat();
            }
            Then::End => String::new(),
            Then::Go(p, v) => {
                let v = v.iter().map(|e| self.core.mcrl2(e, &one.names));
                let now = self.table.places[*p].vars.iter().copied().zip(v).collect();
                format!(" . {}", self.go(*p, &now))
            }
            Then::Say(..) => {
                self.after.push(t);
                let place = self.table.places.len() + self.after.len() - 1;
                let now = t.reads().into_iter().map(|i| (i, one.names[&i].clone())).collect();
                format!(" . {}", self.go(place, &now))
            }
        };
        let sum: Vec<String> = one.vars.iter().map(|i| format!("{}: {}", one.names[i], self.core.mcrl2_sort(&self.core.vars[*i].1))).collect();
        let sum = if sum.is_empty() { String::new() } else { format!("sum {} . ", sum.join(", ")) };
        vec![format!("{sum}({}) -> {}{next}", one.when.join(" && "), one.word)]
    }

    /// The process in this place, with these values; what is not read there is always the same.
    fn go(&mut self, place: usize, now: &BTreeMap<Id, String>) -> String {
        let mut v = vec![place.to_string()];
        for i in &self.remembers {
            let sort = &self.core.vars[*i].1;
            let next = self.unread.len();
            v.push(now.get(i).cloned().unwrap_or_else(|| self.unread.entry(sort.clone()).or_insert_with(|| format!("unread'{next}")).clone()));
        }
        format!("Table'({})", v.join(", "))
    }
}

fn sign(how: How) -> &'static str {
    match how {
        How::In => "in",
        How::Equal => "==",
        How::Less => "<",
        How::AtMost => "<=",
    }
}
