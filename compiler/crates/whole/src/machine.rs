//! A machine: what it does with a word that it hears, and what it says by itself, from the table of its steps.
use crate::print::{call, constructor, Print, Scope};
use crate::search::Search;
use core_lang::tree::*;
use steps::{values, Step, Table, Then};

/// The names of one machine here.
struct Names {
    /// The sort of where it can be, and the constructor of each place; then those of the words it has still to say.
    state: String,
    places: Vec<String>,
    end: String,
    /// What comes of a word heard: `Next`, with its constructor and that for a word that nothing takes.
    next: String,
    goes: String,
    lost: String,
    /// What it says: `Says`, with its constructor and that for silence, where it may have done what has no word.
    says: String,
    word: String,
    silent: String,
    hears: String,
    speaks: String,
}

/// Words that follow a word at once: each is a place too, with what it reads.
type After<'t> = Vec<(String, &'t Then, Vec<Id>)>;

impl Print<'_> {
    pub fn machine(&mut self, m: Id) {
        let w = self.w;
        let table = &steps::machine(&w.machines[m].role);
        let n = self.names_of(m, table);
        let mut after: After = vec![];
        self.hears(m, &n, table, &mut after);
        self.speaks(&n, table, &mut after);
        // Only where the whole of the process is left can others read what it remembers.
        let fields = |s: &Scope, whole: bool| s.params.iter().map(|(n, s)| (format!("{}''{n}", if whole { "of" } else { "then" }), s.clone())).collect::<Vec<_>>();
        let scope = Scope::new(table.core);
        let places = table.places.iter().zip(&n.places).map(|(p, name)| constructor(name, &fields(&scope.with(&p.vars), p.of == Some(table.proc))) + "?" + &is_at(name));
        let words = after.iter().map(|(name, _, vars)| constructor(name, &fields(&scope.with(vars), false)));
        let cons: Vec<String> = places.chain(words).chain([n.end.clone(), self.names.machines[m].none.clone()]).collect();
        self.declare(&n.state, &cons);
        self.opens(m, &n, table);
        self.in_the_world(m, &n);
    }

    /// Where it begins: with the values that a row gives, or with those of its model.
    fn opens(&mut self, m: Id, n: &Names, t: &Table) {
        let machine = &self.w.machines[m];
        let mut s = Scope::new(t.core);
        if machine.made {
            s = s.with(&t.core.procs[t.proc].params);
            let is = call(&n.places[0], &s.of(&t.places[0].vars));
            self.define(&format!("opened'{}", n.state), &s, &n.state, &is);
        } else if let Some(start) = &t.start {
            let v = self.terms(&s, start);
            self.define(&format!("opened'{}", n.state), &s, &n.state, &call(&n.places[0], &v));
        } else {
            self.refused(machine.span, format!("nobody says how `{}` begins", machine.name), "`init` in its world");
        }
    }

    fn names_of(&mut self, m: Id, table: &Table) -> Names {
        let (of, state) = (self.w.machines[m].name.clone(), self.names.machines[m].state.clone());
        let mut new = |what: &str| self.taken.name(&format!("{what}'{of}"));
        let places = table.places.iter().map(|p| new(&format!("at'{}", p.name))).collect();
        let n = Names {
            places, state, end: new("ended"), next: new("Next"), goes: new("goes"), lost: new("lost"), says: new("Says"), word: new("says"), silent: new("silent"),
            hears: new("hears"), speaks: new("speaks"),
        };
        self.declare(&n.next.clone(), &[format!("{}(to_: {}, owes_: Bool)", n.goes, n.state), n.lost.clone()]);
        self.declare(&n.says.clone(), &[format!("{}(word_: Word, to_: {})", n.word, n.state), format!("{}(is_: {})", n.silent, n.state)]);
        n
    }

    /// For each place and each word, the first step that takes it.
    fn hears<'t>(&mut self, m: Id, n: &Names, t: &'t Table, after: &mut After<'t>) {
        let acts = &self.w.machines[m].role.core.acts;
        self.map(&n.hears, &[n.state.clone(), "Word".into()], &n.next);
        for (a, act) in acts.iter().enumerate() {
            let sorts = self.sorts_of(&act.sorts);
            let came: Vec<String> = (1..=sorts.len()).map(|k| format!("came''{k}")).collect();
            let with: Vec<(String, String)> = came.iter().cloned().zip(sorts).collect();
            for (p, place) in t.places.iter().enumerate() {
                let mut s = Scope::new(t.core).with(&place.vars);
                let at = call(&n.places[p], &s.of(&place.vars));
                s.params.extend(with.clone());
                let is = |s: &&Step| s.by == By::Heard && s.word.as_ref().is_some_and(|w| w.0 == a);
                let steps: Vec<&Step> = t.steps[place.steps.clone()].iter().filter(is).collect();
                if steps.is_empty() {
                    continue;
                }
                let first = self.first(&steps, &s, &came, &n.next, &n.lost, &mut |p, step, s| p.then(&step.then, t, n, s, after, false));
                self.equations(&s.params, &[(format!("{}({at}, {})", n.hears, call(&act.name, &came)), first)]);
            }
            let took = |p: &usize| t.steps[t.places[*p].steps.clone()].iter().any(|s| s.by == By::Heard && s.word.as_ref().is_some_and(|w| w.0 == a));
            let not_there = [("s".to_string(), n.state.clone())];
            let where_: Vec<String> = (0..t.places.len()).filter(took).map(|p| format!("!{}(s)", is_at(&n.places[p]))).collect();
            let when = if where_.is_empty() { String::new() } else { where_.join(" && ") + " -> " };
            self.equations(&[&not_there[..], &with].concat(), &[(format!("{when}{}(s, {})", n.hears, call(&act.name, &came)), n.lost.clone())]);
        }
    }

    /// For each place, the first step that it does by itself.
    fn speaks<'t>(&mut self, n: &Names, t: &'t Table, after: &mut After<'t>) {
        self.map(&n.speaks, std::slice::from_ref(&n.state), &n.says);
        for (p, place) in t.places.iter().enumerate() {
            let s = Scope::new(t.core).with(&place.vars);
            let steps: Vec<&Step> = t.steps[place.steps.clone()].iter().filter(|s| s.by == By::Said).collect();
            let here = call(&n.places[p], &s.of(&place.vars));
            let first = self.first(&steps, &s, &[], &n.says, &format!("{}({here})", n.silent), &mut |p, step, s| {
                let to = p.then(&step.then, t, n, s, after, true);
                p.said(&step.word, to, t, n, s)
            });
            self.equations(&s.params, &[(format!("{}({here})", n.speaks), first)]);
        }
        let mut k = 0;
        while k < after.len() {
            let (name, then, vars) = after[k].clone();
            let Then::Say(_, word, then) = then else { unreachable!("only words are kept so") };
            let s = Scope::new(t.core).with(&vars);
            let to = self.then(then, t, n, &s, after, true);
            let is = self.said(word, to, t, n, &s);
            self.equations(&s.params, &[(format!("{}({})", n.speaks, call(&name, &s.of(&vars))), is)]);
            k += 1;
        }
        let nothing = [n.end.clone(), self.names_none(n)].map(|at| (format!("{}({at})", n.speaks), format!("{}({at})", n.silent)));
        self.equations(&[], &nothing);
    }
    fn names_none(&self, n: &Names) -> String {
        self.names.machines.iter().find(|m| m.state == n.state).map_or(String::new(), |m| m.none.clone())
    }

    /// A map for each step: what it comes to, or else the next one.
    fn first<'c, 't>(&mut self, steps: &[&'t Step], s: &Scope<'c>, came: &[String], result: &str, none: &str, then: &mut dyn FnMut(&mut Self, &'t Step, &Scope<'c>) -> String) -> String {
        let Some((step, rest)) = steps.split_first() else { return none.into() };
        let more = self.first(rest, s, came, result, none, then);
        let is = self.items(&step.path, s, &Search { came, result }, &more, &mut |p, s| {
            // What the word says and no find has told.
            let told = |k: usize| step.path.iter().any(|i| matches!(i, steps::Item::Choose { finds, .. } if finds.iter().any(|f| matches!(f, steps::plan::Find::Came(j, _) if *j == k))));
            let v = values(&step.word);
            let same: Vec<String> = (0..came.len()).filter(|k| !told(*k)).map(|k| format!("{} == {}", p.term(s, &v[k]), came[k])).collect();
            let then = then(p, step, s);
            if same.is_empty() { then } else { format!("if({}, {then}, {more})", same.join(" && ")) }
        });
        let name = self.taken.name("step");
        self.define(&name, s, result, &is);
        call(&name, &s.params.iter().map(|p| p.0.clone()).collect::<Vec<_>>())
    }

    /// `says(word, to)`; what has no word is done in silence, and the next word is that of the place where it leads.
    fn said(&mut self, word: &steps::Word, to: String, t: &Table, n: &Names, s: &Scope) -> String {
        let Some((a, v)) = word else { return format!("{}({to})", n.speaks) };
        let v = self.terms(s, v);
        format!("{}({}, {to})", n.word, call(&t.core.acts[*a].name, &v))
    }

    /// Where it is after the word. Heard, with whether it owes a word at once: in the middle of a sequence it does not wait.
    fn then<'t>(&mut self, then: &'t Then, t: &Table, n: &Names, s: &Scope, after: &mut After<'t>, alone: bool) -> String {
        let of = |to: String, owes: bool| if alone { to } else { format!("{}({to}, {owes})", n.goes) };
        match then {
            Then::End => of(n.end.clone(), false),
            Then::Go(p, v) => {
                let v = self.terms(s, v);
                of(call(&n.places[*p], &v), t.places[*p].of.is_none())
            }
            Then::If(c, a, b) => {
                let c = self.term(s, c);
                format!("if({c}, {}, {})", self.then(a, t, n, s, after, alone), self.then(b, t, n, s, after, alone))
            }
            Then::Say(..) => {
                let known = after.iter().find(|x| std::ptr::eq(x.1, then)).map(|x| (x.0.clone(), x.2.clone()));
                let (name, vars) = known.unwrap_or_else(|| {
                    let mut vars = then.reads();
                    vars.sort();
                    vars.dedup();
                    let name = self.taken.name(&format!("{}'says", n.places[0]));
                    after.push((name.clone(), then, vars.clone()));
                    (name, vars)
                });
                of(call(&name, &s.of(&vars)), true)
            }
        }
    }

    /// `hear` and `says_` of the queue, for this machine at each key.
    fn in_the_world(&mut self, m: Id, n: &Names) {
        let (w, h) = (self.w, self.names.machines[m].clone());
        let of = &w.machines[m];
        let keys: Vec<(String, String)> = h.keys.iter().cloned().zip(self.sorts_of(&of.keys)).collect();
        let (who, key) = (call(&of.name, &h.keys), call(&h.key, &h.keys));
        let (heard, spoke) = (self.taken.name(&format!("heard'{}", of.name)), self.taken.name(&format!("spoke'{}", of.name)));
        let world = ("w".to_string(), "World".to_string());
        let vars = [&keys[..], &[world.clone(), ("v".into(), "Word".into())]].concat();
        let given = [("k".to_string(), h.key_sort.clone()), world, ("p".into(), n.state.clone()), ("o".into(), "Bool".into()), ("v".into(), "Word".into())];
        let put = format!("changed({}(k, p), w)", h.puts);
        self.map(&heard, &[n.next.clone(), h.key_sort.clone(), "World".into()], "Heard");
        self.map(&spoke, &[n.says.clone(), h.key_sort.clone(), "World".into()], "Said");
        self.equations(&given, &[
            (format!("{heard}({}, k, w)", n.lost), "lost".into()), (format!("{heard}({}(p, o), k, w)", n.goes), format!("heard_({put}, o)")),
            (format!("{spoke}({}(p), k, w)", n.silent), format!("silent(if(p == {}, w, {put}))", h.none)), (format!("{spoke}({}(v, p), k, w)", n.word), format!("said(v, {put})")),
        ]);
        self.equations(&vars, &[
            (format!("hear({who}, v, w)"), format!("{heard}({}({}(w)({key}), v), {key}, w)", n.hears, h.at)),
            (format!("says_({who}, w)"), format!("{spoke}({}({}(w)({key})), {key}, w)", n.speaks, h.at)),
        ]);
    }
}

/// The test for a place.
pub fn is_at(place: &str) -> String {
    format!("is''{place}")
}
