//! The rows: for each thing that happens its targets, and for each target what it does. What follows a `for` is a target of its own for
//! each element, because it reads the tables when its turn comes.
use crate::print::{all, call, Print, Scope};
use crate::search::Fit;
use core_lang::tree::*;
use core_lang::walk::named;
use wiring::tree::{Does, Mod, On, Target};

/// What the elements come to: the sort, what it is with none, and how two are joined.
type Joins<'a> = (&'a str, &'a str, &'a str);

impl Print<'_> {
    pub fn rows(&mut self) {
        let w = self.w;
        let mut targets: Vec<String> = vec![];
        for (e, event) in w.events.iter().enumerate() {
            let given = names("a", event.sorts.len());
            self.row(On::Event(e), &format!("row({})", call(&event.name, &given)), &given, &mut targets);
        }
        for (m, machine) in w.machines.iter().enumerate() {
            let keys = names("k", machine.keys.len());
            for (a, act) in machine.role.core.acts.iter().enumerate() {
                let given = names("a", act.sorts.len());
                let left = format!("rowof({}, {})", call(&machine.name, &keys), call(&act.name, &given));
                self.row(On::Says(m, a), &left, &[&keys[..], &given].concat(), &mut targets);
            }
        }
        targets.push("no_target".into());
        self.declare("Target", &targets);
        self.equations(&[("w".into(), "World".into())], &[("acts(no_target, w)".into(), "[]".into())]);
    }

    fn row(&mut self, on: On, left: &str, given: &[String], targets: &mut Vec<String>) {
        let w = self.w;
        let vars: Vec<(String, String)> = given.iter().cloned().zip(self.sorts_of(&w.sorts(on))).collect();
        let mut is: Vec<String> = vec![];
        for r in w.rows.iter().filter(|r| r.on == on) {
            let ids: Vec<Id> = r.with.iter().flat_map(named).collect();
            let mut f = Fit { s: Scope::new(&w.core), open: Default::default(), when: vec![] };
            r.with.iter().zip(given).for_each(|(p, x)| fits(p, x.clone(), &mut f));
            let all_of: Vec<String> = r.targets.iter().map(|t| call(&self.target(t, &t.mods, &ids, targets), &f.s.of(&ids))).collect();
            let list = format!("[{}]", all_of.join(", "));
            is.push(if f.when.is_empty() { list } else { format!("if({}, {list}, [])", all(&f.when)) });
        }
        let is = if is.is_empty() { "[]".into() } else { is.join(" ++ ") };
        self.equations(&vars, &[(left.into(), is)]);
    }

    /// A target, from here on: its constructor, which is given these variables.
    fn target(&mut self, t: &Target, mods: &[Mod], ids: &[Id], targets: &mut Vec<String>) -> String {
        let w = self.w;
        let name = self.taken.name("does");
        let s = Scope::new(&w.core).with(ids);
        targets.push(call(&name, &s.params.iter().map(|p| p.1.clone()).collect::<Vec<_>>()));
        let when = mods.iter().take_while(|m| matches!(m, Mod::When(_))).count();
        let conditions: Vec<String> = mods[..when].iter().map(|m| self.term(&s, m.term())).collect();
        let world = s.and("w", "World");
        let list = match mods.get(when) {
            None => format!("[{}]", self.does(&t.does, &s)),
            Some(Mod::For(p, from)) => {
                let more = [ids, &named(p)].concat();
                let next = self.target(t, &mods[when + 1..], &more, targets);
                let (sort, elements) = self.elements(&world, from);
                self.each(&world, (&sort, &elements), "List(Do)", "[]", &mut |_, s, x, rest| {
                    let mut f = Fit { s: s.clone(), open: Default::default(), when: vec![] };
                    fits(p, x.into(), &mut f);
                    format!("(if({}, [target({})], []) ++ {rest})", all(&f.when), call(&next, &f.s.of(&more)))
                })
            }
            Some(Mod::When(_)) => unreachable!("they are before"),
        };
        let is = if conditions.is_empty() { list } else { format!("if({}, {list}, [])", conditions.join(" && ")) };
        self.equations(&world.params, &[(format!("acts({}, w)", call(&name, &s.of(ids))), is)]);
        name
    }

    fn does(&mut self, d: &Does, s: &Scope) -> String {
        let w = self.w;
        let act = match d {
            Does::Out(o, v) => format!("out_({})", call(&w.outputs[*o].name, &self.terms(s, v))),
            Does::Ask(a, v) => format!("ask_({})", call(&w.asks[*a].word.name, &self.terms(s, v))),
            Does::Name(e, v, _) => format!("call({})", call(&w.events[*e].name, &self.terms(s, v))),
            Does::Later(e, v, _) => format!("later({})", call(&w.events[*e].name, &self.terms(s, v))),
            Does::Tell(m, keys, a, v) => {
                let (keys, v) = (self.terms(s, keys), self.terms(s, v));
                format!("call(word({}, {}))", call(&w.machines[*m].name, &keys), call(&w.acts(*m)[*a].name, &v))
            }
            Does::Put { table, keys, value, thin } => {
                let (h, keys, value) = (self.names.tables[*table].clone(), self.terms(s, keys), self.term(s, value));
                let key = call(&h.key, &keys);
                let put = format!("{}({key}, {}({value}))", h.puts, h.row);
                if *thin { format!("change(if({value} == {{}}, {}({key}), {put}))", h.drops) } else { format!("change({put})") }
            }
            Does::Drop(t, keys) => {
                let (h, keys) = (self.names.tables[*t].clone(), self.terms(s, keys));
                format!("change({}({}))", h.drops, call(&h.key, &keys))
            }
            Does::New(m, keys, v) => {
                let (h, keys, v) = (self.names.machines[*m].clone(), self.terms(s, keys), self.terms(s, v));
                format!("begins({}, {}({}, {}))", call(&w.machines[*m].name, &keys), h.puts, call(&h.key, &keys), call(&format!("opened'{}", h.state), &v))
            }
            Does::End(m, keys) => {
                let (h, keys) = (self.names.machines[*m].clone(), self.terms(s, keys));
                format!("goes({}, {}({}))", call(&w.machines[*m].name, &keys), h.drops, call(&h.key, &keys))
            }
        };
        format!("act_({act})")
    }

    /// `one` for each choice of the names of `for` where every `when` holds, joined.
    pub fn mods<'c>(&mut self, mods: &[Mod], s: &Scope<'c>, j: Joins, one: &mut dyn FnMut(&mut Self, &Scope<'c>) -> String) -> String {
        let Some((m, rest)) = mods.split_first() else { return one(self, s) };
        match m {
            Mod::When(c) => {
                let c = self.term(s, c);
                format!("if({c}, {}, {})", self.mods(rest, s, j, one), j.1)
            }
            Mod::For(p, from) => {
                let (sort, elements) = self.elements(s, from);
                self.each(s, (&sort, &elements), j.0, j.1, &mut |print, s, x, more| {
                    let mut f = Fit { s: s.clone(), open: Default::default(), when: vec![] };
                    fits(p, x.into(), &mut f);
                    let is = print.mods(rest, &f.s, j, one);
                    format!("(if({}, {is}, {}) {} {more})", all(&f.when), j.1, j.2)
                })
            }
        }
    }
}

/// The names of values that come: `a''1`, `a''2`.
fn names(of: &str, n: usize) -> Vec<String> {
    (1..=n).map(|k| format!("{of}''{k}")).collect()
}

/// That a value has this pattern, and what its variables are then.
fn fits(p: &Pattern, text: String, f: &mut Fit) {
    match p {
        Pattern::Var(i) => drop(f.s.names.insert(*i, text)),
        Pattern::Is(e) => f.when.push(format!("{text} == {}", f.s.core.mcrl2(e, &f.s.names))),
        Pattern::Con(s, k, v) => {
            let c = &f.s.core.sorts[*s].cons.as_ref().expect("it has constructors")[*k];
            f.when.push(format!("{}({text})", crate::sort::made_by(c)));
            v.iter().zip(&c.fields).for_each(|(p, field)| fits(p, format!("{}({text})", field.0.as_deref().unwrap_or("_")), f));
        }
        Pattern::First(a, b) => {
            f.when.push(format!("{text} != []"));
            fits(a, format!("head({text})"), f);
            fits(b, format!("tail({text})"), f);
        }
    }
}
