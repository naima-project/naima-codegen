//! The world of the queue: the tables, the machines where they are now, the events and the words; and how each changes.
use crate::print::{call, constructor, Holds, Print, Scope};
use core_lang::tree::*;
use wiring::tree::{Holder, Read, Word};

impl Print<'_> {
    pub fn world(&mut self) {
        self.words();
        self.names.came = self.taken.name("came");
        let w = self.w;
        self.names.tables = w.tables.iter().map(|t| self.holds(&t.name, &t.keys)).collect();
        self.names.machines = w.machines.iter().map(|m| self.holds(&m.name, &m.keys)).collect();
        for (t, h) in w.tables.iter().zip(self.names.tables.clone()) {
            let row = format!("{}({}: {})", h.row, h.value, self.sort(&t.value));
            self.declare(&h.state, &[h.none.clone(), row]);
        }
        let all: Vec<Holds> = self.names.tables.iter().chain(&self.names.machines).cloned().collect();
        let parts = |h: &Holds| [(h.at.clone(), format!("{} -> {}", h.key_sort, h.state)), (h.there.clone(), format!("FSet({})", h.key_sort))];
        let fields: Vec<(String, String)> = all.iter().flat_map(parts).chain([(self.names.came.clone(), "Nat".into())]).collect();
        self.declare("World", &[constructor("world", &fields)]);
        self.changes(&all, &fields);
        self.begins(&all);
    }

    fn holds(&mut self, name: &str, keys: &[Sort]) -> Holds {
        let mut new = |what: &str| self.taken.name(&format!("{what}'{name}"));
        let h = Holds {
            key: new("key"), key_sort: new("Key"), keys: (1..=keys.len()).map(|k| new(&format!("k{k}"))).collect(), at: new("in"), there: new("there"), puts: new("puts"),
            drops: new("drops"), state: new("Has"), none: new("none"), row: new("row"), value: new("value"),
        };
        let fields: Vec<(String, String)> = h.keys.iter().map(|k| format!("of''{k}")).zip(self.sorts_of(keys)).collect();
        self.declare(&h.key_sort, &[constructor(&h.key, &fields)]);
        h
    }

    /// The events, who can hear a word, the words, what goes out and what is asked.
    fn words(&mut self) {
        let w = self.w;
        let plain = |p: &Self, v: &mut dyn Iterator<Item = &Word>| v.map(|x| call(&x.name, &p.sorts_of(&x.sorts))).collect::<Vec<String>>();
        let mut events = plain(self, &mut w.events.iter());
        events.push("word(listener: Who, told: Word)?is_told".into());
        let who = w.machines.iter().map(|m| call(&m.name, &self.sorts_of(&m.keys))).chain(["nobody".into()]).collect::<Vec<_>>();
        let words = w.machines.iter().flat_map(|m| &m.role.core.acts).map(|a| call(&a.name, &self.sorts_of(&a.sorts))).chain(["no_word".into()]).collect::<Vec<_>>();
        let mut outs = plain(self, &mut w.outputs.iter());
        outs.push("no_out".into());
        let mut asks = plain(self, &mut w.asks.iter().map(|a| &a.word));
        asks.push("no_ask".into());
        for (sort, cons) in [("Event", events), ("Who", who), ("Word", words), ("Out", outs), ("Ask", asks)] {
            self.declare(sort, &cons);
        }
        self.line("sort Act = struct call(named: Event)?is_call | later(named: Event)?is_later | out_(told_: Out)?is_out | ask_(asked_: Ask)?is_ask | change(Change) | begins(Who, Change) | goes(Who, Change);
     Heard = struct heard_(after: World, owes: Bool) | lost;  Said = struct silent(still: World)?is_silent | said(word: Word, then_: World);
map  row: Event -> List(Target); rowof: Who # Word -> List(Target); acts: Target # World -> List(Do); changed: Change # World -> World; hear: Who # Word # World -> Heard;
     says_: Who # World -> Said; next_: FSet(Who) -> Who; may_speak: FSet(Who); prompt: Who -> Bool; start: World; outside: World -> List(Event); told_one: World -> World;
     may_come: List(Ask) -> Bool; may_end: Ask # World -> List(Event);
var  w: World; s: FSet(Who); v: Word;
eqn  next_(s) = pick(s); hear(nobody, v, w) = lost; says_(nobody, w) = silent(w); prompt(nobody) = false;");
    }

    /// Something is put at a key, or goes from it: the rest of the world is as it was.
    fn changes(&mut self, all: &[Holds], fields: &[(String, String)]) {
        let one = |h: &Holds| [format!("{}({}, {})", h.puts, h.key_sort, h.state), format!("{}({})", h.drops, h.key_sort)];
        let cons: Vec<String> = all.iter().flat_map(one).chain(["no_change".into()]).collect();
        self.declare("Change", &cons);
        let with = |h: &Holds, at: String, there: String| {
            let of = |f: &(String, String)| if f.0 == h.at { at.clone() } else if f.0 == h.there { there.clone() } else { format!("{}(w)", f.0) };
            call("world", &fields.iter().map(of).collect::<Vec<_>>())
        };
        for h in all {
            // Nobody asks which of the machines are there that always are; to remember it would make two worlds of one.
            let always = self.w.machines.iter().zip(&self.names.machines).any(|(m, n)| !m.made && n.at == h.at);
            let more = if always { "" } else { " + {k}" };
            let vars = [("k".to_string(), h.key_sort.clone()), ("v".into(), h.state.clone()), ("w".into(), "World".into())];
            let put = with(h, format!("{}(w)[k -> v]", h.at), format!("{}(w){more}", h.there));
            let drop = with(h, format!("{}(w)[k -> {}]", h.at, h.none), format!("{}(w) - {{k}}", h.there));
            self.equations(&vars, &[(format!("changed({}(k, v), w)", h.puts), put), (format!("changed({}(k), w)", h.drops), drop)]);
        }
        let came = &fields[fields.len() - 1].0;
        let more: Vec<String> = fields.iter().map(|f| if f.0 == *came { format!("{came}(w) + 1") } else { format!("{}(w)", f.0) }).collect();
        self.names.one_more = call("world", &more);
    }

    /// Nothing is in the tables. A machine that nobody makes is there from the start; one that is alone may speak at once.
    fn begins(&mut self, all: &[Holds]) {
        let w = self.w;
        let mut parts: Vec<String> = vec![];
        for (k, h) in all.iter().enumerate() {
            let m = k.checked_sub(w.tables.len());
            let at = m.filter(|m| !w.machines[*m].made).map_or(h.none.clone(), |m| self.opened(m));
            parts.extend([format!("lambda k: {} . {at}", h.key_sort), "{}".into()]);
        }
        parts.push("0".into());
        let alone: Vec<String> = w.machines.iter().filter(|m| m.keys.is_empty() && !m.made).map(|m| m.name.clone()).collect();
        self.equations(&[], &[("start".into(), call("world", &parts)), ("may_speak".into(), format!("{{{}}}", alone.join(", ")))]);
        for m in &w.machines {
            let vars: Vec<(String, String)> = self.sorts_of(&m.keys).into_iter().enumerate().map(|(k, s)| (format!("a''{}", k + 1), s)).collect();
            let who = call(&m.name, &vars.iter().map(|v| v.0.clone()).collect::<Vec<_>>());
            self.equations(&vars, &[(format!("prompt({who})"), m.prompt.to_string())]);
        }
    }
    /// Where a machine begins that nobody makes: a map, for its place gets its name later.
    fn opened(&mut self, m: Id) -> String {
        format!("opened'{}", self.names.machines[m].state)
    }

    // What a term reads.

    /// `f(w)(a, b)`: a map of the wiring that reads tables or machines, or a question.
    /// `to_role`: it is a map like any other, for a role has no world to give it.
    pub fn read(&mut self, f: &Fun, r: &Read, to_role: bool) {
        let w = self.w;
        let (sorts, result) = (self.sorts_of(&f.params), self.sort(&f.result));
        let name = f.name.trim_end_matches("(w)");
        if to_role {
            self.map(name, &sorts, &result);
        } else {
            self.map(name, &["World".into()], &if sorts.is_empty() { result.clone() } else { format!("({} -> {result})", sorts.join(" # ")) });
        }
        let world = if to_role { Scope::new(&w.core) } else { Scope::new(&w.core).and("w", "World") };
        let given: Vec<String> = (1..=sorts.len()).map(|k| format!("a''{k}")).collect();
        let vars: Vec<(String, String)> = world.params.iter().cloned().chain(given.iter().cloned().zip(sorts)).collect();
        let is = match r {
            Read::Says { given: ids, what } => {
                let mut s = world.clone();
                s.names.extend(ids.iter().copied().zip(given.clone()));
                self.term(&s, what)
            }
            Read::Each { given: ids, mods, what, list } => {
                let mut s = world.clone();
                s.params = vars.clone();
                s.names.extend(ids.iter().copied().zip(given.clone()));
                let (empty, plus) = if *list { ("[]", "++") } else { ("{}", "+") };
                self.mods(mods, &s, (&result, empty, plus), &mut |p, s| {
                    let x = p.term(s, what);
                    if *list { format!("[{x}]") } else { format!("{{{x}}}") }
                })
            }
            Read::Row(t) => {
                let h = self.names.tables[*t].clone();
                let row = format!("{}(w)({})", h.at, call(&h.key, &given));
                let none = match (&w.tables[*t].first, &w.tables[*t].value) {
                    (Some(e), _) => Some(self.term(&Scope::new(&w.core), e)),
                    (None, Sort::Bool) => Some("false".into()),
                    (None, Sort::Set(..)) => Some("{}".into()),
                    _ => None,
                };
                let value = format!("{}({row})", h.value);
                none.map_or(value.clone(), |none| format!("if({row} == {}, {none}, {value})", h.none))
            }
            Read::Remembers(m, at) => self.remembers(*m, *at, &given),
            // Only the program asks this, and no row: it is not in the model.
            Read::Is(..) | Read::In { .. } => return,
            Read::Has(h) => {
                let (h, _) = self.held(*h);
                format!("{} in {}(w)", call(&h.key, &given), h.there)
            }
            Read::Keys(h) => self.keys_after(*h, &given, &vars, &result),
        };
        self.equations(&vars, &[(call(&f.name, &given), is)]);
    }
    fn held(&self, h: Holder) -> (Holds, usize) {
        match h {
            Holder::Table(t) => (self.names.tables[t].clone(), self.w.tables[t].keys.len()),
            Holder::Machine(m) => (self.names.machines[m].clone(), self.w.machines[m].keys.len()),
        }
    }
    /// The last key of all that begin with these.
    fn keys_after(&mut self, h: Holder, first: &[String], vars: &[(String, String)], result: &str) -> String {
        let (h, _) = self.held(h);
        let list = self.list_of(&h.key_sort, &format!("{}(w)", h.there));
        let mut s = Scope::new(&self.w.core);
        s.params = vars.to_vec();
        self.each(&s, (&h.key_sort, &list), result, "{}", &mut |_, _, x, more| {
            let part = |k: usize| format!("of''{}({x})", h.keys[k]);
            let same: Vec<String> = first.iter().enumerate().map(|(k, a)| format!("{} == {a}", part(k))).collect();
            format!("(if({}, {{{}}}, {{}}) + {more})", crate::print::all(&same), part(first.len()))
        })
    }
    /// What a machine remembers, where the whole of its process is left.
    fn remembers(&mut self, m: Id, at: usize, given: &[String]) -> String {
        let role = &self.w.machines[m].role;
        let h = &self.names.machines[m];
        let var = role.core.procs[role.process].params[at];
        format!("of''{}'{var}({}(w)({}))", role.core.vars[var].0, h.at, call(&h.key, given))
    }
}
