//! What is `opaque`: the wiring has only a name for it. It is brought, kept in a table, lent for one act, given away, and nothing
//! else: whoever looked into it, or into two to see whether they are one, would know more than its name.
use crate::check::{terms, terms_of};
use crate::tree::*;
use core_lang::tree::*;
use core_lang::walk::inside;
use text::source::{Message, Span};

pub fn all(w: &Wiring) -> Vec<Message> {
    if !w.types.values().any(|t| matches!(t.how, How::Opaque)) {
        return vec![];
    }
    let l = Looks { w };
    [l.said_what_it_is(), l.in_sorts(), l.in_terms(), l.lent()].concat()
}

struct Looks<'w> {
    w: &'w Wiring,
}

impl Looks<'_> {
    fn said_what_it_is(&self) -> Vec<Message> {
        let told = |i: &Id| self.w.is_opaque(&Sort::Name(*i)) && self.w.core.sorts[*i].cons.is_some();
        let all = self.w.types.iter().filter(|(i, _)| told(i));
        all.map(|(_, t)| Message::refused(t.span, "this is opaque, and somebody says what its values are", "no `sort` line for it, here or in the outside of a trial")).collect()
    }

    // Where it may not be.

    fn in_sorts(&self) -> Vec<Message> {
        let w = self.w;
        let mut places: Vec<(Span, Vec<&Sort>)> = vec![];
        places.extend(w.core.sorts.iter().map(|s| (s.span, s.cons.iter().flatten().flat_map(|c| &c.fields).map(|f| &f.1).collect())));
        places.extend(w.tables.iter().map(|t| (t.span, t.keys.iter().chain(inner(&t.value)).collect())));
        for m in &w.machines {
            let own = m.role.core.procs.iter().flat_map(|p| &p.params).map(|i| &m.role.core.vars[*i].1);
            places.push((m.span, m.keys.iter().chain(m.role.core.acts.iter().flat_map(|a| &a.sorts)).chain(own).collect()));
        }
        places.extend(w.core.funs.iter().enumerate().filter(|(f, _)| !self.reads_a_row(*f)).map(|(_, f)| (f.span, f.params.iter().chain([&f.result]).collect())));
        let words = w.events.iter().chain(&w.outputs).chain(w.asks.iter().map(|a| &a.word));
        places.extend(words.map(|x| (x.span, x.sorts.iter().flat_map(inner).collect())));
        let bad = places.into_iter().filter(|(_, v)| v.iter().any(|s| self.has(s)));
        bad.map(|(span, _)| not_looked_into(span)).collect()
    }
    fn reads_a_row(&self, f: Id) -> bool {
        matches!(self.w.reads.get(&f), Some(Read::Row(_)))
    }
    fn has(&self, s: &Sort) -> bool {
        self.w.is_opaque(s) || inner(s).into_iter().any(|s| self.has(s))
    }

    /// In a term it stands alone, as the whole of what is told, kept or asked.
    fn in_terms(&self) -> Vec<Message> {
        let mut out = vec![];
        for t in self.w.rows.iter().flat_map(|r| &r.targets) {
            t.mods.iter().for_each(|m| self.alone(m.term(), &mut out));
            terms(&t.does).into_iter().for_each(|e| self.alone(e, &mut out));
        }
        self.w.reads.keys().flat_map(|f| terms_of(&self.w.core, &self.w.reads, *f)).for_each(|e| self.alone(e, &mut out));
        self.w.promises.values().for_each(|p| self.alone(&p.holds, &mut out));
        out
    }
    fn alone(&self, e: &E, out: &mut Vec<Message>) {
        let whole = !self.w.is_opaque(&e.sort) || matches!(e.kind, Kind::Var(_) | Kind::Call(..));
        if !whole || inside(e).iter().any(|x| self.w.is_opaque(&x.sort)) {
            return out.push(not_looked_into(e.span));
        }
        inside(e).into_iter().for_each(|x| self.alone(x, out));
    }

    // Lent.

    fn lent(&self) -> Vec<Message> {
        let mut out = vec![];
        for a in &self.w.asks {
            let lent: Vec<&Sort> = a.word.sorts.iter().zip(&a.lent).filter(|(_, l)| **l).map(|(s, _)| s).collect();
            if lent.iter().any(|s| !self.w.is_opaque(s)) {
                out.push(Message::refused(a.word.span, "`mut` lends what is opaque: any other value is given, and what becomes of it is in the answer", "no `mut`"));
            }
            if lent.iter().enumerate().any(|(k, s)| lent[..k].contains(s)) {
                out.push(Message::refused(a.word.span, "two things of one type are lent for one act, and they could be the same", "an ask for each"));
            }
        }
        out
    }
}

fn inner(s: &Sort) -> Vec<&Sort> {
    match s {
        Sort::List(e) | Sort::Set(e, _) => vec![e],
        Sort::Map(k, v) => k.iter().chain([&**v]).collect(),
        _ => vec![],
    }
}

fn not_looked_into(span: Span) -> Message {
    Message::refused(span, "an opaque thing is looked into here, or is a part of something", "it is brought by an event or an answer, kept as the value of a table, lent (`mut`) to an ask, or given to an ask or an output")
}
