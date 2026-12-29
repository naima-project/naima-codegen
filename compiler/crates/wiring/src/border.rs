//! What a program and the code around it say to each other: the events that come from outside, what goes out, and the questions. Where that code is
//! of another language they cross as bytes, in the form of a word that is `far`: `compiler words` prints one side, `compiler rust --words` the other.
use crate::far::{no_form, number};
use crate::tree::*;
use core_lang::tree::{Con, Id, Sort};
use std::collections::BTreeSet;
use text::source::{Message, Span};

pub struct Border {
    /// The events that come from outside. The place of a word is that among these, among the outputs, or among the questions.
    pub said: Vec<Id>,
    /// Another where any name, order or sort of what crosses is another.
    pub number: u64,
}

impl Wiring {
    /// The events that a row says: they are inside, and no word for the code around. One that it may say too is another event, whose row says this one.
    pub fn said_by_rows(&self) -> BTreeSet<Id> {
        let named = |d: &Does| if let Does::Name(e, ..) | Does::Later(e, ..) = d { Some(*e) } else { None };
        self.rows.iter().flat_map(|r| &r.targets).filter_map(|t| named(&t.does)).collect()
    }
    /// The events that no row says and that are the end of no ask; one that is told where an ask fails, if the outside promises something of it.
    pub fn from_outside(&self) -> Vec<Id> {
        let ends: BTreeSet<Id> = self.asks.iter().flat_map(|a| std::iter::once(a.answer).chain(a.fails.as_ref().map(|f| f.event))).collect();
        let inside = self.said_by_rows();
        let is = |e: &Id| !self.comes_to_rest.contains_key(e) && !self.is_of_bytes(*e) && !inside.contains(e) && (!ends.contains(e) || self.promises.contains_key(e) && self.answered(*e).is_none());
        (0..self.events.len()).filter(is).collect()
    }
    /// What the code around promises: of the events that it tells, and of its answers. The other promises are kept by rows.
    pub fn promised_outside(&self) -> Vec<Id> {
        let told = self.from_outside();
        self.promises.keys().copied().filter(|e| self.answered(*e).is_some() || told.contains(e)).collect()
    }

    pub fn border(&self) -> Border {
        let said = self.from_outside();
        let [events, outputs, questions] = self.crossing(&said).map(|v| v.into_iter().map(|(name, _, sorts)| Con { name, fields: sorts.into_iter().map(|s| (None, s)).collect() }).collect::<Vec<_>>());
        Border { said, number: number(self, &[&events, &outputs, &questions]) }
    }
    /// Of the events, the outputs and the questions: the name, the place in the text and the values, of a question with its answer as the last.
    fn crossing(&self, said: &[Id]) -> [Vec<(String, Span, Vec<Sort>)>; 3] {
        let word = |w: &Word| (w.name.clone(), w.span, w.sorts.clone());
        let question = |f: &Id| {
            let f = &self.core.funs[*f];
            (f.name.clone(), f.span, f.params.iter().chain([&f.result]).cloned().collect())
        };
        [said.iter().map(|e| word(&self.events[*e])).collect(), self.outputs.iter().map(word).collect(), self.questions.iter().map(question).collect()]
    }
    /// What crosses there and has no form.
    pub fn border_refused(&self) -> Vec<Message> {
        let one = |(name, span, sorts): (String, Span, Vec<Sort>)| {
            let what = sorts.iter().find_map(|s| no_form(self, s, &mut BTreeSet::new()))?;
            Some(Message::refused(span, format!("`{name}` goes between this program and the code around it, and {what}"), "a list of its rows, in place of a map; the bytes, or a name, in place of what is opaque"))
        };
        self.crossing(&self.from_outside()).into_iter().flatten().filter_map(one).collect()
    }
    /// The names that the text gives to the values of a question.
    pub fn asked_with(&self, question: Id) -> Vec<String> {
        let vars = match self.reads.get(&question) {
            Some(Read::Says { given, .. }) => given.iter().map(|i| self.core.vars[*i].0.clone()).collect(),
            _ => vec![],
        };
        let count = self.core.funs[question].params.len();
        if vars.len() == count { vars } else { (1..=count).map(|k| format!("x{k}")).collect() }
    }
}
