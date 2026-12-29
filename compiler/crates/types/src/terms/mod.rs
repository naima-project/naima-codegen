//! Terms: from a term as written, and the sort wanted of it, to the term of CORE.
//!
//! Each term is asked first which sorts it can have (`infer`), then written in the one that is wanted (`check`). Both
//! answers are kept, so a long term costs its length. Where there is no answer, `blame` says why.
mod blame;
mod build;
mod check;
mod infer;
mod signs;

use crate::names::Names;
use core_lang::tree::*;
use std::collections::HashMap;
use std::rc::Rc;
use syntax::model::tree as t;
use text::source::Span;

/// A term as built: its names found, its sort not yet known. Its parts are places in `Terms::nodes`.
enum Node {
    Var(Id),
    /// Maps, constructors and the like of the model that have this name.
    Name(String),
    Bool(bool),
    Number(u128),
    List(Vec<usize>),
    Set(Vec<usize>),
    Such(Id, usize),
    /// A sign or a function of mCRL2 itself.
    Op(&'static str, Vec<usize>),
    Quant(t::Binder, Vec<Id>, usize),
    Lambda(Vec<Id>, usize),
    Where(Vec<(Id, usize)>, usize),
    Apply(usize, Vec<usize>),
    Update(usize, usize, usize),
    /// Said already.
    Bad,
}

pub struct Terms<'a> {
    pub names: &'a mut Names,
    pub scope: Vec<(String, Id)>,
    nodes: Vec<(Span, Rc<Node>)>,
    can: HashMap<usize, Rc<Vec<Sort>>>,
    done: HashMap<(usize, Sort), Option<E>>,
}

impl<'a> Terms<'a> {
    pub fn new(names: &'a mut Names) -> Terms<'a> {
        Terms { names, scope: vec![], nodes: vec![], can: HashMap::new(), done: HashMap::new() }
    }

    /// The term, in the sort wanted, or nothing, and then why is said.
    pub fn term(&mut self, e: &t::Expr, want: &Sort) -> Option<E> {
        let n = self.build(e);
        self.finish(n, want)
    }
    pub fn finish(&mut self, n: usize, want: &Sort) -> Option<E> {
        let r = self.check(n, want);
        if r.is_none() {
            self.blame(n, Some(want));
            // Who gets no term goes on without it, so somebody must have said why. Not always here, nor of this term: a name that
            // is unknown is told once, where it is first met. With one message of any kind nothing is joined; with none, all would be.
            if self.names.messages.is_empty() {
                self.names.refused(self.nodes[n].0, "this has no meaning here, and why is not known", "another form of it; and tell it to who keeps the compiler");
            }
        }
        r
    }

    /// Variables come into scope. In one list each has its own name, and none that of a function of the model.
    pub fn bind(&mut self, vars: &[t::Vars]) -> Vec<Id> {
        let from = self.scope.len();
        for v in vars {
            let s = self.names.sort(&v.sort);
            for n in &v.names {
                self.clash(&n.text, n.span);
                if self.scope[from..].iter().any(|(o, _)| *o == n.text) {
                    self.names.fault(n.span, format!("two variables `{}` in one list", n.text), "a name for each");
                }
                self.enter(&n.text, s.clone());
            }
        }
        self.scope[from..].iter().map(|x| x.1).collect()
    }

    /// A new variable, in scope from here.
    pub fn enter(&mut self, name: &str, sort: Sort) {
        let i = self.names.var(name, sort);
        self.scope.push((name.into(), i));
    }

    fn clash(&mut self, n: &str, span: Span) {
        if self.names.funs.contains_key(n) {
            self.names.fault(span, format!("the variable `{n}` has the name of a function of the model"), "another name for the variable");
        }
    }

    pub fn lookup(&self, n: &str) -> Option<Id> {
        self.scope.iter().rev().find(|(o, _)| o == n).map(|(_, i)| *i)
    }

    fn node(&self, n: usize) -> Rc<Node> {
        self.nodes[n].1.clone()
    }
}
