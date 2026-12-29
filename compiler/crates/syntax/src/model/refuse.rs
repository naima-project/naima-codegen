//! From the tree of a model to what is refused in it: forms that are mCRL2 and that this compiler does not compile. This list
//! is the only place that says so. None of them is used by the models it was written for; each may be taken in when a model needs it.
//! A role is compiled; a world or a harness is only walked, so it may also use `a | b`, `block` and `rename`.
use super::tree::*;
use text::source::{Message, Span};

pub fn file(f: &File, role: bool) -> Vec<Message> {
    let mut o = vec![];
    for p in &f.parts {
        match &p.kind {
            PartKind::Glob(_) => no(&mut o, p.span, "a global variable, `glob`, has any value at all", "a map without an equation, given from outside, or a parameter"),
            PartKind::Cons(v) => {
                no(&mut o, p.span, "constructors declared with `cons`, whose terms may be equal by equations", "`sort S = struct a | b(S)`");
                sort(&mut o, &v.sort);
            }
            PartKind::Sorts(_) => {}
            PartKind::Sort(_, s) => sort(&mut o, s),
            PartKind::Map(v) => sort(&mut o, &v.sort),
            PartKind::Act(_, s) => s.iter().for_each(|s| sort(&mut o, s)),
            PartKind::Eqns(v, es) => {
                vars(&mut o, v);
                for e in es {
                    e.when.iter().chain([&e.left, &e.right]).for_each(|e| expr(&mut o, e));
                }
            }
            PartKind::Proc(_, v, p) => {
                vars(&mut o, v);
                process(&mut o, p, role);
            }
            PartKind::Init(p) => process(&mut o, p, role),
        }
    }
    o
}

fn no(o: &mut Vec<Message>, span: Span, what: &str, write: &str) {
    o.push(Message::refused(span, what, write));
}

fn vars(o: &mut Vec<Message>, v: &[Vars]) {
    v.iter().for_each(|v| sort(o, &v.sort));
}

/// Of a wiring too, whose sorts are those of the models.
pub fn sort(o: &mut Vec<Message>, s: &Sort) {
    match &s.kind {
        SortKind::Name(n) if n == "Real" => no(o, s.span, "`Real`: exact fractions have no like in the programs made", "`Nat` in a smaller unit"),
        SortKind::Name(_) => {}
        SortKind::Of(w, e) => {
            if matches!(*w, "Bag" | "FBag") {
                no(o, s.span, "a bag", "a map to `Nat` with 0 where nothing is: `S -> Nat`");
            }
            sort(o, e);
        }
        SortKind::Struct(v) => v.iter().flat_map(|c| &c.fields).for_each(|(_, s)| sort(o, s)),
        SortKind::Arrow(a, b) => {
            a.iter().for_each(|s| sort(o, s));
            sort(o, b);
        }
    }
}

fn expr(o: &mut Vec<Message>, e: &Expr) {
    match &e.kind {
        ExprKind::Name(_) | ExprKind::Number(_) => {}
        ExprKind::List(v) | ExprKind::Set(v) => v.iter().for_each(|e| expr(o, e)),
        ExprKind::Bag(_) => no(o, e.span, "a bag", "a map to `Nat` with 0 where nothing is"),
        ExprKind::Such(_, s, b) => {
            sort(o, s);
            expr(o, b);
        }
        ExprKind::Prefix(_, a) => expr(o, a),
        ExprKind::Chain(a, v) => {
            expr(o, a);
            for (op, b) in v {
                if *op == "/" {
                    no(o, b.span, "`/` makes a `Real`", "`div`, the whole part");
                }
                expr(o, b);
            }
        }
        ExprKind::Bind(_, v, e) => {
            vars(o, v);
            expr(o, e);
        }
        ExprKind::Where(e, v) => {
            expr(o, e);
            v.iter().for_each(|(_, e)| expr(o, e));
        }
        ExprKind::Apply(f, v) => {
            expr(o, f);
            v.iter().for_each(|e| expr(o, e));
        }
        ExprKind::Update(f, k, v) => [f, k, v].into_iter().for_each(|e| expr(o, e)),
    }
}

fn process(o: &mut Vec<Message>, p: &Proc, role: bool) {
    of_itself(o, p, role);
    p.parts().into_iter().for_each(|p| process(o, p, role));
}

fn of_itself(o: &mut Vec<Message>, p: &Proc, role: bool) {
    match &p.kind {
        ProcKind::Named(_, v) => v.iter().for_each(|e| expr(o, e)),
        ProcKind::Call(_, v) => v.iter().for_each(|(_, e)| expr(o, e)),
        ProcKind::If(c, ..) => expr(o, c),
        ProcKind::Sum(v, _) => vars(o, v),
        ProcKind::Chain("|", _) if role => no(o, p.span, "actions at the same time, `a | b`", "one after the other, or one action with both arguments; between machines, `comm`"),
        ProcKind::Chain("||_", _) => no(o, p.span, "the left merge `||_`", "`||`"),
        ProcKind::Chain("<<", _) => no(o, p.span, "`<<`, which bounds a process by time", "a word heard when the time is over"),
        ProcKind::Dist(..) => no(o, p.span, "a choice by probability, `dist`", "a word heard that carries the outcome"),
        ProcKind::At(..) => no(o, p.span, "an action at a time, `@`", "the time as an argument of the action"),
        ProcKind::Block(..) if role => no(o, p.span, "`block`", "`allow`, with what may happen"),
        ProcKind::Rename(..) if role => no(o, p.span, "`rename`", "the new name in the process, or `comm`"),
        _ => {}
    }
}
