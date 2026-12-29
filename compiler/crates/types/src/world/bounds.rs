//! From a role with its world to the small model that can be walked to the end: what the world defines is defined, and its
//! bounds are put into the processes.
//!
//! Two kinds of maps of the world have a meaning of their own. `some_a: List(S)` are the values of sort `S` that the
//! action `a` is tried with, where `S` has too many: each variable of sort `S` in its arguments. `bound_P: S -> Bool` ends
//! the walk of `P` where its last parameter does not satisfy it.
use syntax::model::tree::*;
use text::cursor::Name;
use text::source::Span;

/// The maps of the model, each with its sort.
type Maps = [(String, Sort)];

pub fn meet(f: &mut File) {
    let defined = f.parts.iter().filter_map(|p| if let PartKind::Sort(n, _) = &p.kind { Some(n.text.clone()) } else { None }).collect::<Vec<_>>();
    f.undeclare(&defined.iter().map(|s| &**s).collect());
    let maps: Vec<(String, Sort)> = f.parts.iter().flat_map(|p| if let PartKind::Map(v) = &p.kind { v.names.iter().map(|n| (n.text.clone(), v.sort.clone())).collect() } else { vec![] }).collect();
    for p in &mut f.parts {
        if let PartKind::Proc(n, vars, body) = &mut p.kind {
            try_some(body, &maps);
            let bound = format!("bound_{}", n.text);
            let state = vars.last().and_then(|v| v.names.last());
            if let (true, Some(state)) = (maps.iter().any(|m| m.0 == bound), state) {
                only_if(body, apply(&bound, &state.text));
            }
        }
    }
}

/// `sum x: S . a(x) . p` becomes `sum x: S . (x in some_a) -> a(x) . p`, where the world has `some_a: List(S)`.
fn try_some(p: &mut Proc, maps: &Maps) {
    p.parts_mut().into_iter().for_each(|q| try_some(q, maps));
    if let ProcKind::Sum(vars, q) = &mut p.kind {
        for n in tried(vars, q, maps).into_iter().rev() {
            only_if(q, n);
        }
    }
}

/// For each variable that the first action of `p` carries, and that the world has values for: that it is one of them.
fn tried(vars: &[Vars], p: &Proc, maps: &Maps) -> Vec<Expr> {
    let Some((a, args)) = first(p) else { return vec![] };
    let list = format!("some_{}", a.text);
    let Some((_, Sort { kind: SortKind::Of("List", of), .. })) = maps.iter().find(|m| m.0 == list) else { return vec![] };
    let names = vars.iter().filter(|v| v.sort == **of).flat_map(|v| &v.names);
    let carried = names.filter(|n| args.iter().any(|e| reads(e, &n.text)));
    carried.map(|n| Expr { span: n.span, kind: ExprKind::Chain(Box::new(word(&n.text)), vec![("in", word(&list))]) }).collect()
}

/// The action that a process begins with, where there is one alone.
fn first(p: &Proc) -> Option<(&Name, &[Expr])> {
    match &p.kind {
        ProcKind::Named(n, v) => Some((n, v)),
        ProcKind::Chain(".", v) => first(&v[0]),
        ProcKind::If(_, p, None) | ProcKind::Sum(_, p) => first(p),
        _ => None,
    }
}

/// Whether a term under constructors and maps, as `later(n)`, has this name.
fn reads(e: &Expr, n: &str) -> bool {
    match &e.kind {
        ExprKind::Name(x) => x == n,
        ExprKind::Apply(_, v) | ExprKind::List(v) | ExprKind::Set(v) => v.iter().any(|e| reads(e, n)),
        _ => false,
    }
}

/// `p` becomes `c -> p`.
fn only_if(p: &mut Proc, c: Expr) {
    let span = p.span;
    let old = std::mem::replace(p, Proc { span, notes: vec![], kind: ProcKind::Delta });
    p.kind = ProcKind::If(c, Box::new(old), None);
}

fn word(n: &str) -> Expr {
    Expr { span: Span::default(), kind: ExprKind::Name(n.into()) }
}
fn apply(f: &str, x: &str) -> Expr {
    Expr { span: Span::default(), kind: ExprKind::Apply(Box::new(word(f)), vec![word(x)]) }
}
