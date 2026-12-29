//! From a role with its world to the role with only what the world says is given: names and sorts, and not what they are there.
//!
//! What makes a value of a sort of the world, and looks into it, becomes a map like the others; but for the sorts that the
//! role itself looks inside.
use std::collections::BTreeSet;
use syntax::model::tree::*;
use text::cursor::Name;
use text::lex::{lex, Mode, Tok};
use text::source::{Source, Span};

/// The sorts whose shape is kept are given back.
pub fn only_what_is_given(file: &mut File, source: &Source, understood: bool) -> Vec<String> {
    let kept = kept(file, source, understood);
    forget(file, source, &kept);
    kept
}

/// The sorts of the world whose constructors the role names; and where the role cannot do with these alone, as few more
/// as it needs.
fn kept(file: &File, source: &Source, understood: bool) -> Vec<String> {
    let role = Source::new("", source.text[source.start(0)..source.start(1)].to_string());
    let says: BTreeSet<&str> = lex(&role, Mode::Model).tokens.iter().filter(|t| t.tok == Tok::Name).map(|t| &role.text[t.span.start..t.span.end]).collect();
    let named = |c: &Constructor| says.contains(&*c.name.text) || c.ask.as_ref().is_some_and(|a| says.contains(&*a.text));
    let sorts = || file.parts.iter().filter(|p| of_the_world(p, source)).filter_map(|p| if let PartKind::Sort(n, s) = &p.kind { Some((n, s)) } else { None });
    let looked_into: Vec<String> = sorts().filter(|(_, s)| matches!(&s.kind, SortKind::Struct(v) if v.iter().any(named))).map(|(n, _)| n.text.clone()).collect();
    let all: Vec<String> = sorts().map(|(n, _)| n.text.clone()).collect();
    let enough = |keep: &[String]| {
        let mut f = file.clone();
        forget(&mut f, source, keep);
        crate::model(source, &f, false).messages.is_empty()
    };
    if !understood || enough(&looked_into) || !enough(&all) {
        return looked_into;
    }
    all.iter().filter(|s| !looked_into.contains(s)).fold(all.clone(), |kept, s| {
        let less: Vec<String> = kept.iter().filter(|k| *k != s).cloned().collect();
        if enough(&less) { less } else { kept }
    })
}

fn of_the_world(p: &Part, source: &Source) -> bool {
    source.file(p.span.start).0 == 1
}

fn forget(f: &mut File, source: &Source, keep: &[String]) {
    let said: BTreeSet<String> = f.parts.iter().flat_map(|p| if let PartKind::Sorts(v) = &p.kind { v.iter().map(|n| n.text.clone()).collect() } else { vec![] }).collect();
    let mut out = vec![];
    for p in std::mem::take(&mut f.parts) {
        match p.kind {
            _ if !of_the_world(&p, source) => out.push(p),
            PartKind::Eqns(..) => {}
            PartKind::Sort(n, s) if !keep.contains(&n.text) => {
                let is_new = !said.contains(&n.text);
                let maps = if let SortKind::Struct(v) = &s.kind { as_maps(&n, v) } else { vec![] };
                let name = is_new.then(|| PartKind::Sorts(vec![n]));
                out.extend(name.into_iter().chain(maps).map(|kind| Part { span: p.span, notes: vec![], kind }));
            }
            kind => out.push(Part { span: p.span, notes: vec![], kind }),
        }
    }
    f.parts = out;
    f.undeclare(&keep.iter().map(|s| &**s).collect());
}

/// The constructors of `me`, what asks for each and their fields, as maps with no equation.
fn as_maps(me: &Name, v: &[Constructor]) -> Vec<PartKind> {
    let sort = |span: Span, n: &str| Sort { span, kind: SortKind::Name(n.into()) };
    let me = sort(me.span, &me.text);
    let map = |n: &Name, from: Vec<Sort>, to: Sort| {
        let sort = if from.is_empty() { to } else { Sort { span: n.span, kind: SortKind::Arrow(from, Box::new(to)) } };
        PartKind::Map(Vars { names: vec![n.clone()], sort })
    };
    let (mut out, mut fields) = (vec![], BTreeSet::new());
    for c in v {
        out.push(map(&c.name, c.fields.iter().map(|f| f.1.clone()).collect(), me.clone()));
        out.extend(c.ask.iter().map(|a| map(a, vec![me.clone()], sort(a.span, "Bool"))));
        for (n, s) in &c.fields {
            if let Some(n) = n.as_ref().filter(|n| fields.insert(&n.text)) {
                out.push(map(n, vec![me.clone()], s.clone()));
            }
        }
    }
    out
}
