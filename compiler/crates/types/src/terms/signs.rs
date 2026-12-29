//! The signs and the functions of mCRL2 itself: which sorts they are for, and what they are in CORE.
use crate::sorts::{cast, join, list, num, set};
use core_lang::tree::*;
use text::source::Span;

/// What the arguments of a sign must be seen as, and the sort that comes out.
type Signature = (Vec<Sort>, Sort);

/// The table of mCRL2: `op` on arguments of the sorts `v`, or nothing where it is not for them.
pub fn signature(op: &str, v: &[Sort]) -> Option<Signature> {
    on_any(op, v).or_else(|| on_lists(op, v)).or_else(|| on_sets(op, v)).or_else(|| on_a_number(op, v)).or_else(|| on_two_numbers(op, v))
}

fn two(s: &Sort) -> Vec<Sort> {
    vec![s.clone(), s.clone()]
}

fn on_any(op: &str, v: &[Sort]) -> Option<Signature> {
    Some(match (op, v) {
        ("==" | "!=" | "<" | "<=" | ">" | ">=", [a, b]) => (two(&join(a, b)?), Sort::Bool),
        ("&&" | "||" | "=>", [Sort::Bool, Sort::Bool]) => (two(&Sort::Bool), Sort::Bool),
        ("!", [Sort::Bool]) => (vec![Sort::Bool], Sort::Bool),
        ("if", [Sort::Bool, a, b]) => {
            let s = join(a, b)?;
            (vec![Sort::Bool, s.clone(), s.clone()], s)
        }
        _ => return None,
    })
}

fn on_lists(op: &str, v: &[Sort]) -> Option<Signature> {
    Some(match (op, v) {
        ("#", [s @ Sort::List(_)]) => (vec![s.clone()], NAT),
        ("in", [a, Sort::List(b)]) => {
            let s = join(a, b)?;
            (vec![s.clone(), list(s)], Sort::Bool)
        }
        ("|>", [a, Sort::List(b)]) => {
            let s = join(a, b)?;
            (vec![s.clone(), list(s.clone())], list(s))
        }
        ("<|", [Sort::List(b), a]) => {
            let s = join(a, b)?;
            (vec![list(s.clone()), s.clone()], list(s))
        }
        ("++", [a @ Sort::List(_), b @ Sort::List(_)]) => {
            let s = join(a, b)?;
            (two(&s), s)
        }
        // An element of what is always empty has no sort.
        ("head" | "rhead" | ".", [Sort::List(a), ..]) if **a == Sort::Any => return None,
        ("head" | "rhead", [s @ Sort::List(a)]) => (vec![s.clone()], (**a).clone()),
        ("tail" | "rtail", [s @ Sort::List(_)]) => (vec![s.clone()], s.clone()),
        (".", [s @ Sort::List(a), Sort::Num(n)]) if n.low != Low::Int => (vec![s.clone(), num(Low::Nat, n.wide)], (**a).clone()),
        _ => return None,
    })
}

fn on_sets(op: &str, v: &[Sort]) -> Option<Signature> {
    // Two sets of the same elements, and what comes out: finite when `finite` says so of the two.
    let pair = |a: &Sort, f: bool, b: &Sort, g: bool, finite: bool| {
        let s = join(a, b)?;
        Some((vec![set(s.clone(), f), set(s.clone(), g)], set(s, finite)))
    };
    Some(match (op, v) {
        ("#", [s @ Sort::Set(_, true)]) => (vec![s.clone()], NAT),
        ("in", [a, Sort::Set(b, f)]) => {
            let s = join(a, b)?;
            (vec![s.clone(), set(s, *f)], Sort::Bool)
        }
        ("pick", [s @ Sort::Set(a, true)]) if **a != Sort::Any => (vec![s.clone()], (**a).clone()),
        ("+", [Sort::Set(a, f), Sort::Set(b, g)]) => pair(a, *f && *g, b, *f && *g, *f && *g)?,
        ("-", [Sort::Set(a, f), Sort::Set(b, g)]) => pair(a, *f, b, *g, *f)?,
        ("*", [Sort::Set(a, f), Sort::Set(b, g)]) => pair(a, *f, b, *g, *f || *g)?,
        _ => return None,
    })
}

fn on_a_number(op: &str, v: &[Sort]) -> Option<Signature> {
    use Low::*;
    let [Sort::Num(a)] = v else { return None };
    let result = match op {
        "neg" => INT,
        "succ" => num(if a.low == Int { Int } else { Pos }, a.wide),
        "pred" => num(if a.low == Pos { Nat } else { Int }, a.wide),
        "Pos2Nat" if a.low == Pos => num(Nat, a.wide),
        "Pos2Int" if a.low == Pos => INT,
        "Nat2Int" if a.low != Int => INT,
        "Nat2Pos" if a.low != Int => num(Pos, a.wide),
        "Int2Nat" => NAT,
        "Int2Pos" => POS,
        _ => return None,
    };
    Some((v.to_vec(), result))
}

fn on_two_numbers(op: &str, v: &[Sort]) -> Option<Signature> {
    use Low::*;
    let [Sort::Num(a), Sort::Num(b)] = v else { return None };
    // `Int` is the least of the three, `Pos` the most.
    let (least, most) = (a.low.min(b.low), a.low.max(b.low));
    let low = match op {
        "-" => Int,
        "+" if least == Int => Int,
        "+" | "max" => most,
        "*" | "min" => least,
        // `/` is so in a wiring, which has no `div`; in a model it makes a `Real`, and is refused.
        "div" | "/" if b.low == Pos => a.low.min(Nat),
        "mod" if b.low == Pos => Nat,
        _ => return None,
    };
    Some((v.to_vec(), num(low, if op == "mod" { b.wide } else { a.wide || b.wide })))
}

/// The sign as CORE has it: `>` is `<` the other way, `!=` is not `==`, a change of sort is a cast.
pub fn written(span: Span, op: &str, mut v: Vec<E>, sort: Sort) -> E {
    let sets = matches!(v[0].sort, Sort::Set(..));
    let go = |op, v| expr(span, sort.clone(), Kind::Op(op, v));
    if let Some(e) = sifted(span, op, &v, &sort) {
        return e;
    }
    match op {
        "if" => {
            let (b, a, c) = (v.remove(2), v.remove(1), v.remove(0));
            expr(span, sort, Kind::If(c, a, b))
        }
        "Pos2Nat" | "Pos2Int" | "Nat2Int" | "Nat2Pos" | "Int2Nat" | "Int2Pos" => cast(v.remove(0), &sort),
        "!=" => not(&go(Op::Equal, v)),
        ">" | ">=" => {
            v.reverse();
            go(if op == ">" { Op::Less } else { Op::AtMost }, v)
        }
        "=>" => {
            v[0] = not(&v[0]);
            go(Op::Or, v)
        }
        "neg" => go(Op::Take, vec![expr(span, NAT, Kind::Num(0)), v.remove(0)]),
        "succ" => go(Op::Add, vec![v.remove(0), expr(span, POS, Kind::Num(1))]),
        "pred" => go(Op::Take, vec![v.remove(0), expr(span, POS, Kind::Num(1))]),
        _ => go(same_in_core(op, sets), v),
    }
}

/// `a * {x: S | c}` and `a - {x: S | c}` are the elements of `a` with `c`, or without: nobody goes through all of `S` for them.
fn sifted(span: Span, op: &str, v: &[E], sort: &Sort) -> Option<E> {
    let ([a, b], true) = (v, matches!(op, "*" | "-")) else { return None };
    let such = |a: &E, b: &E| match (&a.sort, &b.sort, &b.kind) {
        (Sort::Set(of, true), Sort::Set(all, _), Kind::Such(x, c)) if of == all => {
            let is = expr(b.span, Sort::Bool, Kind::Op(Op::In, vec![expr(b.span, (**of).clone(), Kind::Var(*x)), a.clone()]));
            Some(expr(span, sort.clone(), Kind::Such(*x, and(is, if op == "*" { c.clone() } else { not(c) }))))
        }
        _ => None,
    };
    such(a, b).or_else(|| if op == "*" { such(b, a) } else { None })
}

fn same_in_core(op: &str, sets: bool) -> Op {
    match op {
        "==" => Op::Equal,
        "<" => Op::Less,
        "<=" => Op::AtMost,
        "!" => Op::Not,
        "&&" => Op::And,
        "||" => Op::Or,
        "+" if sets => Op::Union,
        "-" if sets => Op::Minus,
        "*" if sets => Op::Meet,
        "+" => Op::Add,
        "-" => Op::Take,
        "*" => Op::Times,
        "div" | "/" => Op::Div,
        "mod" => Op::Mod,
        "max" => Op::Max,
        "min" => Op::Min,
        "#" => Op::Size,
        "in" => Op::In,
        "|>" => Op::First,
        "<|" => Op::Last,
        "++" => Op::Join,
        "." => Op::Nth,
        "head" => Op::Head,
        "tail" => Op::Tail,
        "rhead" => Op::End,
        "rtail" => Op::Front,
        "pick" => Op::Pick,
        _ => unreachable!("`signature` knows no `{op}`"),
    }
}
