//! What is read of the variables that have their values already.
use super::Do;
use core_lang::elsewhere::Near;
use core_lang::tree::*;
use core_lang::walk::free;
use std::collections::BTreeSet;
use steps::Word;
use wiring::tree::Does;

/// The variables that these read, and that none of them gives a value to before.
pub fn reads(v: &[Do]) -> BTreeSet<Id> {
    v.iter().rev().fold(BTreeSet::new(), |after, d| one(d, after))
}

/// `after`: what is read by all that is done after it.
fn one(d: &Do, mut after: BTreeSet<Id>) -> BTreeSet<Id> {
    let (terms, own, inside): (Vec<&E>, &[Id], &[Do]) = match d {
        Do::Let(i, e) => {
            after.remove(i);
            (vec![e], &[], &[])
        }
        Do::Lets(v, e) => {
            after.retain(|i| !v.contains(i));
            (e.iter().collect(), &[], &[])
        }
        Do::If(c, a, b) => {
            after.extend(reads(a));
            (vec![c], &[], b)
        }
        Do::Each(i, e, v) | Do::Count(i, e, _, v) | Do::Fits(i, e, v) => (vec![e], std::slice::from_ref(i), v),
        Do::All(i, v) => (vec![], std::slice::from_ref(i), v),
        Do::Near(i, near, far, v) => {
            let of = |n: &Near| match n {
                Near::Is(e) | Near::In(e) | Near::Rows(e, _) => free(e),
            };
            after.extend(near.iter().flat_map(of));
            (vec![far], std::slice::from_ref(i), v)
        }
        Do::Open(e, _, _, names, v) => (vec![e], names, v),
        Do::First(e, x, l, v) => {
            let mut inner = reads(v);
            inner.retain(|i| i != x && i != l);
            after.extend(inner);
            (vec![e], &[], &[])
        }
        Do::Asked(_, e, v) => (vec![e], &[], v),
        Do::Sorted(vars, found, then) => {
            after.extend(reads(found));
            (vec![], vars, then)
        }
        Do::Found(v) => {
            after.extend(v);
            (vec![], &[], &[])
        }
        Do::Says(_, e) | Do::Gives(e) | Do::Adds(e, _) => (vec![e], &[], &[]),
        Do::Meets(m) => (m.hidden.iter().chain(m.keeps.iter().flat_map(|k| &k.2)).chain(&m.with).collect(), &[], &[]),
        Do::Say(w) => (word(w), &[], &[]),
        Do::Next(_, v) => (v.iter().collect(), &[], &[]),
        Do::Does(d) => (terms_of(d), &[], &[]),
        Do::Endless(..) | Do::Exists | Do::Line(_) | Do::NoHarm | Do::Can(_) | Do::End | Do::Heard => (vec![], &[], &[]),
    };
    after.extend(terms.into_iter().flat_map(free));
    after.extend(reads(inside).into_iter().filter(|i| !own.contains(i)));
    after
}

fn word(w: &Word) -> Vec<&E> {
    w.iter().flat_map(|(_, v)| v).collect()
}

/// The terms of what a row does, in the order in which they are worked out.
pub fn terms_of(d: &Does) -> Vec<&E> {
    match d {
        Does::Out(_, v) | Does::Ask(_, v) | Does::Name(_, v, _) | Does::Later(_, v, _) | Does::Drop(_, v) | Does::End(_, v) => v.iter().collect(),
        Does::Tell(_, keys, _, v) | Does::New(_, keys, v) => keys.iter().chain(v).collect(),
        Does::Put { keys, value, .. } => keys.iter().chain([value]).collect(),
    }
}
