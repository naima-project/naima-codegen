//! The equations of a map: what they need, whether one always fits, and whether two that fit say the same.
use super::*;

/// One equation: when it fits, what it says, and where it is.
#[derive(Clone)]
struct Fitted {
    when: Vec<Term>,
    result: Term,
    span: Span,
}

impl Needs<'_> {
    pub fn equations(&mut self, f: Id) -> Vec<Need> {
        let core = self.t.core;
        let fun = &core.funs[f];
        let Some(cases) = &fun.cases else { return vec![] };
        let mut needs = vec![];
        let all: Vec<Fitted> = cases.iter().map(|c| self.equation(f, c, &mut needs)).collect();
        if self.asked.insert(f) {
            for j in 1..all.len() {
                for i in 0..j {
                    self.overlap(fun, &all[i], &all[j]);
                }
            }
        }
        let some = all.into_iter().map(|a| self.t.and(a.when)).collect();
        let goal = self.t.or(some);
        needs.push(Need { check: Check::Cover, span: fun.span, what: format!("no equation of `{}` may fit", fun.name), when: vec![], goal, by: vec![] });
        needs
    }

    fn equation(&mut self, f: Id, c: &Case, needs: &mut Vec<Need>) -> Fitted {
        let args = self.of[f].0.clone();
        let mut env = Env::new();
        let mut way = Way { when: self.t.fits_all(&c.with, &args, &mut env), needs: std::mem::take(needs) };
        if let Some(w) = &c.when {
            self.read(w, &env, &mut way);
            way.when.push(self.t.of(w, &env));
        }
        self.read(&c.result, &env, &mut way);
        *needs = way.needs;
        Fitted { when: way.when, result: self.t.of(&c.result, &env), span: c.span }
    }

    fn overlap(&mut self, fun: &Fun, a: &Fitted, b: &Fitted) {
        let when = [&a.when[..], &b.when].concat();
        let goal = self.t.equal(a.result, b.result);
        let what = format!("two equations of `{}` fit and may not say the same", fun.name);
        let told = self.follows(&when, goal);
        self.own.push((Need { check: Check::Overlap, span: b.span, what, when, goal, by: vec![a.span] }, told));
    }
}
