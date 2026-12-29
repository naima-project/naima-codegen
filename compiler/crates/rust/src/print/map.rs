//! The maps of the model as functions of Rust.
use super::apart::alone;
use super::body::{within, Body};
use super::name::{clean, Scope};
use super::sort::copied;
use super::term::is_simple;
use super::{Given, Module};
use ::wiring::tree::{Bytes, Seen, Written};
use core_lang::tree::*;

impl Module<'_> {
    /// A function for each map that has equations; in a trial for those given from outside too.
    pub fn maps(&self) -> String {
        let of = |(f, fun): (usize, &Fun)| match &fun.cases {
            _ if self.reads_state(f) || self.of.is_some_and(|w| w.left_out.contains(&f)) => String::new(),
            Some(cases) if is_simple(cases) => self.one_term(f, fun, &cases[0]),
            Some(cases) => self.by_equations(f, fun, cases),
            None if self.given == Given::Module && self.seen(f).is_some() => self.in_another_sort(f, fun),
            None if self.seen(f).is_some() => self.made_up(f, fun),
            None if self.given == Given::Invented && self.is_between(f) => self.made_up(f, fun),
            None if self.is_made_here(f) => self.text(f, fun),
            None if !self.is_given(f) => self.refuse(fun.span, "a function that no `prim` declares, and that has no term"),
            None if self.given == Given::Invented => self.made_up(f, fun),
            None => String::new(),
        };
        self.core.funs.iter().enumerate().map(of).collect()
    }

    /// The map as a method of the world, when it has equations and what it calls reads tables or machines.
    pub fn method(&self, f: Id) -> Option<String> {
        let fun = &self.core.funs[f];
        let text = self.by_equations(f, fun, fun.cases.as_ref()?).replacen('(', "(&self, ", 1);
        Some(text.trim_end().lines().map(|l| format!("    {l}\n")).collect())
    }

    /// Whether a list may be given to it as a part of one, `&[T]`: not where it looks for it among the keys that the world keeps.
    pub fn takes_parts(&self, f: Id) -> bool {
        !self.reads_state(f) || self.core.funs[f].cases.is_some()
    }

    /// The arguments: their variables, in scope, and how they are declared.
    pub fn arguments(&self, f: Id, b: &mut Body) -> (Vec<Id>, Vec<String>) {
        let fun = &self.core.funs[f];
        let args = b.low.came(&fun.params);
        let mut params = vec![];
        for (k, (i, s)) in args.iter().zip(&fun.params).enumerate() {
            // The name of the first equation that gives one.
            let given = fun.cases.iter().flatten().find_map(|c| if let Pattern::Var(v) = c.with[k] { Some(v) } else { None });
            let n = given.map_or_else(|| format!("a{}", k + 1), |v| clean(&self.core.vars[v].0));
            let n = b.not_a_map(n);
            let n = b.scope.enter(*i, n, !copied(s));
            let sort = self.sort(s);
            let part = sort.strip_prefix("Vec<").and_then(|s| s.strip_suffix('>')).filter(|_| matches!(s, Sort::List(_)) && self.takes_parts(f));
            if let Some(of) = part {
                b.name_of_part(*i);
                params.push(format!("{n}: &[{of}]"));
            } else {
                params.push(format!("{n}: {}{sort}", if copied(s) { "" } else { "&" }));
            }
        }
        (args, params)
    }

    fn one_term(&self, f: Id, fun: &Fun, c: &Case) -> String {
        let mut b = Body::new(self, Scope::default());
        let (args, params) = self.arguments(f, &mut b);
        for (p, i) in c.with.iter().zip(&args) {
            if let Pattern::Var(v) = p {
                let n = b.scope.of[i].clone();
                b.scope.of.insert(*v, n);
            }
        }
        format!("pub fn {}({}) -> rt::Ran<{}> {{\n    Ok({})\n}}\n\n", self.funs[f], params.join(", "), self.sort(&fun.result), within(&b.own(&c.result)))
    }

    /// One must fit, and all that fit say the same: what an equation says is the value at once where no other can fit with it.
    fn by_equations(&self, f: Id, fun: &Fun, cases: &[Case]) -> String {
        let mut b = Body::new(self, Scope::default());
        let (args, mut params) = self.arguments(f, &mut b);
        params.push("at: u32".into());
        let alone = alone(self, cases);
        for (c, alone) in cases.iter().zip(&alone) {
            let todo = b.low.equation(c, &args, *alone);
            let before = b.scope.clone();
            b.all(&todo, 1);
            b.scope = before;
        }
        let (said, end) = match &alone[..] {
            _ if is_simple(cases) => ("", ""),
            all if all.iter().all(|a| *a) => ("", "    rt::stop(rt::What::NoEquation, at)\n"),
            _ => ("    let mut said = None;\n", "    said.map_or_else(|| rt::stop(rt::What::NoEquation, at), Ok)\n"),
        };
        format!("pub fn {}({}) -> rt::Ran<{}> {{\n{said}{}{end}}}\n\n", self.funs[f], params.join(", "), self.sort(&fun.result), b.text)
    }

    /// The text or the bytes that the wiring says it is; in a trial, a value made up for that text. What gathers is printed with what reads, and what makes bytes with their form.
    fn text(&self, f: Id, fun: &Fun) -> String {
        let Some(text) = self.of.and_then(|w| w.texts.get(&f)) else { return String::new() };
        let list = |b: &[u8]| b.iter().map(|b| format!("0x{b:02x}")).collect::<Vec<_>>().join(", ");
        let value = match text {
            _ if self.given == Given::Invented => format!("rt::invent({:?}, &[])", text.name()),
            Written::Text(text) => format!("rt::Of(String::from({text:?}))"),
            Written::Bytes(Bytes::Many, b) => format!("rt::Of(vec![{}])", list(b)),
            Written::Bytes(Bytes::Shared, b) => format!("rt::Of(std::sync::Arc::new(vec![{}]))", list(b)),
            Written::Bytes(Bytes::Just(_), b) => format!("rt::Of([{}])", list(b)),
        };
        format!("pub fn {}(_at: u32) -> rt::Ran<{}> {{\n    Ok({value})\n}}\n\n", self.funs[f], self.sort(&fun.result))
    }

    fn seen(&self, f: Id) -> Option<Seen> {
        self.of?.seen.get(&f).copied()
    }
    /// The same value in another sort. In a trial it is made up, as what a `prim` gives.
    fn in_another_sort(&self, f: Id, fun: &Fun) -> String {
        let mut b = Body::new(self, Scope::default());
        let (args, params) = self.arguments(f, &mut b);
        let (x, of) = (&b.scope.of[&args[0]].text, &fun.params[0]);
        let value = match self.seen(f) {
            Some(Seen::Text) if matches!(of, Sort::List(_)) => format!("rt::Of(rt::text(&{x}.to_vec()))"),
            Some(Seen::Form) => {
                let Sort::Name(i) = of else { return String::new() };
                let cons = self.core.sorts[*i].cons.iter().flatten().enumerate();
                let each: String = cons.map(|(k, c)| format!("        {} {{ .. }} => {:?},\n", self.constructor(*i, k), c.name)).collect();
                format!("rt::Of(String::from(match {x} {{\n{each}    }}))")
            }
            Some(Seen::Nat) => format!("u64::from({x}.0)"),
            Some(Seen::Same) => format!("{x}.clone()"),
            Some(Seen::AllBytes(Bytes::Shared)) => format!("rt::Of(std::sync::Arc::new({x}.0.to_vec()))"),
            Some(Seen::AllBytes(_)) => format!("rt::Of({x}.0.to_vec())"),
            // A list of none or one.
            Some(Seen::IfSoLong(n)) => format!("<[u8; {n}]>::try_from({x}.0.as_slice()).ok().map(rt::Of).into_iter().collect()"),
            Some(Seen::IfItFits) => format!("{x}.try_into().ok().map(rt::Of).into_iter().collect()"),
            _ => format!("rt::Of(rt::text({}{x}))", if copied(of) { "&" } else { "" }),
        };
        format!("pub fn {}({}, _at: u32) -> rt::Ran<{}> {{\n    Ok({value})\n}}\n\n", self.funs[f], params.join(", "), self.sort(&fun.result))
    }

    /// Something of the sort of the result, always the same for the same arguments; an order is the one of the values.
    fn made_up(&self, f: Id, fun: &Fun) -> String {
        let mut b = Body::new(self, Scope::default());
        let (args, mut params) = self.arguments(f, &mut b);
        params.push("_at: u32".into());
        let names: Vec<&String> = args.iter().map(|i| &b.scope.of[i].text).collect();
        let is_order = matches!(&fun.params[..], [a, b] if a == b) && fun.result == Sort::Bool;
        let value = if is_order {
            format!("{} < {}", names[0], names[1])
        } else {
            let with: Vec<String> = names.iter().zip(&fun.params).map(|(n, s)| format!("rt::text({}{n}{})", if copied(s) || matches!(s, Sort::List(_)) { "&" } else { "" }, if matches!(s, Sort::List(_)) { ".to_vec()" } else { "" })).collect();
            format!("rt::invent(\"{}\", &[{}])", fun.name, with.join(", "))
        };
        format!("/// Given from outside; here made up.\npub fn {}({}) -> rt::Ran<{}> {{\n    Ok({value})\n}}\n\n", self.funs[f], params.join(", "), self.sort(&fun.result))
    }
}
