#!/usr/bin/env python3
"""The machines joined: wire.py <folder> <out.rs>. <folder>/wiring.txt names the machines, one for each value of their
keys, and says what is heard where when one of them says something, or when something comes in (docs/small.md)."""
import sys, os, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import small
from small import Toks, rn, seqto
class Wire:
    def __init__(w, d):
        w.d = d; w.m, w.ins, w.rules = {}, {}, []
        for l in re.sub(r'\n[ \t]+', ' ', re.sub(r'%[^\n]*', '', open(d+'/wiring.txt').read())).split('\n'):
            if not l.strip(): continue
            t = Toks(l)
            if '->' not in l:                                  # a machine
                n = t.next(); ks = []
                if t.got('['): ks = small.binders(t); t.want(']')
                t.want('='); mo = t.next(); t.want('.'); pr = t.next(); gv = t.got('given'); fresh = w.terms(t) if gv and t.got('(') else None
                m, wd = small.load(f'{d}/{mo}'); g = small.Gen(m, wd); fc = open(f'{d}/{mo}/faces.txt').read()
                vs = seqto(Toks(re.search(rf'^open {pr}\((.*)\)\s*$', fc, re.M)[1] + ')'), ')')
                new = ', '.join('Default::default()' if e == ('set', []) else 'Fun::new()' if e[0] == 'lam' else g.own_(e, {}, ty) for e, (_, ty) in zip(vs, m.procs[pr][0])) if not gv else None
                w.m[n] = dict(keys=ks, mod=os.path.basename(os.path.abspath(d)) + '_' + mo, proc=pr, gen=g, new=new, fresh=fresh, says=small.faces(f'{d}/{mo}/faces.txt')[pr], pars=dict(m.procs[pr][0]))
            else:
                if t.got('in'): n = t.next(); t.want('('); ps = [] if t.got(')') else small.binders(t); ps and t.want(')'); w.ins[n] = ps; left = ('in', n, [('id', p) for p, _ in ps])
                else: left = w.event(t)
                t.want('->'); ts = []
                while True:
                    if t.got('out'): ts.append(('out',))
                    else:
                        e = w.event(t); lo = None
                        if t.got('for'): x = t.next(); t.want('in'); lo = (x, w.term(t))
                        ts.append(('to', e, lo))
                    if not t.got(';'): break
                if t.peek(): raise SyntaxError(f'after {" ".join(t.t[:t.i])}: {t.peek()}')
                w.rules.append((left, ts))
    def event(w, t):                                           # machine[keys].action(args)
        n = t.next(); ks = []
        if n not in w.m: raise NameError(n)
        if t.got('['):
            while True:
                ks.append(w.term(t))
                if t.got(']'): break
                t.want(',')
        t.want('.'); a = t.next(); return ('ev', n, ks, a, w.terms(t) if t.got('(') else [])
    def terms(w, t):
        r = []
        if t.got(')'): return r
        while True:
            r.append(w.term(t))
            if t.got(')'): return r
            t.want(',')
    def term(w, t):
        x = t.next()
        if x == '{':
            r = []
            while not t.got('}'): r.append(w.term(t)); t.got(',')
            return ('set', r)
        if x.isdigit(): return ('num', x)
        if x in w.m and t.peek() in ('[', '.'): t.i -= 1; _, n, ks, a, args = w.event(t); return ('read', n, ks, a, args)
        if t.got('('): return ('app', x, w.terms(t))
        return ('id', x)
    def val(w, e, env, g=None):
        k = e[0]
        if k == 'num': return e[1]
        if k == 'set': return f'BTreeSet::from([{", ".join(w.val(x, env, g) for x in e[1])}])'
        if k == 'id':
            if e[1] in ('true', 'false'): return e[1]
            if e[1] in env: return f'{rn(e[1])}.clone()'
            if g and e[1] in g[1].con and e[1] in [c for s in g[1].m.sorts.values() if s[0] == 'struct' for c, _, _ in s[1]]: return f'{g[0]}::{g[1].con[e[1]][0]}::{rn(e[1])}'
            return f'w.{rn(e[1])}()'
        if k == 'app':
            if g and e[1] in g[1].con: return f'{g[0]}::{g[1].con[e[1]][0]}::{rn(e[1])}({", ".join(w.val(x, env, g) for x in e[2])})'
            return f'w.{rn(e[1])}({", ".join("&" + w.val(x, env, g) for x in e[2])})'
        _, n, ks, a, args = e; m = w.m[n]; f = m['gen'].isfun(m['gen'].res(m['pars'][a])); p = f'm.{rn(a)}' + (f'.at(&{w.val(args[0], env, g)})' if f else '') + '.clone()'
        return f'self.{n}.get(&{w.key(ks, env)}).map(|m| {p}).unwrap_or_default()' if m['keys'] else f'{{ let m = &self.{n}; {p} }}'
    def key(w, ks, env): k = [w.val(x, env) for x in ks]; return k[0] if len(k) == 1 else f'({", ".join(k)})'
    def make(w, e, env):
        _, n, ks, a, args = e; m = w.m[n]; g = (m['mod'], m['gen'])
        if a not in m['gen'].m.acts: raise NameError(f'{n}.{a}')
        act = f'{m["mod"]}::Act::{rn(a)}' + (f'({", ".join(w.val(x, env, g) for x in args)})' if args else '')
        return f'Event::{n}({w.key(ks, env) + ", " if ks else ""}{act})'
    def targets(w, ts, env, whole):
        r = []
        for x in ts:
            if x[0] == 'out': r.append(f'out.push({whole});'); continue
            _, e, lo = x
            if lo: r.append(f'for {rn(lo[0])} in {w.val(lo[1], env)} {{ next.push({w.make(e, env | {lo[0]})}); }}')
            else: r.append(f'next.push({w.make(e, env)});')
        return ' '.join(r)
    def ty(w, t): return {'Bool': 'bool', 'Nat': 'u64'}.get(t, t) if isinstance(t, str) else {'FSet': 'BTreeSet', 'List': 'Vec'}[t[0]] + f'<{w.ty(t[1])}>'
    def rust(w):
        kt = lambda m: None if not m['keys'] else m['keys'][0][1] if len(m['keys']) == 1 else f'({", ".join(w.ty(t) for _, t in m["keys"])})'
        ev = [f'{n}({kt(m) + ", " if m["keys"] else ""}{m["mod"]}::Act)' for n, m in w.m.items()] + [rn(n) + (f'({", ".join(w.ty(t) for _, t in ps)})' if ps else '') for n, ps in w.ins.items()]
        fs = ', '.join(f'pub {n}: ' + (f'BTreeMap<{kt(m)}, {m["mod"]}::{m["proc"]}>' if m['keys'] else f'{m["mod"]}::{m["proc"]}') for n, m in w.m.items() if m['fresh'] is None)
        arms = []
        for n, m in w.m.items():
            mod, P = m['mod'], m['proc']; ks = [k for k, _ in m['keys']]; kp = 'k, ' if ks else ''; says = []
            for a in m['says']:
                rs = [r for r in w.rules if r[0][0] == 'ev' and r[0][1] == n and r[0][3] == a]
                if not rs: raise SyntaxError(f'nothing says where {n}.{a} goes')
                for (_, _, lk, _, ps), ts in rs:
                    env, pre, q = set(), [], 0
                    for i, kx in enumerate(lk):
                        if kx[1] != '_': env.add(kx[1]); pre.append(f'let {rn(kx[1])} = k{"" if len(lk) == 1 else "." + str(i)}.clone();')
                    pat = []
                    for i, p in enumerate(ps):
                        if p[0] == 'id': pat.append(rn(p[1])); p[1] != '_' and env.add(p[1])
                        else: s = m['gen'].con[p[1]][0]; pat.append(f'{mod}::{s}::{rn(p[1])}({", ".join(rn(y[1]) for y in p[2])})'); env |= {y[1] for y in p[2] if y[1] != '_'}
                    says.append(f'if let {mod}::Act::{rn(a)}{"(" + ", ".join(pat) + ")" if pat else ""} = &a {{ {" ".join(pre)} {w.targets(ts, env, f"Event::{n}({kp.replace(chr(107), chr(107) + chr(46) + "clone()") if ks else ""}a.clone())")} }}')
            body = 'let mut said = vec![]; while let Some(a) = m.say(w) { said.push(a); }'; after = f'for a in said {{ {" ".join(says)} }}'
            if not ks: arms.append(f'            Event::{n}(a) => {{ let m = &mut self.{n}; if !m.step(w, &a) {{ return; }} {body} {after} }}')
            elif m['fresh'] is not None:
                pre = ' '.join(f'let {rn(k)} = k{"" if len(ks) == 1 else "." + str(i)}.clone();' for i, k in enumerate(ks))
                arms.append(f'            Event::{n}(k, a) => {{ let mut m = {{ {pre} {mod}::{P}::new({", ".join(w.val(x, set(ks), (mod, m["gen"])) for x in m["fresh"])}) }}; m.step(w, &a); {body} {after} }}')
            elif m['new'] is None: arms.append(f'            Event::{n}(k, a) => {{ let Some(m) = self.{n}.get_mut(&k) else {{ return; }}; if !m.step(w, &a) {{ return; }} {body} {after} }}')
            else: arms.append(f'            Event::{n}(k, a) => {{ let m = self.{n}.entry(k.clone()).or_insert_with(|| {mod}::{P}::new({m["new"]})); m.step(w, &a); {body} if *m == {mod}::{P}::new({m["new"]}) {{ self.{n}.remove(&k); }} {after} }}')
        for n, ps in w.ins.items():
            r = [ts for l, ts in w.rules if l[0] == 'in' and l[1] == n][0]; a = '(' + ', '.join(rn(p) for p, _ in ps) + ')' if ps else ''
            arms.append(f'            Event::{rn(n)}{a} => {{ {w.targets(r, {p for p, _ in ps}, f"Event::{rn(n)}" + a.replace(",", ".clone(),").replace(")", ".clone())") if a else f"Event::{rn(n)}")} }}')
        ts = sorted({t for m in w.m.values() for _, t in m['keys']} | {x for ps in w.ins.values() for _, t in ps for x in re.findall(r"\w+", str(t)) if x not in ('FSet', 'Bool', 'Nat', 'List')})
        mods = ', '.join(sorted({m['mod'] for m in w.m.values()})); one = ', '.join(f'{n}: ' + ('BTreeMap::new()' if m['keys'] else f'{m["mod"]}::{m["proc"]}::new({m["new"]})') for n, m in w.m.items() if m['fresh'] is None)
        return f'''// The machines joined: written by wire.py from wiring.txt. Do not edit.
#![allow(unused, non_camel_case_types, non_snake_case, clippy::all)]
use std::collections::{{BTreeMap, BTreeSet, VecDeque}};
use super::fun::*; use super::world::{{World, {", ".join(ts)}}}; use super::{{{mods}}};
/// What happens to a machine, or is said by one; and what comes in.
#[derive(Clone, Debug, PartialEq)]
pub enum Event {{ {", ".join(ev)} }}
#[derive(Clone, Debug)]
pub struct Joined {{ {fs} }}
impl Joined {{
    pub fn new() -> Self {{ Joined {{ {one} }} }}
    /// Something comes in: every machine it concerns hears it, and what they say, until all rest. What is for outside is left in `out`.
    pub fn tell(&mut self, w: &World, e: Event, out: &mut Vec<Event>) {{
        let mut todo = VecDeque::from([e]); let mut next = vec![];
        while let Some(e) = todo.pop_front() {{ self.one(w, e, &mut next, out); todo.extend(next.drain(..)); }}
    }}
    fn one(&mut self, w: &World, e: Event, next: &mut Vec<Event>, out: &mut Vec<Event>) {{
        match e {{
{chr(10).join(arms)}
        }}
    }}
}}
'''
if __name__ == '__main__': open(sys.argv[2], 'w').write(Wire(sys.argv[1]).rust())
