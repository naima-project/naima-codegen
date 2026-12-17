#!/usr/bin/env python3
"""The machines of an area joined, for the TypeScript back end: tswire_small.py <area> <out folder> (or through
tsback_small.py wire). <area>/wiring.txt has a line for each machine and for each thing said or heard:

    name[keys] = folder.Process            a machine of this area, one for each value of its keys
    name[keys] = other/folder.Process      a machine of another area's folder, given by the program (`area`)
    in source.event(params) -> targets     something heard from outside: the person, the browser, the core
    machine[keys].action(params) -> targets

Targets, separated by `;`: `out` (to the program's `out`), nothing (heard by nobody), or `m[keys].action(args)`, which
may end in `if <condition>` (the target hears it only then). An argument or a condition may call a function that is
neither a machine nor a parameter: a view, given by the program (`views`). Writes joined.svelte.ts: `join(program)`
returns the store (the machines by name; keyed ones as functions of their keys) and `hear`, one function per `in`
line."""
import re, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from small import Toks, expr, isid
import tsback_small

def parse_ref(t):                                          # name[keys].action(params)  or  name.action(params)
    n = t.next(); keys = []
    if t.got('['):
        while not t.got(']'): x = t.next(); x != ',' and keys.append(x)
    act = None; args = []
    if t.got('.'):
        act = t.next()
        if t.got('('):
            if not t.got(')'):
                while True:
                    args.append(expr(t))
                    if t.got(')'): break
                    t.want(',')
    return n, keys, act, args

def top(s):                                                # split at the commas outside parentheses and brackets
    out, d, cur = [], 0, ''
    for ch in s:
        if ch in '([': d += 1
        if ch in ')]': d -= 1
        if ch == ',' and d == 0: out.append(cur); cur = ''
        else: cur += ch
    return out + [cur]

def main(area, out):
    text = re.sub(r'%[^\n]*', '', open(os.path.join(area, 'wiring.txt')).read())
    machines, rules, ins = {}, [], []
    for l in [x.strip() for x in text.split('\n') if x.strip()]:
        if '->' not in l:
            m = re.match(r'(\w+)(?:\[([\w, ]*)\])?\s*=\s*([\w/-]+)\.(\w+)$', l)
            if not m: raise SyntaxError(l)
            machines[m[1]] = ([k.strip() for k in (m[2] or '').split(',') if k.strip()], m[3], m[4])
            continue
        lhs, rhs = l.split('->', 1)
        if lhs.startswith('in '):
            srcs = []
            for s in top(lhs[3:]):                      # in a.b, c.d -> ...
                t = Toks(s.strip()); src = t.next(); t.want('.'); ev = t.next(); ps = []
                if t.got('('):
                    while not t.got(')'): x = t.next(); x != ',' and ps.append(x)
                srcs.append((src, ev, ps))
            ins.append((srcs, rhs))
        else:
            for part in top(lhs):
                t = Toks(part.strip()); rules.append((parse_ref(t), rhs))
    def targets(rhs):
        r = []
        for x in rhs.split(';'):
            x = x.strip()
            if not x: continue
            if x == 'out': r.append(('out',)); continue
            cond = None
            if ' if ' in x: x, c = x.split(' if ', 1); t = Toks(c); cond = expr(t)
            t = Toks(x); n, keys, act, args = parse_ref(t)
            if n not in machines: raise NameError(f'no machine {n}: {x}')
            r.append(('to', n, keys, act, args, cond))
        return r
    def js(e, env):                                        # a term of the wiring: parameters, constants, views
        k = e[0]
        if k == 'num': return str(e[1])
        if k == 'id': return env.get(e[1], 'true' if e[1] == 'true' else 'false' if e[1] == 'false' else f'"{e[1]}"')
        if k == 'app': return f'p.views.{e[1]}({", ".join(js(x, env) for x in e[2])})'
        if k == 'un': return f'!({js(e[2], env)})'
        if k == 'op':
            o = {'==': '===', '!=': '!==', '&&': '&&', '||': '||'}.get(e[1], e[1]); return f'({js(e[2], env)} {o} {js(e[3], env)})'
        raise TypeError(str(e))
    def call(tg, env, src):
        if tg[0] == 'out': return f'p.out("{src}", [{", ".join(v for v in env.values())}]);'
        _, n, keys, act, args, cond = tg
        ks = ', '.join(env.get(k, f'p.views.{k}()') for k in keys)
        m = f'm.{n}({ks})' if machines[n][0] else f'm.{n}'
        s = f'{m}.{act}({", ".join(js(a, env) for a in args)});'
        return f'if ({js(cond, env)}) {s}' if cond is not None else s
    said = {}
    for (n, keys, act, ps), rhs in rules:
        said.setdefault(n, {})[act] = (keys, [x[1] for x in ps], targets(rhs))
    L = ['// GENERATED from the wiring of this area by naima-codegen\'s small TypeScript back end: do not edit.', '/* eslint-disable */']
    imports = {}
    for n, (keys, folder, P) in machines.items():
        if '/' not in folder: imports.setdefault(folder, set()).add(P)
    for f, ps in sorted(imports.items()): L.append(f'import {{ {", ".join(sorted(ps))} }} from "./{f}.svelte.ts";')
    L.append('''
/** What the program gives the joined machines: where what goes out goes, the views, and other areas' machines. */
export interface Program {
  out(said: string, args: readonly unknown[]): void;
  readonly views: any;
  area(folder: string, process: string, key: readonly unknown[], outputs: Record<string, (...args: any[]) => void>): any;
  world?(machine: string): any;
}

export function join(p: Program) {
  const m: any = {};
  const keyed = (make: (key: readonly unknown[]) => any) => {
    const all = new Map<string, any>();
    return (...key: unknown[]) => {
      const k = JSON.stringify(key);
      let x = all.get(k);
      if (!x) { x = make(key); all.set(k, x); }
      return x;
    };
  };''')
    for n, (keys, folder, P) in machines.items():
        outs = []
        for act, (rkeys, ps, tgs) in said.get(n, {}).items():
            env = {k: f'key[{i}]' for i, k in enumerate(rkeys)} if keys else {}
            env.update({x: f'a{i}' for i, x in enumerate(ps)})
            body = ' '.join(call(tg, env, f'{n}.{act}') for tg in tgs)
            outs.append(f'    {act}: ({", ".join(f"a{i}: any" for i in range(len(ps)))}) => {{ {body} }},')
        o = '{\n' + '\n'.join(outs) + '\n  }'
        make = f'new {P}({o} as any, undefined, p.world?.("{n}"))' if '/' not in folder else f'p.area("{folder}", "{P}", key, {o})'
        if keys: L.append(f'  m.{n} = keyed((key) => {make});')
        else: L.append(f'  m.{n} = (() => {{ const key: unknown[] = []; void key; return {make}; }})();')
    L.append('  const hear = {')
    for srcs, rhs in ins:
        for src, ev, ps in srcs:
            env = {x: f'a{i}' for i, x in enumerate(ps)}
            body = ' '.join(call(tg, env, f'{src}.{ev}') for tg in targets(rhs))
            L.append(f'    "{src}.{ev}": ({", ".join(f"a{i}: any" for i in range(len(ps)))}) => {{ {body} }},')
    L.append('  };')
    L.append('  return { store: m, hear };\n}')
    open(os.path.join(out, 'joined.svelte.ts'), 'w').write('\n'.join(L) + '\n')

if __name__ == '__main__': main(*sys.argv[1:3])
