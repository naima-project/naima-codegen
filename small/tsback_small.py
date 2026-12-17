#!/usr/bin/env python3
"""TypeScript for Svelte 5 from a small model, read as it is written (docs/small.md, "TypeScript back end").

    tsback_small.py machine <folder> <out folder>     one <name>.svelte.ts for the folder, and small-runtime.ts beside it
    tsback_small.py wire <area> <out folder>          joined.svelte.ts from <area>/wiring.txt and the folders it names

Each process named in <folder>/faces.txt becomes a class of the shape the "ui" stance's store expects: a read-only `view`
of its state ($state), `allowed(event)`, and one method per input (an action the process does not say). What it says
goes to the outputs passed to it; an input asks nothing of whoever watches the view (it runs untracked: an effect that calls one is not
run again by what it changed), and what follows it happens in the same call (the state first, then what
was said, in its order, so that an output may call the machine again), and what the machine says unasked
(a summand that begins with something it says) is said before the call returns, until nothing more is to be said.
Maps of spec.mcrl2 become functions; maps and sorts only world.mcrl2 declares are the program's: a sort is a string, a
map a member of the `world` object passed in. Data: Bool boolean, Nat number, FSet and List readonly arrays (a set kept
in one order, so that equal sets are equal arrays), a struct a string when its constructor has no fields, else an
object with `tag`."""
import re, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import small
from small import Toks, expr, unary, binders, typ, Model, isid

# ---- processes: choice, sequence, condition, sum, action, call
def choice(t):
    a = [seq(t)]
    while t.got('+'): a.append(seq(t))
    return a[0] if len(a) == 1 else ('choice', a)
def seq(t):
    a = prefix(t)
    if t.got('.'): return ('seq', a, seq(t))
    return a
def prefix(t):
    if t.got('sum'):
        v = binders(t); t.want('.'); return ('sum', v, seq(t))
    i = t.i; t.stopdot = True
    try:
        c = unary(t)
        if t.got('->'):
            t.stopdot = False; a = seq(t); b = seq(t) if t.got('<>') else None; return ('if', c, a, b)
    except SyntaxError: pass
    t.i = i; t.stopdot = False
    if t.got('('): b = choice(t); t.want(')'); return b
    n = t.next(); a = []
    if t.got('('):
        if not t.got(')'):
            while True:
                if isid(t.peek()) and t.peek(1) == '=': k = t.next(); t.next(); a.append((k, expr(t)))
                else: a.append((None, expr(t)))
                if t.got(')'): break
                t.want(',')
    if n[0].isupper(): return ('call', n, a)
    return ('act', n, [x for _, x in a])
def body(t): return choice(t)
small.body = body

def read(path, m=None):
    m = m or Model(); return m.read(open(path).read()) if os.path.exists(path) else m
def faces(folder):
    says, opens = {}, {}
    for l in open(folder + '/faces.txt'):
        l = re.sub(r'%.*', '', l).strip()
        if not l: continue
        if l.startswith('open '):
            n = l[5:].split('(')[0].strip(); opens[n] = l[5:].strip()
        elif l.startswith('begin '): continue
        elif ':' in l:
            n, s = l.split(':', 1); says[n.strip()] = s.split()
    return says, opens

# ---- branches: what may happen first, under which conditions, and what follows
def expand(n, guards, sums, cont):
    k = n[0]
    if k == 'choice': return [b for x in n[1] for b in expand(x, guards, sums, cont)]
    if k == 'sum': return expand(n[2], guards, sums + n[1], cont)
    if k == 'if':
        r = expand(n[2], guards + [n[1]], sums, cont)
        return r + (expand(n[3], guards + [('un', '!', n[1])], sums, cont) if n[3] else [])
    if k == 'seq': return expand(n[1], guards, sums, [n[2]] + cont)
    if k == 'act': return [(guards, sums, n, cont)]
    if k == 'call': return [(guards, sums, None, [n] + cont)]
    raise SyntaxError(str(n))

class TS:
    def __init__(g, folder, store=False):
        g.store = None
        if store and os.path.exists(folder + '/store.txt'):
            import tsstore_small; g.store = tsstore_small.Store(folder + '/store.txt')
        g.folder = folder; g.name = os.path.basename(os.path.abspath(folder))
        g.w = read(folder + '/world.mcrl2'); g.m = read(folder + '/spec.mcrl2')
        g.gen = small.Gen(g.m, g.w)
        g.says, g.opens = faces(folder)
        g.structs = {}
        for mod in (g.w, g.m):
            for s, d in mod.sorts.items():
                if d[0] == 'struct': g.structs[s] = d[1]
        # a struct the store writes as `value | null`: its first constructor, without fields, is null; the one with a
        # field is its value, or the others, without fields, are words; and a struct of one constructor without its tag
        g.nil, g.val, g.rec = set(), set(), set()
        for s in (g.store.options if g.store else []):
            cs = g.structs[s]; b = [c for c, fs, _ in cs[1:] if len(fs) == 1]
            if cs[0][1] or (b and len(cs) != 2) or any(len(fs) > 1 for _, fs, _ in cs): raise TypeError(f'{g.name}: {s} is not an option')
            g.nil.add(cs[0][0]); g.val |= set(b)
        for s in (g.store.records if g.store else []): g.rec.add(g.structs[s][0][0])
    # types
    def ty(g, t):
        if isinstance(t, str):
            if t in ('Bool',): return 'boolean'
            if t in ('Nat', 'Pos', 'Int'): return 'number'
            if g.store and t in g.store.types: return g.store.types[t]
            if t in g.w.sorts and t not in g.m.sorts: return 'string'
            d = g.m.sorts.get(t)
            if d is not None and d[0] != 'struct': return g.ty(d)
            return t
        if t[0] in ('FSet', 'List'): return f'readonly {g.wrap(g.ty(t[1]))}[]'
        if t[0] == 'fun': return f'(({", ".join(f"a{i}: {g.ty(x)}" for i, x in enumerate(t[1]))}) => {g.ty(t[2])})'
        if t[0] == 'prod': return '[' + ', '.join(g.ty(x) for x in t[1]) + ']'
        raise TypeError(str(t))
    wrap = staticmethod(lambda s: f'({s})' if ' ' in s and not s.startswith('readonly') else s if not s.startswith('readonly') else f'({s})')
    def sortdecl(g, s, cs):
        if g.store and s in g.store.options: return f'export type {s} = ' + ' | '.join(g.ty(fs[0][1]) if fs else f'"{c}"' for c, fs, _ in cs[1:]) + ' | null;'
        if g.store and s in g.store.records: return f'export interface {s} {{ ' + ' '.join(f'readonly {f}: {g.ty(t)};' for f, t in cs[0][1]) + ' }'
        alts = []
        for c, fs, _ in cs:
            if not fs: alts.append(f'"{c}"')
            else: alts.append('{ readonly tag: "' + c + '"; ' + ' '.join(f'readonly {f}: {g.ty(t)};' for f, t in fs) + ' }')
        return f'export type {s} = {" | ".join(alts)};'
    # expressions
    def typeof(g, e, env):
        v = {k: (t, None, None) for k, (t, _) in env.items()}
        try: return g.gen.of(e, v)
        except Exception: return None
    def isset(g, t): t = g.gen.res(t) if t else t; return isinstance(t, tuple) and t[0] == 'FSet'
    def islist(g, t): t = g.gen.res(t) if t else t; return isinstance(t, tuple) and t[0] == 'List'
    def ex(g, e, env):
        k = e[0]
        if k == 'num': return str(e[1])
        if k == 'id':
            x = e[1]
            if x in env: return env[x][1]
            if x in ('true', 'false') or g.store and x == 'null': return x
            if x in g.nil: return 'null'
            if g.store and x in g.store.maps and x not in g.w.maps: return g.store.maps[x]
            if x in g.gen.con: return f'"{x}"'
            if x in g.m.maps: return f'{x}(w)'
            if x in g.w.maps: return f'w.{x}'
            raise NameError(f'{g.name}: {x}')
        if k == 'set': return f'set([{", ".join(g.ex(x, env) for x in e[1])}])' if e[1] else '[]'
        if k == 'list': return f'[{", ".join(g.ex(x, env) for x in e[1])}]'
        if k == 'un':
            if e[1] == '!': return f'!({g.ex(e[2], env)})'
            if e[1] == '#': return f'({g.ex(e[2], env)}).length'
            return f'-({g.ex(e[2], env)})'
        if k == 'q':
            _, q, vs, b = e
            (n, t), = vs if len(vs) == 1 else (_ for _ in ()).throw(SyntaxError('one variable per quantifier'))
            dom = g.domain(n, t, flat(b), env)
            env2 = {**env, n: (t, n)}
            return f'{dom}.{"some" if q == "exists" else "every"}(({n}) => {g.ex(b, env2)})'
        if k == 'app':
            f, a = e[1], e[2]
            if f == 'if': return f'({g.ex(a[0], env)} ? {g.ex(a[1], env)} : {g.ex(a[2], env)})'
            if f == 'Int2Nat': return g.ex(a[0], env)
            if f == 'head': return f'{g.ex(a[0], env)}[0]!'
            if f == 'rhead': return f'{g.ex(a[0], env)}.at(-1)!'
            if f == 'tail': return f'{g.ex(a[0], env)}.slice(1)'
            if f == 'rtail': return f'{g.ex(a[0], env)}.slice(0, -1)'
            if f in g.val: return g.ex(a[0], env)
            if f in g.gen.con:
                s, fs = g.gen.con[f]
                return '{ ' + ('' if f in g.rec else f'tag: "{f}" as const, ') + ', '.join(f'{fn}: {g.ex(x, env)}' for (fn, _), x in zip(fs, a)) + ' }'
            if f in g.gen.rec and g.gen.rec[f][1] in g.nil | g.val: return f'({g.ex(a[0], env)} {"===" if g.gen.rec[f][1] in g.nil else "!=="} null)'
            if f in g.gen.proj and any(f == fn for c in g.val for fn, _ in g.gen.con[c][1]): return f'{g.ex(a[0], env)}!'
            if f in g.gen.rec: s, c, n = g.gen.rec[f]; return f'tagOf({g.ex(a[0], env)}) === "{c}"'
            if f in g.gen.proj: return f'({g.ex(a[0], env)} as any).{f}'
            if f in env: return f'{env[f][1]}({", ".join(g.ex(x, env) for x in a)})'
            if f in g.m.maps: return f'{f}(w, {", ".join(g.ex(x, env) for x in a)})'
            if f in g.w.maps: return f'w.{f}({", ".join(g.ex(x, env) for x in a)})'
            raise NameError(f'{g.name}: {f}')
        if k == 'op':
            o, a, b = e[1:]
            A, B = g.ex(a, env), g.ex(b, env)
            if o == '&&': return f'({A} && {B})'
            if o == '||': return f'({A} || {B})'
            if o == '=>': return f'(!({A}) || {B})'
            if o == '==': return f'eq({A}, {B})'
            if o == '!=': return f'!eq({A}, {B})'
            if o in ('<', '<=', '>', '>='): return f'({A} {o} {B})'
            if o == 'in': return f'has({B}, {A})'
            if o == '|>': return f'[{A}, ...{B}]'
            if o == '<|': return f'[...{A}, {B}]'
            if o == '++': return f'[...{A}, ...{B}]'
            t = g.typeof(a, env) or g.typeof(b, env)
            if g.isset(t) or a[0] == 'set' or b[0] == 'set': return {'+': f'union({A}, {B})', '-': f'minus({A}, {B})', '*': f'meet({A}, {B})'}[o]
            if o in ('+', '*'): return f'({A} {o} {B})'
            if o == '-': return f'Math.max(0, {A} - {B})'
            if o in ('div', 'mod'): return f'({"Math.floor(" + A + " / " + B + ")" if o == "div" else A + " % " + B})'
        raise TypeError(f'{g.name}: {e}')
    def domain(g, n, t, conds, env):
        for c in conds:
            if c[0] == 'op' and c[1] == 'in' and c[2] == ('id', n): return g.ex(c[3], env)
        for c in conds:                                                     # x == con(.., n, ..): n is that field of x
            if c[0] == 'op' and c[1] == '==':
                for x, y in ((c[2], c[3]), (c[3], c[2])):
                    if y[0] == 'app' and y[1] in g.gen.con and ('id', n) in y[2] and not mentions(x, n):
                        f = g.gen.con[y[1]][1][y[2].index(('id', n))][0]; v = g.ex(x, env)
                        if y[1] in g.val: return f'[{v}].filter((x) => x !== null)'
                        if y[1] in g.rec: return f'[{v}.{f}]'
                        return f'[{v} as any].filter((x) => tagOf(x) === "{y[1]}").map((x) => x.{f} as {g.ty(t)})'
        r = g.gen.res(t)
        if isinstance(r, str) and r in g.structs and all(not fs for _, fs, _ in g.structs[r]) and r in g.m.sorts:
            return '([' + ', '.join(f'"{c}"' for c, _, _ in g.structs[r]) + '] as const)'
        if r == 'Bool': return '[false, true]'
        raise TypeError(f'{g.name}: no values for {n}: {t}; say where they are (`{n} in s`)')
    # maps of the specification
    def maps(g):
        out = []
        for f, t in g.m.maps.items():
            fn = isinstance(t, tuple) and t[0] == 'fun'
            ins = t[1] if fn else []
            res = t[2] if fn else t
            q = g.m.eqns.get(f)
            if not q: raise NameError(f'{g.name}: map {f} has no equation')
            ps = [f'a{i}: {g.ty(x)}' for i, x in enumerate(ins)]
            body = []
            for lhs, cond, rhs, vs in q:
                env = {}; tests = []; bound = set()
                for i, p in enumerate(lhs): g.pat(p, f'a{i}', vs, env, bound, tests)
                if cond is not None: tests.append(g.ex(cond, env))
                r = f'return {g.ex(rhs, env)};'
                body.append(f'  if ({" && ".join(tests)}) {r}' if tests else f'  {r}')
            if not body[-1].startswith('  return'): body.append('  throw new Error("' + f + ': no equation holds");')
            out.append(f'export function {f}(w: World{"".join(", " + p for p in ps)}): {g.ty(res)} {{\n' + '\n'.join(body) + '\n}')
        return out
    def world(g):
        ms = [f'  readonly {f}: {g.ty(t)};' for f, t in g.w.maps.items() if any(f in used for used in g.used())]
        return 'export interface World {\n' + '\n'.join(ms) + '\n}' if ms else 'export type World = Record<string, never>;'
    def used(g):
        s = set()
        for ps, ss in g.m.procs.values():
            def walk(x):
                if isinstance(x, tuple): [walk(y) for y in x]
                elif isinstance(x, list): [walk(y) for y in x]
                elif isinstance(x, str): s.add(x)
            walk(ss)
        for q in g.m.eqns.values():
            for lhs, c, r, _ in q:
                def walk(x):
                    if isinstance(x, tuple): [walk(y) for y in x]
                    elif isinstance(x, list): [walk(y) for y in x]
                    elif isinstance(x, str): s.add(x)
                walk(r); walk(c)
        return [s]
    # a process
    def proc(g, P):
        ps, ss = g.m.procs[P]
        said = g.says.get(P, [])
        state = {n: (t, f'this.#s.{n}') for n, t in ps}
        brs = [b for s in ss for b in expand(s, [], [], [])]
        ins = {}; outs = []
        for b in brs:
            a = b[2]
            if a is None or a[1] in said: outs.append(b)
            else: ins.setdefault(a[1], []).append(b)
        S = f'{P}State'; O = f'{P}Out'; I = f'{P}In'
        L = []
        L.append(f'export interface {S} {{\n' + '\n'.join(f'  readonly {n}: {g.ty(t)};' for n, t in ps) + '\n}')
        acts = {**g.m.acts}
        def sig(a):
            t = acts.get(a); return [] if t is None else g.gen.args(t)
        L.append(f'export interface {O} {{\n' + '\n'.join(f'  {a}({", ".join(f"a{i}: {g.ty(t)}" for i, t in enumerate(sig(a)))}): void;' for a in said) + '\n}')
        L.append(f'export type {I} =\n' + '\n'.join(f'  | {{ readonly type: "{a}"{"".join(f"; readonly a{i}: {g.ty(t)}" for i, t in enumerate(sig(a)))} }}' for a in ins) + ';' if ins else f'export type {I} = never;')
        init = g.opens.get(P)
        L.append(f'export class {P} {{')
        L.append(f'  #s = $state<{S}>(undefined as unknown as {S});')
        L.append(f'  readonly #o: {O};')
        L.append(f'  readonly #w: World;')
        L.append(f'  readonly #q: [keyof {O}, unknown[]][] = []; #saying = false;')
        if init:
            t = Toks(init); n = t.next()
            vals = small.seqto(t, ')') if t.got('(') else []
            iv = '{ ' + ', '.join(f'{pn}: {g.ex(v, {})}' for (pn, _), v in zip(ps, vals)) + ' }'
        else: iv = None
        L.append(f'  constructor(outputs: {O}, start?: Partial<{S}>, world?: World) {{')
        L.append(f'    const w = (world ?? {{}}) as World; this.#w = w; this.#o = outputs;')
        L.append(f'    this.#s = {{ ...{iv or "{}"}, ...start }} as {S};')
        L.append('    untrack(() => { this.#settle(); this.#flush(); });\n  }')
        L.append(f'  /** The state, read only. */\n  get view(): Readonly<{S}> {{ return this.#s; }}')
        # allowed
        L.append(f'  /** Whether the event may happen now. */\n  allowed(e: {I}): boolean {{')
        L.append('    const w = this.#w; void w;')
        if ins:
            L.append('    switch (e.type) {')
            for a, bs in ins.items():
                L.append(f'      case "{a}": {{')
                for i, b in enumerate(bs):
                    code = g.match(b, [f'e.a{j}' for j in range(len(sig(a)))], state, lambda env, b=b: ['return true;'])
                    L += ['        ' + x for x in code]
                L.append('        return false;\n      }')
            L.append('    }')
        L.append('    return false;\n  }')
        for a, bs in ins.items():
            args = [f'a{i}: {g.ty(t)}' for i, t in enumerate(sig(a))]
            L.append(f'  {a}({", ".join(args)}): boolean {{ return untrack(() => {{')
            L.append('    const w = this.#w; void w;')
            for b in bs:
                code = g.match(b, [f'a{i}' for i in range(len(args))], state, lambda env, b=b: g.cont(b[3], env, P, ps) + ['this.#settle();', 'this.#flush();', 'return true;'])
                L += ['    ' + x for x in code]
            L.append('    return false;\n  }); }')
        # what it may say at any time and comes back unchanged (a summand that says and returns to the same state): the
        # program's to call when it has something to say, never said by itself, so that settling ends
        def still(b):
            if b[2] is None or b[1]: return False
            try: code = g.cont(b[3], dict(state), P, ps)
            except NameError: return False
            return not any('this.#s =' in x or 'this.#q.' in x for x in code)
        idle = [b for b in outs if still(b)]; outs = [b for b in outs if not still(b)]
        for a in dict.fromkeys(b[2][1] for b in idle):
            L.append(f'  /** Says {a} now, where the model lets it be said at any time. */\n  {a}Now(): boolean {{ return untrack(() => {{')
            L.append('    const w = this.#w; void w;')
            for b in idle:
                if b[2][1] != a: continue
                L += ['    ' + x for x in g.match(b, None, state, lambda env, b=b: g.say(b[2], env) + ['this.#flush();', 'return true;'])]
            L.append('    return false;\n  }); }')
        # what was said is told once the state is the one after it, in order: an output may call the machine again
        if said: L.append('  #flush(): void {\n    if (this.#saying) return;\n    this.#saying = true;\n    try { while (this.#q.length > 0) { const [n, a] = this.#q.shift()!; (this.#o[n] as (...a: unknown[]) => void)(...a); } } finally { this.#saying = false; }\n  }')
        else: L.append('  #flush(): void {}')
        # what it says unasked
        L.append('  #settle(): void {')
        L.append('    const w = this.#w; void w;')
        if outs:
            L.append('    outer: for (let said = true; said; ) {\n      said = false;')
            for b in outs:
                code = g.match(b, None, state, lambda env, b=b: (g.say(b[2], env) if b[2] else []) + g.cont(b[3], env, P, ps) + ['said = true;', 'continue outer;'])
                L += ['      ' + x for x in code]
            L.append('    }')
        L.append('  }')
        L.append('}')
        return L
    def say(g, a, env): return [f'this.#q.push(["{a[1]}", [{", ".join(g.ex(x, env) for x in a[2])}]]);']
    # a branch: its values bound and its conditions checked, then `then(env)`
    def match(g, b, vals, env, then):
        guards, sums, a, cont = b
        env = dict(env); L = []; depth = 0; bound = set(); tests = []
        sv = {n: t for n, t in sums}
        if vals is not None:
            for p, v in zip(a[2], vals):
                g.pat(p, v, sv, env, bound, tests)
        free = [n for n in sv if n not in bound]
        conds = [c for gd in guards for c in flat(gd)]
        lines = []; ind = ''
        for n in free:
            dom = g.domain(n, sv[n], conds, env)
            lines.append(f'{ind}for (const {n} of {dom}) {{'); ind += '  '; env[n] = (sv[n], n)
        test = ' && '.join(tests + [g.ex(gd, env) for gd in guards])
        lines.append(f'{ind}if ({test or "true"}) {{')
        lines += [ind + '  ' + x for x in then(env)]
        lines.append(ind + '}')
        for n in reversed(free): ind = ind[:-2]; lines.append(ind + '}')
        return ['{'] + ['  ' + x for x in lines] + ['}']
    def pat(g, p, v, sv, env, bound, tests):
        if p[0] == 'id' and p[1] in sv and p[1] not in bound: env[p[1]] = (sv[p[1]], v); bound.add(p[1]); return
        if p[0] == 'app' and p[1] in g.val:
            tests.append(f'{v} !== null'); g.pat(p[2][0], v + '!', sv, env, bound, tests); return
        if p[0] == 'app' and p[1] in g.gen.con and g.gen.con[p[1]][1]:
            if p[1] not in g.rec: tests.append(f'tagOf({v}) === "{p[1]}"')
            for (fn, _), q in zip(g.gen.con[p[1]][1], p[2]): g.pat(q, f'({v} as any).{fn}', sv, env, bound, tests)
            return
        tests.append(f'eq({v}, {g.ex(p, env)})')
    # what follows: what it says, conditions, and the next state
    def cont(g, cs, env, P, ps):
        L = []
        for i, n in enumerate(cs):
            k = n[0]
            if k == 'act': L += g.say(n, env)
            elif k == 'seq': return L + g.cont([n[1], n[2]] + cs[i+1:], env, P, ps)
            elif k == 'if':
                L.append(f'if ({g.ex(n[1], env)}) {{'); L += ['  ' + x for x in g.cont([n[2]] + cs[i+1:], env, P, ps)]
                L.append('} else {'); L += ['  ' + x for x in g.cont(([n[3]] if n[3] else []) + cs[i+1:], env, P, ps)]; L.append('}')
                return L
            elif k == 'call':
                if n[1] != P: raise SyntaxError(f'{g.name}: {P} becomes {n[1]}')
                upd = {}
                for j, (key, e) in enumerate(n[2]): upd[key or ps[j][0]] = g.ex(e, env)
                if upd: L.append('this.#s = { ...this.#s, ' + ', '.join(f'{k}: {v}' for k, v in upd.items()) + ' };')
                return L
            else: raise SyntaxError(f'{g.name}: {P}: a choice after what happened: {n[0]}')
        raise SyntaxError(f'{g.name}: {P}: no next state')
    def module(g):
        L = [f'// GENERATED from spec/screens/{g.name} by naima-codegen\'s small TypeScript back end: do not edit.',
             '/* eslint-disable */', 'import { untrack } from "svelte";', 'import { eq, has, set, union, minus, meet, tagOf } from "./small-runtime.ts";', 'void untrack; void eq; void has; void set; void union; void minus; void meet; void tagOf;', '']
        for s, cs in g.structs.items():
            if s in g.m.sorts: L.append(g.sortdecl(s, cs))
        L.append(g.store.world(g) if g.store else g.world())
        L += g.maps()
        for P in g.says: L += [''] + g.proc(P)
        if g.store: L[5:5] = ['import { Runs } from "./small-runtime.ts";'] + g.store.imports(); L += g.store.emit(g)
        return '\n'.join(L) + '\n'

def mentions(e, n): return e == ('id', n) or isinstance(e, (tuple, list)) and any(mentions(x, n) for x in e)
def flat(e): return flat(e[2]) + flat(e[3]) if e[0] == 'op' and e[1] == '&&' else [e]

RUNTIME = '''// GENERATED by naima-codegen's small TypeScript back end: the data of the models. Do not edit.
const key = (x: unknown): string => JSON.stringify(x);
/** Equal as values of the model: deep, a set being one ordered array. */
export function eq(a: unknown, b: unknown): boolean { return a === b || (typeof a === "object" && typeof b === "object" && key(a) === key(b)); }
/** A set: its elements once each, in one order. */
export function set<T>(xs: readonly T[]): readonly T[] {
  const seen = new Map<string, T>();
  for (const x of xs) seen.set(key(x), x);
  return [...seen.keys()].sort().map((k) => seen.get(k)!);
}
export const has = <T>(s: readonly T[], x: T): boolean => s.some((y) => eq(x, y));
export const union = <T>(a: readonly T[], b: readonly T[]): readonly T[] => set([...a, ...b]);
export const minus = <T>(a: readonly T[], b: readonly T[]): readonly T[] => a.filter((x) => !has(b, x));
export const meet = <T>(a: readonly T[], b: readonly T[]): readonly T[] => a.filter((x) => has(b, x));
/** The constructor of a struct value. */
export const tagOf = (x: unknown): string => (typeof x === "string" ? x : (x as { tag: string }).tag);
'''

if __name__ == '__main__':
    from tsstore_small import RUNS
    what, src, out = sys.argv[1:4]
    os.makedirs(out, exist_ok=True)
    open(os.path.join(out, 'small-runtime.ts'), 'w').write(RUNTIME + RUNS)
    if what == 'machine':
        g = TS(src, True); open(os.path.join(out, g.name + '.svelte.ts'), 'w').write(g.module())
    elif what == 'wire':
        import tswire_small; tswire_small.main(src, out)
    else: raise SystemExit(__doc__)
