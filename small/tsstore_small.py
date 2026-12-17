#!/usr/bin/env python3
"""A store of the app around a small model's machine, for the TypeScript back end: <folder>/store.txt, beside spec.mcrl2,
says in names what the model leaves to its world, so that no line connecting the machine to the program is written by hand.

    use name, type Other from path                names of the program's modules, imported
    type Sort = <type>                            what a sort of the world is in the program (else a string)
    option Sort ...                               a struct `none | some(x)` written `x | null`
    record Sort ...                               a struct of one constructor, written without its tag
    map f = .field | value | name                 what a map of the world is: a field of its argument, a constant, a function
    store Name of Process, ...(port: Port, ...)   the class made, of one machine or of several, and what it is made with
    fields param                                  shown as the fields of a state parameter that is an object
    start param = <term>                          a state parameter's first value, from what it is made with
    begin action(<terms>)                         heard as soon as the store is made
    view name[: type] = <term>                            shown beside the state's own parameters
    hear method(params) = action(<terms>)         a method whose words are not the action's own
    query name(params) = <term>                   a question, answered from the model's maps
    give action = <term>                          what the action's method answers with, once all it asked was answered
    said(params) -> port.f(args) then a(args) else b; ...
                                                  what is done when the machine says it: a call of the port, or of the
                                                  machine (`port.f?(args)`, `port?.f(args)`: where there is one); `it` is the answer, `why` the failure in words;
                                                  a(..) and b(..): both hear it; `nothing`: nobody does;
                                                  lacking a(..): heard where there is no such port
    said(words(x)) -> ...                         only when its argument is that constructor, or that word
    said -> ... hears a(args) ...                 as an argument of the call: what makes the machine hear it, when called
    said -> forget other                          what was asked when the machine said the other is waited for no longer

Each input is a method of the class: the machine hears it at once, and the promise returned is kept when every call it led
to was answered. Terms are the model's (its maps and constructors), with parameters, "words" and port.member."""
import re, os, sys

def split(s, sep):
    out, d, cur, q = [], 0, '', False
    for ch in s:
        if ch == '"': q = not q
        if not q:
            if ch in '([{': d += 1
            if ch in ')]}': d -= 1
        if ch == sep and d == 0 and not q: out.append(cur.strip()); cur = ''
        else: cur += ch
    return [x for x in out + [cur.strip()] if x]

def even(s):                                               # no parenthesis closes one opened outside
    d = 0
    for ch in s:
        d += ch == '('; d -= ch == ')'
        if d < 0: return False
    return d == 0

class Store:
    def __init__(s, path):
        s.uses = []; s.types = {}; s.maps = {}; s.options = []; s.records = []; s.stores = []
        text = re.sub(r'(?m)^\s*%.*$|\s%\s.*$', '', open(path).read())
        text = re.sub(r'\n[ \t]+(?=\S)', ' ', text)                      # an indented line goes on the one before
        cur = None
        for l in [x.strip() for x in text.split('\n') if x.strip()]:
            if l.startswith('use '): s.uses.append(re.match(r'use (.*) from (\S+)$', l).groups())
            elif l.startswith('option '): s.options += l[7:].split()
            elif l.startswith('record '): s.records += l[7:].split()
            elif l.startswith('type '): k, v = l[5:].split('=', 1); s.types[k.strip()] = v.strip()
            elif l.startswith('map '): k, v = l[4:].split('=', 1); s.maps[k.strip()] = v.strip()
            elif l.startswith('store '):
                m = re.match(r'store (\w+) of ([\w, ]+)\((.*)\)$', l); cur = dict(name=m[1], of=split(m[2], ','), made=split(m[3], ','), types={}, start={}, begin=[], fields=[], view={}, give={}, hear={}, query={}, said={}); s.stores.append(cur)
            elif re.match(r'(hear|query) ', l):
                m = re.match(r'(hear|query) (\w+)\((.*?)\) = (.*)$', l); cur[m[1]][m[2]] = (split(m[3], ','), m[4])
            elif l.startswith('begin '): cur['begin'].append(re.match(r'begin (\w+)(?:\((.*)\))?$', l).groups())
            elif l.startswith('fields '): cur['fields'] += l[7:].split()
            elif re.match(r'(start|view|give) ', l): w, r = l.split(' ', 1); k, v = r.split('=', 1); cur[w][k.split(':')[0].strip()] = v.strip(); ':' in k and cur['types'].update({k.split(':')[0].strip(): k.split(':', 1)[1].strip()})
            elif '->' in l:
                lhs, rhs = l.split('->', 1); m = re.match(r'(\w+)(?:\((.*)\))?$', lhs.strip())
                cur['said'].setdefault(m[1], []).append((split(m[2] or '', ','), split(rhs, ';')))
            else: raise SyntaxError(f'{path}: {l}')
    def names(s): return {w.strip() for n, _ in s.uses for w in n.split(',') if not w.strip().startswith('type ')}
    def imports(s): return [f'import {{ {n} }} from "{p}";' for n, p in s.uses]

    def world(s, g):
        """The world's maps as the program's."""
        L = []
        for f, t in g.w.maps.items():
            if not any(f in u for u in g.used()) and not any(re.search(rf'\b{f}\b', x) for st in s.stores for x in list(st['view'].values()) + list(st['start'].values()) + list(st['give'].values()) + [t for w in ('hear', 'query') for _, t in st[w].values()] + [c for x in st['said'].values() for _, cs in x for c in cs]) and not any(re.search(rf'\b{f}\b', o) for o in g.opens.values()): continue
            v = s.maps.get(f)
            if v is None: raise NameError(f'{g.name}: store.txt says nothing of the map {f}')
            if v.startswith('.'): v = f'(a) => a{"?" if "| null" in g.ty(t[1][0]) else ""}{v}{" ?? null" if "| null" in g.ty(t[1][0]) else ""}'
            L.append(f'  readonly {f}: {g.ty(t)};'); s.have = getattr(s, 'have', {}); s.have[f] = v
        return ('export interface World {\n' + '\n'.join(L) + '\n}\n' if L else 'export type World = Record<string, never>;\n') + 'const W: World = {' + ', '.join(f'{k}: {v}' for k, v in getattr(s, 'have', {}).items()) + '};'

    def term(s, g, x, env):
        """A term: "words", port.member, port.member(args), else the model's."""
        x = x.strip()
        if x.endswith('!'): return s.term(g, x[:-1], env) + '!'
        if x.startswith('"') or re.fullmatch(r'it(\.\w+)+|null|\[\]', x): return x
        m = re.match(r'(\w+)\((.*)\)$', x)
        if m and m[1] in s.names() and even(m[2]): return f'{m[1]}({", ".join(s.term(g, a, env) for a in split(m[2], ","))})'
        if x in env['made']: return env['made'][x]
        if re.fullmatch(r'\w+(\.\w+)*', x) and x.split('.')[0] in s.names(): return x
        m = re.match(r'(\w+)((?:\.\w+)+)(?:(\??)\((.*)\))?$', x)
        if m and m[1] in env['made'] and even(m[4] or ''):
            call = '' if m[4] is None else (m[3] and '?.' or '') + '(' + ', '.join(s.term(g, a, env) for a in split(m[4], ',')) + ')'
            return f'{env["made"][m[1]]}{m[2]}{call}'
        from small import Toks, expr
        vs = dict(env['vars'])
        def port(m): k = f'port_{len(vs)}'; vs[k] = (None, s.term(g, m[0], env)); return k
        if s.names(): x = re.sub(r'\b(?:' + '|'.join(s.names()) + r')\([^()]*\)', port, x)
        if env['made']: x = re.sub(r'\b(?:' + '|'.join(env['made']) + r')(?:\.\w+)+(?:\??\([^()]*\))?', port, x)
        return g.ex(expr(Toks(x)), vs)

    def emit(s, g):
        from tsback_small import expand
        from small import Toks, expr
        L = []
        for st in s.stores:
            Ps = st['of']; one = len(Ps) == 1
            at = {P: 'machine' if one else P[0].lower() + P[1:] for P in Ps}
            made = {re.split(r'[?:]', m)[0].strip(): f'this.#{re.split(r"[?:]", m)[0].strip()}' for m in st['made']}
            params = [(n, t, P) for P in Ps for n, t in g.m.procs[P][0]]
            state = {n: (t, f'this.{at[P]}.view.{n}') for n, t, P in params}
            for n in {n for n, _, _ in params if [k for k, _, _ in params].count(n) > 1}: raise NameError(f'{g.name}: two machines of {st["name"]} have a parameter {n}')
            heard, owner = {}, {}
            for P in Ps:
                for b in [b for x in g.m.procs[P][1] for b in expand(x, [], [], [])]:
                    a = b[2] and b[2][1]
                    if a is None or a in g.says.get(P, []): continue
                    if owner.get(a, P) != P: raise NameError(f'{g.name}: two machines of {st["name"]} hear {a}')
                    owner[a] = P; heard[a] = g.gen.args(g.m.acts[a]) if g.m.acts.get(a) is not None else []
            def mach(a):
                if a not in owner: raise NameError(f'{g.name}: no machine of {st["name"]} hears {a}')
                return f'this.{at[owner[a]]}.{a}'
            env0 = {'made': {k: k for k in made}, 'vars': {k: (None, k) for k in made}}
            L += ['', f'/** {st["name"]}: the machine{"" if one else "s"} {", ".join(Ps)} with what carries out what {"it says" if one else "they say"}. */', f'export class {st["name"]} {{']
            L += [f'  readonly #{m.replace("?:", ": undefined |") if "?:" in m else re.sub(r" = .*", "", m)};' for m in st['made']]
            L += [f'  readonly {at[P]}: {P};' for P in Ps] + ['  readonly #runs = new Runs();', f'  readonly view: {st["name"]}View;']
            L.append(f'  constructor({", ".join(st["made"])}) {{')
            L.append('    const w = W; void w;')
            L += [f'    this.#{k} = {k};' for k in made]
            def lines(a, sig, names, calls):
                """What is done when the machine says it, as statements."""
                env = {'made': {**made, **{n: n for n in names}}, 'vars': {n: (t, n) for n, t in zip(names, sig)}}
                B = []
                def to(x, it):
                    if x is None or x == 'nothing': return '() => {}'
                    e2 = {'made': {**made, **{n: n for n in names}, it: it}, 'vars': {**env['vars'], it: (None, it)}}; out = []
                    for y in re.split(r'\s+and\s+', x):
                        k = re.match(r'(\w+)(?:\((.*)\))?$', y); out.append(f'{mach(k[1])}({", ".join(s.term(g, z, e2) for z in split(k[2] or "", ","))});')
                    return f'({it}) => {{ {" ".join(out)} }}'
                for c in calls:
                    if c.startswith('forget '): B += [f'this.#runs.forget("{x}");' for x in split(c[7:], ',')]; continue
                    m = re.match(r'(.*?)(?:\s+then\s+(.*?))?(?:\s+else\s+(.*?))?(?:\s+lacking\s+(.*))?$', c); call = m[1]
                    own = re.match(r'(\w+)(?:\((.*)\))?$', call)
                    if own and own[1] not in s.names() and own[1] not in made: B.append(f'{mach(own[1])}({", ".join(s.term(g, z, env) for z in split(own[2] or "", ","))});'); continue
                    given = {}
                    def hears(h): k = f'heard_{len(given)}'; given[k] = f'() => void {mach(h[1])}({", ".join(s.term(g, z, env) for z in split(h[2] or "", ","))})'; return k
                    call = re.sub(r'\bhears (\w+)\(([^()]*)\)', hears, call); guard = None
                    k = re.match(r'(\w+)\?\.', call)
                    if k: guard = made[k[1]]; call = call.replace('?.', '.', 1)
                    k = re.match(r'(\w+)((?:\.\w+)+)\?\(', call)
                    if k: guard = f'{made[k[1]]}{k[2]}'; call = call.replace('?(', '(', 1)
                    e = {'made': {**env['made'], **{x: x for x in given}}, 'vars': env['vars']}
                    call = s.term(g, call, e)
                    if guard: call = call.replace(guard, guard + '!', 1)
                    for x, v in given.items(): call = call.replace(x, v)
                    B.append((f'if ({guard}) ' if guard else '') + (f'{call};' if m[2] is None and m[3] is None else f'this.#runs.run("{a}", () => {call}, {to(m[2], "it")}, {to(m[3], "why")});') + (f' else {{ {to(m[4], "_")[8:-2]} }}' if guard and m[4] else ''))
                return ' '.join(B)
            for P in Ps:
                L.append(f'    this.{at[P]} = new {P}({{')
                for a in g.says.get(P, []):
                    sig = g.gen.args(g.m.acts.get(a)) if g.m.acts.get(a) is not None else []
                    forms = st['said'].get(a, [([], [])]); whole = []
                    ns = [f'a{i}' for i in range(len(sig))]
                    plain = len(forms) == 1 and all(re.fullmatch(r'\w+', x) and x not in g.gen.con and x not in ('true', 'false') for x in forms[0][0])
                    if plain: L.append(f'      {a}: ({", ".join(forms[0][0])}) => {{ {lines(a, sig, *forms[0])} }},'); continue
                    for pats, calls in forms:
                        tests, lets, names, types = [], [], [], []
                        for i, x in enumerate(pats):
                            if x in ('true', 'false'): tests.append(f'{"" if x == "true" else "!"}a{i}'); continue
                            e = expr(Toks(x)); sv = {}
                            def typed(q, t):
                                if q[0] == 'id' and q[1] not in g.gen.con: sv[q[1]] = t
                                if q[0] == 'app':
                                    for z, (_, u) in zip(q[2], g.gen.con[q[1]][1]): typed(z, u)
                            typed(e, sig[i]); env = {}; ts = []
                            g.pat(e, f'a{i}', sv, env, set(), ts); tests += ts
                            for n, (t, v) in env.items(): lets.append(f'const {n} = {v};'); names.append(n); types.append(t)
                        whole.append(f'if ({" && ".join(tests) or "true"}) {{ {" ".join(lets)} {lines(a, types, names, calls)} return; }}')
                    L.append(f'      {a}: ({", ".join(ns)}) => {{\n        ' + '\n        '.join(whole) + '\n      },')
                mine = {n for n, _, Q in params if Q == P}
                start = ', '.join(f'{k}: {s.term(g, v, env0)}' for k, v in st['start'].items() if k in mine)
                L.append(f'    }}, {{ {start} }}, W);')
            L.append('    const me = this;\n    this.view = {')
            got = lambda x: x.replace('this.', 'me.')
            for n, _, P in params:
                if n not in st['view'] and n not in st['fields']: L.append(f'      get {n}() {{ return me.{at[P]}.view.{n}; }},')
            for n, v in st['view'].items(): L.append(f'      get {n}() {{ return {got(s.term(g, v, {"made": made, "vars": state}))}; }},')
            L.append('    }' + (f' as {st["name"]}View' if st['fields'] else '') + ';')
            for n in st['fields']: v = got(state[n][1]); L.append(f'    for (const k of Object.keys({v})) if (!(k in this.view)) Object.defineProperty(this.view, k, {{ enumerable: true, get: () => ({v} as any)[k] }});')
            for a, args in st['begin']: L.append(f'    {mach(a)}({", ".join(s.term(g, x, env0) for x in split(args or "", ","))});')
            L.append('  }')
            inner = {x for fs in st['said'].values() for _, cs in fs for c in cs for x in re.findall(r'(?:\b(?:then|else|lacking|and|hears) |^)(\w+)(?=\(|$| )', c)} - {x for x in st['give']}
            names = lambda ps: {re.split(r'[?:= ]', p)[0]: (None, re.split(r'[?:= ]', p)[0]) for p in ps}
            given = lambda a: [f'    return {s.term(g, st["give"][a], {"made": made, "vars": state})};'] if a in st['give'] else []
            done = set()
            for n, (ps2, to) in st['hear'].items():
                a, args = re.match(r'(\w+)(?:\((.*)\))?$', to).groups(); done.add(a); k = a if n not in st['give'] else n
                L.append(f'  async {n}({", ".join(ps2)}){"" if k in st["give"] else ": Promise<void>"} {{\n    const w = W; void w;')
                L.append(f'    {mach(a)}({", ".join(s.term(g, x, {"made": {**made, **{k: k for k in names(ps2)}}, "vars": {**state, **names(ps2)}}) for x in split(args or "", ","))});\n    await this.#runs.settled();'); L += given(k); L.append('  }')
            for n, (ps2, t) in st['query'].items():
                L.append(f'  {n}({", ".join(ps2)}) {{\n    const w = W; void w;\n    return {s.term(g, t, {"made": {**made, **{k: k for k in names(ps2)}}, "vars": {**state, **names(ps2)}})};\n  }}')
            for a, sig in heard.items():
                if a in inner or a in [b for b, _ in st['begin']] or a in done: continue
                L.append(f'  async {a}({", ".join(f"a{i}: {g.ty(t)}" for i, t in enumerate(sig))}){"" if a in st["give"] else ": Promise<void>"} {{')
                L.append(f'    const w = W; void w;\n    {mach(a)}({", ".join(f"a{i}" for i in range(len(sig)))});\n    await this.#runs.settled();'); L += given(a); L.append('  }')
            L.append('}')
            vs = [f'  readonly {n}: {g.ty(t)};' for n, t, _ in params if n not in st['view'] and n not in st['fields']]
            for n, v in st['view'].items():
                if n in st['types']: vs.append(f'  readonly {n}: {st["types"][n]};'); continue
                t = g.typeof(expr(Toks(v)), state) if not re.match(r'(\w+)\.', v) and not v.startswith('"') else None
                if t is None: raise TypeError(f'{g.name}: the type of the view {n} is not known')
                vs.append(f'  readonly {n}: {g.ty(t)};')
            types = {n: t for n, t, _ in params}
            L += [f'export interface {st["name"]}View' + (' extends ' + ', '.join(g.ty(types[n]) for n in st['fields']) if st['fields'] else '') + ' {'] + vs + ['}']
        return L

RUNS = '''
/** The calls a store made and not yet answered: each answer goes to the machine, a failure in words. */
export class Runs {
  readonly #out = new Map<object, string>();
  #waiting: (() => void)[] = [];
  run<T>(said: string, call: () => Promise<T> | T, then: (it: T) => void, fail: (why: string) => void): void {
    const one = {};
    this.#out.set(one, said);
    void (async () => {
      try {
        let it: T;
        try { it = await call(); } catch (e) { return fail(e instanceof Error ? e.message : String(e)); }
        then(it);
      } finally { this.#out.delete(one); this.#kept(); }
    })();
  }
  /** What was asked when the machine said it is waited for no longer. */
  forget(said: string): void {
    for (const [one, by] of this.#out) if (by === said) this.#out.delete(one);
    this.#kept();
  }
  #kept(): void { if (this.#out.size === 0) for (const go of this.#waiting.splice(0)) go(); }
  /** Kept once nothing asked is unanswered. */
  settled(): Promise<void> { return this.#out.size === 0 ? Promise.resolve() : new Promise((go) => this.#waiting.push(go)); }
}
'''
