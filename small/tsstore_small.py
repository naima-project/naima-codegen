#!/usr/bin/env python3
"""A store of the app around a small model's machine, for the TypeScript back end: <folder>/store.txt, beside spec.mcrl2,
says in names what the model leaves to its world, so that no line connecting the machine to the program is written by hand.

    use name, type Other from path                names of the program's modules, imported
    type Sort = <type>                            what a sort of the world is in the program (else a string)
    option Sort ...                               a struct `none | some(x)` written `x | null`
    record Sort ...                               a struct of one constructor, written without its tag
    map f = .field | value | name                 what a map of the world is: a field of its argument, a constant, a function
    store Name of Process(port: Port, ...)        the class made, and what it is made with
    fields param                                  shown as the fields of a state parameter that is an object
    start param = <term>                          a state parameter's first value, from what it is made with
    begin action(<terms>)                         heard as soon as the store is made
    view name[: type] = <term>                            shown beside the state's own parameters
    hear method(params) = action(<terms>)         a method whose words are not the action's own
    query name(params) = <term>                   a question, answered from the model's maps
    give action = <term>                          what the action's method answers with, once all it asked was answered
    said(params) -> port.f(args) then a(args) else b; ...
                                                  what is done when the machine says it: a call of the port, or of the
                                                  machine (`port.f?(args)`: where the port has it); `it` is the answer, `why` the failure in words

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
                m = re.match(r'store (\w+) of (\w+)\((.*)\)$', l); cur = dict(name=m[1], of=m[2], made=split(m[3], ','), types={}, start={}, begin=[], fields=[], view={}, give={}, hear={}, query={}, said={}); s.stores.append(cur)
            elif re.match(r'(hear|query) ', l):
                m = re.match(r'(hear|query) (\w+)\((.*?)\) = (.*)$', l); cur[m[1]][m[2]] = (split(m[3], ','), m[4])
            elif l.startswith('begin '): cur['begin'].append(re.match(r'begin (\w+)(?:\((.*)\))?$', l).groups())
            elif l.startswith('fields '): cur['fields'] += l[7:].split()
            elif re.match(r'(start|view|give) ', l): w, r = l.split(' ', 1); k, v = r.split('=', 1); cur[w][k.split(':')[0].strip()] = v.strip(); ':' in k and cur['types'].update({k.split(':')[0].strip(): k.split(':', 1)[1].strip()})
            elif '->' in l:
                lhs, rhs = l.split('->', 1); m = re.match(r'(\w+)(?:\((.*)\))?$', lhs.strip())
                cur['said'][m[1]] = (split(m[2] or '', ','), split(rhs, ';'))
            else: raise SyntaxError(f'{path}: {l}')
    def names(s): return {w.strip() for n, _ in s.uses for w in n.split(',') if not w.strip().startswith('type ')}
    def imports(s): return [f'import {{ {n} }} from "{p}";' for n, p in s.uses]

    def world(s, g):
        """The world's maps as the program's."""
        L = []
        for f, t in g.w.maps.items():
            if not any(f in u for u in g.used()) and not any(re.search(rf'\b{f}\b', x) for st in s.stores for x in list(st['view'].values()) + list(st['start'].values()) + list(st['give'].values()) + [t for w in ('hear', 'query') for _, t in st[w].values()] + [c for _, cs in st['said'].values() for c in cs]) and not any(re.search(rf'\b{f}\b', o) for o in g.opens.values()): continue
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
        L = []
        for st in s.stores:
            P = st['of']; ps, _ = g.m.procs[P]; said = g.says.get(P, [])
            made = {re.split(r'[?:]', m)[0].strip(): f'this.#{re.split(r"[?:]", m)[0].strip()}' for m in st['made']}
            state = {n: (t, f's.{n}') for n, t in ps}
            env0 = {'made': {k: k for k in made}, 'vars': {k: (None, k) for k in made}}
            L += ['', f'/** {st["name"]}: the machine {P} with what carries out what it says. */', f'export class {st["name"]} {{']
            L += [f'  readonly #{m.replace("?:", ":") if "?:" not in m else m.replace("?:", ": undefined |")};' for m in st['made']]
            L += [f'  readonly machine: {P};', '  readonly #runs = new Runs();', f'  readonly view: {st["name"]}View;']
            L.append(f'  constructor({", ".join(st["made"])}) {{')
            L.append('    const w = W; void w;')
            L += [f'    this.#{k} = {k};' for k in made]
            L.append(f'    this.machine = new {P}({{')
            for a in said:
                names, calls = st['said'].get(a, ([], []))
                sig = g.gen.args(g.m.acts.get(a)) if g.m.acts.get(a) is not None else []
                env = {'made': {**made, **{n: n for n in names}}, 'vars': {n: (t, n) for n, t in zip(names, sig)}}
                B = []
                for c in calls:
                    m = re.match(r'(.*?)(?:\s+then\s+(.*?))?(?:\s+else\s+(.*))?$', c)
                    def to(x, it):
                        if x is None: return '() => {}'
                        k = re.match(r'(\w+)(?:\((.*)\))?$', x); e2 = {'made': {**made, **{n: n for n in names}, it: it}, 'vars': {**env['vars'], it: (None, it)}}
                        args = [] if k[2] is None else [s.term(g, z, e2) for z in split(k[2], ',')]
                        return f'({it}) => void this.machine.{k[1]}({", ".join(args)})'
                    own = re.match(r'(\w+)(?:\((.*)\))?$', m[1])
                    if own and own[1] not in s.names(): B.append(f'this.machine.{own[1]}({", ".join(s.term(g, z, env) for z in split(own[2] or "", ","))});'); continue
                    call = s.term(g, m[1], env); opt = re.match(r'(\w+)((?:\.\w+)+)\?\(', m[1])
                    B.append(f'{call};' if m[2] is None and m[3] is None else f'this.#runs.run(() => {call}, {to(m[2], "it")}, {to(m[3], "why")});')
                    if opt: B[-1] = B[-1].replace(f'{opt[2]}?.(', f'{opt[2]}!(')
                    if opt: B[-1] = f'if ({made[opt[1]]}{opt[2]}) ' + B[-1]
                L.append(f'      {a}: ({", ".join(names)}) => {{ {" ".join(B)} }},')
            start = ', '.join(f'{k}: {s.term(g, v, env0)}' for k, v in st['start'].items())
            L.append(f'    }}, {{ {start} }}, W);')
            L.append('    const m = this.machine;\n    this.view = {')
            for n, _ in ps:
                if n not in st['view'] and n not in st['fields']: L.append(f'      get {n}() {{ return m.view.{n}; }},')
            for n, v in st['view'].items(): L.append(f'      get {n}() {{ const s = m.view; void s; return {s.term(g, v, {"made": made, "vars": state}).replace("this.#", "")}; }},')
            L.append('    }' + (f' as {st["name"]}View' if st['fields'] else '') + ';')
            for n in st['fields']: L.append(f'    for (const k of Object.keys(m.view.{n})) Object.defineProperty(this.view, k, {{ enumerable: true, get: () => (m.view.{n} as any)[k] }});')
            for a, args in st['begin']: L.append(f'    m.{a}({", ".join(s.term(g, x, env0) for x in split(args or "", ","))});')
            L.append('  }')
            heard = {}
            from tsback_small import expand
            for b in [b for x in g.m.procs[P][1] for b in expand(x, [], [], [])]:
                if b[2] is not None and b[2][1] not in said: heard[b[2][1]] = g.gen.args(g.m.acts[b[2][1]]) if g.m.acts.get(b[2][1]) is not None else []
            answers = {re.match(r'\w+', x)[0] for _, cs in st['said'].values() for c in cs for x in re.findall(r' (?:then|else) (\w+)', c)}
            names = lambda ps: {re.split(r'[?:= ]', p)[0]: (None, re.split(r'[?:= ]', p)[0]) for p in ps}
            given = lambda a: ['    const s = this.machine.view; void s;', f'    return {s.term(g, st["give"][a], {"made": made, "vars": state})};'] if a in st['give'] else []
            for n, (ps2, to) in st['hear'].items():
                a, args = re.match(r'(\w+)(?:\((.*)\))?$', to).groups()
                L.append(f'  async {n}({", ".join(ps2)}){"" if a in st["give"] else ": Promise<void>"} {{\n    const w = W; void w;' if a not in st['give'] else f'  async {n}({", ".join(ps2)}) {{\n    const w = W; void w;')
                L.append(f'    this.machine.{a}({", ".join(s.term(g, x, {"made": {**made, **{k: k for k in names(ps2)}}, "vars": names(ps2)}).replace("w.", "W.", 0) for x in split(args or "", ","))});\n    await this.#runs.settled();'); L += given(a); L.append('  }')
            for n, (ps2, t) in st['query'].items():
                L.append(f'  {n}({", ".join(ps2)}) {{\n    const w = W, s = this.machine.view; void w; void s;\n    return {s.term(g, t, {"made": {**made, **{k: k for k in names(ps2)}}, "vars": {**state, **names(ps2)}})};\n  }}')
            for a, sig in heard.items():
                if a in answers or a in [b for b, _ in st['begin']] or a in st['hear'] or any(re.match(rf'{a}\b', to) for _, to in st['hear'].values()): continue
                opt = [f'a{i}{": " + g.ty(t)}' for i, t in enumerate(sig)]
                give = st['give'].get(a)
                L.append(f'  async {a}({", ".join(opt)}){": Promise<void>" if give is None else ""} {{')
                L.append(f'    this.machine.{a}({", ".join(f"a{i}" for i in range(len(sig)))});\n    await this.#runs.settled();')
                if give is not None: L.append(f'    const w = W, s = this.machine.view; void w; void s;\n    return {s.term(g, give, {"made": made, "vars": state})};')
                L.append('  }')
            L.append('}')
            vs = [f'  readonly {n}: {g.ty(t)};' for n, t in ps if n not in st['view'] and n not in st['fields']]
            from small import Toks, expr
            for n, v in st['view'].items():
                if n in st['types']: vs.append(f'  readonly {n}: {st["types"][n]};'); continue
                t = g.typeof(expr(Toks(v)), state) if not re.match(r'(\w+)\.', v) and not v.startswith('"') else None
                if t is None: raise TypeError(f'{g.name}: the type of the view {n} is not known')
                vs.append(f'  readonly {n}: {g.ty(t)};')
            L += [f'export interface {st["name"]}View' + (' extends ' + ', '.join(g.ty(dict(ps)[n]) for n in st['fields']) if st['fields'] else '') + ' {'] + vs + ['}']
        return L

RUNS = '''
/** The calls a store made and not yet answered: each answer goes to the machine, a failure in words. */
export class Runs {
  readonly #out = new Set<Promise<void>>();
  run<T>(call: () => Promise<T> | T, then: (it: T) => void, fail: (why: string) => void): void {
    const words = (e: unknown) => fail(e instanceof Error ? e.message : String(e));
    let asked: Promise<T>;
    try { asked = Promise.resolve(call()); } catch (e) { asked = Promise.reject(e); }
    const one: Promise<void> = asked.then(then, words).finally(() => this.#out.delete(one));
    this.#out.add(one);
  }
  /** Kept once nothing asked is unanswered. */
  async settled(): Promise<void> { while (this.#out.size > 0) await Promise.all(this.#out); }
}
'''
