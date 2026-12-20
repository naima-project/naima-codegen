#!/usr/bin/env python3
"""Rust from a small model, read as it is written (docs/small.md).

    small.py <folder> <out.rs> [--walk <walk.rs> <world.mcrl2>]

<folder>/spec.mcrl2 holds sorts, maps, actions and processes; <folder>/faces.txt says which actions come in and which go
out of each process. What spec.mcrl2 uses and does not declare (sorts, maps) is declared in <folder>/world.mcrl2 and is
the program's: a trait. --walk also writes a program that walks every state of the generated machine in a finite world
and prints it as a transition system, to be compared with the model's own."""
import re, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import queues, counts, inplace, stepin

TOK = re.compile(r"\s*(?:%[^\n]*\n)?\s*((?:[A-Za-z_][A-Za-z_0-9']*)|\d+|\|>|<\||\+\+|->|<>|=>|==|!=|<=|>=|\|\||&&|\S)")
class Toks:
    def __init__(s, text):
        text = re.sub(r'%[^\n]*', '', text); s.t = re.findall(r"\"[^\"]*\"|[A-Za-z_][A-Za-z_0-9']*|\d+|\|>|<\||\+\+|->|<>|=>|==|!=|<=|>=|\|\||&&|\S", text); s.i = 0
    def peek(s, k=0): return s.t[s.i+k] if s.i+k < len(s.t) else None
    def next(s): s.i += 1; return s.t[s.i-1]
    def got(s, x):
        if s.peek() == x: s.i += 1; return True
        return False
    def want(s, x):
        if not s.got(x): raise SyntaxError(f"expected {x!r}, found {' '.join(s.t[max(0,s.i-8):s.i+6])!r}")
SECT = {'sort', 'map', 'var', 'eqn', 'act', 'proc', 'init', 'cons', 'glob'}
isid = lambda x: x is not None and re.match(r'[A-Za-z_]', x)

# ---- expressions: ('num',n) ('id',x) ('app',f,args) ('ap',term,args) ('op',o,a,b) ('un',o,a) ('set',[..]) ('list',[..]) ('upd',f,k,v) ('q',kind,vars,e) ('lam',vars,e)
LEV = [['=>'], ['||'], ['&&'], ['==', '!='], ['<', '<=', '>', '>=', 'in'], ['|>'], ['<|'], ['++'], ['+', '-'], ['*', 'div', 'mod'], ['.']]
def typ(t):
    def atom():
        x = t.next()
        if x == '(':
            r = typ(t); t.want(')'); return r
        if x in ('FSet', 'List'):
            t.want('('); r = (x, typ(t)); t.want(')'); return r
        return x
    a = [atom()]
    while t.got('#'): a.append(atom())
    if t.got('->'): return ('fun', a, typ(t))
    return a[0] if len(a) == 1 else ('prod', a)
def binders(t):
    out = []
    while True:
        ns = [t.next()]
        while t.got(','): ns.append(t.next())
        t.want(':'); ty = typ(t); out += [(n, ty) for n in ns]
        if not t.got(','): return out
def expr(t, l=0):
    if t.peek() in ('exists', 'forall', 'lambda'):
        k = t.next(); v = binders(t); t.want('.'); e = expr(t); return ('lam', v, e) if k == 'lambda' else ('q', k, v, e)
    if l == len(LEV): return unary(t)
    a = expr(t, l+1)
    while t.peek() in LEV[l]:
        if LEV[l] == ['.'] and t.stopdot: break
        o = t.next(); a = ('op', o, a, expr(t, l if o in ('=>', '|>') else l+1))
    return a
def unary(t):
    x = t.peek()
    if x in ('!', '#', '-'): t.next(); return ('un', x, unary(t))
    return postfix(t)
def seqto(t, end):
    r = []
    if not t.got(end):
        while True:
            r.append(expr(t))
            if t.got(end): break
            t.want(',')
    return r
def postfix(t):
    old, x = t.stopdot, t.next()
    t.stopdot = False
    if x == '(': a = expr(t); t.want(')')
    elif x == '{': a = ('set', seqto(t, '}'))
    elif x == '[': a = ('list', seqto(t, ']'))
    elif x.isdigit(): a = ('num', int(x))
    elif isid(x): a = ('id', x)
    else: raise SyntaxError(f"unexpected {x!r} near {' '.join(t.t[max(0,t.i-8):t.i+6])!r}")
    while True:
        if t.peek() == '(': t.next(); xs = seqto(t, ')'); a = ('app', a[1], xs) if a[0] == 'id' else ('ap', a, xs)   # ('ap', f, args): a term whose value is a function, applied
        elif t.peek() == '[' : t.next(); k = expr(t); t.want('->'); v = expr(t); t.want(']'); a = ('upd', a, k, v)
        else: break
    t.stopdot = old; return a
Toks.stopdot = False

# ---- declarations
class Model:
    def __init__(m): m.sorts, m.maps, m.eqns, m.acts, m.procs, m.order, m.init = {}, {}, {}, {}, {}, [], None
    def read(m, text):
        t = Toks(text); sect = None; vars = {}
        while t.peek():
            if t.peek() in SECT: sect = t.next(); vars = {} if sect == 'var' else vars
            if sect == 'sort':
                n = t.next(); t.want('=')
                if t.got('struct'):
                    cs = []
                    while True:
                        c = t.next(); fs = []
                        if t.got('('):
                            while True:
                                f = t.next() if t.peek(1) == ':' else None; f and t.want(':'); fs.append((f or f'_{len(fs)}', typ(t)))
                                if t.got(')'): break
                                t.want(',')
                        r = t.next() if t.got('?') else None; cs.append((c, fs, r))
                        if not t.got('|'): break
                    m.sorts[n] = ('struct', cs)
                else: m.sorts[n] = typ(t)
                t.want(';')
            elif sect in ('map', 'act'):
                ns = [t.next()]
                while t.got(','): ns.append(t.next())
                ty = typ(t) if t.got(':') else None; t.want(';')
                for n in ns: (m.maps if sect == 'map' else m.acts)[n] = ty
            elif sect == 'var':
                for n, ty in binders(t): vars[n] = ty
                t.want(';')
            elif sect == 'eqn':
                i = t.i; c = None; l = expr(t)
                if t.got('->'): c = l; l = expr(t, 4)
                elif not (l[0] == 'op' and False) and t.peek() != '=': raise SyntaxError('equation near '+' '.join(t.t[i:t.i+4]))
                t.want('='); r = expr(t); t.want(';')
                m.eqns.setdefault(l[1], []).append((l[2] if l[0] == 'app' else [], c, r, dict(vars)))
            elif sect == 'proc':
                n = t.next(); ps = []
                if t.got('('): ps = binders(t); t.want(')')
                t.want('='); ss = [body(t)]
                while t.got('+'): ss.append(body(t))
                t.want(';'); m.procs[n] = (ps, ss); m.order.append(n)
            elif sect == 'init':
                i = t.i
                while t.next() != ';': pass
                m.init = t.t[i:t.i-1]
            else: raise SyntaxError(str(t.peek()))
        return m
def body(t):
    if t.got('sum'): v = binders(t); t.want('.'); return ('sum', v, body(t))
    i = t.i; t.stopdot = True
    try:
        c = unary(t)
        if t.got('->'):
            a = body(t); b = body(t) if t.got('<>') else None; t.stopdot = False; return ('if', c, a, b)
    except SyntaxError: pass
    t.i = i; t.stopdot = False
    if t.got('('):
        b = body(t); t.want(')')
        return ('seq', b, body(t)) if t.got('.') else b      # (a choice) . what follows: a step of its own, then on
    n = t.next(); a = []
    if t.got('('):
        if t.got(')'): a = []
        else:
            while True:
                if isid(t.peek()) and t.peek(1) == '=': k = t.next(); t.next(); a.append((k, expr(t)))
                else: a.append((None, expr(t)))
                if t.got(')'): break
                t.want(',')
    if t.got('.'): return ('act', n, [x for _, x in a], body(t))
    return ('call', n, a)

# ---- Rust
BOOL, NAT, WIDE = 'Bool', 'Nat', 'Wide'                     # sort Wide = Nat: a whole number of 128 bits, where a sum or a product passes 64; a Nat is widened where a Wide is wanted
KW = {'in', 'type', 'move', 'match', 'use', 'loop', 'ref', 'box', 'where', 'self', 'mod', 'fn', 'as', 'final'}
rn = lambda x: x + '_' if x in KW else x
def flat(e, op='&&'): return flat(e[2], op) + flat(e[3], op) if e[0] == 'op' and e[1] == op else [e]
def conj(es):
    r = es[0]
    for x in es[1:]: r = ('op', '&&', r, x)
    return r
def subst(e, s):
    if isinstance(e, list): return [subst(x, s) for x in e]
    if not isinstance(e, tuple) or not e: return e
    if e[0] == 'id': return s.get(e[1], e)
    if e[0] == 'app':
        f = s.get(e[1])
        if f and f[0] != 'id': return ('ap', f, subst(e[2], s))
        return ('app', f[1] if f else e[1], subst(e[2], s))
    if e[0] in ('q', 'lam'):
        vs = e[-2]; s2 = {k: v for k, v in s.items() if k not in [n for n, _ in vs]}
        fr = {n: n + '1' for n, _ in vs if any(n in free(x) for x in s2.values())}
        b = subst(e[-1], {n: ('id', x) for n, x in fr.items()}) if fr else e[-1]
        return e[:-2] + ([(fr.get(n, n), t) for n, t in vs], subst(b, s2))
    return (e[0],) + tuple(x if isinstance(x, str) or not isinstance(x, (tuple, list)) else subst(x, s) for x in e[1:])
def free(e):
    if isinstance(e, list): return set().union(*[free(x) for x in e]) if e else set()
    if not isinstance(e, tuple) or not e: return set()
    if e[0] == 'id': return {e[1]}
    if e[0] == 'app': return {e[1]} | free(e[2])
    if e[0] in ('q', 'lam'): return free(e[-1]) - {n for n, _ in e[-2]}
    return set().union(*[free(x) for x in e[1:] if isinstance(x, (tuple, list))]) if len(e) > 1 else set()
def neg(e):
    if e[0] == 'un' and e[1] == '!': return e[2]
    if e[0] == 'op' and e[1] == '=>': return ('op', '&&', e[2], neg(e[3]))
    return ('un', '!', e)

def rcv(r): return r[1:] if r.startswith('&') else r
class Gen:
    """One module: the sorts, maps and processes of m; what only w declares is the program's, or the walk's when own."""
    begin, changes = {}, set()
    def free(g, x, e): return x in free(e)
    def __init__(g, m, w, own=False):
        g.asked = set()                                         # maps the program asks (a line `asks f g` in faces.txt): written even when inlined
        g.m, g.w, g.own = m, w, own; g.con, g.proj, g.rec = {}, {}, {}
        for mod in (w, m):
            for s, d in mod.sorts.items():
                if d[0] == 'struct':
                    for c, fs, r in d[1]:
                        g.con[c] = (s, fs)
                        for i, (f, t) in enumerate(fs): g.proj.setdefault(f, []).append((s, c, i, t, len(d[1])))
                        if r: g.rec[r] = (s, c, len(fs))
        g.fresh = 0
    def res(g, t):
        while isinstance(t, str) and t != WIDE:
            d = g.m.sorts.get(t) or g.w.sorts.get(t)
            if d is None or d[0] == 'struct': return t
            t = d
        return t
    def ty(g, t):                                              # a sort the world names keeps its name: the program may give its own type
        if t == WIDE: return 'u128'
        if isinstance(t, str) and t in g.w.sorts and t not in g.m.sorts: return t
        t = g.res(t)
        if isinstance(t, str): return {'Bool': 'bool', 'Nat': 'u64', 'Pos': 'u64'}.get(t, t)
        if t[0] == 'FSet': return f'BTreeSet<{g.ty(t[1])}>'
        if t[0] == 'List': return f'Vec<{g.ty(t[1])}>'
        if t[0] == 'fun': r = g.res(t[2]); return f'Fun<{g.ty(t[1][0])}, {g.ty(r[1])}>' if isinstance(r, tuple) and r[0] == 'FSet' else f'Val<{g.ty(t[1][0])}, {g.ty(r)}>'
        raise TypeError(str(t))
    def args(g, t): return [] if t is None else t[1] if t[0] == 'prod' else [t]
    # the type of an expression, None when only its surroundings say it
    def of(g, e, v):
        k = e[0]
        if k == 'num': return NAT
        if k == 'q': return BOOL
        if k == 'id':
            x = e[1]
            if x in v: return g.res(v[x][0])
            if x in ('true', 'false'): return BOOL
            if x in g.con: return g.con[x][0]
            t = g.m.maps.get(x) or g.w.maps.get(x); return g.res(t) if t else None
        if k == 'app':
            f = e[1]
            if f in v: return g.res(g.res(v[f][0])[2])
            if f == 'if': return g.wider(e[2][1], e[2][2], v)
            if f in g.con: return g.con[f][0]
            if f in g.rec: return BOOL
            if f in g.proj:
                s = g.of(e[2][0], v); return g.res([p for p in g.proj[f] if p[0] == s][0][3])
            if f in ('head', 'rhead'): return g.res(g.of(e[2][0], v)[1])
            if f == 'tail': return g.of(e[2][0], v)
            if f in ('Int2Nat', 'Nat2Pos'): return NAT
            t = g.m.maps.get(f) or g.w.maps.get(f)
            if t is None: raise NameError(f)
            return g.res(t[2])
        if k == 'un': return NAT if e[1] in '#-' else BOOL
        if k == 'upd': return g.of(e[1], v)
        if k == 'ap': return g.res(g.res(g.of(e[1], v))[2])
        if k == 'lam': return ('fun', [t for _, t in e[1]], g.of(e[2], {**v, **{n: (g.res(t), rn(n), rn(n)) for n, t in e[1]}}))
        if k in ('set', 'list'):
            t = g.of(e[1][0], v) if e[1] else None; return ('FSet' if k == 'set' else 'List', t) if t else None
        if k == 'op':
            o = e[1]
            if o in ('&&', '||', '=>', '==', '!=', '<', '<=', '>', '>=', 'in'): return BOOL
            if o == '|>': return g.of(e[3], v) or ('List', g.of(e[2], v))
            return g.wider(e[2], e[3], v)
        raise TypeError(str(e))
    def wider(g, a, b, v): x, y = g.of(a, v), g.of(b, v); return WIDE if WIDE in (x, y) else x or y
    copy = lambda g, t: t in (BOOL, NAT, WIDE, 'Pos')
    isset = lambda g, t: isinstance(t, tuple) and t[0] == 'FSet'
    islist = lambda g, t: isinstance(t, tuple) and t[0] == 'List'
    isfun = lambda g, t: isinstance(t, tuple) and t[0] == 'fun'
    # maps that are one plain equation are written in place
    def inline(g, e):
        if e[0] == 'id' and e[1] in g.m.maps and e[1] not in g.asked and len(g.m.eqns.get(e[1], [])) == 1 and g.m.eqns[e[1]][0][:2] == ([], None): return g.inline(g.m.eqns[e[1]][0][2])   # a constant: written in place
        if e[0] == 'app' and e[1] in g.m.maps:
            q = g.m.eqns[e[1]]
            if len(q) == 1 and q[0][1] is None and all(a[0] == 'id' for a in q[0][0]) and e[1] not in free(q[0][2]):
                return g.inline(subst(q[0][2], {a[1]: x for a, x in zip(q[0][0], e[2])}))
        return e
    # an owned value of type t
    def own_(g, e, v, t=None):
        e = g.inline(e); k = e[0]
        if isinstance(t, str) and t in g.w.sorts and not g.own and k == 'op' and e[1] in '+-*' and g.isset(g.res(t)): return f'{rcv(g.whole(e[2], v, t))}.{dict(zip("+-*", ("plus", "minus", "both")))[e[1]]}({g.whole(e[3], v, t)})'
        t = g.res(t) if t else g.of(e, v)
        if t == BOOL: return g.yes(e, v)
        if k == 'num': return str(e[1])
        if t == WIDE and k != 'op' and e[:2] not in (('app', 'if'), ('app', 'Int2Nat'), ('app', 'Nat2Pos')) and g.of(e, v) == NAT: return f'u128::from({g.own_(e, v, NAT)})'
        if k == 'id':
            x = e[1]
            if x in v: return v[x][1] if g.copy(t) else f'{v[x][1]}.to_vec()' if g.islist(t) else f'{v[x][1]}.clone()'
            if x in g.con: return f'{g.con[x][0]}::{rn(x)}'
            return f'w.{rn(x)}()' if x in g.w.maps and x not in g.m.maps or g.world(x) else f'{rn(x)}(w)'
        if k == 'set':
            if not e[1]: return 'Default::default()'
            return f'BTreeSet::from([{", ".join(g.own_(x, v, t[1]) for x in e[1])}])'
        if k == 'list': return f'vec![{", ".join(g.own_(x, v, t[1]) for x in e[1])}]'
        if k == 'lam':                                        # only a constant function, at the start
            if not (free(e[2]) & {n for n, _ in e[1]}):       # a constant: what the map gives where nothing was put
                vt = t[2] if isinstance(t, tuple) and t[0] == 'fun' else g.of(e[2], v); r = g.res(vt)
                if isinstance(r, tuple) and r[0] == 'FSet':
                    if e[2][0] == 'set' and not e[2][1]: return 'Default::default()'
                    raise SystemExit(f'small: a map to sets whose default is not empty is not translated ({e})')
                return f'Val::with({g.own_(e[2], v, vt)})'
            # lambda x . body, reading maps at x (f(x)): the new map is the body at each key of those maps; keys outside them keep
            # the default, so the body must give the default where they do (f(x) - {d}, a counter that stays 0): never guessed
            def apps(x):
                return [x] + [z for y in x[1:] for z in (apps(y) if isinstance(y, tuple) else [w for u in y if isinstance(u, tuple) for w in apps(u)] if isinstance(y, list) else [])]
            (x, xt), = e[1] if len(e[1]) == 1 else (_ for _ in ()).throw(SystemExit(f'small: a lambda of more than one argument is not translated ({e})'))
            fs = sorted({v[a[1]][1] for a in apps(e[2]) if a[0] == 'app' and a[2] == [('id', x)] and a[1] in v} | {rcv(g.ref(a[1], v)) for a in apps(e[2]) if a[0] == 'ap' and a[2] == [('id', x)] and x not in free(a[1])})
            if not fs: raise SystemExit(f'small: a lambda that reads its argument other than as f(x) of a map is not translated ({e})')
            kt, vt = t[1][0], t[2]
            ks = '.chain('.join(f'{f}.keys()' for f in fs) + ')' * (len(fs) - 1)
            body = g.own_(e[2], {**v, x: (g.res(kt), '*x_' if g.copy(g.res(kt)) else 'x_', 'x_')}, vt)
            return f'{{ let mut m_: {g.ty(t)} = Default::default(); let ks_: Vec<{g.ty(kt)}> = {ks}.cloned().collect(); for x_ in ks_ {{ let y_ = {{ let x_ = &x_; {body} }}; m_.put(x_.clone(), y_); }} m_ }}'
        if k == 'ap': r = g.ref(e, v, t); return f'*{r}' if g.copy(t) else f'{r}.to_vec()' if g.islist(t) else f'{r}.clone()'
        if k == 'upd': return f'{g.own_(e[1], v, t)}.set({g.own_(e[2], v, t[1][0])}, {g.own_(e[3], v, t[2])})'
        if k == 'app':
            f, a = e[1], e[2]
            if f in v: return f'{rcv(g.ref(e, v))}.clone()'
            if f == 'if': return f'if {g.yes(a[0], v)} {{ {g.own_(a[1], v, t)} }} else {{ {g.own_(a[2], v, t)} }}'
            if f in g.con: return f'{g.con[f][0]}::{rn(f)}({", ".join(g.own_(x, v, ft) for x, (_, ft) in zip(a, g.con[f][1]))})'
            if f in ('Int2Nat', 'Nat2Pos'): return g.own_(a[0], v, t)
            if f == 'tail': return f'{rcv(g.ref(a[0], v))}[1..].to_vec()'
            if f in g.proj or f in ('head', 'rhead'): r = g.ref(e, v); return f'*{r}' if g.copy(t) else f'{r}.to_vec()' if g.islist(t) else f'{r}.clone()'
            if f in g.m.maps and not g.own:
                return f'{rn(f)}(w, {", ".join(g.ref(x, v, at) for x, at in zip(a, g.args(("prod", g.m.maps[f][1]))))})'
            return f'w.{rn(f)}({", ".join(g.ref(x, v, at) for x, at in zip(a, (g.m.maps if g.own else g.w.maps)[f][1]))})'
        if k == 'un':
            if e[1] == '#':
                s = e[2]; st = g.of(s, v)
                return f'({g.iter(s, v)}.count() as u64)' if g.isset(st) and s[0] == 'op' else f'({rcv(g.ref(s, v))}.len() as u64)'
        if k == 'op':
            o, a, b = e[1:]
            if t in (NAT, WIDE):
                z = t if t == WIDE else None
                return f'({g.own_(a, v, z)} {dict(div="/", mod="%").get(o, o)} {g.own_(b, v, z)})'
            if g.isset(t):
                if o == '+': return f'{g.iter(a, v, t)}.chain({g.iter(b, v, t)}).cloned().collect::<BTreeSet<_>>()'
                return f'{g.iter(e, v, t)}.cloned().collect::<BTreeSet<_>>()'
            if g.islist(t):
                if o == '|>': return f'cons({g.own_(a, v, t[1])}, {g.ref(b, v, t)})'
                if o == '<|': return f'snoc({g.ref(a, v, t)}, {g.own_(b, v, t[1])})'
                if o == '++': return f'[{g.ref(a, v, t)}, {g.ref(b, v, t)}].concat()'
        raise TypeError(f'value {e}')
    def whole(g, e, v, t): return f'&{g.own_(e, v, t)}' if g.inline(e)[0] == 'op' else g.ref(e, v)
    # a reference to a value of type t
    def ref(g, e, v, t=None):
        e = g.inline(e); t = g.res(t) if t else g.of(e, v)
        if e[0] == 'ap': ft = g.res(g.of(e[1], v)); return f'{rcv(g.ref(e[1], v, ft))}.at({g.ref(e[2][0], v, ft[1][0])})'
        if g.copy(t) and not (e[0] == "app" and e[1] in ("head", "rhead", *g.proj) and e[1] not in v) and not (e[0] == 'app' and e[1] in v): return f"&({g.own_(e, v, t)})" if not (e[0] == 'id' and e[1] in v) else f'&{v[e[1]][1]}'
        if e[0] == 'id' and e[1] in v: return f'{v[e[1]][2]}'
        if e[0] == 'app':
            f, a = e[1], e[2]
            if f in v: return f'{v[f][1]}.at({g.ref(a[0], v, g.res(v[f][0])[1][0])})'
            if f == 'head': return f'(&{rcv(g.ref(a[0], v))}[0])'
            if f == 'rhead': return f'{rcv(g.ref(a[0], v))}.last().unwrap()'
            if f in g.proj:
                s = g.of(a[0], v); s, c, i, _, n = [p for p in g.proj[f] if p[0] == s][0]
                k = len(g.con[c][1]); ps = ', '.join('x' if j == i else '_' for j in range(k))
                return f'(match {g.ref(a[0], v)} {{ {s}::{rn(c)}({ps}) => x{", _ => unreachable!()" if n > 1 else ""} }})'
        return f'&{"(" if e[0] in ("op", "app") else ""}{g.own_(e, v, t)}{")" if e[0] in ("op", "app") else ""}' if not g.islist(t) else f'&({g.own_(e, v, t)})[..]'
    # the elements of a set, by reference
    def iter(g, e, v, t=None):
        e = g.inline(e); t = t or g.of(e, v)
        if e[0] == 'op' and e[1] == '*' and e[3][0] == 'set' and e[2][0] != 'set': e = ('op', '*', e[3], e[2])   # the few are looked up in the many
        if e[0] == 'op' and e[1] == '*' and e[2][:2] == ('op', '+') and g.plain(e[3], v): e = ('op', '*', e[3], e[2])   # a union is not built to be looked through
        if e[0] == 'op' and e[1] == '*' and all(g.plain(z, v) and not g.ours(z, v) for z in e[2:]): return f'meet({g.ref(e[2], v)}, {g.ref(e[3], v)})'
        if e[0] == 'op' and e[1] in '*-':
            x = g.new(); v2 = {**v, x: (t[1], f'(**{x})', f'(*{x})')} if not g.copy(g.res(t[1])) else {**v, x: (t[1], f'**{x}', f'*{x}')}
            c = ('op', 'in', ('id', x), e[3]); return f'{g.iter(e[2], v, t)}.filter(|{x}| {g.yes(c if e[1] == "*" else neg(c), v2)})'
        if e[0] == 'set' and not e[1]: return f'[].iter()'
        if e[0] == 'set': return f'[{", ".join(g.own_(x, v, t[1]) for x in e[1])}].iter()'
        return f'{rcv(g.ref(e, v, t))}.iter()'
    def new(g): g.fresh += 1; return f'x_{g.fresh}'
    # a condition
    def yes(g, e, v):
        e = g.inline(e); k = e[0]
        if k == 'id': return e[1] if e[1] in ('true', 'false') else v[e[1]][1] if e[1] in v else g.call0(e[1])
        if k == 'ap': return f'*{g.ref(e, v, BOOL)}'
        if k == 'un': return f'!({g.yes(e[2], v)})' if not (e[2][0] == 'un') else g.yes(e[2][2], v)
        if k == 'q':
            _, q, vs, b = e
            if q == 'forall': return f'!({g.yes(("q", "exists", vs, neg(b)), v)})'
            return g.search(vs, flat(b), v, lambda v2, rest: ' && '.join(g.yes(x, v2) for x in rest) or 'true')
        if k == 'app':
            f, a = e[1], e[2]
            if f == 'if': return f'(if {g.yes(a[0], v)} {{ {g.yes(a[1], v)} }} else {{ {g.yes(a[2], v)} }})'
            if f in g.rec: s, c, n = g.rec[f]; return f'matches!({g.ref(a[0], v)}, {s}::{rn(c)}{"(..)" if n else ""})'
            if f in g.proj: return f'*{g.ref2(e, v)}'
            if f in g.m.maps and not g.own: return f'{rn(f)}(w, {", ".join(g.ref(x, v, at) for x, at in zip(a, g.m.maps[f][1]))})'
            return f'w.{rn(f)}({", ".join(g.ref(x, v, at) for x, at in zip(a, (g.m.maps if g.own else g.w.maps)[f][1]))})'
        o, a, b = e[1:]
        if o in ('&&', '||'): return f'({g.yes(a, v)} {o} {g.yes(b, v)})'
        if o == '=>': return f'(!({g.yes(a, v)}) || {g.yes(b, v)})'
        if o == 'in':
            b = g.inline(b)
            if b[0] == 'op' and b[1] in '+-*':
                l, r = g.yes(('op', 'in', a, b[2]), v), g.yes(('op', 'in', a, b[3]), v)
                return f'({l} || {r})' if b[1] == '+' else f'({l} && {r})' if b[1] == '*' else f'({l} && !({r}))'
            if b[0] in ('set', 'list'): return '(' + (' || '.join(g.yes(('op', '==', a, x), v) for x in b[1]) or 'false') + ')'
            return f'{rcv(g.ref(b, v))}.contains({g.ref(a, v)})'
        t = g.wider(a, b, v)
        if t == WIDE: return f'({g.own_(a, v, t)} {o} {g.own_(b, v, t)})'
        if o in ('==', '!='):
            n = '!' if o == '!=' else ''
            for x, y in ((a, b), (b, a)):
                if y == ('set', []) and x[0] == 'op' and x[1] == '*' and all(g.plain(z, v) for z in x[2:]):
                    own = [g.ours(z, v) for z in x[2:]]     # the program's own type: looked up, not walked
                    if any(own): i = own.index(True); return f'{"" if n else "!"}{g.ref(x[3-i], v)}.iter().any(|x| {g.ref(x[2+i], v)}.contains(x))'.replace('&self', 'self')
                    return f'{n}apart({g.ref(x[2], v)}, {g.ref(x[3], v)})'
                if y in (('set', []), ('list', [])): return f'{n}{g.iter(x, v)}.next().is_none()' if g.isset(t) else f'{n}{rcv(g.ref(x, v))}.is_empty()'
            if t == BOOL: return f'({g.yes(a, v)} {o} {g.yes(b, v)})'
            return f'({g.own_(a, v)} {o} {g.own_(b, v)})' if t == NAT else f'({g.ref(a, v, t)} {o} {g.ref(b, v, t)})'
        if g.isset(t) and o == '<=' and (u := g.inline(b))[0] == 'op' and u[1] in '+-*':   # a union is not built to be looked in
            x = g.new(); v2 = {**v, x: (t[1], f'*{x}' if g.copy(g.res(t[1])) else f'(*{x})', x)}
            return f'{g.iter(a, v, t)}.all(|{x}| {g.yes(("op", "in", ("id", x), u), v2)})'
        if g.isset(t) and o == '<=': return f'{rcv(g.ref(a, v, t))}.is_subset({g.ref(b, v, t)})'
        return f'({g.own_(a, v)} {o} {g.own_(b, v)})' if t == NAT else f'({g.ref(a, v, t)} {o} {g.ref(b, v, t)})'
    def ref2(g, e, v):
        f, a = e[1], e[2]; s = g.of(a[0], v); s, c, i, _, n = [p for p in g.proj[f] if p[0] == s][0]
        ps = ', '.join('x' if j == i else '_' for j in range(len(g.con[c][1])))
        return f'(match {g.ref(a[0], v)} {{ {s}::{rn(c)}({ps}) => x{", _ => unreachable!()" if n > 1 else ""} }})'
    def call0(g, x): return f'w.{rn(x)}()' if x not in g.m.maps or g.world(x) else f'{rn(x)}(w)'
    def world(g, x): return not g.own and x in g.m.maps and not g.m.eqns.get(x) and x in g.w.eqns   # declared by the model, its equation the world's
    def bind(g, n, t, v): t = g.res(t); return {**v, n: (t, f'*{rn(n)}' if g.copy(t) else rn(n), rn(n))}
    def ours(g, e, v): return e[0] == 'id' and len(v[e[1]]) > 3 and v[e[1]][3] in g.w.sorts
    def plain(g, e, v): return e[0] == 'id' and e[1] in v or e[0] == 'app' and (e[1] in v or e[1] in g.proj and len(e[2]) == 1 and g.plain(e[2][0], v))   # a field of a value at hand is at hand
    # where a variable's values come from: a set it must be in, or a function that must hold something for it
    def source(g, vs, cs, v):
        left = {n for n, _ in vs}
        for n, t in vs:
            if g.res(t) == BOOL: return n, t, '[false, true].iter()', None
            for c in cs:
                c = g.inline(c)
                if c[0] == 'op' and c[1] == 'in' and c[2] == ('id', n) and not (free(c[3]) & left): return n, t, g.iter(c[3], v), c
                if c[0] == 'op' and c[1] == '==' and ('id', n) in (c[2], c[3]):
                    e = c[3] if c[2] == ('id', n) else c[2]
                    if not (free(e) & left): return n, t, f'[{g.own_(e, v, t)}].iter()', c
        for n, t in vs:
            for c in cs:
                c = g.inline(c); f = None
                if (it := counts.where(c, n, v)): return n, t, it, None
                if c[0] == 'op' and c[1] == 'in': f = c[3]
                if c[0] == 'op' and c[1] == '!=' and c[3] == ('set', []): f = c[2]
                while f and f[0] == 'op' and f[1] in '*-': f = f[2]
                if f and f[0] == 'app' and f[1] in v and f[2] == [('id', n)]: return n, t, f'{v[f[1]][1]}.keys()', None
        raise TypeError(f'nothing says where {[n for n, _ in vs]} come from in {cs}')
    def cs(g, es): return [y for x in es for y in (lambda i: g.cs(flat(i)) if i[0] == 'op' and i[1] == '&&' else [i])(g.inline(x))]
    def search(g, vs, es, v, then):
        es = g.cs(es); left = {n for n, _ in vs}
        if not vs: return then(v, es)
        known = [e for e in es if not free(e) & left]
        if known: return ' && '.join([g.yes(e, v) for e in known] + [g.search(vs, [e for e in es if e not in known], v, then)])
        for e in es:
            if e[0] == 'op' and e[1] == '||':
                a = flat(e, '||'); q = [x for x in a if not free(x) & left]; r = [x for x in a if free(x) & left]; o = [x for x in es if x is not e]
                if q and r:
                    q = q[0] if len(q) == 1 else ('op', '||', q[0], q[1]); r2 = r[0]
                    for x in r[1:]: r2 = ('op', '||', r2, x)
                    return f'(if {g.yes(q, v)} {{ {g.search(vs, o, v, then)} }} else {{ {g.search(vs, o + [r2], v, then)} }})'
        n, t, it, c = g.source(vs, es, v); v2 = g.bind(n, t, v); used = [c]
        if c:
            two = [x for x in es if x[0] == 'op' and x[1] == 'in' and x[2] == ('id', n) and g.plain(x[3], v) and not free(x[3]) & left]
            if len(two) > 1: it = f'meet({g.ref(two[0][3], v)}, {g.ref(two[1][3], v)})'; used = two[:2]
        if n in g.begin and it.startswith('meet('): it = f'from_meet({it[5:-1]}, &w.{rn(g.begin[n])}())'
        elif n in g.begin and it.endswith('.iter()'): it = f'from_({it[:-7]}, &w.{rn(g.begin[n])}())'
        return f'{it}.any(|{rn(n)}| {g.search([x for x in vs if x[0] != n], [e for e in es if not any(e is u for u in used)], v2, then)})'

    def sorts(g, mod):
        out = []
        for s, d in mod.sorts.items():
            if d[0] != 'struct': out.append(f'pub type {s} = {g.ty(s if s == WIDE else d)};'); continue
            cs = ', '.join(rn(c) + (f'({", ".join(g.ty(t) for _, t in fs)})' if fs else '') for c, fs, _ in d[1])
            out.append(f'#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]\npub enum {s} {{ {cs} }}')
            if g.own and not d[1][0][1]: out.append(f'impl Default for {s} {{ fn default() -> Self {{ {s}::{rn(d[1][0][0])} }} }}')   # the walk: the first is the one of nothing
        return out
    def fns(g, mod, method):
        out = []
        for f, t in ({**{f: g.w.maps[f] for f in mod.eqns if f not in mod.maps and f in g.w.maps}, **mod.maps} if method else mod.maps).items():   # the walk's world: a map the model declares and the world gives
            if f not in mod.eqns: continue
            if not method and f in stepin.maps(g): out.append(stepin.fn(g, f))
            ats, rt = ([], t) if t[0] != 'fun' else (t[1], t[2]); q = mod.eqns[f]
            if not method and f not in g.asked and len(q) == 1 and q[0][1] is None and all(a[0] == 'id' for a in q[0][0]) and f not in free(q[0][2]): continue
            pt = lambda a: f'&[{g.ty(g.res(a)[1])}]' if g.islist(g.res(a)) else f'&{g.ty(a)}'
            if not method and g.fold(f): continue
            if not method and (l := g.gather(f, ats, rt, pt) or inplace.scan(g, f, ats, rt, pt)): out.append(l); continue
            b = []
            for ps, c, r, vt in q:
                v, pre, n = {}, [], 0
                for i, (p, a) in enumerate(zip(ps, ats)):
                    if p[0] == 'id' and p[1] in vt: v = g.bind(p[1], a, v); pre.append(f'let {rn(p[1])} = a{i};')
                    elif p == ('list', []): pre.append(f'if a{i}.is_empty() {{'); n += 1
                    elif p[0] == 'op' and p[1] == '|>':
                        pre.append(f'if let [{rn(p[2][1])}, {rn(p[3][1])} @ ..] = a{i} {{'); n += 1
                        v = g.bind(p[2][1], g.res(a)[1], v); v = g.bind(p[3][1], a, v)
                    elif p[0] == 'app' and p[1] in g.con:
                        s, fs = g.con[p[1]]; pre.append(f'if let {s}::{rn(p[1])}({", ".join(rn(x[1]) for x in p[2])}) = a{i} {{'); n += 1
                        for x, (_, ft) in zip(p[2], fs): v = g.bind(x[1], ft, v)
                    else: pre.append(f'if *a{i} == {g.own_(p, v, a)} {{'); n += 1
                if c: pre.append(f'if {g.yes(c, v)} {{'); n += 1
                b.append(f'        {" ".join(pre)} return {g.own_(r, v, rt)}; {"}" * n}')
            sg = ', '.join(f'a{i}: {pt(a)}' for i, a in enumerate(ats))
            last = b[-1].rstrip().endswith(';')
            out.append(f'    pub fn {rn(f)}({"&self" if method else "w: &World"}{", " if sg else ""}{sg}) -> {g.ty(rt)} {{\n' + ('        let w = self;\n' if method else '') + '\n'.join(b) + ('' if last else '\n        unreachable!()') + '\n    }')
        return out
    # a map that gathers something from each element of a list: f(.., []) = empty, f(.., x |> l) = E ++ f(.., l), or +
    def gather(g, f, ats, rt, pt):
        q = g.m.eqns.get(f, [])
        if len(q) != 2 or q[0][1] or q[1][1]: return None
        i = [k for k, p in enumerate(q[1][0]) if p[0] == 'op' and p[1] == '|>']; R = q[1][2]
        if len(i) != 1 or q[0][0][i[0]] != ('list', []) or q[0][2] not in (('list', []), ('set', [])) or R[0] != 'op' or R[1] not in ('++', '+'): return None
        i = i[0]; ps = q[1][0]; x, l = ps[i][2][1], ps[i][3][1]
        if R[3][:2] != ('app', f) or R[3][2][i] != ('id', l) or any(p[0] != 'id' for k, p in enumerate(ps) if k != i): return None
        mv = [k for k in range(len(ps)) if k != i and R[3][2][k] != ps[k]]
        if len(mv) > 1: return None
        v = {}
        for k, (p, a) in enumerate(zip(ps, ats)): v = g.bind(x, g.res(a)[1], v) if k == i else g.bind(p[1], a, v)
        def put(e):
            e = g.inline(e)
            if e in (('list', []), ('set', [])): return ''
            if e[0] == 'op' and e[1] in ('++', '+'): return put(e[2]) + ' ' + put(e[3])
            if e[0] == 'app' and e[1] == 'if': return f'if {g.yes(e[2][0], v)} {{ {put(e[2][1])} }} else {{ {put(e[2][2])} }}'
            if e[0] == 'list': return ' '.join(f'got.push({g.own_(y, v, g.res(rt)[1])});' for y in e[1])
            return f'got.extend({g.iter(e, v, g.res(rt))}.cloned());' if g.isset(g.res(rt)) else f'got.extend({g.own_(e, v, rt)});'
        sg = ', '.join(f'{rn(p[1]) if k != i else "l"}: {pt(a)}' for k, (p, a) in enumerate(zip(ps, ats)))
        own, go = '', ''
        if mv: z = rn(ps[mv[0]][1]); own = f'let mut at = {z}.clone(); '; go = f' let next = {g.own_(R[3][2][mv[0]], v, ats[mv[0]])}; at = next;'
        into = f'let {rn(ps[mv[0]][1])} = &at; ' if mv else ''
        return f'    pub fn {rn(f)}(w: &World, {sg}) -> {g.ty(rt)} {{\n        {own}let mut got = {"BTreeSet" if g.isset(g.res(rt)) else "Vec"}::new(); for {rn(x)} in l {{ {into}{put(R[2])}{go} }} got\n    }}'
    # a map that goes through a list changing a function at some elements: f(h, .., []) = h, f(h, .., x |> l) = f(if(C, h[x -> E], h), .., l).
    # Over a list of everything it is done in place, at the elements C names: its variables, C and E
    def fold(g, f):
        q = g.m.eqns.get(f, [])
        if len(q) != 2 or q[0][1] or q[1][1] or not q[1][0] or q[0][0][-1] != ('list', []) or q[1][0][-1][:2] != ('op', '|>'): return None
        ps = q[1][0]; x, l = ps[-1][2][1], ps[-1][3][1]; R = q[1][2]
        if q[0][2] != q[0][0][0] or R[0] != 'app' or R[1] != f or R[2][1:] != ps[1:-1] + [('id', l)]: return None
        h = ps[0]; e = R[2][0]; c = []
        if e[0] == 'app' and e[1] == 'if' and e[2][2] == h: c = flat(e[2][0]); e = e[2][1]
        if e[0] != 'upd' or e[1] != h or e[2] != ('id', x) or e[3][0] != 'op' or e[3][1] not in '+-' or e[3][2] != ('app', h[1], [('id', x)]): return None
        return [p[1] for p in ps[:-1]], x, c, e[3][1], e[3][3]
    # how a value of the process changes, as steps done in place: (worked out before, done after); None when it is made anew
    def change(g, k, e, v, guard, now, late):
        if k in getattr(g, 'qs', ()): return queues.change(g, k, e, v, guard, now, late)
        tk = v[k][0]; p = v[k][1]; me = ('id', k)
        if e == me: return True
        if (c := inplace.change(g, k, e, v, guard, now, late)) is not None: return c
        def let(x): now.append(f'let n{len(now)} = {x};'); return f'n{len(now)-1}'
        when = lambda x, none: f'if {guard} {{ {x} }} else {{ {none} }}' if guard else x
        if e[0] == 'app' and e[1] == 'if' and len(e[2]) == 3:
            c = g.yes(e[2][0], v); a, b = e[2][1], e[2][2]; n = (len(now), len(late))
            if g.change(k, a, v, f'{guard} && {c}' if guard else c, now, late) and g.change(k, b, v, f'{guard} && !({c})' if guard else f'!({c})', now, late): return True
            del now[n[0]:], late[n[1]:]; return False
        if e[0] == 'op' and e[1] in '+-' and g.isset(tk):
            if not g.change(k, e[2], v, guard, now, late): return False   # e[3] speaks of the value before: worked out before
            n = let(when(f'{g.iter(e[3], v, tk)}.cloned().collect::<Vec<_>>()', 'vec![]'))
            late.append(f'for y in {n} {{ {p}.{"insert(y)" if e[1] == "+" else "remove(&y)"}; }}'); return True
        if e[0] == 'upd':
            if not g.change(k, e[1], v, guard, now, late): return False
            s = e[3]; at = g.own_(e[2], v, tk[1][0])
            if s[0] == 'op' and s[1] in '+-' and s[2] == ('app', k, [e[2]]) and g.isset(g.res(tk[2])):
                n = let(when(f'({at}, {g.iter(s[3], v, g.res(tk[2]))}.cloned().collect::<Vec<_>>())', f'({at}, vec![])'))
                late.append(f'for y in {n}.1 {{ {p}.{"add" if s[1] == "+" else "cut"}({n}.0.clone(), y); }}' if s[1] == '+' else f'for y in {n}.1 {{ {p}.cut(&{n}.0, &y); }}'); return True
            if e[1] != me and k in free(s): return False
            n = let(when(f'Some(({at}, {g.own_(s, v, tk[2])}))', 'None')); late.append(f'if let Some((x, y)) = {n} {{ {p}.put(x, y); }}'); return True
        if e[0] == 'app' and e[1] in g.m.maps and (f := g.fold(e[1])):
            if not g.change(k, e[2][0], v, guard, now, late): return False
            ps, x, c, o, s = f; z = g.new(); sb = {**dict(zip(ps, e[2])), ps[0]: me, x: ('id', z)}; c, s = subst(c, sb), subst(s, sb); T = tk[1][0]
            it, u = (f'{p}.keys()', None) if o == '-' and not c else g.source([(z, T)], g.cs(c), v)[2:]
            v2 = g.bind(z, T, v); c = ' && '.join(g.yes(y, v2) for y in g.cs(c) if y is not u and y != u) or 'true'
            n = let(when(f'{{ let mut got = vec![]; for {z} in {it} {{ if {c} {{ for y in {g.iter(s, v2, g.res(tk[2]))} {{ got.push(({z}.clone(), y.clone())); }} }} }} got }}', 'vec![]'))
            late.append(f'for (x, y) in {n} {{ {p}.{"add(x, y)" if o == "+" else "cut(&x, &y)"}; }}'); return True
        if (c := stepin.call(g, k, e, v, guard, now, late)) is not None: return c
        if (r := g.pick(e)) is not None: return g.change(k, r, v, guard, now, late)
        # the struct made again from its own fields: each field changed where it is (stepin.py)
        if (c := stepin.struct(g, k, e, v, guard, now, late)) is not None: return c
        return False
    # a map called on terms that say which of its equations holds (a constructor where it matches one): that equation's right side
    def pick(g, e):
        if e[0] != 'app' or e[1] not in g.m.maps or e[1] in g.changes or not g.m.eqns.get(e[1]): return None
        for ps, c, r, vt in g.m.eqns[e[1]]:
            s = {}
            def match(p, x):
                if p[0] == 'id' and p[1] in vt: s[p[1]] = x; return True
                if p[0] in ('id', 'app') and p[1] in g.con:
                    if x[0] not in ('id', 'app') or x[1] not in g.con: raise LookupError
                    return p[1] == x[1] and all(match(a, b) for a, b in zip(p[2], x[2])) if p[0] == 'app' else p == x
                raise LookupError
            try:
                if len(ps) == len(e[2]) and all(match(p, x) for p, x in zip(ps, e[2])): return None if c else subst(r, s)
            except LookupError: return None
        return None
    def norm(g, e):
        while (r := g.pick(e)) is not None: e = r
        return g.inline(e)
    # what follows an action: the actions still to be said, then the process again
    def emit(g, b, v, ctx=None):
        """What a step says and nothing more: actions, choices, helper processes; ctx: the helper being written (name,
        label, parameters), whose own call goes round its loop again and whose end (tau, or nothing left) leaves it."""
        if b[0] == 'if': return f'if {g.yes(b[1], v)} {{ {g.emit(b[2], v, ctx)} }} else {{ {g.emit(b[3], v, ctx) if b[3] else ""} }}'
        if b[0] == 'seq': return g.emit(b[1], v, None if ctx is None else (*ctx[:3], False)) + ' ' + g.emit(b[2], v, ctx)
        if b[0] == 'sum':
            vs, c, inner = b[1], [], b[2]
            if inner[0] == 'if' and inner[3] is None: c, inner = flat(inner[1]), inner[2]
            f = g.new(); names = [n for n, _ in vs]
            got = g.search(vs, c, v, lambda v3, r: '(' + ' && '.join([g.yes(x, v3) for x in r] + [f'{{ {f} = Some(({", ".join(g.own_(("id", n), v3, t) for n, t in vs)},)); true }}']) + ')')
            v2 = dict(v)
            for n, t in vs: v2[n] = (g.res(t), rn(n), f'&{rn(n)}' if not g.islist(g.res(t)) else f'&{rn(n)}[..]')
            leave = f'break \'{ctx[1]};' if ctx else ''
            return f'let mut {f} = None; if !({got}) {{ {leave} }} if let Some(({", ".join(rn(n) for n in names)},)) = {f} {{ {g.emit(inner, v2, ctx)} }}'
        if b[0] == 'act':
            if b[1] == 'tau': return g.emit(b[3], v, ctx)
            if b[1] in g.m.procs: return g.helper(b[1], [(None, x) for x in b[2]], v) + ' ' + g.emit(b[3], v, ctx)
            return f'self._then.push_back({g.mk(b[1], b[2], v)}); ' + g.emit(b[3], v, ctx)
        n, a = b[1], b[2]
        end = f'break \'{ctx[1]};' if ctx and (len(ctx) < 4 or ctx[3]) else ''
        if n == 'tau': return end
        if ctx and n == ctx[0]:
            ps = ctx[2]; a = [(k or ps[i][0], e) for i, (k, e) in enumerate(a)]; t = dict(ps)
            now = [f'let n{i} = {g.own_(e, v, t[k])};' for i, (k, e) in enumerate(a)]
            return ' '.join(now + [f'{rn(k)} = n{i};' for i, (k, _) in enumerate(a)]) + f' continue \'{ctx[1]};'
        if n in g.m.procs: return g.helper(n, a, v) + ' ' + end
        if n in g.m.acts: return f'self._then.push_back({g.mk(n, [x for _, x in a], v)}); ' + end      # an action last: said, and the step is over
        raise TypeError(f'{n}: a step ends in a process the program cannot follow')
    def helper(g, n, a, v):
        """A helper process called with these arguments: its parameters are locals, its body a loop round its own call."""
        q, ss = g.m.procs[n]; lab = f'h{g.new()[2:]}'; t = dict(q)
        a = [(k or q[i][0], e) for i, (k, e) in enumerate(a)]
        lets = [f'let mut {rn(k)}: {g.ty(t[k])} = {g.own_(e, v, t[k])};' for k, e in a]
        v2 = dict(v)
        for k, _ in a: v2[k] = (g.res(t[k]), rn(k), f'&{rn(k)}' if not g.islist(g.res(t[k])) else f'&{rn(k)}[..]')
        b = ss[0]
        for x in ss[1:]: b = ('alt', b, x)
        assert len(ss) == 1, f'{n}: a helper process is one summand (a choice inside it is written with <>)'
        return '{ ' + ' '.join(lets) + f" #[allow(unused_assignments, unused_mut)] '{lab}: loop {{ {g.emit(b, v2, (n, lab, q))} break '{lab}; }} }}"
    def after(g, b, v, ps, me):
        if b[0] == 'seq': return g.emit(b[1], v) + ' ' + g.after(b[2], v, ps, me)
        if b[0] == 'act' and b[1] == 'tau': return g.after(b[3], v, ps, me)
        if b[0] == 'act' and b[1] in g.m.procs and (r := stepin.split(g, b, v, ps, me)) is not None: return r
        if b[0] == 'act' and b[1] in g.m.procs: return g.helper(b[1], [(None, x) for x in b[2]], v) + ' ' + g.after(b[3], v, ps, me)
        if b[0] == 'if': return f'if {g.yes(b[1], v)} {{ {g.after(b[2], v, ps, me)} }} else {{ {g.after(b[3], v, ps, me) if b[3] else "self._over = true;"} }}'
        if b[0] == 'act': return f'self._then.push_back({g.mk(b[1], b[2], v)}); {g.after(b[3], v, ps, me)}'
        n, a = b[1], b[2]
        if n == 'delta': return 'self._over = true;'
        if n != me and n in g.m.procs and any(x[0] in ('sum', 'seq') or x[0] == 'call' and x[1] == n for x in [g.m.procs[n][1][0]]): return g.helper(n, a, v)
        if n != me:
            q, ss = g.m.procs[n]; assert len(ss) == 1; s = {p: x for (p, _), (_, x) in zip(q, a)}
            return g.after(subst(ss[0], s), v, ps, me)
        a = [(k or ps[i][0], e) for i, (k, e) in enumerate(a)]; t = dict(ps); late, now = [], []
        for k, e in a:
            n = (len(now), len(late))
            if g.change(k, e, v, None, now, late): continue
            del now[n[0]:], late[n[1]:]
            now.append(f'let n{len(now)} = {g.own_(e, v, t[k])};'); late.append(f'self.{rn(k)} = n{len(now)-1};')
        return ' '.join(now + late)
    def mk(g, n, a, v): return f'Act::{rn(n)}' + (f'({", ".join(g.own_(x, v, t) for x, t in zip(a, g.args(g.m.acts[n])))})' if a else '')
    def summands(g, me):
        for s in g.m.procs[me][1]:
            vs, c = [], []
            while s[0] in ('sum', 'if') and (s[0] == 'sum' or s[3] is None):
                if s[0] == 'sum': vs += s[1]; s = s[2]
                else: c += flat(s[1]); s = s[2]
            yield vs, c, s
    def proc(g, me, out):
        ps = g.m.procs[me][0]; v = {}; g.qs = queues.of(g, me)
        for n, t in ps: v[n] = (g.res(t), f'self.{rn(n)}', f'&self.{rn(n)}' if not g.islist(g.res(t)) or n in g.qs else f'&self.{rn(n)}[..]', *([t] if isinstance(t, str) else []))
        f = ', '.join(f'pub {rn(n)}: {queues.ty(g, t) if n in g.qs else g.ty(t)}' for n, t in ps)
        step, can, vis = {}, {}, []
        for vs, c, s in g.summands(me):
            n, a, rest = s[1], s[2], s[3]; ats = g.args(g.m.acts[n]); v2 = dict(v); pre, k, left = [], 0, dict(vs); eq = []
            for i, (x, t) in enumerate(zip(a, ats)):
                if x[0] == 'id' and x[1] in left: v2 = g.bind(x[1], left.pop(x[1]), v2); pre.append(f'let {rn(x[1])} = a{i};')
                elif x[0] == 'app' and x[1] in g.con and any(y[0] == 'id' and y[1] in left for y in x[2]):
                    so, fs = g.con[x[1]]; many = len((g.m.sorts.get(so) or g.w.sorts[so])[1]) > 1; names = []
                    for y, (_, ft) in zip(x[2], fs):
                        if y[0] == 'id' and y[1] in left: left.pop(y[1]); v2 = g.bind(y[1], ft, v2); names.append(rn(y[1]))
                        else: z = g.new(); v2 = g.bind(z, ft, v2); names.append(z); eq.append(('op', '==', ('id', z), y))
                    pre.append(f'if let {so}::{rn(x[1])}({", ".join(names)}) = a{i} {{' if many else f'let {so}::{rn(x[1])}({", ".join(names)}) = a{i};'); k += many
                else: z = f'b{i}'; v2 = g.bind(z, t, v2); pre.append(f'let {z} = a{i};'); eq.append(('op', '==', ('id', z), x))
            if left: raise TypeError(f'{me}: {n} does not say {list(left)}')
            cond = ' && '.join(g.yes(x, v2) for x in c + eq) or 'true'
            can.setdefault(n, []).append(f'                {" ".join(pre)} if {cond} {{ return true; }} {"}" * k}')
            step.setdefault(n, []).append(f'                {" ".join(pre)} if {cond} {{ {g.after(rest, v2, ps, me)} return true; }} {"}" * k}')
            if n in out: vis.append(f'        if {g.search(vs, c, v, lambda v3, r: " && ".join([g.yes(x, v3) for x in r] + [f"f({g.mk(n, a, v3)})"]))} {{ return; }}')
        arm = lambda all_: '\n'.join(f'            Act::{rn(n)}{"(" + ", ".join(f"a{i}" for i in range(len(g.args(g.m.acts[n])))) + ")" if g.args(g.m.acts[n]) else ""} => {{\n' + '\n'.join(b) + '\n            }' for n, b in all_.items())
        new = ', '.join(f'{rn(n)}: {g.ty(t)}' for n, t in ps); R = f'''
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct {me} {{ {f}{", " if f else ""}_then: VecDeque<Act>, _over: bool }}
impl {me} {{
    pub fn new({new}) -> Self {{ {me} {{ {", ".join(rn(n) + (f': {rn(n)}.into()' if n in g.qs else '') for n, _ in ps)}{", " if ps else ""}_then: VecDeque::new(), _over: false }} }}
    /// What happened, or what was said: false when it cannot be now.
    pub fn step(&mut self, w: &World, a: &Act) -> bool {{
        if self._over {{ return false; }}
        if let Some(x) = self._then.front() {{ if x != a {{ return false; }} self._then.pop_front(); return true; }}
        match a {{
{arm(step)}
            #[allow(unreachable_patterns)]
            _ => {{}}
        }}
        false
    }}
    /// Whether it can be now: nothing changes.
    pub fn can(&self, w: &World, a: &Act) -> bool {{
        if self._over {{ return false; }}
        if let Some(x) = self._then.front() {{ return x == a; }}
        match a {{
{arm(can)}
            #[allow(unreachable_patterns)]
            _ => {{}}
        }}
        false
    }}
    /// Each thing it may say now, in the specification's order, until `f` takes one.
    pub fn may(&self, w: &World, f: &mut dyn FnMut(Act) -> bool) {{
        if let Some(x) = self._then.front() {{ f(x.clone()); return; }}
        if self._over {{ return; }}
{chr(10).join(vis)}
    }}
    /// Whether it must speak before it hears anything else.
    pub fn owes(&self) -> bool {{ !self._then.is_empty() }}
    /// The next thing it says, done.
    pub fn say(&mut self, w: &World) -> Option<Act> {{
        let mut x = None; self.may(w, &mut |a| {{ x = Some(a); true }});
        if let Some(a) = &x {{ self.step(w, a); }}
        x
    }}
    /// What happened, and all it then says, in order: for a machine the program steps itself.
    pub fn hear(&mut self, w: &World, a: Act) -> Vec<Act> {{
        let taken = self.step(w, &a); debug_assert!(taken, "refused {{a:?}}");
        std::iter::from_fn(|| self.say(w)).collect()
    }}
}}'''
        return R
    # a function's value where nothing was put: a model struct's Default is the body of a constant lambda giving it
    # (`lambda r: Rec . fresh`, in an equation or in faces.txt's open line), so a map of it is a Val. Two different are refused.
    def defaults(g):
        found = {}
        def walk(e):
            if isinstance(e, list):
                for x in e: walk(x)
            elif isinstance(e, tuple) and e:
                if e[0] == 'lam' and not (free(e[2]) & {n for n, _ in e[1]}):
                    t = g.of(e[2], {})
                    if isinstance(t, str) and t in g.m.sorts and g.m.sorts[t][0] == 'struct':
                        if found.get(t, e[2]) != e[2]: raise SystemExit(f'small: two defaults of {t}: {found[t]} and {e[2]}')
                        found[t] = e[2]
                for x in e[1:]: walk(x)
        for q in g.m.eqns.values():
            for _, _, r, _ in q: walk(r)
        walk(getattr(g, 'opens', []))
        g.found = found
        if g.own: return []
        return [f'impl Default for {t} {{ fn default() -> Self {{ let w = &World::default(); {g.own_(b, {}, t)} }} }}' for t, b in found.items()]
    def module(g, name, faces):
        acts = ', '.join(rn(n) + (f'({", ".join(g.ty(t) for t in g.args(ty))})' if ty else '') for n, ty in g.m.acts.items())
        use = [s for s in g.w.sorts if s not in g.m.sorts]
        used = {p for p, o in faces.items()}
        return '\n'.join([f'// {name}: written by small.py from its model. Do not edit.', '#![allow(unused, non_camel_case_types, non_snake_case, clippy::all)]',
            'use std::collections::{BTreeMap, BTreeSet, VecDeque};', 'use super::fun::*;', f'use super::world::{name}::{{World{"".join(", " + s for s in use)}}};',
            *g.sorts(g.m), *g.defaults(), f'#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]\npub enum Act {{ {acts} }}', *[x.replace('    pub fn', 'pub fn', 1) for x in g.fns(g.m, False)],
            *[g.proc(p, faces[p]) for p in g.m.order if p in used]]) + '\n'

FUN = '''// The few pieces every module uses: written by small.py. Do not edit.
#![allow(unused)]
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
/// A function that gives a set, empty but where something was put.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Fun<K: Ord, V: Ord> { m: BTreeMap<K, BTreeSet<V>>, none: BTreeSet<V> }
impl<K: Ord + Clone, V: Ord + Clone> Fun<K, V> {
    pub fn new() -> Self { Fun { m: BTreeMap::new(), none: BTreeSet::new() } }
    pub fn at<Q: std::borrow::Borrow<K>>(&self, k: Q) -> &BTreeSet<V> { self.m.get(k.borrow()).unwrap_or(&self.none) }
    pub fn keys(&self) -> impl Iterator<Item = &K> { self.m.keys() }
    pub fn put(&mut self, k: K, s: BTreeSet<V>) { if s.is_empty() { self.m.remove(&k); } else { self.m.insert(k, s); } }
    pub fn add(&mut self, k: K, x: V) { self.m.entry(k).or_default().insert(x); }
    pub fn cut(&mut self, k: &K, x: &V) { if let Some(s) = self.m.get_mut(k) { s.remove(x); if s.is_empty() { self.m.remove(k); } } }
    pub fn set(mut self, k: K, s: BTreeSet<V>) -> Self { self.put(k, s); self }
}
impl<K: Ord + Clone, V: Ord + Clone> Default for Fun<K, V> { fn default() -> Self { Self::new() } }
/// A function that gives a value, the value's default but where something was put.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Val<K: Ord, V> { m: BTreeMap<K, V>, none: V }
impl<K: Ord + Clone, V: Clone + Default + PartialEq> Val<K, V> {
    pub fn new() -> Self { Val { m: BTreeMap::new(), none: V::default() } }
    pub fn with(none: V) -> Self { Val { m: BTreeMap::new(), none } }
    pub fn at(&self, k: &K) -> &V { self.m.get(k).unwrap_or(&self.none) }
    pub fn keys(&self) -> impl Iterator<Item = &K> { self.m.keys() }
    pub fn put(&mut self, k: K, x: V) { if x == self.none { self.m.remove(&k); } else { self.m.insert(k, x); } }
    pub fn set(mut self, k: K, x: V) -> Self { self.put(k, x); self }
}
impl<K: Ord + Clone, V: Clone + Default + PartialEq> Default for Val<K, V> { fn default() -> Self { Self::new() } }
/// Nothing in both; what is in both, looking from the smaller.
pub fn apart<T: Ord>(a: &BTreeSet<T>, b: &BTreeSet<T>) -> bool { let (a, b) = if a.len() < b.len() { (a, b) } else { (b, a) }; !a.iter().any(|x| b.contains(x)) }
pub fn meet<'a, T: Ord>(a: &'a BTreeSet<T>, b: &'a BTreeSet<T>) -> impl Iterator<Item = &'a T> { let (a, b) = if a.len() < b.len() { (a, b) } else { (b, a) }; a.iter().filter(move |x| b.contains(*x)) }
/// From `x` on, then those before it.
pub fn from_<'a, T: Ord>(s: &'a BTreeSet<T>, x: &T) -> impl Iterator<Item = &'a T> { s.range(x..).chain(s.range(..x)) }
pub fn from_meet<'a, T: Ord>(a: &'a BTreeSet<T>, b: &'a BTreeSet<T>, x: &T) -> impl Iterator<Item = &'a T> { let (a, b) = if a.len() < b.len() { (a, b) } else { (b, a) }; from_(a, x).filter(move |y| b.contains(*y)) }
pub fn cons<T: Clone>(x: T, l: &[T]) -> Vec<T> { let mut r = vec![x]; r.extend_from_slice(l); r }
pub fn snoc<T: Clone>(l: &[T], x: T) -> Vec<T> { let mut r = l.to_vec(); r.push(x); r }
''' + open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib.rs')).read() + open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'queue.rs')).read() + open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'peaks.rs')).read() + open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ordered.rs')).read()

# ---- the walk: a program that visits every state the generated machine can reach in a finite world
def walk(d, world, name, start):
    """start: (process, its first values as written in the model). Gives the world's module and the walking program."""
    m, w = load(d, world); g = Gen(m, w); g.begin, g.changes = begins(d+'/faces.txt'), inplace.names(d+'/faces.txt'); some = {k: w.eqns.pop(k) for k in list(w.eqns) if k.startswith('some_')}; gw = Gen(w, m, True); fc = faces(d+'/faces.txt')
    ws = '\n'.join(['#![allow(unused, non_camel_case_types, non_snake_case, clippy::all)]', 'use std::collections::{BTreeMap, BTreeSet};', f'use super::super::{{fun::*, {name}::*}};',
        *gw.sorts(w), '#[derive(Clone, Debug, Default, PartialEq)]\npub struct World;', 'impl World {', *gw.fns(w, True), *inplace.own(g, w), '}'])
    done, out = set(), []
    def show(t):
        t = g.res(t); n = re.sub(r'\W+', '_', g.ty(t))
        if n in done: return n
        done.add(n); R = g.ty(t)
        if t == BOOL: out.append(f'fn all_{n}() -> Vec<bool> {{ vec![false, true] }} fn show_{n}(x: &bool) -> String {{ x.to_string() }}')
        elif t in (NAT, 'Pos', WIDE): out.append(f'fn all_{n}() -> Vec<{R}> {{ (0..6).collect() }} fn show_{n}(x: &{R}) -> String {{ x.to_string() }}')
        elif isinstance(t, str):
            cs = (m.sorts.get(t) or w.sorts[t])[1]; al, sh = [], []
            for c, fs, _ in cs:
                ks = [show(f) for _, f in fs]; xs = [f'y{i}' for i in range(len(fs))]
                al.append(''.join(f'for {x} in all_{k}() {{ ' for x, k in zip(xs, ks)) + f'r.push({t}::{rn(c)}' + (f'({", ".join(x + ".clone()" for x in xs)})' if xs else '') + ');' + ' }' * len(xs))
                sh.append(f'{t}::{rn(c)}' + (f'({", ".join(xs)}) => format!("{c}({", ".join(["{}"] * len(xs))})", {", ".join(f"show_{k}({x})" for x, k in zip(xs, ks))})' if xs else f' => "{c}".to_string()'))
            out.append(f'fn all_{n}() -> Vec<{R}> {{ let mut r = vec![]; {" ".join(al)} r }} fn show_{n}(x: &{R}) -> String {{ match x {{ {", ".join(sh)} }} }}')
        elif t[0] == 'FSet':
            k = show(t[1]); out.append(f'fn all_{n}() -> Vec<{R}> {{ let a = all_{k}(); (0..1usize << a.len()).map(|b| a.iter().enumerate().filter(|(i, _)| b >> i & 1 == 1).map(|(_, x)| x.clone()).collect()).collect() }} fn show_{n}(x: &{R}) -> String {{ format!("{{{{{{}}}}}}", x.iter().map(|y| show_{k}(y)).collect::<Vec<_>>().join(", ")) }}')
        elif t[0] == 'List':
            k = show(t[1]); out.append(f'fn all_{n}() -> Vec<{R}> {{ unimplemented!() }} fn show_{n}(x: &{R}) -> String {{ format!("[{{}}]", x.iter().map(|y| show_{k}(y)).collect::<Vec<_>>().join(", ")) }}')
        else: raise TypeError(f'walk: {t}')
        return n
    proc, vals = start; t = Toks(vals + ')'); vs = seqto(t, ')'); pars = m.procs[proc][0]
    cut = f'if !s.owes() && !w.bound_{proc}(&s.{rn(pars[-1][0])}) {{ continue; }} ' if f'bound_{proc}' in w.maps else ''      # the state: the last parameter (a family's member takes its key first)   # the world's bound: a state of the process outside it is not left (check_small.py)
    init = ', '.join(g.own_(e, {}, ty) for e, (_, ty) in zip(vs, pars)); go, sa = [], []
    seen, todo, words = set(), [proc], set()        # the process and every helper it calls (a Say that says its outputs): their actions are all tried
    while todo:
        p = todo.pop()
        if p in seen: continue
        seen.add(p); ws_ = set(re.findall(r'\w+', ' '.join(str(b) for b in m.procs[p][1]))); words |= ws_; todo += [q for q in ws_ & set(m.procs) if q not in seen]
    mine = words & set(m.acts)
    for a in sorted(mine):
        ks = [show(x) for x in g.args(m.acts[a])]; xs = [f'y{i}' for i in range(len(ks))]
        if f'some_{a}' in some and a in fc[proc]: go.append(f'for a in said.iter() {{ if matches!(a, Act::{rn(a)}(..)) {{ try_(a.clone(), true); }} }}')
        elif f'some_{a}' in some and len(ks) > 1 and len(pars) >= len(ks) and [str(x) for _, x in pars[:len(ks) - 1]] == [str(x) for x in g.args(m.acts[a])[:len(ks) - 1]] and str(w.maps[f'some_{a}']) == str(('List', g.args(m.acts[a])[-1])):
            # a family's member hears what carries its key first: its own key (the process's first parameters), then each of the world's some_<a>
            kv = ''.join(f's.{rn(p)}.clone(), ' for p, _ in pars[:len(ks) - 1])
            go.append(f'for y0 in {g.own_(some[f"some_{a}"][0][2], {}, ("List", g.args(m.acts[a])[-1]))} {{ try_(Act::{rn(a)}({kv}y0.clone()), {str(a in fc[proc]).lower()}); }}')
        elif f'some_{a}' in some and len(ks) > 1:              # several values: each number among the world's some_<a>, the rest all
            sv = g.own_(some[f"some_{a}"][0][2], {}, ("List", NAT))
            def src(k, s_):                                   # a number or a list: among some_<a>; the rest: all
                if s_ == NAT: return sv                        # the model's sort (k is the Rust type shown: u64)
                if isinstance(s_, tuple) and s_[0] == 'List': return g.own_(some[f"some_{a}"][0][2], {}, ("List", s_))
                return f"all_{k}()"
            go.append(''.join(f'for {x} in {src(k, s_)} {{ ' for x, k, s_ in zip(xs, ks, g.args(m.acts[a]))) + f'try_(Act::{rn(a)}({", ".join(x + ".clone()" for x in xs)}), {str(a in fc[proc]).lower()});' + ' }' * len(xs))
        elif f'some_{a}' in some: go.append(f'for y0 in {g.own_(some[f"some_{a}"][0][2], {}, ("List", m.acts[a]))} {{ try_(Act::{rn(a)}(y0.clone()), {str(a in fc[proc]).lower()}); }}')      # too many to try: some
        else: go.append(''.join(f'for {x} in all_{k}() {{ ' for x, k in zip(xs, ks)) + f'try_(Act::{rn(a)}' + (f'({", ".join(x + ".clone()" for x in xs)})' if xs else '') + f', {str(a in fc[proc]).lower()});' + ' }' * len(xs))
        sa.append(f'Act::{rn(a)}' + (f'({", ".join(xs)}) => format!("{a}({", ".join(["{}"] * len(xs))})", {", ".join(f"show_{k}({x})" for x, k in zip(xs, ks))})' if xs else f' => "{a}".to_string()'))
    return ws, f"""#![allow(unused, non_camel_case_types, non_snake_case, clippy::all)]
use std::collections::{{BTreeMap, BTreeSet, VecDeque, HashMap, HashSet}}; use super::{{fun::*, {name}::*, world::{name}::*}};
{chr(10).join(out)}
fn show(a: &Act) -> String {{ match a {{ {", ".join(sa)}, _ => unreachable!() }} }}
pub fn main() {{
    let w = World; let w = &w; let s0 = {proc}::new({init}); let mut ids = BTreeMap::new(); ids.insert(s0.clone(), 0usize);
    let mut todo = VecDeque::from([s0]); let mut lines = vec![];
    while let Some(s) = todo.pop_front() {{
        let from = ids[&s]; {cut}let mut said = BTreeSet::new(); s.may(w, &mut |a| {{ said.insert(a); false }});
        let mut can = BTreeSet::new();
        let mut try_ = |a: Act, says: bool| {{ let mut n = s.clone(); if n.step(w, &a) {{
            if says {{ can.insert(a.clone()); }}
            let k = ids.len(); let to = *ids.entry(n.clone()).or_insert(k); if to == k {{ todo.push_back(n); }}
            lines.push(format!("({{from}},\\"{{}}\\",{{to}})", show(&a))); }} }};
        {chr(10).join(go)}
        assert!(said == can, "what it may say and what it can say differ: {{said:?}} {{can:?}} in {{s:?}}");
    }}
    println!("des (0,{{}},{{}})", lines.len(), ids.len()); for l in lines {{ println!("{{l}}"); }}
}}
"""
def asks(path): return {x for l in open(path) if l.startswith('asks ') for x in l.split('%')[0].split()[1:]}      # the maps the program asks
def opens(path): return [seqto(Toks(l.split('%')[0].split('(', 1)[1]), ')') for l in open(path) if l.startswith('open ')]      # the first values of each process
def begins(path): return dict(l.split('%')[0].split()[1:3] for l in open(path) if l.startswith('begin '))
def faces(path):
    r = {}
    for l in open(path):
        l = l.split('%')[0]
        if ':' in l and not l.startswith(('open ', 'begin ')): p, a = l.split(':'); r[p.strip()] = a.split()
    return r
def load(d, world='world.mcrl2'):
    m = Model().read(open(d+'/spec.mcrl2').read()); w = Model().read(re.split(r'\n(?=act |proc |init )', open(d+'/'+world).read())[0]); return m, w
def main(d, out):
    m, w = load(d); n = '_'.join(os.path.abspath(d).split('/')[-2:]); g = Gen(m, w); g.begin, g.changes = begins(d+'/faces.txt'), inplace.names(d+'/faces.txt'); g.asked = asks(d+'/faces.txt'); g.opens = opens(d+'/faces.txt'); open(out, 'w').write(g.module(n, faces(d+'/faces.txt')))
if __name__ == '__main__': main(*sys.argv[1:3])
