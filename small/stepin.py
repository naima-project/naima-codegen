"""A process's state changed where it is (small.py), at the cost of what changes: a map put, a set insert.

A step `P(next(s, x))` whose state is a struct of one constructor was written as a new struct made of clones of every
field, so a role holding n records cost O(n) per input. Here:

- a field given again as it was is not touched; `f(s) + E`, `f(s) - E` insert or remove E's elements; `f(s) <| e` pushes;
  `f(s)[k -> v]` puts at k, and `f(s)[k -> f(s)(k) + E]` (a function to sets) adds E's elements at k; `if(c, A, B)` does
  A or B; anything else is the value made anew and put in the field (`field`);
- a map that gives a new value of the struct it is given at position j (`next`, `core`, `gain`, ...: `maps`) also has a
  version `f_in_place(.., &mut s, ..)` that changes it there (`fn`), the struct case above applied to its equations; a map
  that goes through a list changing the struct at each element (`f([], .., s) = s; f(x |> l, .., s) = f(l, .., E)`) is a
  loop changing it at each element (`loop`). A call `g(E, ..)` of one changes the state by E first, then calls it
  (`call`); an argument that speaks of E's value reads the state then, one that speaks of the state before is refused
  (the value is then made anew, as before);
- outputs that speak of the next state as well as of the one before (`Say(out(s, x)) . P(next(s, x))` with
  `out(s, x) = .. ++ asks(next(s, x), s)`): the parts that do not are worked out first, the state is changed in place,
  then the others read the new state, and of the one before only the fields they read, copied first (`split`).

Every value read is read before anything is changed (`now`), every change is done after (`late`), so the behaviour is
the model's; check_small.py checks the generated machine against the model."""

def maps(g):
    """The maps that give a new value of the struct they are given, with the position of that argument."""
    if '_sm' in g.__dict__: return g._sm
    g._sm = {}
    for f, t in g.m.maps.items():
        if t[0] != 'fun' or not g.m.eqns.get(f): continue
        rt = g.res(t[2])
        if not (isinstance(rt, str) and rt in g.m.sorts and g.m.sorts[rt][0] == 'struct' and len(g.m.sorts[rt][1]) == 1): continue
        js = [i for i, a in enumerate(t[1]) if g.res(a) == rt]
        if js and all(q[0][js[0]][0] == 'id' for q in g.m.eqns[f]): g._sm[f] = js[0]
    return g._sm

def lets(now):
    def let(y): now.append(f'let n{len(now)} = {y};'); return f'n{len(now)-1}'
    return let

def field(g, at, cur, x, ft, v, guard, now, late):
    """The field whose value before is cur made x: at(code) runs code with z_ the field, by &mut."""
    let = lets(now); when = lambda y, none: f'if {guard} {{ {y} }} else {{ {none} }}' if guard else y
    x = g.norm(x); t = g.res(ft); ty = g.ty(ft)
    if x == cur: return
    if x[0] == 'app' and x[1] == 'if' and len(x[2]) == 3:
        c = let(when(g.yes(x[2][0], v), 'false'))
        field(g, at, cur, x[2][1], ft, v, c, now, late); field(g, at, cur, x[2][2], ft, v, f'!{c}' if not guard else f'({guard} && !{c})', now, late)
        return
    if x[0] == 'op' and x[1] in '+-' and g.isset(t) and ty.startswith('BTreeSet<'):
        field(g, at, cur, x[2], ft, v, guard, now, late)
        n = let(when(f'{g.iter(x[3], v, t)}.cloned().collect::<Vec<_>>()', 'vec![]'))
        late.append(at(f'for y in {n} {{ z_.{"insert(y)" if x[1] == "+" else "remove(&y)"}; }}')); return
    if x[0] == 'op' and x[1] == '<|' and g.islist(t):
        field(g, at, cur, x[2], ft, v, guard, now, late)
        n = let(when(f'Some({g.own_(x[3], v, t[1])})', 'None')); late.append(at(f'if let Some(y) = {n} {{ z_.push(y); }}')); return
    if x[0] == 'upd' and g.isfun(t):
        field(g, at, cur, x[1], ft, v, guard, now, late)
        key = g.own_(x[2], v, t[1][0]); y = g.norm(x[3]); r = g.res(t[2])
        if x[1] == cur and g.isset(r) and y[0] == 'op' and y[1] in '+-' and g.norm(y[2]) == ('ap', cur, [x[2]]):
            n = let(when(f'Some(({key}, {g.iter(y[3], v, r)}.cloned().collect::<Vec<_>>()))', 'None'))
            late.append(at(f'if let Some((k_, ys)) = {n} {{ for y in ys {{ {"z_.add(k_.clone(), y)" if y[1] == "+" else "z_.cut(&k_, &y)"}; }} }}')); return
        n = let(when(f'Some(({key}, {g.own_(x[3], v, t[2])}))', 'None')); late.append(at(f'if let Some((k_, y)) = {n} {{ z_.put(k_, y); }}')); return
    n = let(when(f'Some({g.own_(x, v, ft)})', 'None')); late.append(at(f'if let Some(y) = {n} {{ *z_ = y; }}'))

def struct(g, k, e, v, guard, now, late):
    """k (a struct of one constructor) made again from its fields: each field changed where it is. None: not one."""
    from small import rn
    tk = v[k][0]; d = isinstance(tk, str) and g.m.sorts.get(tk)
    if not (e[0] == 'app' and d and d[0] == 'struct' and len(d[1]) == 1 and e[1] == d[1][0][0]): return None
    c, fs, _ = d[1][0]; p = v[k][1]; me = ('id', k)
    at = lambda i: lambda x: f'{{ let {tk}::{rn(c)}({", ".join("z_" if j == i else "_" for j in range(len(fs)))}) = &mut {p}; {x} }}'
    for i, ((f, ft), x) in enumerate(zip(fs, e[2])): field(g, at(i), ('app', f, [me]), x, ft, v, guard, now, late)
    return True

def swap(e, a, b):
    """e with every a in it b."""
    if e == a: return b
    if isinstance(e, tuple): return tuple(swap(x, a, b) for x in e)
    if isinstance(e, list): return [swap(x, a, b) for x in e]
    return e

def call(g, k, e, v, guard, now, late):
    """k changed by a map of maps(g): its argument at j changed first, then the map done in place there. None: not one."""
    from small import rn, free
    sm = maps(g)
    if e[0] != 'app' or e[1] not in sm: return None
    if len(g.m.eqns[e[1]]) > 1 and g.pick(e) is not None: return None        # an equation chosen by a constructor: its right side
    j = sm[e[1]]; a = e[2]; me = ('id', k); p = v[k][1]; ats = g.m.maps[e[1]][1]
    let = lets(now); when = lambda y, none: f'if {guard} {{ {y} }} else {{ {none} }}' if guard else y
    if a[j] != me and k in free(swap([x for i, x in enumerate(a) if i != j], a[j], ('id', '_new_'))): return False   # reads the state before
    if not g.change(k, a[j], v, guard, now, late): return False
    early, before, after, refs = [], [], [], []
    for i, (x, t) in enumerate(zip(a, ats)):
        if i == j: refs.append(f'&mut {p}'); continue
        if a[j] != me and a[j] in [x] + list(sub(x)):
            y = f'y{i}'; after.append(f'let {y} = {g.own_(swap(x, a[j], me), v, t)};'); refs.append(f'&{y}'); continue
        if x[0] == 'id' and x[1] in v and x[1] != k and not v[x[1]][1].startswith('self.'): refs.append(g.ref(x, v, t)); continue
        y = f'y{i}'; early.append(g.own_(x, v, t)); before.append(y); refs.append(f'&{y}')
    n = let(when(f'Some(({"".join(z + ", " for z in early)}))', 'None'))
    late.append(f'if let Some(({"".join(z + ", " for z in before)})) = {n} {{ {" ".join(after)} {rn(e[1])}_in_place(w, {", ".join(refs)}); }}')
    return True

def sub(e):
    """Every term in e."""
    if isinstance(e, tuple) and e:
        yield e
        for x in e[1:]: yield from sub(x)
    elif isinstance(e, list):
        for x in e: yield from sub(x)

def loop(g, f, j):
    """f([], .., s) = s; f(x |> l, .., s) = f(l, .., E): (the list's position, x, E); None when f is not one."""
    from small import free
    q = g.m.eqns[f]
    if len(q) != 2 or q[0][1] or q[1][1]: return None
    (p0, _, r0, _), (p1, _, r1, _) = q
    i = [k for k, p in enumerate(p1) if p[0] == 'op' and p[1] == '|>']
    if len(i) != 1 or p0[i[0]] != ('list', []) or r0 != p0[j]: return None
    i = i[0]
    if r1[:2] != ('app', f) or r1[2][i] != p1[i][3] or any(r1[2][k] != p1[k] or p1[k][0] != 'id' for k in range(len(p1)) if k not in (i, j)): return None
    if p1[i][2][0] != 'id' or p1[i][3][1] in free(r1[2][j]): return None
    return i, p1[i][2][1], r1[2][j]

def fn(g, f):
    """f_in_place(w, .., &mut s, ..): f's equations done on s where it is."""
    from small import rn
    t = g.m.maps[f]; ats, rt = t[1], t[2]; j = maps(g)[f]
    pt = lambda i, a: f'&mut {g.ty(a)}' if i == j else f'&[{g.ty(g.res(a)[1])}]' if g.islist(g.res(a)) else f'&{g.ty(a)}'
    sg = ', '.join(f'a{i}: {pt(i, a)}' for i, a in enumerate(ats))
    def me(n, v): return {**v, n: (g.res(ats[j]), f'(*{rn(n)})', f'&(*{rn(n)})', *([ats[j]] if isinstance(ats[j], str) else []))}
    def body(n, e, v):
        now, late = [], []
        if not g.change(n, e, v, None, now, late): now, late = [f'let n0 = {g.own_(e, v, rt)};'], [f'*{rn(n)} = n0;']
        return ' '.join(now + late)
    if (lp := loop(g, f, j)):
        i, x, E = lp; ps = g.m.eqns[f][1][0]; v = {}; pre = []
        for k, p in enumerate(ps):
            if k in (i, j): continue
            v = g.bind(p[1], ats[k], v); pre.append(f'let {rn(p[1])} = a{k};')
        v = me(ps[j][1], g.bind(x, g.res(ats[i])[1], v))
        return f'    pub fn {rn(f)}_in_place(w: &World, {sg}) {{\n        let {rn(ps[j][1])} = &mut *a{j}; {" ".join(pre)} for {rn(x)} in a{i} {{ {body(ps[j][1], E, v)} }}\n    }}'
    b = []
    for ps, c, r, vt in g.m.eqns[f]:
        v, pre, n = {}, [], 0
        for i, (p, a) in enumerate(zip(ps, ats)):
            if i == j: pre.append(f'let {rn(p[1])} = &mut *a{i};'); v = me(p[1], v)
            elif p[0] == 'id' and p[1] in vt: v = g.bind(p[1], a, v); pre.append(f'let {rn(p[1])} = a{i};')
            elif p == ('list', []): pre.append(f'if a{i}.is_empty() {{'); n += 1
            elif p[0] == 'op' and p[1] == '|>':
                pre.append(f'if let [{rn(p[2][1])}, {rn(p[3][1])} @ ..] = a{i} {{'); n += 1
                v = g.bind(p[2][1], g.res(a)[1], v); v = g.bind(p[3][1], a, v)
            elif p[0] == 'app' and p[1] in g.con:
                s, fs = g.con[p[1]]; pre.append(f'if let {s}::{rn(p[1])}({", ".join(rn(x[1]) for x in p[2])}) = a{i} {{'); n += 1
                for x, (_, ft) in zip(p[2], fs): v = g.bind(x[1], ft, v)
            else: pre.append(f'if *a{i} == {g.own_(p, v, a)} {{'); n += 1
        if c: pre.append(f'if {g.yes(c, v)} {{'); n += 1
        b.append(f'        {{ {" ".join(pre)} {body(ps[j][1], r, v)} return; {"}" * n} }}')
    return f'    pub fn {rn(f)}_in_place(w: &World, {sg}) {{\n' + '\n'.join(b) + '\n        unreachable!()\n    }'

def reads(g, f, i, busy):
    """The fields of the struct given to f at i that f reads; None when it uses it otherwise (whole, compared, returned)."""
    if (f, i) in busy: return set()
    busy = busy | {(f, i)}; got = set()
    for ps, c, r, _ in g.m.eqns[f]:
        if ps[i][0] != 'id': return None
        u = uses(g, ps[i][1], [r] + ([c] if c else []), busy)
        if u is None: return None
        got |= u
    return got

def uses(g, n, es, busy):
    """The fields of n that es read; None when they use n otherwise."""
    got = set(); me = ('id', n)
    def walk(e):
        if isinstance(e, list): return all(walk(x) for x in e)
        if not isinstance(e, tuple) or not e: return True
        if e == me: return False
        if e[0] == 'app' and isinstance(e[2], list):
            for i, x in enumerate(e[2]):
                if x != me:
                    if not walk(x): return False
                elif e[1] in g.proj and len(e[2]) == 1: got.add(e[1])
                elif e[1] in g.m.maps and g.m.eqns.get(e[1]) and (r := reads(g, e[1], i, busy)) is not None: got.update(r)
                else: return False
            return True
        return all(walk(x) for x in e[1:])
    return got if walk(es) else None

def split(g, b, v, ps, me):
    """`Say(O) . P(N)` where O speaks of N: O's parts without N said of the state before, the state changed in place, then
    the others, reading N as the state now and of the state before only the fields they read, copied. None: not one."""
    from small import rn, free, flat
    rest = b[3]
    if len(b[2]) != 1 or rest[0] != 'call' or rest[1] != me or len(rest[2]) != 1: return None
    k, N = rest[2][0][0] or ps[0][0], rest[2][0][1]
    if v[k][1] != f'self.{rn(k)}': return None
    O = g.norm(b[2][0]); parts = flat(O, '++')
    if not any(N in list(sub(x)) for x in parts): return None
    tk = v[k][0]; d = isinstance(tk, str) and g.m.sorts.get(tk)
    if not (d and d[0] == 'struct' and len(d[1]) == 1): return None
    c, fs, _ = d[1][0]; ot = g.res(g.m.procs[b[1]][0][0][1]); new = ('id', '_t_')
    late = [swap(x, N, new) if N in list(sub(x)) else None for x in parts]
    used = set()
    for x in late:
        if x is not None and k in free(x):
            u = uses(g, k, [x], set())
            if u is None: return None
            used |= u
    okd = lambda t: (lambda r: g.isset(r) or g.islist(r) or g.isfun(r) or r in ('Bool', 'Nat', 'Pos') or r in getattr(g, 'found', {}))(g.res(t))
    if any(f not in used and not okd(ft) for f, ft in fs): return None
    code = []
    for i, x in enumerate(parts):
        if late[i] is None: code.append(f'let o{i}: {g.ty(ot)} = {g.own_(x, v, ot)};')
    if any(x is not None and k in free(x) for x in late):
        code.append(f'let old_ = {tk}::{rn(c)}({", ".join(g.own_(("app", f, [("id", k)]), v, ft) if f in used else "Default::default()" for f, ft in fs)});')
    now, lt = [], []
    if not g.change(k, N, v, None, now, lt): now, lt = [f'let n0 = {g.own_(N, v, tk)};'], [f'self.{rn(k)} = n0;']
    code.append('{ ' + ' '.join(now + lt) + ' }')
    v2 = {**v, '_t_': v[k], k: (tk, 'old_', '&old_', *v[k][3:])}
    for i, x in enumerate(late):
        if x is not None: code.append(f'let o{i}: {g.ty(ot)} = {g.own_(x, v2, ot)};')
    v3 = {**v, '_o_': (ot, '_o_', '&_o_[..]')}
    code.append(f'let _o_: {g.ty(ot)} = [{", ".join(f"o{i}" for i in range(len(parts)))}].concat();')
    return ' '.join(code) + ' ' + g.helper(b[1], [(None, ('id', '_o_'))], v3)
