"""Values of the program's own type changed where they are (small.py), and lists gone through in a loop.

A line `change f g` in faces.txt names maps the world declares that take a process's value first and give the next one:
`x = f(x, a)` is written `w.f_(&mut self.x, a)`, so a value of a type of the program's own (a tree, runs, a machine) is
changed in place, never copied. `wiring.txt` declares them `change f(x: T, a: A)`, the program's `prim::f(w, x, a)`.

A map that goes through a list with values that change, `f([], n) = r; f(x |> l, n) = f(l, e)`, is written as a loop."""
def names(path): return {f for l in open(path) if l.startswith('change ') for f in l.split('%')[0].split()[1:]}
def change(g, k, e, v, guard, now, late):
    """The change x = f(x, ...) of parameter k done in place; None when it is none of these."""
    from small import rn
    if e[0] != 'app' or e[1] not in g.changes: return None
    if not g.change(k, e[2][0], v, guard, now, late): return False
    ts = g.w.maps[e[1]][1][1:]; args = ', '.join(g.own_(x, v, t) for x, t in zip(e[2][1:], ts)) + ','
    now.append(f'let n{len(now)} = ' + (f'if {guard} {{ Some(({args})) }} else {{ None }};' if guard else f'Some(({args}));'))
    late.append(f'if let Some(y) = n{len(now)-1} {{ w.{e[1]}_(&mut self.{rn(k)}, {", ".join(f"&y.{i}" for i in range(len(ts)))}); }}'); return True
def own(g, w):
    """The walk's world: the same maps, given a value to change."""
    from small import rn
    out = []
    for f in sorted(g.changes):
        ts = w.maps[f][1]; a = ', '.join(f'a{i}: &{g.ty(t)}' for i, t in enumerate(ts) if i)
        ref = lambda i, t: f'&a{i}[..]' if g.islist(g.res(t)) else f'a{i}'
        out.append(f'    pub fn {f}_(&self, a0: &mut {g.ty(ts[0])}, {a}) {{ let n = self.{rn(f)}({", ".join(ref(i, t) for i, t in enumerate(ts))}); *a0 = n; }}')
    return out
def scan(g, f, ats, rt, pt):
    """f([], ..) = r; f(x |> l, ..) = f(l, ..) as a loop; None when f is not one."""
    from small import rn
    q = g.m.eqns.get(f, [])
    if len(q) != 2 or q[0][1] or q[1][1]: return None
    (p0, _, r, _), (p1, _, R, _) = q; i = [k for k, p in enumerate(p1) if p[0] == 'op' and p[1] == '|>']
    if len(i) != 1 or p0[i[0]] != ('list', []) or R[:2] != ('app', f) or R[2][i[0]] != p1[i[0]][3]: return None
    i = i[0]; x, l = p1[i][2][1], p1[i][3][1]; rest = [k for k in range(len(p1)) if k != i]
    if any(p1[k][0] != 'id' or p0[k][0] != 'id' for k in rest): return None
    if any(g.free(l, R[2][k]) for k in rest): return None
    v, u = {}, {}
    for k in rest: v = g.bind(p1[k][1], ats[k], v); u = g.bind(p0[k][1], ats[k], u)
    v = g.bind(x, g.res(ats[i])[1], v); mv = [k for k in rest if R[2][k] != p1[k]]; n = lambda k: rn(p1[k][1])
    sg = ', '.join(f'{"l" if k == i else n(k)}: {pt(a)}' for k, a in enumerate(ats))
    own = ' '.join(f'let mut at{k} = {n(k)}.clone();' for k in mv); into = ' '.join(f'let {n(k)} = &at{k};' for k in mv)
    go = ' '.join(f'let to{k} = {g.own_(R[2][k], v, ats[k])};' for k in mv) + ' ' + ' '.join(f'at{k} = to{k};' for k in mv)
    end = ' '.join(f'let {rn(p0[k][1])} = {f"&at{k}" if k in mv else n(k)};' for k in rest)
    return f'    pub fn {rn(f)}(w: &World, {sg}) -> {g.ty(rt)} {{\n        {own} for {rn(x)} in l {{ {into} {go} }} {end} {g.own_(r, u, rt)}\n    }}'
