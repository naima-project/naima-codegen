"""Lists kept as queues (small.py): a list parameter of a process that the model only takes the head and the tail of,
puts at the back of (l <| x), asks of (x in l, l == [], #l), is written as fun.rs's Queue, and each step changes it in
place: tail drops the front, <| pushes at the back. Any other use keeps it a Vec, made anew at each step."""
def _ok(e, k):                                   # k read only as a queue is read
    if not isinstance(e, tuple) or not e: return True
    me = ('id', k)
    if e == me: return False
    if e[0] == 'app' and e[1] == 'head' and e[2] == [me]: return True
    if e[0] == 'op' and e[1] == 'in' and e[3] == me: return _ok(e[2], k)
    if e[0] == 'op' and e[1] in ('==', '!=') and me in (e[2], e[3]) and ('list', []) in (e[2], e[3]): return True
    if e[0] == 'un' and e[1] == '#' and e[2] == me: return True
    return all(_ok(x, k) if isinstance(x, tuple) else all(_ok(y, k) for y in x) if isinstance(x, list) else True for x in e[1:])
def _says(e, k): return e == ('id', k) or isinstance(e, (tuple, list)) and any(_says(x, k) for x in e) or e == k
def _new(e, k):                                  # k's next value: itself, its tail, itself with one more at the back
    me = ('id', k)
    if e == me or e == ('app', 'tail', [me]): return True
    if e[0] == 'op' and e[1] == '<|' and e[2] == me: return _ok(e[3], k)
    if not _says(e, k): return True              # another list, made anew
    if e[0] == 'app' and e[1] == 'if' and len(e[2]) == 3: return _ok(e[2][0], k) and _new(e[2][1], k) and _new(e[2][2], k)
    return False
def _rest(g, b, k, me, ps):
    if b is None: return True
    if b[0] == 'if': return _ok(b[1], k) and _rest(g, b[2], k, me, ps) and _rest(g, b[3], k, me, ps)
    if b[0] == 'act': return all(_ok(x, k) for x in b[2]) and _rest(g, b[3], k, me, ps)
    n, a = b[1], b[2]
    if n != me: return False
    return all(_new(e, k) if (x or ps[i][0]) == k else _ok(e, k) for i, (x, e) in enumerate(a))
def of(g, me):
    """The list parameters of process me kept as queues."""
    ps = g.m.procs[me][0]; r = set()
    for k, t in ps:
        if not g.islist(g.res(t)): continue
        if all(all(_ok(x, k) for x in c) and all(_ok(x, k) for x in s[2]) and _rest(g, s[3], k, me, ps) for _, c, s in g.summands(me) if s[0] == 'act'): r.add(k)
    return r
def ty(g, t): return f'Queue<{g.ty(g.res(t)[1])}>'
def change(g, k, e, v, guard, now, late):
    """k's change done in place; False when it is not one a queue makes."""
    from small import rn
    p = f'self.{rn(k)}'; me = ('id', k)
    if e == me: return True
    def let(x): now.append(f'let n{len(now)} = {x};'); return f'n{len(now)-1}'
    if not _says(e, k):
        x = g.own_(e, v, g.res(v[k][0]))
        if guard: n = let(f'if {guard} {{ Some({x}) }} else {{ None }}'); late.append(f'if let Some(y) = {n} {{ {p} = y.into(); }}')
        else: n = let(x); late.append(f'{p} = {n}.into();')
        return True
    if e == ('app', 'tail', [me]):
        if guard: n = let(guard); late.append(f'if {n} {{ {p}.pop_front(); }}')
        else: late.append(f'{p}.pop_front();')
        return True
    if e[0] == 'op' and e[1] == '<|' and e[2] == me:
        x = g.own_(e[3], v, g.res(v[k][0])[1])
        if guard: n = let(f'if {guard} {{ Some({x}) }} else {{ None }}'); late.append(f'if let Some(y) = {n} {{ {p}.push_back(y); }}')
        else: n = let(x); late.append(f'{p}.push_back({n});')
        return True
    if e[0] == 'app' and e[1] == 'if' and len(e[2]) == 3:
        c = g.yes(e[2][0], v); a, b = e[2][1], e[2][2]
        return change(g, k, a, v, f'{guard} && {c}' if guard else c, now, late) and change(g, k, b, v, f'{guard} && !({c})' if guard else f'!({c})', now, late)
    return False
