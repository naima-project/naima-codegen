"""Functions that count (small.py): a process's `n: K -> Nat` keeps only the keys whose count is not 0, so where the
condition says `n(k) > 0` (or `n(k) != 0`, `0 < n(k)`), the keys to look through are those it keeps, never every key."""
def where(c, n, v):
    """What `c` gives to look through for the variable `n`; None when it says no such thing."""
    if c[0] != 'op': return None
    _, o, a, b = c
    if o in ('<', '!=') and a == ('num', 0): o, a, b = '>', b, a
    if o not in ('>', '!=') or b != ('num', 0): return None
    if a[0] != 'app' or a[1] not in v or a[2] != [('id', n)]: return None
    t = v[a[1]][0]
    return f'{v[a[1]][1]}.keys()' if isinstance(t, tuple) and t[0] == 'fun' and t[2] == 'Nat' else None
