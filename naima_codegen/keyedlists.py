"""Keyed lists (docs/spec.md §3.10.8): a list parameter kept sorted by a key field, with
no two elements of one key, represented as an ordered map from the key to the element.

A parameter declared `repr = "keyed"` with `key = "<projection>"` is a list of a
structured sort of one constructor, `key` one of its fields, whose sort has an order.
The model keeps it as a list; the generator keeps it, in Rust, as a `BTreeMap` from
the key to the element. That is exact when every value of the parameter is sorted by
the key with no key twice. It is: the initial value is `[]`, and every summand's new
value of the parameter is, on every path of its `if`s, the parameter itself or a chain
of *keyed writes* applied to it, each of which keeps a list sorted by key with no key
twice. A keyed write is a map whose equations are exactly one of

    put   f([], x) = [x];
          f(r |> l, x) = if(p(r) < p(x), r |> f(l, x), if(p(r) == p(x), x |> l, x |> (r |> l)));
    drop  f([], q) = [];  f(r |> l, q) = if(p(r) == q, l, r |> f(l, q));
    upto  f([], q) = [];  f(r |> l, q) = if(p(r) <= q, r |> f(l, q), []);
    all   f(l, []) = l;   f(l, x |> m) = f(g(l, x), m);       with g a put by the same key

with `p` the key's projection: put places `x` at its key, replacing the element there;
drop removes the element at `q`; upto keeps the elements whose keys are at most `q`;
all puts each element of a list, in turn. `[]` in place of the parameter starts again
from the empty list.

Reads are maps whose equations are exactly one of

    above f([], q) = [];     f(r |> l, q) = if(p(r) <= q, f(l, q), r |> l);
    below f([], q) = [];     f(r |> l, q) = if(p(r) < q, r |> f(l, q), []);
    at    f([], q) = [];     f(r |> l, q) = if(p(r) == q, r |> [], f(l, q));
    find  f([], q) = false;  f(r |> l, q) = (p(r) == q) || f(l, q);

the elements after `q`, before `q`, at `q`, and whether one is at `q`. Applied to the
parameter, they and `head`, `rhead`, `#` and `== []` of the parameter or of such a read
are a look-up of the map: `head(above(P, q))` is the first entry after `q`,
`rhead(below(P, q))` the last before it, `head(at(P, q))` the entry at `q`. Any other
use of the parameter reads it as the list of its elements, in order.
"""

from __future__ import annotations

from .expr import App, Op, Var, show

WRITES = ("put", "drop", "upto", "all")
READS = ("above", "below", "at", "find")


def _head(e):
    return e.head.name if isinstance(e, App) and isinstance(e.head, Op) else None


def _is_nil(e) -> bool:
    return isinstance(e, Op) and e.name == "[]"


def _true(c) -> bool:
    return c is None or (isinstance(c, Op) and c.name == "true")


def _templates(f: str, p: str, r: str, l: str, a: str) -> dict:
    """The step equations' right sides, shown, by kind."""
    return {
        "put": "if((%s(%s) < %s(%s)), (%s |> %s(%s, %s)), if((%s(%s) == %s(%s)), (%s |> %s), (%s |> (%s |> %s))))"
               % (p, r, p, a, r, f, l, a, p, r, p, a, a, l, a, r, l),
        "drop": "if((%s(%s) == %s), %s, (%s |> %s(%s, %s)))" % (p, r, a, l, r, f, l, a),
        "upto": "if((%s(%s) <= %s), (%s |> %s(%s, %s)), [])" % (p, r, a, r, f, l, a),
        "above": "if((%s(%s) <= %s), %s(%s, %s), (%s |> %s))" % (p, r, a, f, l, a, r, l),
        "below": "if((%s(%s) < %s), (%s |> %s(%s, %s)), [])" % (p, r, a, r, f, l, a),
        "at": "if((%s(%s) == %s), (%s |> []), %s(%s, %s))" % (p, r, a, r, f, l, a),
        "find": "((%s(%s) == %s) || %s(%s, %s))" % (p, r, a, f, l, a),
    }


def _puts_all(eqs: list, name: str, kinds: dict):
    """The put map g of an `all` (see the module), or None."""
    if len(eqs) != 2 or not all(isinstance(e.lhs, App) and len(e.lhs.args) == 2 and _true(e.cond) for e in eqs):
        return None
    base = [e for e in eqs if _is_nil(e.lhs.args[1])]
    step = [e for e in eqs if _head(e.lhs.args[1]) == "|>"]
    if len(base) != 1 or len(step) != 1:
        return None
    b, st = base[0], step[0]
    l, cell = st.lhs.args[0], st.lhs.args[1].args
    if not all(isinstance(v, Var) for v in (b.lhs.args[0], l, *cell)) or show(b.rhs) != b.lhs.args[0].name \
            or len({l.name, cell[0].name, cell[1].name}) != 3:
        return None
    for g, k in kinds.items():
        if k[0] == "put" and show(st.rhs) == "%s(%s(%s, %s), %s)" % (name, g, l.name, cell[0].name, cell[1].name):
            return g
    return None


def keyed_maps(lps, projections: dict) -> dict:
    """{map name: (kind, element sort, projection)} for the maps whose equations are
    exactly one of the keyed writes or reads; projections: {name: element sort} of the
    candidate key projections."""
    eqs: dict = {}
    for e in lps.equations:
        h = e.lhs.head if isinstance(e.lhs, App) else e.lhs
        eqs.setdefault(h.name, []).append(e)
    out = {}
    for m in lps.maps:
        s = m.sort
        if s[0] != "->" or len(s[1]) != 2 or s[1][0][0] != "List":
            continue
        el = s[1][0][1]
        es = eqs.get(m.name, [])
        if len(es) != 2 or not all(isinstance(e.lhs, App) and _true(e.cond) for e in es):
            continue
        base = [e for e in es if _is_nil(e.lhs.args[0])]
        step = [e for e in es if _head(e.lhs.args[0]) == "|>"]
        if len(base) != 1 or len(step) != 1:
            continue
        b, st = base[0], step[0]
        cell = st.lhs.args[0].args
        if not all(isinstance(x, Var) for x in (b.lhs.args[1], st.lhs.args[1], *cell)):
            continue
        r, l, a, ab = cell[0].name, cell[1].name, st.lhs.args[1].name, b.lhs.args[1].name
        if len({r, l, a}) != 3:
            continue
        for p, ps in projections.items():
            if ps != el:
                continue
            for kind, want in _templates(m.name, p, r, l, a).items():
                if show(st.rhs) != want:
                    continue
                base_want = "(%s |> [])" % ab if kind == "put" else "false" if kind == "find" else "[]"
                list_out = s[2] == s[1][0]
                if show(b.rhs) == base_want and (list_out or kind == "find") \
                        and (kind != "put" or s[1][1] == el):
                    out[m.name] = (kind, el, p)
    for m in lps.maps:
        s = m.sort
        if m.name not in out and s[0] == "->" and len(s[1]) == 2 and s[1][0] == s[1][1] == s[2]:
            g = _puts_all(eqs.get(m.name, []), m.name, out)
            if g is not None and out[g][1] == s[2][1]:
                out[m.name] = ("all",) + out[g][1:]
    return out


class Keyed:
    """The keyed lists of a model (see the module): {parameter: (element sort, key
    projection)} and the recognised maps."""

    def __init__(self, lpss: list, params: dict, projections: dict):
        lps = lpss[0]
        self.maps = keyed_maps(lps, projections)
        self.params = dict(params)
        self.problems: list = []
        for n, (el, p) in sorted(self.params.items()):
            for x in lpss:
                for s in x.summands:
                    for m, e in s.assigns:
                        if m == n and self.write_plan(e, n) is None:
                            self.problems.append((n, s, "a new value of %s that is not %s under keyed writes by %s: %s"
                                                  % (n, n, p, show(e)[:100])))

    def kind(self, name: str, n: str):
        k = self.maps.get(name)
        return k[0] if k is not None and k[2] == self.params[n][1] and k[1] == self.params[n][0] else None

    def write_plan(self, e, n: str):
        """("keep",) | ("ops", [(kind, arg)...], kind of WRITES or "clear") | ("if", cond, plan, plan); None when e is
        not the parameter under keyed writes on every path."""
        if isinstance(e, Var) and e.name == n:
            return ("keep",)
        h = _head(e)
        if h == "if" and len(e.args) == 3:
            a, b = self.write_plan(e.args[1], n), self.write_plan(e.args[2], n)
            return None if a is None or b is None else ("if", e.args[0], a, b)
        ops = []
        while h is not None and self.kind(h, n) in WRITES and len(e.args) == 2:
            ops.append((self.kind(h, n), e.args[1]))
            e = e.args[0]
            h = _head(e)
        if _is_nil(e):
            ops.append(("clear", None))
        elif not (isinstance(e, Var) and e.name == n):
            return None
        if ops:
            return ("ops", list(reversed(ops)))
        return None

