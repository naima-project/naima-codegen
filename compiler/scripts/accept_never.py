"""The warnings of communications that never happen, against the definition: random compositions of processes without data that
go on as they were, so that one step tells all. What each step is made with is counted out here, operator by operator.

    accept_never.py [N [SEED]]"""
import json
import random
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

import children
import under_test

ACTS = "abcdef"


def bag(names):
    return tuple(sorted(names))


def words(rng, most=2):
    return bag(rng.choice(ACTS) for _ in range(rng.choice([1, 1, 1, most])))


def operator(rng, kind, inside):
    """Its entries; for most of them out of what can stand there."""
    names = sorted({n for step, _ in inside for n in step}) or list(ACTS)
    if kind == "comm":
        left = rng.sample(ACTS, len(ACTS)) if rng.random() < 0.2 else rng.sample(names, len(names))
        groups = []
        while len(left) >= 2 and len(groups) < 2:
            n = rng.choice([2, 2, 3])
            some, left = left[:n], left[n:]
            if len(some) == 2 and rng.random() < 0.2:
                some.append(some[0])
            groups.append((bag(some), rng.choice(ACTS)))
        return groups
    if kind == "allow":
        steps = sorted({s for s, _ in inside if s})
        some = [s for s in steps if rng.random() < 0.6][:8]
        return sorted({*some, words(rng)})
    if kind == "rename":
        return sorted({rng.choice(names): rng.choice(ACTS) for _ in range(2)}.items())
    return sorted(set(rng.choices(names, k=rng.choice([1, 2]))))


class Model:
    def __init__(self, rng):
        self.leaves = [sorted({words(rng) for _ in range(rng.choice([1, 2, 2, 3]))}) for _ in range(rng.choice([2, 3, 4]))]
        self.operators = 0
        self.tree = self.grow(rng, list(range(len(self.leaves))), 0)
        if self.tree[0] != "op" or self.tree[2] != "allow":
            # Else many are refused, for more joint actions than can be told.
            self.tree = ("op", 0, "allow", operator(rng, "allow", self.steps(self.tree)), self.tree)

    def grow(self, rng, leaves, deep):
        if len(leaves) > 2 or len(leaves) == 2 and rng.random() < 0.5:
            cut = rng.randrange(1, len(leaves))
            tree = ("par", [self.grow(rng, leaves[:cut], deep + 1), self.grow(rng, leaves[cut:], deep + 1)])
        elif len(leaves) == 2:
            tree = ("par", [("leaf", k) for k in leaves])
        else:
            tree = ("leaf", leaves[0])
        for _ in range(rng.choice([0, 1, 1, 2] if deep else [1, 2, 3])):
            kind = rng.choice(["comm", "comm", "comm", "allow", "allow", "hide", "block", "rename"])
            entries = operator(rng, kind, self.steps(tree))
            if entries:
                self.operators += 1
                tree = ("op", self.operators, kind, entries, tree)
        return tree

    def steps(self, tree, off={}, seen=None):
        """Each step: its words, and the communications that made it. `off`: of an operator, what it does not touch, or None: it
        is not there. `seen` gets what can stand inside each operator."""
        if tree[0] == "leaf":
            return {((), frozenset())} | {(w, frozenset()) for w in self.leaves[tree[1]]}
        if tree[0] == "par":
            a, b = (self.steps(t, off, seen) for t in tree[1])
            return {(bag(x + y), m | n) for (x, m), (y, n) in product(a, b)}
        _, number, kind, entries, inner = tree
        inside = self.steps(inner, off, seen)
        if seen is not None:
            seen[number] = {n for s, _ in inside for n in s}
        free = off.get(number, ())
        if free is None:
            return inside
        out = set()
        for step, made in inside:
            if kind == "comm":
                have, made = Counter(step), set(made)
                for k, (group, to) in enumerate(entries):
                    need = Counter(group)
                    # What it makes meets nobody in the same operator.
                    n = min(Counter(step)[a] // need[a] for a in need)
                    if n:
                        have.subtract({a: n * need[a] for a in need})
                        have[to] += n
                        made.add((number, k))
                step = bag(have.elements())
            elif kind == "allow":
                if step and step not in entries:
                    continue
            elif kind == "block":
                if any(a in entries and a not in free for a in step):
                    continue
            elif kind == "hide":
                step = tuple(a for a in step if a not in entries or a in free)
            else:
                to = dict(entries)
                step = bag(a if a in free else to.get(a, a) for a in step)
            out.add((step, frozenset(made)))
        return out

    def text(self):
        """The model, and where each operator and each communication is."""
        o, at = "", {}

        def put(tree):
            nonlocal o
            if tree[0] == "leaf":
                o += f"P{tree[1]}"
            elif tree[0] == "par":
                for k, t in enumerate(tree[1]):
                    o += "(" if k == 0 else " || "
                    put(t)
                o += ")"
            else:
                _, number, kind, entries, inner = tree
                at[len(o) + 1] = (number, kind)
                o += kind + "({"
                for k, e in enumerate(entries):
                    o += ", " if k else ""
                    if kind == "comm":
                        at[len(o) + 1] = (number, k)
                        o += "|".join(e[0]) + " -> " + e[1]
                    else:
                        o += "|".join(e) if kind == "allow" else f"{e[0]} -> {e[1]}" if kind == "rename" else e
                o += "}, "
                put(inner)
                o += ")"

        o = "init "
        put(self.tree)
        procs = "\n     ".join(f"P{k} = " + " + ".join(f"{'(' + '|'.join(w) + ')' if len(w) > 1 else w[0]} . P{k}" for w in v) + ";" for k, v in enumerate(self.leaves))
        return f"act {', '.join(ACTS)};\nproc {procs}\n{o};\n", at

    def groups(self, tree=None):
        tree = tree or self.tree
        if tree[0] == "par":
            return [g for t in tree[1] for g in self.groups(t)]
        if tree[0] == "leaf":
            return []
        own = [((tree[1], k), g) for k, g in enumerate(tree[3])] if tree[2] == "comm" else []
        return own + self.groups(tree[4])


def one(compiler, folder, number, seed):
    model = Model(random.Random(f"{seed}.{number}"))
    text, at = model.text()
    path = folder / f"m{number}.mcrl2"
    path.write_text(text, encoding="utf-8")
    made = children.run([compiler, "rust", "--program", path, folder / f"o{number}"], 10)
    if made is None:
        return "late", 0, 0, 0
    if made.returncode:
        assert "refused" in made.stdout and "panicked" not in made.stderr, (text, made)
        return "refused", 0, 0, 0, 0
    warnings = json.loads((folder / f"o{number}/manifest.json").read_text(encoding="utf-8")).get("warnings", [])
    told = {at[w["at"]["column"]]: w for w in warnings if w["kind"] == "communication-never-happens"}
    limits = len(warnings) - len(told)
    seen = {}
    happens = {g for _, m in model.steps(model.tree, seen=seen) for g in m}
    groups = dict(model.groups())
    # Where the compiler says that it may lack steps, it says of fewer that they never happen, and still of none wrongly.
    never = set(groups) - happens
    assert set(told) <= never if limits else set(told) == never, f"{text}\ntold {sorted(told)}, never {sorted(never)}"
    assert made.stderr.count(": warning: ") == len(warnings), (text, made.stderr)
    whole = 0
    for g, w in told.items():
        words, to = groups[g]
        assert w["result"] == to and [p["action"] for p in w["participants"]] == sorted(words), f"{text}\n{w}"
        # One that is said, and always met inside already, is present too.
        assert all(p["present"] or p["action"] not in seen[g[0]] for p in w["participants"]), f"{text}\n{w}"
        # Each of these operators keeps it from happening, also when the others that are told do not.
        off = {}
        for r in w["removed_by"]:
            n, kind = at[r["at"]["column"]]
            assert kind == r["operator"], (text, r)
            off[n] = None if kind == "allow" else {*off.get(n, ()), *r["actions"]}
        can = lambda off: any(g in m for _, m in model.steps(model.tree, off))  # noqa: E731
        for n in off:
            assert not can({k: v for k, v in off.items() if k != n}), f"{text}\nalso for others than {n}: {w}"
        whole += bool(off) and can(off)
    return "made", len(told), sum(bool(w["removed_by"]) for w in told.values()), whole, limits


def main(number=100, seed=1):
    children.end_with_us()
    compiler = under_test.compiler(release=True)
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(8) as pool:
        all = list(pool.map(lambda k: one(compiler, Path(tmp), k, seed), range(number)))
    made = [r for r in all if r[0] == "made"]
    assert len(made) > number * 0.8 and sum(r[2] for r in made) > number / 10, (len(made), sum(r[2] for r in made))
    print(f"never: {len(made)} models and {number - len(made)} refused or too long; {sum(r[1] for r in made)} warnings, each true and none missing, but in {sum(r[4] > 0 for r in made)} models that told a limit; operators are told for {sum(r[2] for r in made)}, and they are all that is in the way for {sum(r[3] for r in made)}")


if __name__ == "__main__":
    main(*map(int, sys.argv[1:]))
