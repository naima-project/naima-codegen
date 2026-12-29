#!/usr/bin/env python3
"""Random terms against the mCRL2 tools: terms_against_mcrl2.py <compiler> <scratch folder> <how many> [first seed]

Each term, of a random sort and with now and then a part of a wrong one, is asked twice: whether it has a sort, of
mcrl22lps and of `compiler check`; and, where both say yes, what it is worth, of lps2lts and of `compiler walk`. The same
seed gives the same terms. A term on which our program stops is counted apart, and must not be worth a value for the tools
(but where they look at both sides of `&&`, or past 64 bits). `element of nothing` is
wanted: `head([])` has no sort here, and for mCRL2 any. Ends with 1 when some term is not judged alike."""
import concurrent.futures, os, random, re, subprocess, sys
from walk_against_mcrl2 import canon
import bounded
from bounded import NOT_FINISHED, was_stopped

bounded.needed()

HEAD = '''sort D = struct a | b | c(of: Nat)?is_c; E = struct x | y;
map  kn, zn: Nat; kp: Pos; ki: Int; kd: D; ke: E; kb: Bool; ln: List(Nat); lp: List(Pos); se: FSet(E); te: Set(E); sn: FSet(Nat);
     m: E -> Nat; g: E -> FSet(E); f: Nat -> Nat; f2: Pos # Int -> Nat; h: D -> E; h: E -> D; sd: FSet(D); lls: List(List(Nat));
var  n: Nat; i: Int; p: Pos; d: D; e: E;
eqn  kn = 2; zn = 0; kp = 3; ki = -2; kd = c(1); ke = y; kb = true; ln = [0, 2]; lp = [2, 1]; se = {y}; te = {x, y}; sn = {0, 3};
     m(x) = 0; m(y) = 5; g(x) = {}; g(y) = {x}; f(n) = n + 1; f2(p, i) = if(i > 0, p, 0); h(d) = if(is_c(d), x, y); h(e) = if(e == x, a, c(4));
     sd = {a, c(2)}; lls = [[], [1]];
'''
ATOMS = {'Bool': ['kb', 'true', 'false'], 'Pos': ['kp', '1', '2'], 'Nat': ['kn', 'zn', '0', '3'], 'Int': ['ki', '-1'], 'D': ['a', 'kd', 'b'], 'E': ['x', 'y', 'ke'],
         'List(Nat)': ['ln', '[]'], 'List(Pos)': ['lp', '[]', '[1]'], 'FSet(E)': ['se', '{}'], 'Set(E)': ['te', '{}'], 'FSet(Nat)': ['sn', '{}'], 'FSet(D)': ['sd', '{}'],
         'E -> Nat': ['m'], 'E -> FSet(E)': ['g'], 'List(List(Nat))': ['lls', '[]']}
SORTS = list(ATOMS); NUM = ['Pos', 'Nat', 'Int']
class Gen:
    def __init__(g, seed): g.r = random.Random(seed); g.n = 0; g.vars = []
    def of(g, s, deep):
        if g.r.random() < 0.03: s = g.r.choice(SORTS)
        own = [v for v, t in g.vars if t == s]
        if deep <= 0 or g.r.random() < 0.12: return g.r.choice(ATOMS[s] + own * 2)
        t = lambda s, k=1: g.of(s, deep - k); c = g.r.choice; N = lambda: c([s, s, 'Pos', 'Nat', 'Int'] if s in NUM else NUM)
        def under(e, f):
            g.n += 1; v = f'v{g.n}'; g.vars.append((v, e)); r = f(v); g.vars.pop(); return r
        lists = {'Nat': 'List(Nat)', 'Pos': 'List(Pos)', 'List(Nat)': 'List(List(Nat))'}; sets = {'E': 'FSet(E)', 'Nat': 'FSet(Nat)', 'D': 'FSet(D)'}
        o = [lambda: f'if({t("Bool")}, {t(s)}, {t(s)})']
        if s in lists: o += [lambda: f'head({t(lists[s])})', lambda: f'rhead({t(lists[s])})', lambda: f'({t(lists[s])}) . ({t("Nat")})']
        if s in sets: o += [lambda: f'pick({t(sets[s])})']
        if s in NUM: o = o + [lambda: f'({t(N())} {c("+*")} {t(N())})'] * 2 + [lambda: f'{c(["max", "min"])}({t(N())}, {t(N())})', lambda: f'(({t(N())}) {c(["div", "mod"])} {t("Pos")})', lambda: f'{c(["succ", "pred"])}({t(N())})',
            lambda: f'{c(["Int2Nat", "Nat2Pos", "Pos2Nat", "Nat2Int", "Pos2Int", "Int2Pos"])}({t(N())})']
        if s == 'Int': o += [lambda: f'({t(N())} - {t(N())})', lambda: f'-({t(N())})']
        if s == 'Nat': o += [lambda: f'#({t(c(["List(Nat)", "FSet(E)", "FSet(D)"]))})', lambda: f'f({t("Nat")})', lambda: f'f2({t("Pos")}, {t("Int")})', lambda: f'of({t("D")})', lambda: f'({t("E -> Nat")})({t("E")})', lambda: f'(v whr v = {t(c(SORTS))} end)' if g.r.random() < .3 else f'(zz + zz whr zz = {t("Nat")} end)']
        if s == 'E': o += [lambda: f'h({t("D")})']
        if s == 'D': o += [lambda: f'h({t("E")})', lambda: f'c({t("Nat")})']
        if s == 'Bool':
            def pair(): q = c(SORTS); return f'({t(q)} {c(["==", "!=", "<", "<=", ">", ">="] if "->" not in q else ["==", "!="])} {t(q)})'
            def isin(): q = c(list(lists) + list(sets)); return f'({t(q)} in {t(({**lists, **sets} if c([0, 1]) else {**sets, **lists})[q])})'
            o = o + [pair, isin] * 2 + [lambda: f'({t("Bool")} {c(["&&", "||", "=>"])} {t("Bool")})', lambda: f'!({t("Bool")})', lambda: f'is_c({t("D")})',
                lambda: under('E', lambda v: f'({c(["exists", "forall"])} {v}: E . {t("Bool")})'), lambda: under('Nat', lambda v: f'(exists {v}: Nat . {v} < {g.r.randint(1, 4)} && {t("Bool")})')]
        if s.startswith('List('):
            e = s[5:-1]; o += [lambda: '[' + ', '.join(t(e) for _ in range(c([1, 2, 3]))) + ']', lambda: f'({t(e)} |> {t(s)})', lambda: f'({t(s)} <| {t(e)})', lambda: f'({t(s)} ++ {t(s)})', lambda: f'{c(["tail", "rtail"])}({t(s)})']
        if s.startswith('FSet('):
            e = s[5:-1]; o += [lambda: '{' + ', '.join(t(e) for _ in range(c([1, 2, 3]))) + '}', lambda: f'({t(s)} {c("+-*")} {t(s)})']
            if e == 'E': o += [lambda: f'({t("E -> FSet(E)")})({t("E")})', lambda: f'({t(s)} {c("+-*")} {t("Set(E)")})']
        if s == 'Set(E)': o += [lambda: under('E', lambda v: f'{{{v}: E | {t("Bool")}}}'), lambda: f'({t(c([s, "FSet(E)"]))} {c("+-*")} {t(c([s, "FSet(E)"]))})', lambda: t('FSet(E)')]
        if s.startswith('E -> '): o += [lambda: under('E', lambda v: f'(lambda {v}: E . {t(s[5:])})'), lambda: f'({t(s)})[{t("E")} -> {t(s[5:])}]']
        return c(o)()

def main():
    compiler, scratch, many = sys.argv[1], sys.argv[2], int(sys.argv[3]); first = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    os.makedirs(scratch, exist_ok=True)
    def run(out, *c):
        with open(out, 'w') as f:
            try: code = subprocess.run(c, stdout=f, stderr=subprocess.STDOUT, timeout=20).returncode
            except subprocess.TimeoutExpired: return None
        if was_stopped(code): raise MemoryError
        return code
    def one(seed):
        g = Gen(seed); s = g.r.choice([s for s in SORTS if '->' not in s and s != 'Set(E)']); e = g.of(s, g.r.choice([2, 3, 4])); d = f'{scratch}/{seed}'
        open(d + '.mcrl2', 'w').write(HEAD + f'act  r: {s};\ninit r({e}) . delta;\n')
        ours = run(d + '.ours', compiler, 'check', d + '.mcrl2'); tool = run(d + '.tool', 'mcrl22lps', '-q', '-lregular2', d + '.mcrl2', d + '.lps')
        said = open(d + '.ours').read(); why = open(d + '.tool').read()
        if 'refused: ' in said and ours == 3: return seed, 'refused', e
        typed = 'typecheck' not in why and tool == 0
        if re.search(r'` is not for \S*(List|FSet)\(\?\)', said) and typed: return seed, 'element of nothing', e
        if (ours == 0) != typed: return seed, 'JUDGED', f'{s}: {e}\n  ours: {said.strip()[-300:] if ours else "typed"}\n  tools: {why.strip()[-300:] if tool else "typed"}'
        if not typed: return seed, 'both refuse', e
        with open(d + '.a', 'w') as o, open(d + '.stops', 'w') as x:
            try: code = subprocess.run([compiler, 'walk', d + '.mcrl2'], stdout=o, stderr=x, timeout=20).returncode
            except subprocess.TimeoutExpired: return seed, 'no end', e
        if was_stopped(code): raise MemoryError
        if run(d + '.tool', 'lps2lts', '-q', d + '.lps', d + '.aut') is None: return seed, 'no end', e
        a, b = [[l for l in open(p + '.c').read().split('\n')[1:]] for p in (d + '.a', d + '.aut') if canon(p) is not None]
        stops = open(d + '.stops').read()
        if stops: return seed, 'ours stops', f'{e}\n  {stops.splitlines()[0].split("mcrl2:")[-1]}\n  tools: {b[0]}'
        return (seed, 'same', e) if a == b else (seed, 'WORTH', f'{s}: {e}\n  ours {a[0]}\n  tools {b[0]}')
    def judged(seed):
        try: return one(seed)
        except MemoryError: return seed, NOT_FINISHED, ''
    count = {}
    with concurrent.futures.ThreadPoolExecutor(2) as x:
        for seed, k, e in x.map(judged, range(first, first + many)):
            count[k] = count.get(k, 0) + 1
            if k in ('JUDGED', 'WORTH', 'ours stops', 'no end', NOT_FINISHED): print(k, seed, e)
    print(dict(sorted(count.items())))
    return any(k in count for k in ('JUDGED', 'WORTH'))

if __name__ == '__main__': sys.exit(main())
