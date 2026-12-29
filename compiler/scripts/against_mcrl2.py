#!/usr/bin/env python3
"""The parser against the mCRL2 tools: against_mcrl2.py [--pairs] [--seconds N] <compiler> <scratch folder> [folder or file.mcrl2]...

For each file, on copies in the scratch folder:
  verdict   the tools and the compiler agree on whether it is in the language. A file with no `init` is given `init delta;`.
  grouping  the file and the same file written again by the compiler, with every bracket, are the same tree to the tools.
            Each process is put inside `rename({}, ..)`: the tools warn of it and repeat the process in their own words. Of
            a whole specification the data is compared too, as the linear process shows it; its summands are not, since
            the lineariser orders and numbers them by accident. When it is refused, the words of refusal show the terms.
With --pairs, also every two signs of data and of processes beside each other, and each binder and prefix beside each sign.
A folder's spec.mcrl2 is also tried together with the data of the world.mcrl2 beside it, for its grouping."""
import os, re, subprocess, sys, concurrent.futures
import bounded
from bounded import NOT_FINISHED, was_stopped

bounded.needed()

args = sys.argv[1:]
pairs = '--pairs' in args and not args.remove('--pairs')
seconds = int(args.pop(args.index('--seconds') + 1)) if '--seconds' in args else 20
if '--seconds' in args: args.remove('--seconds')
if len(args) < 2: sys.exit(__doc__)
compiler, scratch, paths = os.path.abspath(args[0]), os.path.abspath(args[1]), args[2:]
os.makedirs(scratch, exist_ok=True)

stopped = []

def run(*c):
    try: r = subprocess.run(c, capture_output=True, text=True, timeout=seconds, errors='replace')
    except subprocess.TimeoutExpired: return None, ''
    if was_stopped(r.returncode): stopped.append(c); return None, ''
    return r.returncode, r.stdout + r.stderr

def check(path):
    """Whether it is in the language (None: no answer in time), and what the tools say, without the places."""
    code, said = run('mcrl22lps', '-e', path)
    if code is None: return None, ''
    return not re.search(r'syntax error|ambiguous parse trees|^Line \d+, column \d+: ', said, re.M), re.sub(r'[Ll]ine \d+, column \d+|\'[^\']*\.mcrl2\'', '', said)

def data(path):
    """The sorts, maps and equations as the tools hold them, a line each, in the order of the alphabet."""
    if run('mcrl22lps', '-q', '-n', '-f', path, path + '.lps')[0] != 0: return None
    code, said = run('lpspp', path + '.lps')
    return sorted(re.split(r'^(?:act|glob|proc|init)\b', said, flags=re.M)[0].split('\n')) if code == 0 else None

def shown(text):
    """Every process inside `rename({}, ..)`. The words of the sections name nothing else, so they can be looked for."""
    out, inside, depth, head = [], False, 0, False
    for t in re.findall(r"%[^\n]*|[A-Za-z_][\w']*|\s+|==|=>|<=|>=|!=|.", text, re.S):
        if t[0] == '%': continue
        if t in ('sort', 'cons', 'map', 'glob', 'var', 'eqn', 'act', 'proc', 'init'):
            inside = t in ('proc', 'init'); head = True
            if t == 'init': out += [t, ' rename({}, ']; head = False; continue
        if inside:
            depth += (t in '([{') - (t in ')]}')
            if t == '=' and head and depth == 0: out.append('= rename({}, '); head = False; continue
            if t == ';': out.append(')'); head = True
        out.append(t)
    return ''.join(out)

def write(name, text):
    p = os.path.join(scratch, name)
    with open(p, 'w') as f: f.write(text)
    return p

def ours(path):
    """The file written again, or None with the message."""
    code, said = run(compiler, 'print', path)
    return (said, '') if code == 0 else (None, 'REFUSED ' * (code == 3) + said)

def grouping(n, a, b):
    """a and b, two texts: how they are the same, 'untried', or 'DIFFERENT'."""
    pa, pb = write(f'{n}.a.mcrl2', shown(a)), write(f'{n}.b.mcrl2', shown(b))
    (ya, sa), (yb, sb) = check(pa), check(pb)
    if None in (ya, yb): return 'untried'
    if (ya, sa) != (yb, sb): return 'DIFFERENT'
    if 'well-formed' not in sa: return 'words'
    la, lb = data(write(f'{n}.c.mcrl2', a)), data(write(f'{n}.d.mcrl2', b))
    if la is None and lb is None: return 'same processes, data untried'
    return 'same processes and data' if la == lb else 'untried' if None in (la, lb) else 'DIFFERENT'

def one(job):
    n, path, text = job
    n = f'{n:05}'
    src = write(f'{n}.mcrl2', text); again, why = ours(src)
    y, said = check(src); body = text
    if not y:
        body = text + '\ninit delta;\n'; z, s2 = check(write(f'{n}.i.mcrl2', body))
        if z: y, said = z, s2
        else: body = text
    v = 'untried' if y is None else 'refused on purpose' if why.startswith('REFUSED') else 'agree' if y == (again is not None) else 'DISAGREE'
    g = ''
    if again is not None and y:
        g = grouping(n, body, again + ('' if body == text else '\ninit delta;\n'))
        w = os.path.join(os.path.dirname(path), 'world.mcrl2')
        if os.path.basename(path) == 'spec.mcrl2' and os.path.exists(w):
            # Of the world the declarations of data: its actions and processes are of the check it was made for.
            wt = re.split(r'^(?=(?:act|proc|init)\b)', open(w).read(), flags=re.M)[0]; wa, _ = ours(write(f'{n}.w.mcrl2', wt))
            if wa is not None: g += '; with world: ' + grouping(n + 'w', text + '\n' + wt + '\ninit delta;\n', again + '\n' + wa + '\ninit delta;\n')
    return path, v, y, g, (why or said if v == 'DISAGREE' else '')

def cases():
    data = ['=>', '||', '&&', '==', '!=', '<', '<=', '>', '>=', 'in', '|>', '<|', '++', '+', '-', '/', 'div', 'mod', '*', '.']
    d = lambda e: f'map f: Nat;\neqn f = {e};\ninit tau;\n'          # p, q, r are unknown: the refusal repeats the whole term
    for a in data:
        for b in data:
            yield f'data {a} {b}', d(f'p {a} q {b} r')
            yield f'data {a} whr {b}', d(f'p {a} q whr z = 1 end {b} r')
        for k in ('exists x: Nat . ', 'forall x: Nat . ', 'lambda x: Nat . ', '!', '-', '#'):
            yield f'data {k}{a}', d(f'{k}p {a} q')
            for b in data:
                yield f'data {a} {k}{b}', d(f'p {a} {k}q {b} r')
                for b2 in (a, '=='): yield f'data {a} {b} {k}{b2}', d(f'p {a} s {b} {k}q {b2} r')
            yield f'data {a} {k} whr {a}', d(f'p {a} {k}q whr z = 1 end {a} r')
            for k2 in ('exists y: Nat . ', '!'): yield f'data {k2}{k}{a}', d(f'{k2}{k}p {a} q')
        yield f'data whr {a}', d(f'p {a} q whr z = 1 end')
        yield f'data whr after {a}', d(f'p whr z = 1 end {a} q')
        yield f'data exists whr {a}', d(f'exists x: Nat . p {a} q whr z = 1 end')
    q = lambda p: f'act a, b, c, d, e; n: Bool;\ninit {p};\n'
    procs = ['+', '||', '||_', '<<', '.', '|']
    heads = {'sum': 'sum x: Bool . ', 'if': '(true) -> ', 'if else': 'true -> e <> ', 'if sum': 'true -> sum x: Bool . ', 'sum if': 'sum x: Bool . true -> '}
    for a in procs:
        for b in procs:
            yield f'process {a} {b}', q(f'a {a} b {b} c')
            for k, h in heads.items():
                yield f'process {a} {k} {b}', q(f'a {a} {h}b {b} c')
                yield f'process {k} {a} else {b}', q(f'{h}a {a} b <> c {b} d')
                yield f'process then {k} {a} else {b}', q(f'true -> {h}a {a} b <> c {b} d')
            yield f'process if {a} else {b}', q(f'true -> a {a} b <> c {b} d')
            yield f'process {a} if {b} else', q(f'e {a} true -> a {b} b <> c {a} d')
            for c in procs: yield f'process {a} {b} {c}', q(f'a {a} b {b} c {c} d')
        yield f'process {a} @', q(f'a {a} b @ 1 {a} c')
        for k, h in heads.items():
            yield f'process {k} {a}', q(f'{h}a {a} b')
            yield f'process {a} {k} @', q(f'c {a} {h}a @ 1 {a} b')
            yield f'process then {k} {a}', q(f'true -> {h}a {a} b')

jobs = []
for p in paths:
    fs = [p] if os.path.isfile(p) else sorted(os.path.join(d, f) for d, _, l in os.walk(p) for f in l if f.endswith('.mcrl2'))
    jobs += [(f, open(f, errors='replace').read()) for f in fs]
if pairs: jobs += list(cases())
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as x: done = list(x.map(one, [(i, *j) for i, j in enumerate(jobs)]))
count = {}
for path, v, y, g, why in done:
    for k in [f'verdict {v}: ' + {True: 'in the language', False: 'not in the language', None: ''}[y]] + (['grouping: ' + x for x in g.split('; ')] if g else []): count[k] = count.get(k, 0) + 1
    if 'DIS' in v or 'DIFFERENT' in g or v == 'untried': print(v, g, path, '\n   ', ' '.join(why.split())[:300])
    elif '-v' in os.environ.get('SHOW', ''): print(v, g, path)
for c in stopped: print(NOT_FINISHED, *c)
for k in sorted(count): print(f'{count[k]:7} {k}')
sys.exit(any('DIS' in d[1] or 'DIFFERENT' in d[3] for d in done))
