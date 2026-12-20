"""What a wiring may say when everything decided is a model's (docs/small.md, "A strict wiring").

A strict wiring names machines, binds each effect to one call of another module, routes what a machine says to what
another hears, and shows functions that tell an event and give what a machine answers. It holds no variable of its own,
decides nothing and computes nothing: a condition, a list made from another, a sum, a loop that is not one call for each
of a machine's values, a function with a body that reads what the program holds: each is a rule outside the models, and
is reported here. A function that reads nothing held (an atomic, stateless operation: bytes, hashes, arithmetic) stays.

`python3 strict.py <folder>...`: each line of each wiring under the folders that breaks this, and their count by file.
`--count`: the counts only. Exit status 1 when there is any.
"""
import sys, os, re

KEYS = ('effect', 'hold', 'public', 'uses', 'on', 'foreign', 'default', 'object', 'of', 'pure', 'trait', 'impl', 'macro',
        'waits', 'time', 'rust', 'shared', 'wait', 'arrives', 'case', 'shell', 'pub', 'models', 'import', 'sort', 'table',
        'given', 'prim', 'change', 'event', 'output', 'alias', 'prompt', 'driven', 'shape', 'question', 'fun', 'include', 'under', 'share', 'view')
COMPUTE = [(r'\bwhen\b', 'a condition'), (r'\bif\(', 'a choice'), (r'\[[^\]]*\bfor\b[^\]]*\bwhen\b|\{[^}]*\bfor\b[^}]*\bwhen\b', 'a list chosen from another'),
           (r'(?<![-<>=!])\s[-+*/]\s(?!>)', 'arithmetic'), (r'#\w|#\[|#\(', 'a count'), (r'\bsum_of\(|\bmost_of\(|\bleast_of\(', 'a sum'),
           (r'\blet\b', 'a value worked out'), (r'&&|\|\||!=|==|<=|>=|\s<\s|\s>\s', 'a comparison'), (r'\+\+', 'lists joined'),
           (r'\bnth\(|\bfront\(|\brest\(|\blast_of\(|\bsome\(|\blowest\(', 'a value chosen')]
ASSIGN = re.compile(r'(?:^|;|->)\s*(\w+)(?:\[[^\]]*\])?\s=\s(?!=)')
STATE = set()                                                  # names of what the wiring holds: tables, variables, machines, held things
MACHINES = set()                                               # the machines of the wiring: what a model is asked through
WIRED = set()                                                  # the functions the wiring writes (fun, on)
METHODS = set()                                                # the lines of `of` blocks: a type's methods, not routes
IMPURE = set()                                                 # functions that read them, themselves or through another

def state(ls):
    """An atomic, stateless operation (it reads nothing the program holds) may stay by hand; one that reads state decides.
    Held: a table or machine (read as name[..] or name.), a variable set by a route (one set only as the program is made is
    configuration), a held thing; and a function that reads any of them."""
    STATE.clear(); IMPURE.clear(); METHODS.clear(); MACHINES.clear(); WIRED.clear(); body = {}; given = set(); keyed = set(); inof = False
    for l in ls:                                               # as the generator reads them (wire.py): from `of T` to `of .`, a line
        k = l.split()[0]                                       # `name(..) [-> T] = body` that is not of the wiring's own kinds
        if k == 'of': inof = l != 'of .'
        elif inof and k not in KEYS and re.match(r'(\w+)\((.*?)\)(?: -> (.*?))? = (.*)$', l): METHODS.add(l)
    routes = ' '.join(l for l in ls if '->' in l and l not in METHODS and not l.startswith(('pub', 'fun', 'on ', 'effect', 'question')))
    for l in ls:
        if m := re.match(r'(?:table|hold) (\w+)', l): keyed.add(m[1])
        elif m := re.match(r'given (\w+)', l): given.add(m[1])
        elif m := re.match(r'(\w+)(?:\[.*?\])? = [\w.]+( given(\(.*\))?)?$', l): keyed.add(m[1]); MACHINES.add(m[1])
        elif m := re.match(r'fun (\w+)', l): body[m[1]] = l.split('=', 1)[1] if '=' in l else ''; WIRED.add(m[1])
        elif m := re.match(r'on \S* ?(\w+)\(', l): body[m[1]] = l.split(' = ', 1)[1] if ' = ' in l else ''; WIRED.add(m[1])
    STATE.update(keyed); STATE.update(g for g in given if g != 'time' and re.search(rf'(?:^|[;>]|\bfor\b[^;]*?)\s*{g}(?:\[[^\]]*\])?\s=\s(?!=)', routes))
    def reads(t):
        return any(re.search(rf'\b{re.escape(n)}\s*[\[.]|\bin {re.escape(n)}\b|#{re.escape(n)}\b|\bfor \S+ in {re.escape(n)}\b', t) for n in keyed) or \
               any(re.search(rf'\b{re.escape(n)}\b(?!\s*\()', t) for n in STATE - keyed) or any(re.search(rf'(?<![:.\w]){re.escape(f)}\(', t) for f in IMPURE)
    grew = True
    while grew:
        grew = False
        for f, b in body.items():
            if f not in IMPURE and reads(b): IMPURE.add(f); grew = True

def lines(path):
    text = open(path).read()
    d = os.path.dirname(path)
    while re.search(r'(?m)^include ', text): text = re.sub(r'(?m)^include (\S+)', lambda m: open(f'{d}/{m[1]}').read(), text)
    text = re.sub(r'%[^\n]*', '', text)
    return [l.strip() for l in re.sub(r'\n[ \t]+', ' ', text).split('\n') if l.strip()]

def computes(t):                                               # a term over constants only is configuration, not a rule
    if not re.search(r'\b(?![A-Z_0-9]+\b)[a-z_]\w*\b(?!\()', re.sub(r'"[^"]*"|\b(?:own|move|copy|made|ask|crate|self|super|as)\b|::\w+', '', t)): return []
    return [why for p, why in COMPUTE if re.search(p, t)]

def given_by_models(v):
    """A default that chooses no value itself: each value in it a model's function asked through its machine
    (`m.f(..)`), around them only the type's constructor and conversions the wiring does not write; no number, no
    text, nothing worked out, no name of the wiring's (a `fun` constant is a value chosen in the wiring)."""
    if not v or computes(v) or re.search(r'"|(?<![\w.])\d', v): return False
    calls = re.findall(r'(?<![\w.:])([a-z_]\w*)\s*\(', v); asked = re.findall(r'\b([a-z_]\w*)\.([a-z_]\w*)\s*\(', v)
    bare = re.findall(r'(?<![\w.:])([a-z_]\w*)\b(?!\s*[(.])', re.sub(r'\b(?:own|move|copy)\b|::\w+', '', v))
    return bool(asked) and not bare and all(m in MACHINES for m, _ in asked) and not (set(calls) & WIRED)

def judge(l):
    """Why this line is a rule outside the models, or None."""
    if l.startswith('under '): l = l.split(': ', 1)[1]
    k = l.split()[0]
    if k in ('pure', 'models', 'import', 'rust', 'foreign', 'public', 'uses', 'shell', 'trait', 'impl', 'prompt', 'driven',
             'alias', 'sort', 'event', 'output', 'prim', 'change', 'shared', 'include', 'share', 'view'): return None   # share, view: names of pubs only (wire.py writes the calls)
    if k == 'given': return None if re.match(r'given time\b', l) else 'a variable of the wiring'
    if k == 'table': return 'a table of the wiring'
    if k == 'question': return 'a question worked out in the wiring'
    if k == 'macro': return 'clauses named in the wiring'
    if k in ('object', 'of'): return 'a type with behaviour of its own' if k == 'object' else None
    if k == 'default': return None if given_by_models(l.split(' = ', 1)[1] if ' = ' in l else '') else 'a value worked out in the wiring'
    if k == 'on':                                                # one call of another module, its arguments as they come, binds; anything more is a rule
        body = l.split(' = ', 1)[1] if ' = ' in l else ''
        name = re.match(r'on \S* ?(\w+)\(', l)
        if name and name[1] not in IMPURE: return None                                 # atomic and stateless: it may stay by hand
        return 'a function with a body' if computes(body) or ';' in body else None
    if k == 'fun':
        if l.split()[1].split('(')[0].split(':')[0] not in IMPURE: return None        # atomic and stateless: it may stay by hand
        body = l.split('=', 1)[1].strip() if '=' in l else ''
        return 'a function that works something out' if computes(body) else None      # a constant, a conversion or one call binds
    if k in ('wait', 'arrives', 'case'): return None
    if k == 'time': return None if ' by ' in l and not computes(l.split(' by ', 1)[1]) else 'the time worked out'
    if k == 'waits': return 'a wait on a variable of the wiring'
    if k == 'hold':
        v = l.split(' = ', 1)[1] if ' = ' in l else ''
        return 'a held value worked out' if v and computes(v) else None
    if k == 'effect':
        if re.match(r'effect [^=]*?\) ?(?::[^=]*)?= ', l) or re.match(r'effect \w+(?::[^=]*)? = ', l): return 'an effect worked out in the wiring'
        by = l.split(' by ', 1)[1] if ' by ' in l else ''
        c = computes(by)
        return f'an effect whose call works out its arguments ({", ".join(c)})' if c else None
    if k == 'pub':
        cs = [c.strip() for c in re.split(r'\s\|\s', l)[1:]]
        bad = []
        for c in cs:
            ck = c.split()[0] if c else ''
            if ck in ('let', 'unless', 'count', 'text', 'gate', 'call', 'keep', 'each', 'all', 'any', 'stir'): bad.append(f'`{ck}`')
            elif computes(c) or ASSIGN.search(c): bad.append(f'`{ck}` works out ({", ".join(computes(c)) or "an assignment"})')
        return 'a function that ' + '; '.join(bad) if bad else None
    if re.match(r'\w+(\[.*?\])? = [\w.]+( given(\(.*\))?)?$', l): return None      # a machine
    if k in ('shape', 'use'): return None if k == 'use' or not computes(l.split(':', 1)[1]) else 'a shape worked out in the wiring'
    meth = re.match(r'\w+\(.*?\)(?: -> .*?)? = (.*)$', l) if l in METHODS else None
    if meth: return 'a method that works something out' if computes(meth[1]) or ';' in meth[1] else None   # a line of an `of` block: `-> T =` is its answer's type, not a variable set
    if '->' in l or re.match(r'\w+(\(.*?\))? = \w+ ->', l):
        rhs = l.split('->', 1)[1]
        why = computes(l.replace('->', ' '))
        if ASSIGN.search(rhs): why.append('a variable set')
        if re.search(r'\bfor \w+(?:, \w+)* in [^;]*\bfor\b', rhs) or re.search(r'\bfor \(', rhs): why.append('a loop over what was worked out')
        if re.search(r'\bthen\b', rhs) and re.search(r'\bthen \w+\([^)]*[\[#]', rhs): why.append('a later event worked out')
        return 'a route that decides or computes: ' + ', '.join(dict.fromkeys(why)) if why else None
    if m := re.match(r'\w+\(.*?\)(?: -> .*?)? = (.*)$', l): return 'a method that works something out' if computes(m[1]) or ';' in m[1] else None      # of a type: one call binds
    return 'not a line a strict wiring has'

def files(roots):
    for r in roots:
        for d, _, fs in os.walk(r):
            if 'generated' in d.split(os.sep): continue
            for f in fs:
                if f.endswith('.txt') and f not in ('breaks.txt', 'faces.txt', 'replaces.txt', 'NEXT.txt') and (f == 'wiring.txt' or open(os.path.join(d, f)).read().lstrip().startswith(('%', 'shell', 'pure', 'models', 'import', 'rust', 'hold', 'effect', 'pub', 'fun', 'on ', 'given', 'event', 'object', 'trait', 'foreign', 'uses', 'public'))):
                    yield os.path.join(d, f)

def main(args):
    count = '--count' in args; roots = [a for a in args if not a.startswith('--')]
    seen, total = set(), 0
    for p in sorted(files(roots)):
        if os.path.basename(p) != 'wiring.txt' and any(open(q).read().find(f'include {os.path.basename(p)}') >= 0 for q in files([os.path.dirname(p)]) if q != p): continue
        ls = lines(p); state(ls)
        bad = [(l, why) for l in ls if (why := judge(l))]
        total += len(bad)
        print(f'{len(bad):5}  {p}')
        if not count:
            for l, why in bad: print(f'       {why}: {l[:150]}')
    print(f'{total:5}  in all')
    return 1 if total else 0

if __name__ == '__main__': sys.exit(main(sys.argv[1:]))
