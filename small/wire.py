#!/usr/bin/env python3
"""The machines joined: wire.py <folder> <out folder>. <folder>/wiring.txt names the machines, one for each value of their
keys, and says what is heard where when one of them says something, or when something comes in. Writes world.rs (the
types, and what the models leave to the program) and joined.rs (docs/small.md)."""
import sys, os, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import small
from small import Toks, rn, seqto, typ, binders, Model
LEV = [['||'], ['&&'], ['==', '!=', '<', '<=', '>', '>=', 'in'], ['+', '++', '-'], ['*', '/']]
def commas(s):                                                  # what lies between the commas of a type, not inside one
    l, n, x = [], 0, ''
    for c in s.replace('->', '\0'):
        n += (c in '(<[') - (c in ')>]')
        if c == ',' and n == 0: l.append(x.strip()); x = ''
        else: x += c
    return [y.replace('\0', '->') for y in l + [x.strip()] if y]
def split_top(s, sep=','):                                     # split at sep outside brackets
    out, d, cur = [], 0, ''
    for ch in s:
        if ch == sep and d == 0: out.append(cur.strip()); cur = ''; continue
        d += ch in '([{<'; d -= ch in ')]}>'; cur += ch
    return out + ([cur.strip()] if cur.strip() else [])

def shared_views(d, text):
    """`share S [derives] | pub ..`: the shell, held once and shared by every S (Arc<Mutex<..>>); each pub named is a
    method of S that takes the lock and calls that pub with the same arguments (`new() -> Self` makes the shell; then S
    is also its Default; `name=pub`: the method `name` calls that pub). `view V key: K [derives] | pub .. [| Trait: pub ..]`: a holder's view of the shared shell, known
    by its key: each pub named is a method of V (of the Trait after `Trait:`) whose first parameter is the view itself.
    In the shell's pubs a view stands for its key (`&V` and `V` are K there); a pub answering V answers a key, and the
    method gives the view of it. A pub answering Result<T, E> answers T in the shell (a call there has no error of its
    own: what it tells is told, as in any shell), and the method Ok(T). Nothing is written in the wiring but the names: these are the object, of, macro and
    default lines the generator reads, made here from the pubs' own signatures."""
    ls = re.sub(r'\n[ \t]+', ' ', text).split('\n')
    sh = [l.strip() for l in ls if l.strip().startswith('share ')]
    if not sh: return text
    shell = next(l.split()[1] for l in ls if l.strip().startswith('shell '))
    path = f'crate::small::{os.path.basename(d)}::shell::{shell}'; held = f'Arc<Mutex<{path}>>'
    m = re.match(r'share (\w+)\s*(\[[^\]]*\])?\s*\|(.*)$', sh[0]); S, Sd, Sp = m[1], m[2] or '', m[3].split()
    views = []
    for l in ls:
        if m := re.match(r'\s*view (\w+) (\w+): (\S+)\s*(\[[^\]]*\])?\s*\|(.*)$', l):
            parts = [x.strip() for x in m[5].split('|')]
            views.append((m[1], m[2], m[3], m[4] or '', parts[0].split(), [(q.split(':')[0].strip(), q.split(':', 1)[1].split()) for q in parts[1:]]))
    vt = {v[0]: v for v in views}
    def isview(ty): return next((v for v in vt if ty.strip() in (v, f'&{v}', f'&mut {v}')), None)
    sigs = {}
    for i, l in enumerate(ls):
        if not (m := re.match(r'\s*pub (\w+)\(', l)): continue
        dpt, j = 1, m.end()
        while dpt: dpt += l[j] == '('; dpt -= l[j] == ')'; j += 1
        params = [tuple(x.strip() for x in q.split(':', 1)) for q in split_top(l[m.end():j - 1])]
        rest = l[j:]; ret = None
        if rm := re.match(r'\s*-> (.*?)(?= \||$)', rest): ret = rm[1].strip(); rest = rest[rm.end():]
        sigs[m[1]] = (params, ret)
        key = lambda ty: vt[isview(ty)][2] if isview(ty) else ty
        sret = ret[7:-1].rsplit(',', 1)[0].strip() if ret and ret.startswith('Result<') else ret     # the shell answers what is inside; the method, Ok of it
        sret = None if sret == '()' else 'u64' if sret == 'usize' else sret     # a count: the model's number in the shell, usize in the method
        ls[i] = l[:m.end()] + ', '.join(f'{n}: {key(ty)}' for n, ty in params) + ')' + (f' -> {vt[sret][2] if sret in vt else sret}' if sret else '') + rest
    def method(name, kind, recv, key=None):
        name, _, pub = name.partition('='); pub = pub or name       # public=pub: the method's name, then the pub it calls
        if pub not in sigs: raise SyntaxError(f'{d}: {kind} names {pub}, not a pub of the shell')
        params, ret = sigs[pub]; ps = params
        if key:
            if not ps or not isview(ps[0][1]): raise SyntaxError(f'{d}: {name}, a method of the view, has no view as its first parameter')
            ps = ps[1:]
        args = ([f'own {key}'] if key else []) + [f'own {n}.{vt[isview(ty)][1]}' if isview(ty) else n if ty.startswith('&') else f'own {n}' if re.fullmatch(r'bool|char|[ui](8|16|32|64|128|size)|f32|f64', ty) else f'move {n}' for n, ty in ps]
        sig = ', '.join([recv] + [f'{n}: {ty}' for n, ty in ps]) if recv else ', '.join(f'{n}: {ty}' for n, ty in ps)
        if ret == 'Self': return f'{name}({sig}) -> Self = {S}(Arc::new(own Mutex::new(own {path}::{pub}({", ".join(args)})!)!)!)'
        call = f'shared_.{pub}({", ".join(args)})!'
        if ret in vt: return f'{name}({sig}) -> {ret} = {ret}(own shared, own {call})'
        return f'{name}({sig})' + (f' -> {ret}' if ret else '') + f' = {call}'
    out = ['import std::sync::{Arc, Mutex, PoisonError}', 'macro shared_ | shared.lock()!.unwrap_or_else(own PoisonError::into_inner)!',
           f'object {S}(shared: {held}) {Sd}'.strip()] + ([f'default {S} = {S}::new()!'] if 'new' in Sp else []) + [f'of {S}']
    out += [method(n, 'share', None if sigs.get(n.partition('=')[2] or n, ([], None))[1] == 'Self' else 'me') for n in Sp]
    for V, k, K, Vd, own, traits in views:
        out += [f'object {V}(shared: {held}, {k}: {K}) {Vd}'.strip(), f'of {V}'] + [method(n, 'view', 'me', k) for n in own]
        for tr, ns in traits: out += [f'of {V} as {tr}'] + [method(n, 'view', 'mut me', k) for n in ns]
    out.append('of .')
    return '\n'.join(l for l in ls if not re.match(r'\s*(share|view) ', l)) + '\n' + '\n'.join(out) + '\n'

def answered(ls):                                               # a function's answer is what a machine says while it is called (docs/small.md):
    out, more, i = [], [], 0                                    # answer m.a(x, y) [= term]: the one said; answers ..: all of them, in order
    for l in ls:
        if not l.strip().startswith('pub ') or not re.search(r'\s\|\s+answers? ', l): out.append(l); continue
        m = re.match(r'(\s*pub \w+(?:<.*?>(?=\())?\(.*?\)(?=\s*(?:->|\||$)))\s*(?:->\s*(.*?))?\s*(\|\s.*)$', l); head, ret, cs = m[1], (m[2] or '').strip(), [c.strip() for c in re.split(r'\s\|\s', ' ' + m[3]) if c.strip()]
        inner = ret[7:-1].rsplit(',', 1)[0].strip() if ret.startswith('Result<') else ret
        keep, resets, ends = [], [], []
        for c in cs:
            a = re.match(r'(answers?) (\w+(?:\[.*?\])?)\.(\w+)(?:\((.*?)\))?(?: = (.*))?$', c)
            if not a: keep.append(c); continue
            i += 1; n = f'answer_{i}'; many = a[1] == 'answers'; ps = [x.strip() for x in (a[4] or 'x').split(',')]
            t = inner[4:-1] if many and inner.startswith('Vec<') else inner[7:-1] if inner.startswith('Option<') else inner
            more += [f'rust Answer{i} = {t}', f'given {n}: List(Answer{i})', f'{a[2]}.{a[3]}({", ".join(ps)}) -> {n} = {n} ++ [{a[5] or (ps[0] if len(ps) == 1 else "(" + ", ".join(ps) + ")")}]']
            resets.append(f'tell {n} = []'); ends.append(f'take {n}' if many else f'give {n}' if inner.startswith(('Option<', 'Vec<')) else f'give nth({n}, 0)' if ret.startswith('Result<') else f'give first_or_default({n})')      # no answer: the type's own default
        out.append(head + (f' -> {ret}' if ret else '') + ' | ' + ' | '.join(resets + keep + ends))
    return more + out
class Wire:
    def __init__(w, d):
        w.d = w.md = d; w.imports = []; w.changes = {}; w.name = os.path.basename(os.path.abspath(d)); w.m, w.mods, w.rust, w.sorts, w.tables, w.given, w.prims, w.funs, w.events, w.outs, w.shapes, w.alias, w.rules, w.questions = {}, {}, {}, Model(), {}, {}, {}, {}, {}, {}, {}, {}, [], {}
        text = open(d+'/wiring.txt').read(); later = []; w.effects, w.pubs, w.shell = {}, [], None; w.known = {}; w.awaits = []; w.pure = False; w.objects, w.of, w.fields = {}, None, (); w.lends = []; w.under = {}; w.objof = {}; w.term_ = ''; w.tenv = {}; w.pubcon = {'Ok': ('Ok', None, 1), 'Err': ('Err', None, 1), 'Some': ('Some', None, 1), 'None': ('None', None, 0)}; w.macros = {}; w.waits = None; w.paths = {}; w.shown = []; w.ons = []; w.holds, w.ops, w.publics, w.traits, w.into, w.time = {}, {}, [], {}, None, None; w.shared = None
        while re.search(r'(?m)^include ', text): text = re.sub(r'(?m)^include (\S+)', lambda m: open(f'{d}/{m[1]}').read(), text)      # a part of the wiring in a file of its own; what it includes is read from this folder
        text = re.sub(r'%[^\n]*', '', text); text = shared_views(d, text)
        for l in answered(re.sub(r'\n[ \t]+', ' ', text).split('\n')):
            if not (l := l.strip()): continue
            cfg = None
            if l.startswith('under '): cfg, l = l[6:].split(': ', 1)      # under CFG: on .. | op(..) = ..: only in a build made so
            k = l.split()[0]; op = None
            if k == 'effect' and ' by ' in l and re.search(r'::|\w\]?\.\w+\(|\)[!?]|\bcaught\b|\binto\b', l.split(' by ', 1)[1]): l, op = l.split(' by ', 1)
            if k == 'effect' and (m := re.search(r' (?=drops \w|fails )', l)): l, op = l[:m.start()], l[m.end():]       # ... drops h[k], i[k]: let go of; ... fails E: what was called ends with that
            if k == 'effect' and op is None and (m := re.match(r'(effect [^=]*?) = (.*)$', l)): l, op = m[1], 'term ' + m[2]      # effect n(args): T = term: what comes of several questions to what is held
            if k == 'hold' and l.split()[1] != '->':                                     # hold name[k: K]: Type [= value]: what the program holds and only hands to what uses it
                m = re.match(r'hold (\w+)(?:\[(.*?)\])?: (.*?)(?: = (.*))?$', l); w.holds[m[1]] = (binders(Toks(m[2] + ']')) if m[2] else [], m[3], m[4]); continue
            if k == 'public': w.public(l[7:]); continue
            if k == 'uses':                                     # uses <folder> as <path>: the public types of another wiring, as its own
                _, o, _, q = l.split(); n = len(w.publics); a = set(w.pubcon); ls = [x[7:] for x in re.sub(r'\n[ \t]+', ' ', re.sub(r'%[^\n]*', '', open(f'{d}/{o}/wiring.txt').read())).split('\n') if x.startswith('public ')]
                for x in ls: w.public(x.strip())
                del w.publics[n:]; names = [re.match(r'\w+', x)[0] for x in ls]; w.lends.append(f'{q}::{{{", ".join(names)}}}'); w.shown = [x for x in w.shown if x not in names]
                for x in names: w.rust.setdefault(x, (x, ''))
                for x in re.sub(r'\n[ \t]+', ' ', re.sub(r'%[^\n]*', '', open(f'{d}/{o}/wiring.txt').read())).split('\n'):      # its traits too: known, written there
                    if x.startswith('trait '): n_, *b_ = [y.strip() for y in x[6:].split(' | ')]; w.known[n_.split()[0]] = (n_.split()[1:], b_)
                continue
            if k == 'on':                                       # on Type name(me, args) -> T = term: what a type is asked; on . name(..): asked of nobody; on Type const X: T = value
                m = re.match(r'on (\S+) (?:const (\w+): (.*?) = (.*)|(\w+)\((.*?)\) -> (.*?) = (.*))$', l); w.ons.append(m.groups()); w.under[len(w.ons) - 1] = cfg; continue
            if k == 'foreign':                                  # foreign path::Name = A(n) | B | C{x, y}: a type of another module, taken apart and made here
                q, _, cs = l[8:].partition(' = '); q, _, as_ = q.partition(' as '); n = as_ or q.split('::')[-1]; w.rust[n] = (q, '')       # ... as N: its constructors are N_A
                for c in cs.split(' | '):
                    c, _, a = c.replace('{', '(').partition('('); v = [x.strip() for x in a[:-1].split(',') if x.strip()]; w.pubcon[f'{n}_{c}'] = (q if c == n or '{' in l and ' | ' not in cs else f'{n}::{c}', v if '{' in l and v and not v[0].isdigit() else None, len(v))
                    if not as_: w.pubcon[c] = w.pubcon[f'{n}_{c}']
                continue
            if k == 'default': n, _, v = l[8:].partition(' = '); w.ons.append(('default', None, None, None, n, '', '', v)); continue      # default Type = term
            if k == 'object':                                   # object Name<..>(field: T, ..) [derives]: what holds things of other modules; of A, B as Trait: each op(args) = term that follows is done by both
                m = re.match(r'object (\w+)(<.*?>)?\((.*)\)(?: \[(.*)\])?$', l); w.objects[m[1]] = (m[2] or '', [[y.strip() for y in x.split(':', 1)] for x in commas(m[3])], m[4] or '', []); w.pubcon[m[1]] = (m[1], [x.split(':')[0].strip() for x in commas(m[3])] or None, len(commas(m[3]))); continue
            if k == 'of': m = re.match(r'of (.*?)(?: as (\w+))?$', l); w.of = None if m[1] == '.' else ([x.strip() for x in m[1].split(',')], m[2]); continue
            if w.of and (m := re.match(r'(\w+)\((.*?)\)(?: -> (.*?))? = (.*)$', l)): [w.objects[x][3].append((w.of[1],) + m.groups() + (cfg,)) for x in w.of[0]]; continue
            if l == 'pure': w.pure = True; continue                 # no machines: functions and types only
            if k == 'trait': n, *b = [x.strip() for x in l[6:].split(' | ')]; w.traits[n.split()[0]] = (n.split()[1:], b); continue
            if k == 'impl': w.into = l[4:].strip(); continue       # what follows is of that trait
            if k == 'macro': a, *b = [x.strip() for x in l[6:].split(' | ')]; w.macros[a] = b; continue       # macro name | clause | ..: what that clause of a function stands for
            if k == 'waits' and len(l.split()) == 2 and l.split()[1] in w.given: w.waits = l.split()[1]; continue     # something is to be done while this holds something
            if k == 'time' and ' = ' in l: w.time = 'term ' + l.split(' = ', 1)[1]; continue
            if k == 'time' and ' by ' in l: w.time = l.split(' by ', 1)[1]; continue
            if k == 'rust':
                n, r = l[5:].split('=', 1); r, _, as_ = r.partition(' as '); w.rust[n.strip()] = (r.strip(), as_.strip())
            elif k == 'shared': w.shared = l.split()[1]                  # shared Name: the program behind a lock, each of its functions through a shared reference
            elif k == 'wait': m = re.match(r'wait (\w+)\((.*?)\)((?: (?:each|last) \w+)*)$', l); w.awaits.append((m[1], m[2], dict(re.findall(r'(each|last) (\w+)', m[3])), []))      # wait name(what it waits on) [each pub] [last pub]: the program's one loop, an async fn that owns it
            elif k == 'arrives': b, _, r = l[8:].partition(' = '); fut, _, g = r.partition(' if '); w.awaits[-1][3].append((b.strip(), fut.strip(), g.strip(), []))      # arrives x = <future> [if <guard>]: one thing it waits on, raw Rust over self and its arguments
            elif k == 'case': p_, _, act = l[5:].partition(' => '); w.awaits[-1][3][-1][3].append((p_.strip(), act.strip()))      # case <pattern> => <Rust>: what is done with what arrived, a function of the program as a rule; skip: not `each`; stop: the loop ends
            elif k == 'shell': _, n, host, err, st = l.split(None, 4); w.shell = (n, host, err, st)          # shell <name> <what does the effects> <error> <what each call is given>
            elif k == 'pub':
                m = re.match(r'pub (\w+(?:<.*?>(?=\())?)\((.*?)\)(?=\s*(?:->|\||$))\s*(?:->\s*(.*?))?\s*(?:\|\s|$)(.*)', l); w.pubs.append((m[1], m[2], (m[3] or '').strip(), [c.strip() for c in re.split(r'\s\|\s', m[4]) if c.strip()], w.into))
            elif k == 'effect':                                 # effect [now|first] [free] name(args)[: what it answers]
                t = Toks(l); t.next(); how = [t.next() for _ in range(3) if t.peek() in ('now', 'first', 'free', 'background')]; n = t.next(); ps = []
                if t.got('('): ps = [] if t.peek() == ')' else binders(t); t.next()
                a = typ(t) if t.got(':') else None
                w.effects[n] = (ps, a, how); w.outs[n] = (ps, None)
                if op: w.ops[n] = op
                if t.got('by'): o = t.next(); later.append(('by', n, o, t))       # ... by op(args): what the host is asked, when it is not that name with all of them
                if a and a != ('name', 'Told') and a != 'Told': w.events[n+'_'] = (ps + [('answer', a)], None)
            elif k == 'models': w.md = os.path.normpath(f'{d}/{l.split()[1]}'); w.name = os.path.basename(os.path.abspath(w.md))     # where the machines' folders are, when not here
            elif k == 'import': w.imports.append(l[7:].strip())
            elif k == 'sort': w.sorts.read(l + ';')
            elif k in ('table', 'given', 'prim', 'change', 'event', 'output'):
                t = Toks(l); t.next(); n = t.next(); ps = []
                if t.got('[') or t.got('('): ps = [] if t.peek() in (')', ']') else binders(t); t.next()
                r = typ(t) if t.got(':') else None
                if k in ('prim', 'change') and ' = ' in l: w.paths[n] = l.split(' = ', 1)[1]       # prim name(args): T = path: a function of another module
                dict(table=w.tables, given=w.given, prim=w.prims, change=w.changes, event=w.events, output=w.outs)[k][n] = (ps, r)
            elif k == 'alias': t = Toks(l); t.next(); m = t.next(); t.want('.'); s = t.next(); t.want('='); w.alias[m, s] = t.next()
            elif l == 'prompt': w.prompt = True                        # a machine says what it has to say before it hears more
            elif k == 'driven': w.driven = l.split()[1:]; [w.load(mo) for mo in w.driven]   # driven m...: machines the program steps itself; their world only
            elif k == 'shape': later.append(l)
            elif k == 'question': later.append(l)
            elif k == 'fun': t = Toks(l); t.next(); n = t.next(); ps = []; t.got('(') and (ps := binders(t), t.want(')')); t.want(':'); r = typ(t); t.want('='); assert n not in w.funs, f'{n}: a fun of that name is there already'; w.funs[n] = (ps, r, t)
            elif '->' not in l: w.machine(Toks(l))
            else: later.append(l)
        w.fails = {o[4] for o in w.ons if o[0] == '.' and (o[6] or '').startswith('Result<')}
        for s, dd in w.sorts.sorts.items(): assert dd[0] == 'struct', s
        w.con = {}
        for s, dd in w.sorts.sorts.items():
            for c, fs, _ in dd[1]: w.con.setdefault(c, []).append((None, s, fs))
        for mo, (m, _) in w.mods.items():
            if mo in getattr(w, 'driven', ()): continue          # its constructors are no names of the wiring
            for s, dd in m.sorts.items():
                if dd[0] == 'struct':
                    for c, fs, _ in dd[1]: w.con.setdefault(c, []).append((mo, s, fs))
        for n, (ps, r, t) in w.funs.items(): w.funs[n] = (ps, r, w.all(t))
        w.by = {l[1]: (l[2], w.args(l[3]) if l[3].got('(') else []) for l in later if l[0] == 'by'}; later = [l for l in later if l[0] != 'by']
        for l in later:
            try: (w.shape if l.startswith('shape') else w.question if l.startswith('question') else w.rule)(l)
            except Exception as e: raise SyntaxError(f'{e}\n  in: {l[:160]}') from None
        if os.path.exists(f'{d}/compose.mcrl2'): w.compose(f'{d}/compose.mcrl2')
    def public(w, l):                                           # public Name[(fields)] [[more it derives]] [= A | B(T)]: a type the application sees, its values written as any other's
        m = re.match(r'(\w+)(?:\((.*?)\))?(?: \[(.*?)\])?(?: = (.*))?$', l); n, fs, ds, cs = m.groups(); ds = (ds or '').split(); by = ds[ds.index('by') + 1] if 'by' in ds else None; ds = ['Clone'] + ds[ds.index('by') + 2:] if by else ds; w.shown += [n] * ('Display' in ds); ds = ' '.join(x for x in ds if x != 'Display'); d = f'#[derive({", ".join(([] if by or ds.startswith("only") else ["Debug", "Clone", "PartialEq", "Eq", "PartialOrd", "Ord", "Hash"]) + ds.replace("only", "").split())})]\n'; w.rust[n] = (n, '')
        if cs:
            w.publics.append(f'{d}pub enum {n} {{ {", ".join(("#[default] " if "Default" in (ds or "") and i == 0 else "") + c for i, c in enumerate(cs.split(" | ")))} }}')
            for c in cs.split(' | '):
                if m := re.match(r'(\w+)\s*\{(.*)\}$', c.strip()): fs = [x.split(':')[0].strip() for x in commas(m[2])]; w.pubcon[m[1]] = w.pubcon[f'{n}_{m[1]}'] = (f'{n}::{m[1]}', fs, len(fs)); continue      # C { f: T, .. }: a variant with named fields
                c, _, a = c.partition('('); w.pubcon[c.strip()] = w.pubcon[f'{n}_{c.strip()}'] = (f'{n}::{c.strip()}', None, len(commas(a[:-1])))
        elif re.match(r'\w+: ', fs or ''):
            l = [[y.strip() for y in x.split(':', 1)] for x in commas(fs)]; w.pubcon[n] = (n, [f for f, _ in l], len(l))
            w.publics.append(f'{d}pub struct {n} {{ {", ".join(f"pub {f}: {t}" for f, t in l)} }}\nimpl {n} {{ {" ".join(f"pub(crate) fn {f}(&self) -> &{t} {{ &self.{f} }}" for f, t in l)} }}')
            if by: w.publics.append(f'impl PartialEq for {n} {{ fn eq(&self, o: &Self) -> bool {{ self.{by} == o.{by} }} }}\nimpl Eq for {n} {{}}\nimpl PartialOrd for {n} {{ fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {{ Some(self.cmp(o)) }} }}\nimpl Ord for {n} {{ fn cmp(&self, o: &Self) -> std::cmp::Ordering {{ self.{by}.cmp(&o.{by}) }} }}\nimpl std::hash::Hash for {n} {{ fn hash<H: std::hash::Hasher>(&self, h: &mut H) {{ self.{by}.hash(h); }} }}\nimpl core::fmt::Debug for {n} {{ fn fmt(&self, f: &mut core::fmt::Formatter<\'_>) -> core::fmt::Result {{ write!(f, "{n}({{:02x?}})", self.{by}) }} }}')
        else: l = commas(fs or ''); w.pubcon[n] = (n, None, len(l)); w.publics.append(f'{d}pub struct {n}({", ".join("pub " + x for x in l)});\nimpl {n} {{ pub(crate) fn it(&self) -> &{l[0]} {{ &self.0 }} }}')
    def made(w, f, vs):                                         # one of those, with these in it; in a pattern too
        p, fs, n = w.pubcon[f]; return p + (f' {{ {", ".join(f"{a}: {v}" for a, v in zip(fs, vs))} }}' if fs else f'({", ".join(vs)})' if vs else '')
    def question(w, l):                                         # question name(params): type = term; a machine's action asks whether it may happen now
        t = Toks(l); t.next(); n = t.next(); ps = []
        if t.got('('): ps = binders(t); t.want(')')
        t.want(':'); r = typ(t); t.want('='); w.questions[n] = (ps, r, w.all(t))
    def all(w, t):
        e = w.term(t)
        if t.peek(): raise SyntaxError(f'after {" ".join(t.t[max(0, t.i-12):t.i])}: {t.peek()}')
        return e
    def load(w, mo):
        if mo not in w.mods: w.mods[mo] = small.load(f'{w.md}/{mo}')
        return w.mods[mo]
    def ours(w, s, m, mo):
        """A role's term written in the wiring: each of the role's sorts named by its module (`State::st(.., Class::no)`)."""
        for so in sorted(m.sorts, key=len, reverse=True): s = re.sub(rf'(?<![\w:]){so}::', f'super::{w.name}_{mo}::{so}::', s)
        for f in sorted(set(m.maps) | set(m.eqns), key=len, reverse=True): s = re.sub(rf'(?<![\w:.]){rn(f)}\(w\b', f'super::{w.name}_{mo}::{rn(f)}(w', s)
        return s
    def machine(w, t):
        n = t.next()
        if n == 'use': w.load(t.next()); return
        ks = []
        if t.got('['): ks = binders(t); t.want(']')
        t.want('='); mo = t.next(); t.want('.'); pr = t.next(); gv = t.got('given'); fresh = w.args(t) if gv and t.got('(') else None
        m, wd = w.load(mo); g = small.Gen(m, wd); g.asked = small.asks(f'{w.md}/{mo}/faces.txt'); fc = open(f'{w.md}/{mo}/faces.txt').read()
        vs = seqto(Toks(re.search(rf'^open {pr}\((.*)\)\s*$', fc, re.M)[1] + ')'), ')')
        new = None if gv else (f'w.{rn(e[1])}()' if e[0] == 'id' and (e[1] in w.funs or e[1] in w.prims or e[1] in w.given) else 'Default::default()' if e in (('set', []), ('list', [])) or e[0] == 'lam' and isinstance(ty, tuple) and (mo, ty[2]) in w.alias else w.ours(g.own_(e, {}, ty), m, mo) for e, (_, ty) in zip(vs, m.procs[pr][0]))
        if new is not None:                                     # a member whose process takes its key first is made with its key
            new = list(new)
            if ks and [str(ty) for _, ty in m.procs[pr][0][:len(ks)]] == [str(ty) for _, ty in ks]: new[:len(ks)] = ['k.clone()'] if len(ks) == 1 else [f'k.{i}.clone()' for i in range(len(ks))]
            new = ', '.join(new)
        w.m[n] = dict(keys=ks, mo=mo, mod=f'{w.name}_{mo}', proc=pr, gen=g, new=new, opens=re.search(rf'^open {pr}\((.*)\)\s*$', fc, re.M)[1], fresh=fresh, says=small.faces(f'{w.md}/{mo}/faces.txt')[pr], pars=dict(m.procs[pr][0]))
    # ---- terms
    def args(w, t, end=')'):
        r = []
        if t.got(end): return r
        while True:
            r.append(w.term(t))
            if t.got(end): return r
            t.want(',')
    def term(w, t, l=0):
        if l == len(LEV): return w.un(t)
        a = w.term(t, l+1)
        while t.peek() in LEV[l] and not (t.peek() == 'in' and getattr(t, 'let_', 0)): o = t.next(); a = ('op', o, a, w.term(t, l+1))
        return a
    def un(w, t):
        if t.peek() in ('!', '#'): return ('un', t.next(), w.un(t))
        x = t.next()
        if x == '(':
            a = w.term(t)
            if t.got(','): a = ('pair', [a] + w.args(t))
            else: t.want(')')
        elif x in '{[':
            end = dict(zip('{[', '}]'))[x]; k = 'set' if x == '{' else 'list'
            if t.got(end): return (k, [])
            e = w.term(t)
            if t.peek() == 'for': ms = w.mods_(t); t.want(end); return ('all', k, e, ms)
            return (k, [e] + (w.args(t, end) if t.got(',') else (t.want(end), [])[1]))
        elif x.isdigit(): a = ('num', x)
        elif x[0] == '"': a = ('str', x)
        elif x == 'inside': a = ('inside', w.un(t))             # what a shared thing holds, looked into where it is
        elif x == 'by' and t.peek(1) == ':': n = t.next(); t.next(); return ('each', n, w.term(t))     # by x: term: a function
        elif x == 'let': n = t.next(); t.want('='); t.let_ = getattr(t, 'let_', 0) + 1; v = w.term(t); t.let_ -= 1; t.want('in'); return ('let', n, v, w.term(t))
        elif x in w.m and t.peek() == '.' and t.peek(2) == '(' and t.peek(1) in w.m[x]['gen'].m.maps and t.peek(1) not in w.m[x]['pars']: t.next(); f = t.next(); t.want('('); a = ('mod', w.m[x]['mo'], f, w.args(t))      # a question its model answers: one of its maps
        elif x in w.m and t.peek() in ('[', '.'): t.i -= 1; a = ('read',) + w.ev(t)[1:]
        elif x in w.mods and t.peek() == '.': t.next(); f = t.next(); t.want('('); a = ('mod', x, f, w.args(t))
        elif x in w.holds and w.holds[x][0] and t.peek() == '[': t.next(); a = ('hold', x, w.args(t, ']'))
        elif x == 'found' and t.peek() in w.tables: n = t.next(); t.want('['); a = ('found', n, w.args(t, ']'))      # what is there under that key: one, or none
        elif x in w.tables and t.peek() == '[': t.next(); a = ('tab', x, w.args(t, ']'))
        elif x in ('own', 'move') and t.peek() and re.match(r'[\w"\[{]', t.peek()) and t.peek() not in ('in', 'for', 'when'): a = (x, w.un(t))      # given away: a copy, or itself
        elif t.peek() == ':' and t.peek(1) == ':':              # path::fn(args): a function of another module
            while t.peek() == ':' and t.peek(1) == ':': t.i += 2; x += '::' + t.next()
            a = w.asked_(t, ('path', x, w.args(t))) if t.got('(') else ('const', x)
        elif t.got('('): a = ('app', x, w.args(t))
        else: a = ('id', x)
        while t.got('.'):
            f = t.next(); a = w.asked_(t, ('call', a, f, w.args(t))) if t.got('(') else ('dot', a, f)      # x.f(args): a method
        return a
    def asked_(w, t, a):                                        # ! cannot fail; or none: a list, empty when it fails or is not there; else the failure goes on
        if t.got('!'): return a + ('',)
        if t.peek() == 'or' and t.peek(1) == 'none': t.i += 2; return a + ('.into_iter().collect::<Vec<_>>()',)
        if t.peek() == 'but': t.next(); return a + (f' but {t.next()}',)            # but NotFound: a list, empty then; any other failure goes on
        return a + ('?',)
    def mods_(w, t):                                            # for p in s ... when c
        ms = []
        while t.peek() in ('for', 'when', 'if'):
            if t.next() == 'for': p = w.un(t); t.want('in'); ms.append(('for', p, w.term(t)))
            else: ms.append(('when', w.term(t)))
        return ms
    def ev(w, t):                                               # machine[keys].action(args)
        n = t.next(); ks = []
        if t.got('['): ks = w.args(t, ']')
        t.want('.'); a = t.next(); return ('ev', n, ks, a, w.args(t) if t.got('(') else [])
    def rule(w, l):
        t = Toks(l)
        if t.peek() in w.effects and t.peek(1) in ('(', '='):                               # what came of an effect: name(args) = answer -> ...
            n = t.next(); a = w.args(t) if t.got('(') else []; left = ('in', n+'_', a + [w.un(t)]) if t.got('=') else ('in', n, a)
        elif t.peek() in w.events: n = t.next(); left = ('in', n, w.args(t) if t.got('(') else [])
        elif t.peek() in w.m: left = w.ev(t)
        else: raise NameError(f'{t.peek()}: neither a machine nor something that comes in')
        t.want('->'); ts = w.targets(t)
        if t.peek(): raise SyntaxError(f'after {" ".join(t.t[max(0, t.i-12):t.i])}: {t.peek()}')
        w.rules.append((left, ts))
    def targets(w, t):
        ts = []
        while t.peek():                                         # nothing after the arrow: nobody hears it
            x = t.peek()
            if x == 'out': t.next(); n = t.next(); w.outs[n]; e = ('out', n, w.args(t) if t.got('(') else [])
            elif x == 'then': t.next(); n = t.next(); w.events[n]; w.later = True; e = ('then', n, w.args(t) if t.got('(') else [])
            elif x == 'wake': t.next(); n = t.next(); e = ('wake', n, w.args(t, ']') if t.got('[') else [])
            elif x in w.given: t.next(); t.want('='); e = ('give', x, w.term(t))
            elif x in w.events: t.next(); e = ('in', x, w.args(t) if t.got('(') else [])
            elif x in w.tables or x in w.m:
                t.next(); ks = w.args(t, ']') if t.got('[') else []
                if t.got('.'): a = t.next(); e = ('ev', x, ks, a, w.args(t) if t.got('(') else [])
                else:
                    o = t.next(); o += t.next() if o in '+-' else ''
                    e = (('kill', x, ks) if t.got('none') else ('new', x, ks, (t.want('new'), t.want('('), w.args(t))[2])) if x in w.m else ('put', x, ks, o, w.term(t))
            else: raise NameError(f'{x}: nothing that hears, in: {" ".join(t.t)[:80]}')
            ts.append((e, w.mods_(t)))
            if not t.got(';'): break
        return ts
    def compose(w, path):
        """The folder's roles together, in mCRL2: `init hide(H, allow(A, comm(C, P || Q || ...)))`. Each process of the
        parallel is the machine of the wiring that runs it; each `a | b | .. -> r` of C is one machine's action heard by the
        others, the same data in the same order: a route, written here and nowhere else. r in H stays inside; r in A only
        is the program's as well, the event r of the wiring. Every action of every process is in C or in A."""
        src = re.sub(r'%[^\n]*', '', open(path).read()); init = re.search(r'\binit\b(.*);', src, re.S)[1]
        def args(s, i):                                         # the arguments of the call whose ( is at i, split at the top
            out, d, j = [], 0, i + 1
            for k in range(i, len(s)):
                d += {'(': 1, '{': 1, '[': 1, ')': -1, '}': -1, ']': -1}.get(s[k], 0)
                if d == 1 and s[k] == ',': out.append(s[j:k]); j = k + 1
                if d == 0: out.append(s[j:k]); return [x.strip() for x in out]
            raise SyntaxError(f'{path}: unclosed')
        def op(s, name):
            m = re.match(rf'\s*{name}\s*\(', s)
            return args(s, m.end() - 1) if m else None
        def names(s): return [x.strip() for x in s.strip().strip('{}').split(',') if x.strip()]
        al = {}                                                 # sort A = B;: one sort by two names (shared by the roles)
        for b in re.findall(r'\bsort\b(.*?)(?=\b(?:act|proc|init|map|eqn|var|cons|glob)\b|\Z)', src, re.S):
            al.update(re.findall(r'(?:^|;)\s*(\w+)\s*=\s*(\w+)\s*(?=;)', b))
        same = lambda ty: re.sub(r'\w+', lambda m: al.get(m[0], m[0]), str(ty))
        e, hid, allowed = init, set(), None
        if (a := op(e, 'hide')): hid, e = set(names(a[0])), a[1]
        if (a := op(e, 'allow')): allowed, e = set(names(a[0])), a[1]
        ren = []                                                # rename({x -> y}, ..): the program tells y, the one machine (or family) that does x hears it
        if (a := op(e, 'rename')): ren, e = names(a[0]), a[1]
        if not (a := op(e, 'comm')): raise SyntaxError(f'{path}: init is hide(H, allow(A, [rename(R,] comm(C, P || ..)))')
        comms, par = names(a[0]), a[1]
        if allowed is None: raise SyntaxError(f'{path}: no allow: what may happen is not said')
        parts, d, j = [], 0, 0
        for k, c in enumerate(par):
            d += {'(': 1, '{': 1, '[': 1, ')': -1, '}': -1, ']': -1}.get(c, 0)
            if d == 0 and par[k:k+2] == '||': parts.append(par[j:k]); j = k + 2
        parts.append(par[j:]); comp = []
        for x in parts:                                         # P(..), or a family's member: sum k: K . P(k, ..), its key its first parameters
            P = re.match(r'[\s(]*(?:sum\s+[^.]*\.\s*)?\(?\s*([A-Za-z_]\w*)', x)[1]; ns = [n for n, m in w.m.items() if m['proc'] == P]
            if len(ns) != 1: raise SyntaxError(f'{path}: {P} is run by {len(ns)} machines of the wiring, not one')
            if ns[0] in comp: raise SyntaxError(f'{path}: {P} twice in the parallel: a family is written once')
            comp.append(ns[0])
        if left := [n for n in w.m if n not in comp]: raise SyntaxError(f'{path}: {left} not in the parallel')
        def own(n):                                             # the actions of the machine's process and those it goes on as
            m = w.m[n]; spec = re.sub(r'%[^\n]*', '', open(f'{w.md}/{m["mo"]}/spec.mcrl2').read()); body = {}
            for b in re.findall(r'\bproc\b(.*?)(?=\b(?:act|map|eqn|var|sort|init|cons|glob)\b|\Z)', spec, re.S):
                for d_ in b.split(';'):
                    if mm := re.match(r'\s*(\w+)\s*(?:\(.*?\))?\s*=(.*)', d_, re.S): body[mm[1]] = mm[2]
            seen, todo, ids = set(), [m['proc']], set()
            while todo:
                q = todo.pop()
                if q in seen or q not in body: continue
                seen.add(q); ws = set(re.findall(r'\b\w+\b', body[q])); ids |= ws; todo += [x for x in ws if x in body]
            return [x for x in m['gen'].m.acts if x in ids]
        acts = lambda n: w.m[n]['gen'].m.acts; said = set(); mine = {n: set(own(n)) for n in comp}      # what each process does (one module may hold several)
        for c in comms + ren:
            m = re.fullmatch(r'\s*(\w+(?:\s*\|\s*\w+)' + ('*' if c in ren else '+') + r')\s*->\s*(\w+)\s*', c)
            if not m: raise SyntaxError(f'{path}: {c}: not a | b -> c' + (' (a rename: x -> y)' if c in ren else ''))
            if c in ren and '|' in m[1]: raise SyntaxError(f'{path}: {c}: a rename renames one action')
            xs, res = [x.strip() for x in m[1].split('|')], m[2]; snd, rcv, used, also = None, [], set(), []
            for x in xs:
                s_ = [n for n in comp if x in w.m[n]['says'] and n not in used]
                h_ = [n for n in comp if x in mine[n] and x not in w.m[n]['says'] and n not in used]
                if snd is None and s_ and not h_: snd = (s_[0], x); also = [(n2, x) for n2 in s_[1:]]; used |= set(s_)      # said by one, or by several (each heard alike)
                elif len(h_) == 1: rcv.append((h_[0], x)); used.add(h_[0])
                else: raise SyntaxError(f'{path}: {c}: {x} is said or heard by {s_ + h_}, not one machine')
            if not rcv or snd is None and (res in hid or res not in w.events): raise SyntaxError(f'{path}: {c}: one machine says it, the others hear it; or the program tells it (an event of the wiring, allowed) and they all hear it')
            n, x = snd or rcv[0]; ty = w.m[n]['gen'].args(acts(n)[x])
            def keyed(n2, x2):                                  # does the member hear x2 by its key: True if each time its process does x2
                m = w.m[n2]; ps, ss = m['gen'].m.procs[m['proc']]  # its key parameters come first, False if some time not,
                kn = [('id', p) for p, _ in ps[:len(m['keys'])]]; firsts = []      # None if it never does x2 there or has no key parameter
                def walk(b):
                    if isinstance(b, (list, tuple)):
                        if len(b) > 2 and b[0] == 'act' and b[1] == x2 and isinstance(b[2], list): firsts.append(b[2][:len(kn)] == kn)
                        for y in b: walk(y)
                walk(ss); return None if len(ps) <= len(m['keys']) or not firsts else all(firsts)
            def heard(n2, x2):                                  # a family's member hears what carries its key first: which one hears is in the data.
                ks = w.m[n2]['keys']                            # An action of a member not done with its key first says no one member: refused,
                if ks and keyed(n2, x2) is False: raise SyntaxError(f'{path}: {c}: {n2}.{x2} is not done with the key first: which member hears it is not in the data (a role says it to each, by its key)')
                if ks and [same(k) for _, k in ks] != [same(k) for k in ty[:len(ks)]]: raise SyntaxError(f'{path}: {c}: {n2} is a family: which one hears is not in the data (its key first)')
                return [('id', f'x{i}') for i in range(len(ks))]
            for n2, x2 in rcv:
                if same(w.m[n2]['gen'].args(acts(n2)[x2])) != same(ty): raise SyntaxError(f'{path}: {c}: {n}.{x} and {n2}.{x2} carry different data')
            if snd and any(r_[0][0] == 'ev' and r_[0][1] == n and r_[0][3] == x for r_ in w.rules): raise SyntaxError(f'{path}: {n}.{x} is routed here and in the wiring')
            vs = [('id', f'x{i}') for i in range(len(ty))]; ts = [(('ev', n2, heard(n2, x2), x2, vs), []) for n2, x2 in rcv]
            if snd is None:                                     # the program tells it, every one of them hears it
                if res not in allowed: raise SyntaxError(f'{path}: {res} is the program\'s: allow it')
                if len(w.events[res][0]) != len(ty): raise SyntaxError(f'{path}: {c}: the event {res} carries {len(w.events[res][0])} values, the actions {len(ty)}')
                if any(r_[0][0] == 'in' and r_[0][1] == res for r_ in w.rules): raise SyntaxError(f'{path}: {res} is routed here and in the wiring')
                w.rules.append((('in', res, vs), ts)); said |= set(rcv); continue
            if res not in hid:
                if res not in allowed: raise SyntaxError(f'{path}: {res} is neither hidden nor allowed: it never happens')
                if res not in w.events: raise SyntaxError(f'{path}: {res} is the program\'s: the wiring hears it as `event {res}`')
                ts.append((('in', res, vs), []))
            elif res not in allowed: raise SyntaxError(f'{path}: {res} is hidden but not allowed: it never happens')
            for n, x in [(n, x)] + also:
                if any(r_[0][0] == 'ev' and r_[0][1] == n and r_[0][3] == x for r_ in w.rules): raise SyntaxError(f'{path}: {n}.{x} is routed here and in the wiring')
                if same(w.m[n]['gen'].args(acts(n)[x])) != same(ty): raise SyntaxError(f'{path}: {c}: {n}.{x} carries other data')
                w.rules.append((('ev', n, [('id', k) for k, _ in w.m[n]['keys']], x, vs), ts)); said |= {(n, x)} | set(rcv)
        for n in comp:
            for x in own(n):
                if (n, x) not in said and x not in allowed: raise SyntaxError(f'{path}: {n}.{x} is neither in comm nor allowed: it never happens')
    def path(w, mo, s): return f'super::{w.name}_{mo}::{s}' if mo else s
    def cons(w, c, at):                                         # whose constructor: of the module spoken to, of the wiring, or of the one that has it
        l = w.con.get(c, []); l = [x for x in l if x[0] == at] or [x for x in l if x[0] is None] or l
        if not l: return None
        if len(l) > 1: raise NameError(f'{c}: of {[x[:2] for x in l]}')
        return l[0]
    def key(w, ks, env): k = [w.val(x, env) for x in ks]; return k[0] if len(k) == 1 else f'({", ".join(k)})'
    def val(w, e, env, at=None):
        k = e[0]; w.env = env
        if k == 'num': return e[1]
        if k == 'str': return f'{e[1]}.to_string()'
        if k == 'let': return f'{{ let {rn(e[1])} = &{w.val(e[2], env)}; {w.val(e[3], set(env) | {e[1]}, at)} }}'
        if k in ('set', 'list'): return 'Default::default()' if not e[1] else f'{"BTreeSet::from" if k == "set" else "vec!"}{"(" if k == "set" else ""}[{", ".join(w.val(x, env, at) for x in e[1])}]{")" if k == "set" else ""}'
        if k == 'pair': return f'({", ".join(w.val(x, env, at) for x in e[1])})'
        if k == 'id':
            x = e[1]
            if x in ('true', 'false'): return x
            if x in w.fields and x not in env: return f'self.{x}.clone()'
            if x in env: return f'{rn(x)}.to_vec()' if isinstance(w.tenv.get(x), tuple) and w.tenv[x][0] == 'List' else f'{rn(x)}.clone()'
            if x in w.pubcon: return w.made(x, [])
            if x.isupper() and len(x) > 1: return x                # a constant
            if x in w.tables: return f'{w.W}.{x}.clone()'          # a table, gone through: its keys with what each has
            if x in w.given or x in w.funs: return f'{w.W}.{rn(x)}()'
            c = w.cons(x, at)
            if not c and x in w.holds and not w.holds[x][0] and w.holds[x][2]: return f'self.{x}.clone()'
            if not c: raise NameError(x)
            return f'{w.path(c[0], c[1])}::{rn(x)}'
        if k == 'all':
            env2, pre, post = w.loops(e[3], env, True); return f'{{ let mut got = {"BTreeSet" if e[1] == "set" else "Vec"}::new(); {pre} got.{"insert" if e[1] == "set" else "push"}({w.val(e[2], env2, at)}); {post} got }}'
        if k == 'app':
            f, a = e[1], e[2]
            if f in w.pubcon: return w.made(f, [w.val(y, env) for y in a])
            if f == 'text' and f not in w.prims and f not in w.funs: return f'format!({a[0][1]}{"".join(", " + w.ref(y, env) for y in a[1:])})'
            if f == 'if': return f'if {w.val(a[0], env)} {{ {w.val(a[1], env, at)} }} else {{ {w.val(a[2], env, at)} }}'
            if f in ('min', 'max'): return f'std::cmp::{f}({w.val(a[0], env)}, {w.val(a[1], env)})'
            if f == 'ahead': return f'{w.ref(a[0], env)}.iter().next().cloned().into_iter().collect::<Vec<_>>()'      # the first, if there is one
            if f == 'cut': return f'cut(&{w.ref(a[0], env)}, {w.val(a[1], env)}, |x| {w.W}.{rn(a[2][1])}(x))'
            if f in w.prims or f in w.funs or f in w.given or f == 'read' or f == 'write' and any(x[2] for x in w.shapes.values()): return f'{w.W}.{rn(f)}({", ".join(w.ref(x, env) for x in a)})'
            if f in w.questions and w.W != 'w': return f'self.{rn(f)}({", ".join(w.ref(x, env) for x in a)})'      # another question
            c = w.cons(f, at)
            if c: return f'{w.path(c[0], c[1])}::{rn(f)}({", ".join(w.val(x, env, c[0]) for x in a)})'
            if f in w.holds: return f'(self.{f})({", ".join(w.arg(x, env) for x in a)})'       # a function that is held
            return f'{f}({", ".join(w.arg(x, env) for x in a)})' + '?' * (f in w.fails)         # one of fun.rs, or of `on .`
        if k == 'mod': return f'super::{w.name}_{e[1]}::{rn(e[2])}({"w" if w.W == "w" else "&self.w"}, {", ".join(w.ref(x, env) for x in e[3])})'
        if k == 'each' and e[1] == 'none': return f'move || {w.val(e[2], env)}'
        if k == 'each': return f'|{rn(e[1])}| {w.val(e[2], set(env) | {e[1]})}'
        if k == 'own': return w.val(e[1], env)
        if k == 'found': return f'{w.W}.{e[1]}.get(&{w.key(e[2], env)}).into_iter().cloned().collect::<Vec<_>>()'
        if k == 'const': return e[1]
        if k == 'move': return f'{rn(e[1][1][1])}.{e[1][2]}' if e[1][0] == 'dot' else f'self.{e[1][1]}' if e[1][1] in w.fields else rn(e[1][1])
        if k in ('path', 'call'):
            v, how = (f'{e[1]}({", ".join(w.arg(x, env) for x in e[2])})', e[3]) if k == 'path' else (f'{w.on_(e[1], env)}.{rn(e[2])}({", ".join(w.arg(x, env) for x in e[3])})', e[4])
            return v + how if not how.startswith(' but ') else f'match {v} {{ Ok(x) => vec![x], Err(e) if e.kind() == std::io::ErrorKind::{how[5:]} => vec![], Err(e) => return Err(e.into()) }}'
        if k == 'dot' and e[2].isdigit(): return f'{w.ref(e[1], env)}.{e[2]}.clone()'
        if k == 'dot' and e[1][0] == 'id' and e[2] in w.objof.get(e[1][1], ()): return f'{rn(e[1][1])}.{rn(e[2])}.clone()'
        if k == 'dot': return f'{w.val(e[1], env)}.{rn(e[2])}().clone()'
        if k == 'read' and e[3] in w.m[e[1]]['gen'].m.acts:     # may the machine do this now?
            _, n, ks, a, args = e; m = w.m[n]; act = w.act(e, env); W = w.W.replace('self.', '&self.') if w.W != 'w' else 'w'
            if not m['keys']: return f'self.{n}.can({W}, &{act})'
            return f'self.{n}.get(&{w.key(ks, env)}).is_some_and(|m| m.can({W}, &{act}))'
        if k in ('tab', 'read'): return f'{w.ref(e, env)}.clone()' if k == 'tab' or not w.one(e) else f'{w.one(e)}.clone()'
        if k == 'un': return f'!({w.val(e[2], env)})' if e[1] == '!' else f'({w.ref(e[2], env)}.len() as u64)'
        if len(e) != 4: raise SyntaxError(f'no value: {e}')
        _, o, a, b = e
        if o in ('!=', '==') and ('num', '0') in (a, b):             # #[x for x in s when c] != 0: whether one is, stopping at the first
            l = a if b == ('num', '0') else b
            if l[0] == 'un' and l[1] == '#' and l[2][0] == 'all':
                env2, pre, post = w.loops(l[2][3], env, True); w.qn = getattr(w, 'qn', 0) + 1; q = f"'q{w.qn}"
                return f'{"!" if o == "==" else ""}({q}: {{ {pre} break {q} true; {post} false }})'
        if o == '==' and a[0] == 'read' and w.m[a[1]]['keys'] and not a[4] and w.m[a[1]]['pars'].get(a[3]) in w.m[a[1]]['gen'].m.sorts:
            return f'self.{a[1]}.get(&{w.key(a[2], env)}).is_some_and(|m| m.{rn(a[3])} == {w.val(b, env, w.m[a[1]]["mo"])})'    # a sort of the model's own has no first value: false of one not there
        if o == 'in':
            if b[0] == 'id' and b[1] in w.tables: return f'{w.W}.{b[1]}.contains_key({w.ref(a, env)})'
            if b[0] == 'id' and b[1] in w.m and w.m[b[1]]['keys']: return f'self.{b[1]}.contains_key({w.ref(a, env)})'
            return f'{w.ref(b, env)}.contains({w.ref(a, env)})'
        if o == '++':                                           # one list, made once
            l = [b]
            while a[0] == 'op' and a[1] == '++': l.insert(0, a[3]); a = a[2]
            return '{ let mut got = Vec::new(); ' + ' '.join(f'got.extend({w.val(x, env, at)});' for x in [a] + l if x != ('list', [])) + ' got }'
        return f'({w.val(a, env, at)} {o} {w.val(b, env, at)})'
    def arg(w, e, env): return w.val(e, env) if e[0] in ('own', 'move') else w.ref(e, env)
    def on_(w, e, env):                                         # what a method is asked of: where it is
        if e == ('id', 'itself'): return 'self'                # the program
        if e[0] == 'id': return f'self.{e[1]}' if e[1] in w.fields or e[1] in w.holds and e[1] not in env else rn(e[1]) if e[1] in env else w.ref(e, env)
        if e[0] == 'dot' and not e[2].isdigit(): return f'{w.on_(e[1], env)}.{rn(e[2])}()'
        return w.val(e, env) if e[0] in ('call', 'path') else w.ref(e, env)
    def one(w, e):
        _, n, ks, a, args = e; m = w.m[n]
        return None if m['keys'] else f'self.{n}.{rn(a)}' + (f'.at({w.ref(args[0], e and w.env)})' if args else '')
    def ref(w, e, env):                                         # read where it is
        w.env = env
        if e[0] == 'id' and e[1] in env: return rn(e[1])
        if e[0] == 'id' and e[1] in w.fields: return f'(&self.{e[1]})'
        if e[0] == 'dot' and not e[2].isdigit() and w.rooted(e): return f'({w.on_(e, env)})'
        if e == ('list', []): return '(&[])'
        if e[0] == 'id' and e[1] in w.tables: return f'(&{w.W}.{e[1]})'
        if e[0] == 'id' and e[1] in w.m and w.m[e[1]]['keys'] and e[1] not in w.given: return f'(&self.{e[1]})'
        if e[0] == 'tab': return f'({w.W}.{e[1]}.get(&{w.key(e[2], env)}).unwrap_or(&Default::default()))'
        if e[0] == 'read':
            if (o := w.one(e)): return f'(&{o})' if not e[4] else f'({o})'
            _, n, ks, a, args = e; m = w.m[n]; f = f'm.{rn(a)}' + (f'.at({w.ref(args[0], env)})' if args else '')
            return f'(self.{n}.get(&{w.key(ks, env)}).map(|m| {"" if args else "&"}{f}).unwrap_or(&Default::default()))'
        if e[0] == 'app' and e[1] == 'nth' and len(e[2]) == 2 and w.term_ == 'op': return f'({w.ref(e[2][0], env)}.get(*{w.ref(e[2][1], env)} as usize).unwrap_or(&Default::default()))'      # one of a list, handed to a call: where it is
        if e[0] == 'dot' and e[2].isdigit(): return f'(&{w.ref(e[1], env)}.{e[2]})'
        if e[0] == 'dot': return f'({w.ref(e[1], env)}.{rn(e[2])}())'
        return f'(&{w.val(e, env)})'
    # ---- patterns: (the pattern in Rust, what it binds, conditions)
    def pat(w, p, at, env, eq):
        if p[0] == 'id':
            if p[1] == '_': return '_'
            if p[1] in w.pubcon: return w.made(p[1], [])
            c = None if p[1] in env else w.cons(p[1], at)
            if c and not c[2]: return f'{w.path(c[0], c[1])}::{rn(p[1])}'
            if p[1] in env: z = f'x_{len(eq)}'; eq.append((z, p[1])); return z
            env.add(p[1]); return rn(p[1])
        if p[0] == 'pair': return f'({", ".join(w.pat(x, at, env, eq) for x in p[1])})'
        if p[0] == 'app' and p[1] in w.pubcon: v = w.made(p[1], [w.pat(x, at, env, eq) for x in p[2]]); return v[:-2] + ', .. }' if v.endswith(' }') and w.pubcon[p[1]][1] else v
        if p[0] == 'app':
            c = w.cons(p[1], at)
            if not c: raise NameError(p[1])
            return f'{w.path(c[0], c[1])}::{rn(p[1])}({", ".join(w.pat(x, c[0], env, eq) for x in p[2])})'
        raise SyntaxError(f'pattern {p}')
    def where(w, e, env):                                       # a list, a set or a table gone through where it is, when only read
        if e[0] == 'found': return f'{w.W}.{e[1]}.get(&{w.key(e[2], env)})'
        if e[0] == 'hold': return f'self.{e[1]}.get(&{w.key(e[2], env)})'
        if e[0] == 'id' and e[1] in w.holds and e[1] not in env: return f'self.{e[1]}.iter()'
        if e[0] == 'dot' and not e[2].isdigit(): return w.ref(e, env)+'.iter()'
        if e[0] != 'id': return None
        x = e[1]; t = w.tenv.get(x) if x in env else w.given[x][1] if x in w.given else None
        if x in env or x in w.given: return (rn(x) if x in env else f'{w.W}.{x}') + '.iter()' if isinstance(t, tuple) and t[0] in ('List', 'FSet') else None
        if x in w.tables: return f'{w.W}.{x}.iter()'
        if w.m.get(x, {}).get('keys'): return f'self.{x}.keys()'
    def loops(w, ms, env, quiet=False):
        env = set(env); pre, post = '', ''
        for m in ms:
            if m[0] == 'when': pre += f'if {w.val(m[1], env)} {{ '; post += '} '; continue
            if m[2][0] == 'list' and len(m[2][1]) == 1 and (m[2][1][0][0] == 'inside' or m[2][1][0][0] == 'id' and m[2][1][0][1] in env):      # one thing looked into: where it is
                eq = []; x = m[2][1][0]; r = f'&**{w.ref(x[1], env)}' if x[0] == 'inside' else w.ref(x, env); p = w.pat(m[1], w.mo, env, eq); pre += f'for it_ in [{r}] {{ if let {p} = it_ {{ '; post += '} } '
                for x in eq: pass
                if not eq: continue
                raise SyntaxError('a pattern with a value in it, of one thing')
            ks = m[2][0] == 'id' and m[2][1] not in env and w.m.get(m[2][1], {}).get('keys'); both = ks and len(ks) == 1 and m[1][0] == 'pair' and len(m[1][1]) == 2      # (key, machine): each machine with its key
            if quiet and both: eq = []; p = w.pat(m[1], w.mo, env, eq); pre += f'for it_ in self.{m[2][1]}.iter() {{ if let {p} = it_ {{ '; post += '} } '; continue
            if (quiet or m[2][0] == 'hold' or m[2][0] == 'id' and m[2][1] in w.holds) and (s := w.where(m[2], env)): eq = []; p = w.pat(m[1], w.mo, env, eq); pre += f'for it_ in {s} {{ if let {p} = it_ {{ '; post += '} } '; continue
            if m[2][0] == 'id' and m[2][1] in env: eq = []; p = w.pat(m[1], w.mo, env, eq); pre += f'for it_ in {rn(m[2][1])}.iter() {{ if let {p} = it_ {{ ' + ''.join(f'if *{z} == {rn(x)} {{ ' for z, x in eq); post += '} } ' + '} ' * len(eq); continue      # what is named is read where it is
            ks = m[2][0] == 'id' and w.m.get(m[2][1], {}).get('keys'); both = ks and len(ks) == 1 and m[1][0] == 'pair' and len(m[1][1]) == 2      # (key, machine): each machine with its key
            s = (f'self.{m[2][1]}.iter().map(|(k, m)| (k.clone(), m.clone())).collect::<Vec<_>>()' if both else f'self.{m[2][1]}.keys().cloned().collect::<Vec<_>>()') if ks else w.val(m[2], env); eq = []; p = w.pat(m[1], w.mo, env, eq)      # the machines there are, gone through: their keys
            pre += f'for it_ in {s} {{ if let {p} = &it_ {{ '; post += '} } '
        return env, pre, post
    def rooted(w, e): return w.rooted(e[1]) if e[0] == 'dot' else e[0] == 'id' and e[1] in w.fields
    def args_(w, vs, env, at): return f'({", ".join(w.val(x, env, at) for x in vs)})' if vs else ''
    def act(w, e, env): m = w.m[e[1]]; assert e[3] in m['gen'].m.acts, e[3]; return f'super::{m["mod"]}::Act::{rn(e[3])}' + w.args_(e[4], env, m['mo'])
    def target(w, e, ms, env):
        env, pre, post = w.loops(ms, env); k = e[0]
        if k == 'out': s = f'out.push(Out::{rn(e[1])}{w.args_(e[2], env, None)});'
        elif k == 'in': s = f'next.push(Event::{rn(e[1])}{w.args_(e[2], env, None)});'
        elif k == 'then': s = f'self.then.push_back(Event::{rn(e[1])}{w.args_(e[2], env, None)});'
        elif k == 'wake': s = f'self.due.insert(Key::{e[1]}{"(" + w.key(e[2], env) + ")" if e[2] else ""});'
        elif k == 'give' and len(e[2]) == 4 and e[2][1] == '++' and e[2][2] == ('id', e[1]): s = f'let more_ = {w.val(e[2][3], env)}; self.w.{e[1]}.extend(more_);'      # put behind, in place
        elif k == 'give': s = f'self.w.{e[1]} = {w.val(e[2], env)};'
        elif k == 'kill' and e[2][-1] == ('id', '_'): s = f'let k0 = {w.val(e[2][0], env)}; while let Some(key_) = self.{e[1]}.range((k0.clone(), Default::default())..).map(|(k, _)| k).next().filter(|k| k.0 == k0).cloned() {{ self.{e[1]}.remove(&key_); }}'
        elif k == 'kill': s = f'self.{e[1]}.remove(&{w.key(e[2], env)});'
        elif k == 'new':
            m = w.m[e[1]]; a = [w.val(x, env) for x in e[3]]; a += ['Default::default()'] * (len(m['pars']) - len(a))
            s = f'let m = super::{m["mod"]}::{m["proc"]}::new({", ".join(a)}); self.{e[1]}.insert({w.key(e[2], env)}, m);'
        elif k == 'put':
            _, n, ks, o, v = e; s = '' if ks[-1] == ('id', '_') else f'let key_ = {w.key(ks, env)}; '
            if o == '=' and ks[-1] == ('id', '_'): return f'{pre}let k0 = {w.val(ks[0], env)}; while let Some(key_) = self.w.{n}.range((k0.clone(), Default::default())..).map(|(k, _)| k).next().filter(|k| k.0 == k0).cloned() {{ self.w.{n}.remove(&key_); }} {post}'
            if o == '=': s += f'self.w.{n}.remove(&key_);' if v == ('id', 'none') else f'let val_ = {w.val(v, env)}; self.w.{n}.insert(key_, val_);'
            else: s += f'let val_ = {w.val(v, env)}; ' + (f'self.w.{n}.entry(key_).or_default().insert(val_);' if o == '+=' else f'if let Some(s) = self.w.{n}.get_mut(&key_) {{ s.remove(&val_); if *s == Default::default() {{ self.w.{n}.remove(&key_); }} }}')
        else:
            _, n, ks, a, vs = e; m = w.m[n]; act = w.act(e, env)
            if ks and ks[-1] == ('id', '_'):                   # every one whose first key is this
                s = f'let k0 = {w.val(ks[0], env)}; for k in self.{n}.range((k0.clone(), Default::default())..).map(|(k, _)| k).take_while(|k| k.0 == k0) {{ next.push(Event::{n}(k.clone(), {act})); }}'
            else: s = f'next.push(Event::{n}({w.key(ks, env) + ", " if ks else ""}{act}));'
        return f'{pre}{s} {post}'
    # ---- shapes: a sort as a type of the messages, both ways
    def shape(w, l):
        t = Toks(l); t.next(); s = t.next(); mo = None
        if t.got('.'): mo, s = s, t.next()
        t.want('='); p = t.next()
        while t.peek() == ':' and t.peek(1) == ':': t.i += 2; p += '::' + t.next()
        fr = t.got('framed'); t.want(':'); cs = []; known = {c: fs for c, fs, _ in (w.mods[mo][0] if mo else w.sorts).sorts[s][1]}
        while True:
            c = t.next(); vs = []
            if t.got('('):
                while True:
                    vs.append(t.next())
                    if t.got(')'): break
                    t.want(',')
            t.want('='); r = t.next(); fs = []; named = t.peek() == '{'
            if t.got('{') or t.got('('):
                while True:
                    f = None
                    if named: f = t.next(); t.want(':')
                    x = t.next(); nt = None
                    if t.peek() in ('(', '*'): nt = (x, t.got('*')); t.want('('); x = t.next(); t.want(')')
                    fs.append((f, x, nt))
                    if t.next() in '})': break
            cs.append((c, vs, r, fs, named, dict(zip(vs, [ty for _, ty in known[c]]))))
            if not t.got('|'): break
        if t.peek(): raise SyntaxError(f'shape {s}: {t.peek()}')
        w.shapes[s] = (mo, p, fr, cs)
    def out_(w, x, ty, nt):                                     # from &x
        if nt and nt[1]: return f'{x}.iter().map(|y| {nt[0]}(y.clone())).collect()'
        if nt: return f'{nt[0]}({x}.clone())'
        if isinstance(ty, tuple): return f'{x}.iter().map(|y| {w.out_("y", ty[1], None)}).collect()'
        return f'to_{ty}({x})' if ty in w.shapes else f'(**{x}).clone()' if w.rust.get(ty, ('', ''))[1] else f'{x}.clone()'
    def in_(w, x, ty, nt):                                      # from x, taken
        if nt and nt[1]: return f'{x}.into_iter().map(|y| y.0).collect()'
        if nt: return f'{x}.0'
        if isinstance(ty, tuple): return f'{x}.into_iter().map(|y| {w.in_("y", ty[1], None)}).collect()' if ty[1] not in w.shapes else f'{x}.into_iter().filter_map(from_{ty[1]}).collect()'
        return f'from_{ty}({x})?' if ty in w.shapes else f'{x}.into()' if w.rust.get(ty, ('', ''))[1] else x
    def given_(w, x, ty, nt):                                   # from x, given away
        if nt: return f'{x}.into_iter().map({nt[0]}).collect()' if nt[1] else f'{nt[0]}({x})'
        if isinstance(ty, tuple): return f'{x}.into_iter().map(|y| {w.given_("y", ty[1], None)}).collect()'
        return f'given_{ty}({x})' if ty in w.shapes else f'std::sync::Arc::unwrap_or_clone({x})' if w.rust.get(ty, ('', ''))[1] else x
    def shapes_(w):
        r = []
        for s, (mo, p, fr, cs) in w.shapes.items():
            S = w.path(mo, s); to, fro = [], []
            for c, vs, rc, fs, named, ty in cs:
                lp = f'{S}::{rn(c)}' + (f'({", ".join(rn(v) for v in vs)})' if vs else '')
                a = [(f'{f}: ' if f else '') + (w.out_(rn(x), ty[x], nt) if x in ty else x) for f, x, nt in fs]
                b = [(f'{f}: ' if f else '') + (rn(x) if x in ty else '_') for f, x, nt in fs]
                wrap = lambda l: f'({", ".join(l)})' if rc == 'Pair' else p + ('' if rc == 'Is' else f'::{rc}') + ((' { ' + ', '.join(l) + ' }' if named else f'({", ".join(l)})') if fs else '')
                to.append(f'{lp} => {wrap(a)}'); nts = {x: nt for _, x, nt in fs}
                fro.append(f'{wrap(b)} => {S}::{rn(c)}' + (f'({", ".join(w.in_(rn(v), ty[v], nts[v]) for v in vs)})' if vs else ''))
            given = [f'{l.split(" => ")[0]} => ' + ('' if rc == 'Pair' else p + ('' if rc == 'Is' else f'::{rc}')) + ((' { ' + ', '.join(g) + ' }' if named else f'({", ".join(g)})') if fs else '') for l, (c, vs, rc, fs, named, ty) in zip(to, cs) for g in [[(f'{f}: ' if f else '') + w.given_(rn(x), ty.get(x), nt) for f, x, nt in fs]]]
            r.append(f'pub fn given_{s}(x: {S}) -> {p} {{ match x {{ {", ".join(given)} }} }}')
            r.append(f'pub fn to_{s}(x: &{S}) -> {p} {{ match x {{ {", ".join(to)} }} }}\npub fn from_{s}(x: {p}) -> Option<{S}> {{ Some(match x {{ {", ".join(fro)}, _ => return None }}) }}')
        return r
    # ---- the files
    def ty(w, t):
        if isinstance(t, tuple) and t[0] == 'fun': return f'Fun<{w.ty(t[1][0])}, {w.ty(t[2][1])}>' if isinstance(t[2], tuple) and t[2][0] == 'FSet' else f'Val<{w.ty(t[1][0])}, {w.ty(t[2])}>'
        if isinstance(t, tuple) and t[0] == 'prod': return f'({", ".join(w.ty(x) for x in t[1])})'
        if isinstance(t, tuple): return {'FSet': 'BTreeSet', 'List': 'Vec'}[t[0]] + f'<{w.ty(t[1])}>'
        if t in ('Bool', 'Nat', 'Unit'): return {'Bool': 'bool', 'Nat': 'u64', 'Unit': '()'}[t]
        if t in w.rust or t in w.sorts.sorts: return t
        for mo, (m, _) in w.mods.items():
            if t in m.sorts: return w.path(mo, t)
        raise NameError(t)
    def world(w):
        w.W = 'w'; w.mo = None
        o = ['// The world of the machines joined: written by wire.py from wiring.txt. Do not edit.', '#![allow(unused, non_camel_case_types, non_snake_case, clippy::all)]',
             'use std::collections::{BTreeMap, BTreeSet};', 'use super::fun::*;' + ' use super::prim;' * any(n not in w.paths for n in [*w.prims, *w.changes]), *(f'pub(crate) use {x};' for x in w.imports), *(f'pub use {x};' for x in w.lends)]
        o += [(f'pub use {r};' if r.endswith('::' + n) else f'pub type {n} = {r};') for n, (r, _) in w.rust.items() if n != r] + w.publics + w.faces() + [f'impl core::fmt::Display for {n} {{ fn fmt(&self, f: &mut core::fmt::Formatter<\'_>) -> core::fmt::Result {{ write!(f, "{{self:?}}") }} }}' for n in w.shown] + w.asked() + w.objs()
        for s, (_, cs) in w.sorts.sorts.items():
            o.append(f'#[derive(Clone, {"" if any(fs for _, fs, _ in cs) else "Copy, "}Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]\npub enum {s} {{ {", ".join(rn(c) + (f"({chr(44).join(w.ty(t) for _, t in fs)})" if fs else "") for c, fs, _ in cs)} }}')
            if any(r == s for _, r in w.tables.values()) or (s in w.alias.values() and not cs[0][1]): c, fs, _ = cs[0]; o.append(f'impl Default for {s} {{ fn default() -> Self {{ {s}::{rn(c)}' + (f'({", ".join("Default::default()" for _ in fs)})' if fs else '') + ' } }')
            fields = {f: t for c, fs, _ in cs for f, t in fs if not f.startswith('_') and all(f in [g for g, _ in fs2] for _, fs2, _ in cs)}
            o.append(f'impl {s} {{ ' + ' '.join(f'pub fn {rn(f)}(&self) -> &{w.ty(t)} {{ match self {{ ' + ' | '.join(f'{s}::{rn(c)}({", ".join("x" if g == f else "_" for g, _ in fs)})' for c, fs, _ in cs) + ' => x } }' for f, t in fields.items()) + ' }')
        kt = lambda ps: w.ty(ps[0][1]) if len(ps) == 1 else f'({", ".join(w.ty(t) for _, t in ps)})'
        o.append('#[derive(Clone, Debug, Default, PartialEq, Eq)]\npub struct World {\n' + ''.join(f'    pub {n}: {w.ty(r)},\n' for n, (_, r) in w.given.items()) + ''.join(f'    pub {n}: BTreeMap<{kt(ps)}, {w.ty(r)}>,\n' for n, (ps, r) in w.tables.items()) + '}\nimpl World {')
        pt = lambda t: f'&[{w.ty(t[1])}]' if isinstance(t, tuple) and t[0] == 'List' else f'&{w.ty(t)}'
        for n, (_, r) in w.given.items(): o.append(f'    pub fn {n}(&self) -> {w.ty(r)} {{ self.{n}.clone() }}')
        for n, (ps, r) in w.prims.items(): o.append(f'    pub fn {n}(&self{"".join(f", {rn(p)}: {pt(t)}" for p, t in ps)}) -> {w.ty(r)} {{ {w.paths.get(n, f"prim::{n}")}({", ".join(rn(p) for p, _ in ps)}) }}')
        for n, (ps, _) in w.changes.items(): o.append(f'    pub fn {n}_(&self, {rn(ps[0][0])}: &mut {w.ty(ps[0][1])}{"".join(f", {rn(p)}: {pt(t)}" for p, t in ps[1:])}) {{ {f"{w.paths[n]}({', '.join(rn(p) for p, _ in ps)})" if n in w.paths else f"prim::{n}(self, {', '.join(rn(p) for p, _ in ps)})"} }}')
        for n, (ps, r, e) in w.funs.items(): w.tenv = dict(ps); o.append(f'    pub fn {n}(&self{"".join(f", {rn(p)}: {pt(t)}" for p, t in ps)}) -> {w.ty(r)} {{ let w = self; {w.val(e, {p for p, _ in ps})} }}')
        for s, (mo, p, fr, _) in w.shapes.items():
            if fr: o.append(f'    pub fn write(&self, m: &{w.path(mo, s)}) -> Vec<u8> {{ to_{s}(m).to_bytes() }}\n    pub fn read(&self, b: &[u8]) -> Vec<{w.path(mo, s)}> {{ {p}::from_bytes(b).ok().and_then(from_{s}).into_iter().collect() }}')
        o.append('}'); o += w.shapes_()
        for mo, (m, wd) in w.mods.items():
            own = []
            for s in wd.sorts:
                if s in m.sorts: continue
                a = w.alias.get((mo, s), s)
                if a in w.rust or a in w.sorts.sorts: own.append(f'pub use super::{a}{f" as {s}" if a != s else ""};')
                else:
                    at = [x for x, (y, _) in w.mods.items() if a in y.sorts]
                    if len(at) != 1: raise NameError(f'{mo}: {s} is of {at or "nobody"}')
                    own.append(f'pub use super::super::{w.name}_{at[0]}::{a}{f" as {s}" if a != s else ""};')
            o.append(f'pub mod {w.name}_{mo} {{ pub use super::World; {" ".join(own)} }}')
        if w.pure: o = [re.sub(r'^pub type', 'pub(crate) type', x).replace('pub struct World', 'pub(crate) struct World') for x in o]
        return '\n'.join(o) + '\n'
    def joined(w):
        w.W = 'self.w'; w.tenv = {}
        kt = lambda m: None if not m['keys'] else w.ty(m['keys'][0][1]) if len(m['keys']) == 1 else f'({", ".join(w.ty(t) for _, t in m["keys"])})'
        kept = {n: m for n, m in w.m.items() if m['fresh'] is None}
        ev = [f'{n}({kt(m) + ", " if m["keys"] else ""}super::{m["mod"]}::Act)' for n, m in w.m.items()] + [rn(n) + (f'({", ".join(w.ty(t) for _, t in ps)})' if ps else '') for n, (ps, _) in w.events.items()]
        ou = [rn(n) + (f'({", ".join(w.ty(t) for _, t in ps)})' if ps else '') for n, (ps, _) in w.outs.items()]
        fs = ', '.join(f'pub {n}: ' + (f'BTreeMap<{kt(m)}, super::{m["mod"]}::{m["proc"]}>' if m['keys'] else f'super::{m["mod"]}::{m["proc"]}') for n, m in kept.items())
        one = ', '.join(f'{n}: ' + ('BTreeMap::new()' if m['keys'] else f'super::{m["mod"]}::{m["proc"]}::new({m["new"]})') for n, m in kept.items()); one += ', ' * bool(one)
        arms, says, talk = [], [], []
        for n, m in w.m.items():
            P = f'super::{m["mod"]}::{m["proc"]}'; ks = [k for k, _ in m['keys']]; kp = 'k, ' if ks else ''; b = []
            for a in m['says']:
                rs = [r for r in w.rules if r[0][0] == 'ev' and r[0][1] == n and r[0][3] == a]
                if not rs: raise SyntaxError(f'nothing says where {n}.{a} goes')
                for (_, _, lk, _, ps), ts in rs: b.append(w.arm(lk, f'super::{m["mod"]}::Act::{rn(a)}', ps, ts, m['mo']))
            says.append(f'    fn said_{n}(&mut self, {f"k: {kt(m)}, " if ks else ""}a: super::{m["mod"]}::Act, next: &mut Vec<Event>, out: &mut Vec<Out>) {{\n' + '\n'.join(b) + '\n    }')
            go = f'for a in said {{ self.said_{n}({"k.clone(), " if ks else ""}a, next, out); }}'; d = f'let mut said = vec![]; while let Some(a) = m.say(w) {{ said.push(a); }}'
            if m['fresh'] is not None:
                env = set(ks); pre = ' '.join(f'let {rn(k)} = &k{"" if len(ks) == 1 else "." + str(i)};' for i, k in enumerate(ks))
                arms.append(f'            Event::{n}(k, a) => {{ let w = &self.w; let mut m = {{ {pre} {P}::new({", ".join(w.val(x, env) for x in m["fresh"])}) }}; m.step(w, &a); {d} {go} }}'); continue
            K = f'Key::{n}{"(k)" if ks else ""}'; Kc = f'Key::{n}{"(k.clone())" if ks else ""}'
            get = f'let Some(m) = self.{n}.get_mut(&k) else {{ return }};' if ks and m['new'] is None else f'let m = self.{n}.entry(k.clone()).or_insert_with(|| {P}::new({m["new"]}));' if ks else f'let m = &mut self.{n};'
            arms.append(f'            Event::{n}({kp}a) => {{ {"if self.due.remove(&" + Kc + ") { self.talk(" + Kc + ", next, out); } " if getattr(w, "prompt", False) else ""}let w = &self.w; {get} m.step(w, &a); if m.owes() {{ self.talk({Kc}, next, out); }} else {{ self.due.insert({K}); }} }}')
            end = f'if *m == {P}::new({m["new"]}) {{ self.{n}.remove(&k); }}' if ks and m['new'] is not None else ''
            talk.append(f'            {K} => {{ let w = &self.w; {f"let Some(m) = self.{n}.get_mut(&k) else {{ return }};" if ks else f"let m = &mut self.{n};"} {d} {end} {go} }}')
        for n, (ps, _) in w.events.items():
            rs = [r for r in w.rules if r[0][0] == 'in' and r[0][1] == n]
            if not rs: raise SyntaxError(f'nothing hears {n}')
            says.append(f'    fn on_{n}(&mut self, a: Event, next: &mut Vec<Event>, out: &mut Vec<Out>) {{\n' + '\n'.join(w.arm([], f'Event::{rn(n)}', l[2], ts, None) for l, ts in rs) + '\n    }')
            arms.append(f'            Event::{rn(n)}{"(..)" if ps else ""} => self.on_{n}(e, next, out),')
        lat = ('then: VecDeque<Event>, ', 'then: VecDeque::new(), ', 'else if let Some(e) = self.then.pop_front() { next.push(e); } ') if getattr(w, 'later', False) else ('',)*3
        return f'''// The machines joined: written by wire.py from wiring.txt. Do not edit.
#![allow(unused, non_camel_case_types, non_snake_case, clippy::all)]
use std::collections::{{BTreeMap, BTreeSet, VecDeque}};
use super::fun::*; use super::world::*;
/// What happens: to a machine, or coming in.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {{ {", ".join(ev)} }}
/// What is for outside.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Out {{ {", ".join(ou)} }}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Key {{ {", ".join(n + (f"({kt(m)})" if m["keys"] else "") for n, m in kept.items())} }}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Joined {{ pub w: World, due: BTreeSet<Key>, {lat[0]}{fs} }}
impl Joined {{
    pub fn new(w: World) -> Self {{ Joined {{ due: BTreeSet::new(), {lat[1]}{one}w }} }}
    /// Something comes in: every machine it concerns hears it; then they speak, one after the other, until all rest.
    pub fn tell(&mut self, e: Event, out: &mut Vec<Out>) {{
        let mut todo = VecDeque::from([e]); let mut next = vec![];
        loop {{
            if let Some(e) = todo.pop_front() {{ self.one(e, &mut next, out); }} else if let Some(k) = self.due.pop_first() {{ self.talk(k, &mut next, out); }} {lat[2]}else {{ return; }}
            todo.extend(next.drain(..));
        }}
    }}
    fn one(&mut self, e: Event, next: &mut Vec<Event>, out: &mut Vec<Out>) {{
        match e {{
{chr(10).join(arms)}
        }}
    }}
    fn talk(&mut self, k: Key, next: &mut Vec<Event>, out: &mut Vec<Out>) {{
        match k {{
{chr(10).join(talk)}
        }}
    }}
{chr(10).join(says)}
{chr(10).join(w.asks())}
}}
'''
    # ---- the program around the machines: what they ask for is done by the host, one call each, and its answer told back
    KEYS = ('PublicKey', 'ContentHash', 'EventId')              # names the program has a type for: told by their bytes
    def asked(w):                                               # the functions of `on`
        o = []
        for x in w.keyed_defaults(): o.append(x)
        for ty, c, ct, cv, n, ps, ret, body in w.ons:
            if ty == 'default': o.append(f'impl Default for {n} {{ fn default() -> Self {{ let w = &World::default(); {w.val(w.all(Toks(body)), set())} }} }}'); continue
            if c: f = f'pub const {c}: {ct} = {cv};'
            else:
                env, sig, pre = set(), [], []; w.tenv = {}
                for p in commas(ps):
                    x, _, t = p.partition(': '); env.add(x); w.tenv[x] = ('List', None) if t.startswith('&[') and ';' not in t.rsplit(']', 1)[0].rsplit(']', 1)[-1] else None
                    if x == 'me': sig.append('&self'); pre.append('let me = self;')
                    elif t.startswith('mut '): sig.append(f'{rn(x)}: {t[4:]}')
                    else: sig.append(f'{rn(x)}: {t}'); pre += [] if t.startswith('&') else [f'let {rn(x)} = &{rn(x)};']
                body, *no = re.split(r' fails (?=[\w:]+\()', body); res = ret.startswith('Result<'); inner = ret[7:-1].rsplit(',', 1)[0] if res else ret
                for x in no: er, c_ = x.split(' when ', 1); pre.append(f'if {w.val(w.all(Toks(c_)), env)} {{ return Err({er}); }}')
                if res:
                    o.append((lambda f: f if ty == '.' else f'impl {ty} {{ {f} }}')(f'pub fn {rn(n)}({", ".join(sig)}) -> {ret} {{ let w = &World::default(); {" ".join(pre)} Ok({w.out_to(inner, w.val(w.all(Toks(body)), env))}) }}')); continue
                f = f'#[must_use] pub fn {rn(n)}({", ".join(sig)}) -> {ret} {{ let w = &World::default(); {" ".join(pre)} {w.out_to(ret, w.val(w.all(Toks(body)), env))} }}'
                if ret[0] == '&' and 'static' not in ret or ret.startswith('Option<&'): f = f'#[must_use] pub fn {rn(n)}({", ".join(sig)}) -> {ret} {{ let me = self; {w.ref(w.all(Toks(body)), env)}{".as_ref()" * (ret[0] == "O")} }}'
                if ret == "&'static str": f = f.replace('.to_string()', '')
            o.append(f if ty == '.' else f'impl {ty} {{ {f} }}')
        return [(f'#[cfg({w.under[i]})] ' if w.under.get(i) else '') + w.lean(x) for i, x in enumerate(o)]
    def keyed_defaults(w):
        """A keyed machine's state where no machine is (m[k].s of a key not made): the Default of each of its struct
        sorts is its first value, from the model's open line, unless the wiring says `default` for it or the model gives one."""
        said = {n for ty, _, _, _, n, *_ in w.ons if ty == 'default'}; o = []
        for n, m in w.m.items():
            if not m['keys']: continue
            g = m['gen']; g.opens = small.opens(f'{w.md}/{m["mo"]}/faces.txt'); g.defaults(); vals = []; d, cur = 0, ''
            for ch in m['opens'] + ',':
                if ch == ',' and d == 0: vals.append(cur.strip()); cur = ''; continue
                d += ch in '([{' ; d -= ch in ')]}'; cur += ch
            for (_, t), v in zip(m['pars'].items(), vals):
                if not (isinstance(t, str) and t in g.m.sorts and g.m.sorts[t][0] == 'struct') or t in g.found: continue
                ty = f'super::{m["mod"]}::{t}'
                if ty in said or t in said: continue
                said.add(ty)
                try: o.append(f'impl Default for {ty} {{ fn default() -> Self {{ let w = &World::default(); {w.val(w.all(Toks(v)), set())} }} }}')
                except (NameError, KeyError, SyntaxError, TypeError): pass      # not a term of the wiring: none written, as before
        return o
    def lean(w, x): return x if re.search(r'\bw\.(?!default)|\bsuper::sync_\w+::\w+\(w\s*[,)]', x) else x.replace('let w = &World::default(); ', '')      # the world used: a method of it, or given to a model's function
    def objs(w):
        o = []
        for n, (g, fs, ds, ms) in w.objects.items():
            o.append((f'#[derive({", ".join(ds.split())})]\n' if ds else '') + f'pub struct {n}{g}' + (f' {{ {", ".join(f"pub(crate) {f}: {t}" for f, t in fs)} }}' if fs else ';'))
            use = re.sub(r'(\w+): [^,>]+', r'\1', g)
            for tr in dict.fromkeys(m[0] for m in ms):
                o.append(f'impl{g} {tr + " for " if tr else ""}{n}{use} {{')
                for t, f, ps, ret, body, cfg in ms:
                    if t != tr: continue
                    if tr in w.traits: sig = next(x for x in w.traits[tr][1] if re.match(rf'(mut )?{f}\(', x)); m = re.match(r'(mut )?\w+\((.*?)\)(?=\s*(?:->|$))\s*(?:-> (.*?))?(?: = .*)?$', sig); me, ps, ret = '&mut self' if m[1] else '&self', m[2], m[3] or ''
                    else: me = '&self' if re.match(r'(mut )?me\b', ps) else ''; me = me.replace('&', '&mut ') if ps.startswith('mut me') else me; ps = re.sub(r'^(mut )?me(, )?', '', ps)
                    w.fields = tuple(x for x, _ in fs) if me else (); env = {'me'} if me else set(); w.tenv = {}; go = ['let me = &*self;'] if me else []
                    for p in commas(ps):
                        x, y = [z.strip() for z in p.split(':', 1)]; env.add(x); w.objof[x] = [a for a, _ in w.objects[y[1:]][1]] if y[1:] in w.objects else (); w.tenv[x] = ('List', None) if y.startswith('&[') and ';' not in y else None
                        if not y.startswith('&') and ' ' not in y and y in ('u64', 'usize', 'u32', 'bool', '[u8; 32]'): go.append(f'let {x} = &{x};')
                    for a_, b_ in w.macros.items(): body = re.sub(rf'\b{a_}\b(?=\.)', lambda m: b_[0], body)
                    body, _, ex = body.partition(' except '); *st, last = [x.strip() for x in body.split(' ; ')]; res = (ret or '').startswith('Result<'); inner = ret[7:-1].rsplit(',', 1)[0] if res else ret
                    if inner == '()' or not ret: st, last = st + [last], None
                    for x in st:
                        if x.startswith('let '): v, _, y = x[4:].partition(' = '); go.append(f'let mut {v} = {w.val(w.all(Toks(y)), env)};'); env.add(v)
                        else: go.append(w.val(w.all(Toks(x)), env) + ';')
                    if last is not None:
                        v = w.val(w.all(Toks(last)), env)
                        if ex: pt, _, y = ex.partition(' = '); v = f'match {v.rstrip("?")} {{ Ok(x) => x, Err({pt}) => return Ok({w.val(w.all(Toks(y)), env)}), Err(e) => return Err(e.into()) }}'
                        v = f'({v}).into_iter().next()' if inner.startswith('Option<') else w.out_to(inner, v)
                    else: v = '()'
                    o.append(f'    #[cfg({cfg})]' if cfg else ''); o.append(f'    {"" if tr else "pub "}fn {f}({", ".join(([me] if me else []) + [p for p in commas(ps)])}){" -> " + ret if ret else ""} {{ let w = &World::default(); {" ".join(go)} {f"Ok({v})" if res else v} }}')
                o.append('}')
        w.fields = (); return [w.lean(x) for x in o]
    def held(w, x, env):                                        # a held thing, if x is one: its name and key
        m = re.match(r'(\w+)(?:\[(.*)\])?$', x)
        if not m or m[1] not in w.holds: return None
        return m[1], w.key([w.all(Toks(y)) for y in commas(m[2])], env) if m[2] else None
    def op(w, text, env, given, q='?', part=False):
        j_ = lambda x: re.sub(r'\bself\.(w\.|(?:' + '|'.join(w.m) + r')\b)', r'self.j.\1', x)                         # OP(args)[!] [caught f] [into h[k]]: one call; what it needs that is not held: it is not done, and answers nothing
        if text.startswith('term '): return j_(w.val(w.all(Toks(text[5:])), env | set(w.handed)))
        if text.startswith('fails '): return f'return Err({text[6:]})'
        if text.startswith('drops '): return ' '.join(f'self.{n}' + (f'.remove(&{j_(k)});' if k else '.take();') for n, k in [w.held(x, env) for x in commas(text[6:])])
        task_ = text.startswith('task ')                       # task f(args): started on the runtime, f's future owning its arguments; what it finds comes back as the program's events
        if task_: text = text[5:].rstrip('!') + '!'
        w.on = getattr(w, 'on', 0) + 1; L = f"'op{w.on}"
        m = re.match(r'(.*?\)|take \w+(?:\[.*?\])?|own .*?)(\??)(!?)( or none)?( but [\w:]+(?:\(_\))?)?(?: caught (\w+))?(?: into (\w+(?:\[.*\])?)(, rest)?)?( once)?$', text); j = lambda x: re.sub(r'\bself\.(w\.|(?:' + '|'.join(w.m) + r')\b)', r'self.j.\1', x); pre = []; h = 0
        call, ask, sure, none, but, caught, into, rest_, once = m.groups(); i = call.index('(') if '(' in call else 0; d = 0
        for i, c in enumerate(call if '(' in call and not call.startswith(('take ', 'own ')) else ''):                             # the bracket the arguments begin with, after a key's
            d += (c == '[') - (c == ']')
            if c == '(' and d == 0: break
        f, a = call[:i], []
        def get(x, how):
            nonlocal h; n, k = w.held(x, env); ks, ty, init = w.holds[n]; h += 1; v = f'h_{h}'
            if not ks and init: pre.append(f'let {v} = ' + (f'std::mem::take(&mut self.{n});' if how == 'take' else f'&self.{n};' if getattr(w, 'ro', False) else f'&mut self.{n};')); return v
            pre.append(f'let Some({v}) = self.{n}' + ((f'.remove(&{j(k)})' if how == 'take' else f'.get_mut(&{j(k)})') if ks else '.take()' if how == 'take' else '.as_mut()') + ' else { break ' + L + ' Default::default() };'); return v
        if f in w.holds: f = f'({get(f, "")})'
        elif (n := re.match(r'(\w+(?:\[.*\])?)\.([\w.]+)$', f)) and w.held(n[1], env): f = f'{get(n[1], "")}.' + '.'.join(rn(y) + '()' * (i < n[2].count('.')) for i, y in enumerate(n[2].split('.')))      # a part of what is held (its accessor), then its call
        for x in commas(call[i+1:-1]) if not call.startswith(('take ', 'own ')) else []:
            if x.startswith('made '):                           # what another call makes, given away
                pr, b = w.op(x[5:], env, given, q, part=True); pr = [re.sub(r"'op\d+", L, y) for y in pr]; pre += [y.replace('let h_', f'let g{len(pre)}_h_').replace('let Some(h_', f'let Some(g{len(pre)}_h_') for y in pr]; a.append(re.sub(r'\bh_(\d+)', lambda m: next((z for z in re.findall(r'g\d+_h_\d+', ' '.join(pre)) if z.endswith(f'_h_{m[1]}')), m[0]), b)); continue
            if (m2 := re.match(r'telling (\w+)\.(\w+)$', x)): a.append(f'{{ let t = self.{m2[1]}.clone(); move || t.{m2[2]}() }}'); continue      # called back: the held thing is told
            if (m2 := re.match(r'telling (\w+)\.(\w+) when (\w+)$', x)): a.append(f'{{ let t = self.{m2[1]}.clone(); move |e| if {m2[3]}(&e) {{ t.{m2[2]}(); }} }}'); continue      # called back: the held thing is told, if that function says so
            if x.startswith('ask '): a.append('&' + w.op(x[4:] + ('' if x.endswith('!') else '!'), env, given, q)); continue      # one call inside the other
            if x.startswith('take ') and w.held(x[5:], env): a.append(get(x[5:], 'take'))
            elif w.held(x, env): a.append(get(x, ''))
            elif x.startswith('copied ') and w.held(x[7:], env): a.append(f'{get(x[7:], "")}.clone()')      # a copy of what is held: the call is not made without it
            elif x.startswith('copy '): a.append(f'self.{x[5:]}.clone()')
            elif x.startswith('own '): a.append(j(w.val(w.all(Toks(x[4:])), env)))      # given away
            elif x in w.handed: a.append(x)
            else: w.term_ = 'op'; a.append(j(w.ref(w.all(Toks(x)), env))); w.term_ = ''
        body = get(call[5:], 'take') if call.startswith('take ') else f'{f}({", ".join(a)})'
        if call.startswith('own '): body = j(w.val(w.all(Toks(call[4:])), env))
        if task_: body = f'tokio::spawn({body})' if into else f'{{ tokio::spawn({body}); }}'      # held, or let run to its end
        if call.startswith(('take ', 'own ')): sure = '!'
        if none: body += ask + '.into_iter()' + ('.collect::<Vec<_>>()' if not into or rest_ else '.next()'); sure = '!'
        if but and '::' in but: body = f'match {body} {{ Err({but[5:]}) => Default::default(), x => x? }}'; sure = '!'      # but an error of the library: as if there were nothing
        elif but: body = f'match {body} {{ Err(e) if e.kind() == std::io::ErrorKind::{but[5:]} => Default::default(), x => x? }}'; sure = '!'
        if part: return pre, body + ('' if sure else q)
        if caught: body = f'match {body} {{ Ok(x) => x, Err(e) => {{ self.{caught}.get_or_insert(e); Default::default() }} }}'
        elif not sure: body += q
        if into and once:                                       # there already: not made again
            n, k = w.held(into, env); return f'if !self.{n}.contains_key(&{j(k)}) {{ {" ".join(pre)} let x = {body}; self.{n}.insert({j(k)}, x); }}'
        if into:
            n, k = w.held(into.rstrip('?'), env); ks = w.holds[n][0]; put = f'self.{n}.insert({j(k)}, x);' if ks else f'self.{n} = {"x" if w.holds[n][2] else "Some(x)"};'
            body = f'{{ let x = {body}; {put} }}' if not rest_ and not none else f'match {body} {{ Some(x) => {{ {put} true }} None => false }}' if not rest_ else f'{{ let mut came_ = {body}; match came_.pop() {{ Some((x, a, b)) => {{ {put} vec![(a, b)] }} None => vec![] }} }}'       # the first of what came is held, the rest told
        return f"{L}: {{ {' '.join(pre)} {body} }}" if pre else body
    def behind(w, text, env, vs):                               # done by another thread, one after the other: path(args) into <what it is put with> waking <whom>
        m = re.match(r'([\w:]+)\((.*)\) into (\w+)\[(\w+)\] waking (\w+)$', text); j = lambda x: re.sub(r'\bself\.(w\.|(?:' + '|'.join(w.m) + r')\b)', r'self.j.\1', x); a, c = [], []
        for x in commas(m[2]):
            if x.startswith('copy '): a.append(f'self.{x[5:]}.clone()' if w.holds[x[5:]][2] else f'match &self.{x[5:]} {{ Some(x) => x.clone(), None => return Ok(()) }}'); c.append(f'&a{len(c)}')
            else: own = x.startswith('own '); a.append(j(w.val(w.all(Toks(x[4:] if own else x)), env))); c.append(f'{"" if own else "&"}a{len(c)}')
        w.back = m[3]
        return f'{{ {" ".join(f"let {v} = &{v};" for v in vs)} let ({", ".join(f"a{i}" for i in range(len(a)))},) = ({", ".join(a)},); let (back, wake) = (self.back.0.clone(), self.{m[5]}.clone()); let k = {m[4]}.clone(); self.behind(Box::new(move || {{ let x = {m[1]}({", ".join(c)}); let _ = back.send((k, x)); if let Some(w) = &wake {{ w.wake(); }} }}))?; }}'
    def faces(w):                                               # trait Name [shared] | [mut] op(args) [-> T] [= what it is by itself]: an interface, and a shared one seen through it
        o = []
        for n, (how, l) in w.traits.items():
            a, b = [], []; w.traits[n] = (how, l); sup = [x for x in how if x not in ('shared', 'blanket')]
            for x in l:
                sig, _, by = x.partition(' = '); mu = sig.startswith('mut '); sig = sig[4:] if mu else sig; me = '&mut self' if mu else '&self'; f, _, ps = sig.partition('('); ps = f'({me}' + (', ' if not ps.startswith(')') else '') + ps
                a.append(f'fn {f}{ps}' + (f' {{ {"" if by == "()" else by} }}' if by else ';'))
                b.append(f'fn {f}{ps} {{ self.0.lock().unwrap_or_else(std::sync::PoisonError::into_inner).{f}({", ".join(y.split(":")[0] for y in commas(ps[1:ps.rindex(")", 0, (ps + " ->").index(" ->"))])[1:])}) }}')
            o.append(f'pub trait {n}{": " + " + ".join(sup) if sup else ""} {{ {chr(10).join(a)} }}')
            if 'blanket' in how: o.append(f'impl<T: {" + ".join(sup)}> {n} for T {{}}')
            if 'shared' in how: o.append(f'#[derive(Debug)]\npub struct Shared<T>(pub std::sync::Arc<std::sync::Mutex<T>>);\nimpl<T: {n}> {n} for Shared<T> {{ {chr(10).join(b)} }}')
        return o
    def glue(w):                                                # shell Name<'a,T:Bound> ...: a program over borrowed or generic parts, its parameters on the type and its impls
        if '<' not in w.shell[0]: return w.glue_(w.shell[0])
        base, gen = w.shell[0].split('<', 1); gen = '<' + gen.replace(',', ', '); use = re.sub(r':[^,>]+', '', gen); w.shell = (base,) + tuple(w.shell[1:])
        text = w.glue_(base).replace(f'pub struct {base} {{', f'pub struct {base}{gen} {{')
        return re.sub(rf'(?m)^impl (\S+ for )?{base} {{', lambda m: f'impl{gen} {m[1] or ""}{base}{use} {{', text)
    def glue_(w, _):
        w.back = None; name, host, err, st = w.shell; w.W = 'self.w'; w.mo = None; given, sty = [x.strip() for x in st.split(':', 1)] if ':' in st else ('', ''); sty, _, w.dflt = sty.partition(' = '); more = [[y.strip() for y in x.split(':', 1)] for x in commas(st)] if ':' in st else []      # several: a: A, b: B
        w.handed = dict(more) if len(more) > 1 else {given: sty} if given else {}; given = '|'.join(w.handed); kt = lambda ps: w.ty(ps[0][1]) if len(ps) == 1 else f'({", ".join(w.ty(t) for _, t in ps)})'; acts = {}; G = ''.join(f', {a}: {b}' for a, b in w.handed.items()); g1 = ''.join(f'{a}, ' for a in w.handed)
        for n, (ps, a, how) in w.effects.items():
            vs = [rn(p) for p, _ in ps]; free = 'now' in how or 'free' in how or not given; o = f'Out::{rn(n)}' + (f'({", ".join(vs)})' if vs else '')
            call = f'self.host.{rn(n)}({", ".join(([] if free or not given else [given]) + ["&" + v for v in vs])})?'
            if n in w.by:
                op, bs = w.by[n]; env = {p for p, _ in ps}
                call = '()' if op == 'nothing' else f'self.host.{rn(op)}({", ".join(([] if free or not given else [given]) + [re.sub(chr(92) + "bself" + chr(92) + ".", "self.j.", w.ref(b, env)) if b[0] == "id" and b[1] not in env else ("&" if b[0] == "id" else "") + re.sub(chr(92) + "bself" + chr(92) + ".", "self.j.", w.ref(b, env)) for b in bs])})?'
            if n in w.ops and 'background' not in how:
                call = f'{{ {" ".join(f"let {v} = &{v};" for v in vs)} {w.op(w.ops[n], {p for p, _ in ps}, given)} }}'; free = 'now' in how or 'free' in how or not re.search(rf'\b({given})\b', w.ops[n]) if given else True
            if 'background' in how: call = w.behind(w.ops[n], {p for p, _ in ps}, vs); free = True
            if isinstance(a, tuple) and a[0] == 'List' and a[1] in w.shapes and not w.ops.get(n, '').startswith('term '): call = f'{call}.into_iter().filter_map(from_{a[1]}).collect::<Vec<_>>()'
            told = f'for e in {call} {{ self.told(e, out); }}' if a == ('name', 'Told') or a == 'Told' else f'{{ let answer = {call}; self.told(Event::{rn(n+"_")}({", ".join(vs + ["answer"])}), out); }}' if a else f'{{ {call}; }}'
            if told.endswith('?;'): told = f'{{ {told} }}'
            if not a and 'for it_' not in told:                  # nobody is told of it after: what is handed over once is given, not copied
                for v in vs:
                    if told.count(f'{v}.clone()') == 1 and len(re.findall(rf'\b{v}\b', told)) == 3 and f'let {v} = &{v};' in told: told = told.replace(f'let {v} = &{v}; ', '').replace(f'{v}.clone()', v)
            acts[n] = o, told, free
        if l := [n for n in w.outs if n not in w.effects]: raise NameError(f'{l}: outputs nobody does')
        pat = lambda h: ' | '.join(acts[n][0].split('(')[0] + ('(..)' if w.effects[n][0] else '') for n, (_, _, how) in w.effects.items() if h in how) or '_ if false'
        arms = lambda f: '\n'.join(f'            {o} => {t}' for o, t, x in acts.values() if x == f)
        o = [f"""// The program around the machines, written by wire.py from wiring.txt: each effect is one call, its answer told back.
#![allow(unused, non_camel_case_types, non_snake_case, clippy::all)]
use std::collections::{{BTreeMap, BTreeSet, VecDeque}};
use super::fun::*; use super::world::*; use super::joined::*; {f'use {host.rsplit("::", 1)[0]}::*;' if host != 'none' else ''}
pub struct {name} {{ pub(crate) j: Joined, {f'pub(crate) host: {host}, ' if host != 'none' else ''}{''.join(f'pub(crate) {n}: ' + (f'BTreeMap<{kt(ks)}, {t}>' if ks else t if i else f'Option<{t}>') + ', ' for n, (ks, t, i) in w.holds.items())}{f'back: (std::sync::mpsc::Sender<({kt(w.holds[w.back][0])}, Result<{w.holds[w.back][1]}, {err}>)>, std::sync::mpsc::Receiver<({kt(w.holds[w.back][0])}, Result<{w.holds[w.back][1]}, {err}>)>), jobs: Option<std::sync::mpsc::Sender<Box<dyn FnOnce() + Send>>>, ' if w.back else ''}soon: VecDeque<Out>, out: VecDeque<Out>, happened: bool }}
impl core::fmt::Debug for {name} {{ fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ f.debug_struct("{name}").finish_non_exhaustive() }} }}
impl {name} {{
    fn told(&mut self, e: Event, out: &mut Vec<Out>) {{ {f'self.j.w.time = {w.op(w.time, set(), given)}; ' if w.time else 'self.j.w.time = self.host.time(); ' if 'time' in w.given else ''}self.j.tell(e, out); }}
    /// The machines hear something; what they ask at once is done at once, the rest in its order.
    pub(crate) fn tell(&mut self, e: Event) -> Result<(), {err}> {{ self.happened = true; let mut out = Vec::new(); self.told(e, &mut out); self.sort(out) }}
    fn sort(&mut self, out: Vec<Out>) -> Result<(), {err}> {{
        for o in out {{ match o {{ {pat('now')} => self.alone(o)?, {pat('first')} => self.soon.push_back(o), _ => self.out.push_back(o) }} }}
        Ok(())
    }}
    /// What needs no {given}.
    fn alone(&mut self, o: Out) -> Result<(), {err}> {{
        let mut back = Vec::new(); let out = &mut back;
        match o {{
{arms(True)}
            _ => {{}}
        }}
        self.sort(back)
    }}
    fn act(&mut self{G}, o: Out) -> Result<(), {err}> {{
        let mut back = Vec::new(); let out = &mut back;
        match o {{
{arms(False)}
            o => self.alone(o)?,
        }}
        self.sort(back)
    }}
    /// Everything asked is done; then they hear that all rests, until nothing more is asked.
    fn run(&mut self{G}) -> Result<(), {err}> {{
        loop {{
            while let Some(o) = self.soon.pop_front().or_else(|| self.out.pop_front()) {{ self.act({g1}o)?; }}
            {'self.tell(Event::rest)?;' if 'rest' in w.events else ''}
            if self.soon.is_empty() && self.out.is_empty() {{ self.happened = false; return Ok(()); }}
        }}
    }}
    fn pending(&self) -> bool {{ self.happened || !self.soon.is_empty() || !self.out.is_empty(){' || self.host.pending()' if host != 'none' else f' || !self.j.w.{w.waits}.is_empty()' if w.waits else ''} }}"""]
        o += [w.pub(*p[:4], given, sty, host, acts) for p in w.pubs if not p[4]] + ['}']
        if w.back: o.insert(1, f'''    /// Done by a thread of its own, which is there from the first of these on, and ends with this program.
    fn behind(&mut self, f: Box<dyn FnOnce() + Send>) -> Result<(), {err}> {{
        if self.jobs.is_none() {{
            let (jobs, asked) = std::sync::mpsc::channel::<Box<dyn FnOnce() + Send>>();
            std::thread::Builder::new().name("{name}".to_owned()).spawn(move || {{ for f in asked {{ f(); }} }})?;
            self.jobs = Some(jobs);
        }}
        if let Some(jobs) = &self.jobs {{ let _ = jobs.send(f); }}
        Ok(())
    }}''')
        for t in dict.fromkeys(p[4] for p in w.pubs if p[4]):
            v = t.split()[-1] if t.startswith('view ') else None         # impl view Name: what is asked of the machines as they are, lent
            o += [f'/// The machines as they are, lent.\n#[derive(Debug, Clone, Copy)]\npub struct {v}<\'a> {{ j: &\'a Joined }}\nimpl {v}<\'_> {{' if v else f'impl {t} for {name} {{'] + [(lambda x, f=p[0]: x if v else (lambda y: y if t not in w.traits and t not in w.known else y.replace(f'fn {rn(f)}(&self', f'fn {rn(f)}(&mut self', 1) if any(re.match(rf'mut {f}\(', s) for s in (w.traits.get(t) or w.known[t])[1]) else y.replace(f'fn {rn(f)}(&mut self', f'fn {rn(f)}(&self', 1))(x.replace('    pub fn', '    fn', 1)))(w.pub_in(t, p, given, sty, host, acts)) for p in w.pubs if p[4] == t] + ['}']      # the receiver the trait says: `&mut self` for a call that may change, else `&self`
        for n, ps, ends, arms in w.awaits:                       # the loop: whatever arrives first is handed to the program, then `each`; none can come any more: `last`
            act = lambda x: re.sub(r'\bskip\b', 'continue', re.sub(r'\bstop\b', 'break', x))
            o += [f'impl {name} {{', f'    /// Waits on all of these at once, for ever: each arrival is handed to the program as it comes; no clock.', f'    pub async fn {n}(mut self{", " + ps if ps else ""}) {{', '        loop {', '            tokio::select! {']
            o += [f'                {b} = {fut}{", if " + g if g else ""} => match {b} {{ ' + ' '.join(f'{p_} => {{ {act(x)} }}' for p_, x in cs) + ' },' for b, fut, g, cs in arms]
            o += ['                else => break,', '            }'] + ([f'            self.{ends["each"]}();'] if 'each' in ends else []) + ['        }'] + ([f'        self.{ends["last"]}();'] if 'last' in ends else []) + ['    }', '}']
        return '\n'.join(o) + '\n' + (w.lock(name, '\n'.join(o)) if w.shared else '')
    def lock(w, name, text):                                    # shared Name: each function of the program, through the lock
        S = w.shared; L = 'self.0.lock().unwrap_or_else(std::sync::PoisonError::into_inner)'; o = [f'/// [`{name}`] behind a lock: each of its functions through a shared reference.\npub struct {S}(std::sync::Mutex<{name}>);',
            f'impl core::fmt::Debug for {S} {{ fn fmt(&self, f: &mut core::fmt::Formatter<\'_>) -> core::fmt::Result {{ f.debug_struct("{S}").finish_non_exhaustive() }} }}']
        def fwd(m, tr):
            f, ps, r = m.group(1), m.group(2), m.group(3); l = commas(ps); me = l[0] if l and 'self' in l[0] else None; a = ', '.join(x.split(':')[0].strip() for x in (l[1:] if me else l))
            if 'mut self' == me: return None
            if not me: return f'    pub fn {f}({ps}) -> {r} {{ ' + (f'{name}::{f}({a}).map(|x| Self(std::sync::Mutex::new(x)))' if r.startswith('Result<') else f'Self(std::sync::Mutex::new({name}::{f}({a})))') + ' }' if r and 'Self' in r else None
            call = f'<{name} as {tr}>::{f}(&mut *g' + (f', {a})' if a else ')') if tr else f'g.{f}({a})'
            return f'    {"" if tr else "pub "}fn {f}({"&mut self" if tr and me == "&mut self" else "&self"}' + (', ' + ', '.join(l[1:]) if len(l) > 1 else '') + f'){" -> " + r if r else ""} {{ let mut g = {L}; {call} }}'
        body = re.search(rf'(?ms)^impl {name} {{\n(.*?)^}}', text)[1]
        o += [f'impl {S} {{'] + [x for m in re.finditer(r'(?m)^    pub fn (\w+)\((.*?)\)(?: -> (.*?))? \{$', body) if (x := fwd(m, None))] + ['}']
        for t, b in re.findall(rf'(?ms)^impl (\S+) for {name} {{\n(.*?)^}}', text):
            o += [f'impl {t} for {S} {{'] + [x for m in re.finditer(r'(?m)^    fn (\w+)\((.*?)\)(?: -> (.*?))? \{$', b) if (x := fwd(m, t))] + ['}']
        return '\n'.join(o) + '\n'
    def pub(w, n, ps, ret, body, given, sty, host, acts):      # a function of the program: each clause of it in turn
        held = '|'.join(w.holds) or '-'; j = lambda x: re.sub(rf'\bself\.(?!(?:{held}|pending)\b)', 'self.j.', x); env, pre, sig, go = set(), [], [], []
        w.tenv = {}; res = ret.startswith('Result<'); inner = ret[7:-1].rsplit(',', 1)[0] if res else ret; q = '?' if res else ''; done = make = None; world = 'World::default()'; cnt = []; mut = False; lent = set(); plain = not w.m or any(c.startswith(('call ', 'as ')) for c in body); static_ = False
        for p in commas(ps):
            if p in w.handed: sig.append(f'{p}: {w.handed[p]}'); env.add(p); continue
            x, t = [y.strip() for y in p.split(':', 1)]; x = rn(x); env.add(x); sig.append(f'{x}: {t}'); b = t.lstrip('&'); w.tenv[x] = ('List', None) if t.startswith('Vec<') else None
            if plain: continue                                  # what is written out takes them as they come
            f = f'({x} as u64)' if t == 'usize' and any(c.startswith(('give', 'tell')) for c in body) else f'{x}.0' if b in w.KEYS else f'{x}.iter().map(|x| x.0).collect::<Vec<_>>()' if b.strip('[]') in w.KEYS else f'{x}.into_iter().map(|x| x.0).collect::<Vec<_>>()' if t.startswith('impl IntoIterator') \
                else f'{x}.into_iter().map(|(a, b)| (a.0, b)).collect::<Vec<_>>()' if t.startswith('Vec<(PublicKey, ') else x if t in ('u64', 'u32', 'bool', 'Address', 'Vec<u8>', 'SwarmName', 'std::net::SocketAddr', 'SocketAddr') or t in w.pubcon or w.rust.get(t, (' ',))[0][0] == '(' or t.startswith('Option<') or re.match(r'\[u8; \d+\]$', t) else None
            if f: pre.append(f'let {x} = &{f};'); lent.add(x)
        val = lambda x: j(w.val(w.all(Toks(x)), env)); tell = lambda e: f'self.tell({e})?;' if res else f'let _ = self.tell({e});'
        def call(c):
            m = re.match(r'([\w:.]+)\((.*)\)$', c); a = []; t = Toks(m[2])
            while t.peek(): e = w.term(t); a.append(rn(e[1]) + ('.clone()' if rn(e[1]) in lent else '') if e[0] == 'id' and e[1] in env else '&' + j(w.val(e, env))); t.got(',')
            return f'self.host.{m[1]}({", ".join(a)})'
        for c in [y for c in body for y in w.macros.get(c, [c])]:
            k, _, x = c.partition(' ')
            if k in ('run', 'do', 'tell', 'from', 'act', 'stir', 'take', 'host', 'mut') or x.startswith('host ') or k == 'call' and re.search(r'self\.(?!pending|host|j)\w+\(', x): mut = True
            if k in ('each', 'raise'): mut = True
            if k == 'run': v = ', '.join(w.handed) if set(w.handed) <= env or not w.dflt else w.dflt; go.append(f'self.run({v})?;' if res else f'let _ = self.run({v});')
            elif k in ('each', 'all', 'any'):                   # every one of them held is told, or asked
                m = re.match(r'(\w+)\.(.*)$', x)
                if k == 'each': go.append(f'for h_ in self.{m[1]}.values_mut() {{ h_.{m[2]}; }}')
                else: go.append(f'let given_ = self.{m[1]}.values().{k}(|h_| h_.{m[2]});'); done = True
            elif k == 'drain': a, _, ev = x.partition(' '); go.append(f'while let Ok((k, x)) = self.back.1.try_recv() {{ let there = x.is_ok(); if let Ok(x) = x {{ self.{a}.insert(k.clone(), x); }} {tell(f"Event::{rn(ev)}(k, there)")} }}'); mut = True      # what was done behind, so far
            elif k == 'taken': go.append(f'let given_ = std::mem::take(&mut self.{x});'); mut = done = True
            elif k == 'by': go.append(f'let given_ = {w.op(x, env, given, q)};'); done = True; mut = mut or any(re.search(rf'\b{h}\b', x) for h in w.holds)
            elif k == 'own': owned = True
            elif k == 'put': a, _, v = x.partition(' = '); go.append(f'self.{a} = {v};'); mut = True        # a held thing, or none
            elif k == 'keep': a, _, v = x.partition(' = '); v, _, each = v.partition(' for '); e2 = env | set(re.findall(r'\w+', each.split(' in ')[0])); n_, k_ = w.held(a, e2); go.append((f'for {each} {{ ' if each else '') + (f'let k_ = {j(k_)}; self.{n_}.insert(k_, {v});' if k_ else f'self.{n_} = Some({v});') + (' }' if each else '')); mut = True
            elif k == 'raise': go.append(f'if let Some(e) = self.{x}.take() {{ return Err(e); }}')
            elif k == 'do' and x.startswith('for '):             # do for x in xs: one call of each
                m = re.match(r'for (\w+) in (\w+): (.*)$', x); mut = True; go.append(f'for {m[1]} in {m[2]}.iter() {{ {w.op(m[3], env | {m[1]}, given, q)}; }}')
            elif k == 'lend': n_, k_ = w.held(x, env); go.append(f'let given_ = self.{n_}.get(&{j(k_)}).map(|x| &**x as _);' if k_ else f'let given_ = self.{n_}.as_ref();'); done = True      # what is held there, as it is
            elif k == 'do': mut = True; go.append(w.op(x, env, given, q) + ';')       # one call, of what is held
            elif k == 'tell':
                t = Toks(x)
                for e, ms in w.targets(t): go.append(f'{{ let (mut next, mut out): (Vec<Event>, Vec<Out>) = Default::default(); {j(w.target(e, ms, env))} ' + (f'self.sort(out){q}; ' if e[0] == 'out' else f'for e in next {{ {tell("e")} }} ') + '}')
            elif k == 'from': go.append(f'for e in {call(x)}{q} {{ {tell("e")} }}')
            elif k == 'act':                                    # only these, of what waits, and what comes of them
                p = ' | '.join(acts[y][0].split('(')[0] + '(..)' for y in x.split()); go.append(f'while let Some(i) = self.out.iter().position(|o| matches!(o, {p})) {{ if let Some(o) = self.out.remove(i) {{ self.alone(o)?; }} }}')
            elif k == 'say': go.append(f'self.tell({x})?;'); mut = True          # an event as it is
            elif k == 'held': n_, k_ = w.held(x, env); go.append(f'if let Some(x) = self.{n_}.remove(&{j(k_)}) {{ return Ok(x); }}'); mut = True        # it is there already
            elif k == 'gate': go.append('if !self.pending() { return Ok(Default::default()); }')
            elif k == 'unless': go.append(f'if {x if x.startswith("self.") else val(x)} {{ return {"Ok(Default::default())" if res else "Default::default()" if ret else ""}; }}')
            elif k == 'mut': mut = True
            elif k == 'stir': go.append('self.happened = true;')
            elif k == 'let': a, _, v = x.partition(' = '); go.append(f'let {a} = &{val(v)};'); env.add(a)
            elif k == 'host': go.append(call(x.rstrip('!')) + q * (x[-1] != '!') + ';')
            elif k == 'world': world = x
            elif k == 'first': a, _, v = x.partition(' = '); pre.append(f'let {a} = {v};')       # before the program is there; a thing held from the start (hold x: T = given)
            elif k == 'make' and not x: make = 'none'
            elif k == 'make': make = call(x).replace('self.host.', host + '::') + q
            elif k == 'take': go.append('let given_ = ' + w.out_to(inner, f'std::mem::take(&mut self.j.w.{x})' + '.into_iter().collect::<Vec<_>>()' * (x in w.tables)) + ';'); done = True
            elif k == 'give': done = True; go.append('let given_ = ' + (call(x[5:].rstrip('!')) + q * (x[-1] != '!') if x.startswith('host ') else w.out_to(inner, val(x))) + ';')
            elif k == 'as':                                     # what another function of the program, or one of no one's, does with these
                m = re.match(r'([\w:]+)\((.*)\)$', x); self_ = '' if '::' in m[1] else 'Self::' if any(c2 == 'make' for p_ in w.pubs if p_[0] == m[1] for c2 in p_[3]) else 'self.'
                go.append(f'return {self_}{m[1]}({", ".join(rn(y) if y in env else j(w.val(w.all(Toks(y[4:])), env)) if y.startswith("own ") else j(w.ref(w.all(Toks(y)), env)) for y in commas(m[2]))});'); done = res = False; static_ = self_ != 'self.'
            elif k == 'view': go.append(f'let given_ = {x} {{ j: &self.j }};'); done = True
            elif k == 'cast':                                   # what is held there, as the type asked for, if it is of that type
                n_, k_ = w.held(x, env); a, m = ('&mut', '_mut') if 'mut' in body else ('&', ''); go.append(f'let given_ = self.{n_}.get{m}(&{j(k_)}).and_then(|t| ({a} **t as {a} dyn std::any::Any).downcast{m or "_ref"}());'); done = True
            elif k == 'call': done = True; go.append(f'let given_ = {x};' if ret else f'{x};'); done = bool(ret); res = res and 'Self' not in ret and '::whole' not in x
            elif k == 'count': a, _, v = x.partition(' '); cnt.append(f'("{a}", ({val(v)}) as usize)')
            elif k == 'text':                                   # text "..." terms for ...
                m = re.match(r'"([^"]*)"\s*(.*)$', x); t = Toks(m[2]); a = [w.term(t)]
                while t.got(','): a.append(w.term(t))
                e2, p1, p2 = w.loops(w.mods_(t), env); go.append('let mut given_ = String::new(); ' + j(f'{p1} given_ += &format!("{m[1]}", {", ".join(w.val(y, e2) for y in a)}); {p2}')); done = True
            else: raise SyntaxError(f'{n}: {c}')
        if cnt: go.append(f'let given_ = vec![{", ".join(cnt)}];'); done = True
        if make: go = [f'let mut made = Self {{ j: Joined::new({world}), ' + (f'host: {make}, ' if host != 'none' else '') + ''.join(f'{n}: {"BTreeMap::new()" if ks else n if i == "given" else i or "None"}, ' for n, (ks, t, i) in w.holds.items()) + ('back: std::sync::mpsc::channel(), jobs: None, ' if w.back else '') + 'soon: VecDeque::new(), out: VecDeque::new(), happened: false };'] + [re.sub(r'\bself\b', 'made', x) for x in go] + ['let given_ = ' + ('std::boxed::Box::new(made);' if inner.startswith('Box<') else 'made;')]; done = True      # made whole, or boxed as the trait it is
        if any(c == 'own' for c in body): return f'    pub fn {rn(n)}(mut self, {", ".join(sig)}) -> {ret} {{\n        ' + '\n        '.join(pre + go + ['self']) + '\n    }'
        static = make or static_ or any(c.startswith('call') and 'self' not in c for c in body)
        end = 'Ok(given_)' if done and res else 'given_' if done else 'Ok(())' if res else ''
        return f'    pub fn {rn(n)}({", ".join(([] if static else ["&mut self" if mut else "&self"]) + sig)}){" -> " + ret if ret else ""} {{\n        ' + '\n        '.join(pre + go + ([end] if end else [])) + '\n    }'
    def pub_in(w, t, p, *a):                                   # a call of a trait's: what is held only read, where the trait does not let it change
        tr = w.traits.get(t) or w.known.get(t); w.ro = tr is not None and not any(re.match(rf'mut {p[0]}\(', s) for s in tr[1])
        try: return w.pub(*p[:4], *a)
        finally: w.ro = False
    def out_to(w, t, v):                                        # a value of the machines, as the program has it
        f = w.conv(t); return v if f is None else f'({f}({v}))'
    def conv(w, t):
        t = t.strip(); t = w.rust[t][0] if w.rust.get(t, (' ',))[0][0] == '(' else t
        if t in w.KEYS: return w.rust.get(t, (t,))[0]       # by the path the wiring gives it
        if t == 'Duration' or t.endswith('::Duration'): return 'std::time::Duration::from_micros'
        if t == 'usize': return '(|x: u64| x as usize)'
        if t in w.shapes: return f'(|x| to_{t}(&x))'
        for s, (_, p, _, _) in w.shapes.items():
            if p.split('::')[-1] == t.split('::')[-1]: return f'given_{s}'
        if m := re.match(r'(?:[\w:]+::)?(Vec|Option|HashSet)<(.*)>$', t):
            f = w.conv(m[2]); return f'(|l: Vec<_>| l.into_iter()' + (f'.map({f})' if f else '') + ('.next())' if m[1] == 'Option' else '.collect())') if f or m[1] != 'Vec' else None
        if t.startswith('('):
            l = commas(t[1:-1]); fs = [w.conv(x) for x in l]; vs = [f'x{i}' for i in range(len(l))]
            return f'(|({", ".join(vs)})| ({", ".join(f"{f}({x})" if f else x for f, x in zip(fs, vs))}))' if any(fs) else None
        return None
    def asks(w):
        out = []
        for n, (ps, r, e) in w.questions.items():
            env = {x for x, _ in ps}
            out.append(f'    pub fn {rn(n)}(&self, {", ".join(f"{rn(x)}: &{w.ty(ty)}" for x, ty in ps)}) -> {w.ty(r)} {{ {w.val(e, env)} }}')
        return out
    def arm(w, lk, con, ps, ts, mo):
        env, eq, pre = set(), [], ''; w.mo = mo
        for i, kx in enumerate(lk):
            if kx[1] != '_': env.add(kx[1]); pre += f'let {rn(kx[1])} = &k{"" if len(lk) == 1 else "." + str(i)}; '
        p = con + (f'({", ".join(w.pat(x, mo, env, eq) for x in ps)})' if ps else '')
        c = ' && '.join(f'*{z} == {rn(x)}' for z, x in eq); go = []
        for e, ms in ts:
            try: go.append(f'            {{ {w.target(e, ms, env)} }}')
            except NameError as x: raise NameError(f'{x} in {con}: {e}')
        return f'        if let {p} = &a {{ {pre}{f"if {c} {{" if c else ""}\n' + '\n'.join(go) + f'\n        }}{"}" if c else ""}'
if __name__ == '__main__':
    w = Wire(sys.argv[1])
    for n, t in [('world', w.world())] + ([] if w.pure else [('joined', w.joined())]) + ([('shell', w.glue())] if w.shell else []): open(f'{sys.argv[2]}/{n}.rs', 'w').write(t)
