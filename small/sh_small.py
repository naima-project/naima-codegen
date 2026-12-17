#!/usr/bin/env python3
"""A POSIX shell script's decisions from small models, the commands left to the script as its primitives.

    sh_small.py <out.sh> <folder> ...       the functions of each folder's processes, to be read in with `.`
    sh_small.py --into <script> <folder> ...  the same, written between the script's lines `# <machines>` and `# </machines>`
    sh_small.py --check <folder> ...        the script and the model, walked together over the world, must be the same

For a process P: `P_run <event> [<word> ...]` hears the event and all that follows it. What P says is a call of `P_<action>
<word> ...`, written by hand: a command, deciding nothing. What came of a command is the next event, told with `P_tell <event>
[<word> ...]` from inside it; P_run ends when there is nothing more to hear, and fails if an event cannot be now.

Data: Bool true or false; a constant its name; a list or a finite set its elements, one space between, a set kept in the
order things came. It takes one process in a summand, conditions after what happened, lists, sets and constants of the
specification; anything else is refused. What a command says is told before the next state is kept, so that a command must
not call P_run of the process that called it."""
import os, re, subprocess, sys, tempfile
import small, tsback_small as ts

LIB = r'''has() { case " $2 " in *" $1 "*) return 0;; esac; return 1; }
first() { set -- $1; printf %s "${1-}"; }
rest() { set -- $1; [ $# -eq 0 ] || shift; printf %s "$*"; }
both() { set -- $1 $2; printf %s "$*"; }
with() { if has "$2" "$1"; then printf %s "$1"; else both "$1" "$2"; fi; }
less() { l=; for x in $1; do has "$x" "$2" || l="$l${l:+ }$x"; done; printf %s "$l"; }
'''

class Sh(ts.TS):
    def bad(g, what): raise SyntaxError(f'{g.name}: the shell back end does not take {what}')
    def kind(g, e, env):
        if e[0] == 'set': return 'set'
        if e[0] == 'list': return 'list'
        t = g.typeof(e, env); t = g.gen.res(t) if t else t
        return 'set' if g.isset(t) else 'list' if g.islist(t) else t
    # a word, for use between double quotes
    def word(g, e, env):
        k = e[0]
        if k == 'id':
            x = e[1]
            if x in env: return env[x][1]
            if x in ('true', 'false') or x in g.gen.con: return x
            if x in g.m.maps or x in g.w.maps: return f'$({x})'
            g.bad(x)
        if k in ('set', 'list'): return ' '.join(g.word(x, env) for x in e[1])
        if k == 'app':
            f, a = e[1], e[2]
            if f == 'if': return f'$(if {g.test(a[0], env)}; then printf %s "{g.word(a[1], env)}"; else printf %s "{g.word(a[2], env)}"; fi)'
            if f == 'head': return f'$(first "{g.word(a[0], env)}")'
            if f == 'tail': return f'$(rest "{g.word(a[0], env)}")'
            if f in g.m.maps: return f'$({f} {" ".join(chr(34) + g.word(x, env) + chr(34) for x in a)})'
            g.bad(f)
        if k == 'op':
            o, a, b = e[1:]
            if o in ('++', '|>', '<|'): return f'$(both "{g.word(a, env)}" "{g.word(b, env)}")'
            if o == '+' and b[0] == 'set' and len(b[1]) == 1: return f'$(with "{g.word(a, env)}" "{g.word(b[1][0], env)}")'
            if o == '-' and 'set' in (g.kind(a, env), g.kind(b, env)): return f'$(less "{g.word(a, env)}" "{g.word(b, env)}")'
        if k in ('op', 'un'): return f'$(if {g.test(e, env)}; then printf true; else printf false; fi)'
        g.bad(str(e))
    def test(g, e, env):
        k = e[0]
        if k == 'id' and e[1] == 'true': return ':'
        if k == 'id' and e[1] == 'false': return 'false'
        if k == 'un' and e[1] == '!': return f'! {{ {g.test(e[2], env)}; }}'
        if k == 'op':
            o, a, b = e[1:]
            if o == '&&': return f'{{ {g.test(a, env)} && {g.test(b, env)}; }}'
            if o == '||': return f'{{ {g.test(a, env)} || {g.test(b, env)}; }}'
            if o in ('==', '!='):
                if g.kind(a, env) == 'set' and ('set', []) not in (a, b): g.bad('two sets compared')
                return f'[ "{g.word(a, env)}" {"=" if o == "==" else "!="} "{g.word(b, env)}" ]'
            if o == 'in': return f'has "{g.word(a, env)}" "{g.word(b, env)}"'
        return f'[ "{g.word(e, env)}" = true ]'
    def maps(g):
        out = []
        for f, t in g.m.maps.items():
            q = g.m.eqns.get(f) or g.bad(f'{f}, which has no equation')
            if len(q) != 1 or any(p[0] != 'id' for p in q[0][0]) or q[0][1] is not None: g.bad(f'the equations of {f}: one, with variables alone')
            lhs, _, rhs, vs = q[0]
            out.append(f'{f}() {{ printf %s "{g.word(rhs, {p[1]: (vs[p[1]], "$" + str(i + 1)) for i, p in enumerate(lhs)})}"; }}')
        return out
    def body(g, cs, env, P, ps, ind):
        L = []
        for i, n in enumerate(cs):
            if n[0] == 'act': L.append(ind + ' '.join([f'{P}_{n[1]}'] + [f'"{g.word(x, env)}"' for x in n[2]]))
            elif n[0] == 'seq': return L + g.body([n[1], n[2]] + cs[i+1:], env, P, ps, ind)
            elif n[0] == 'if':
                return L + [f'{ind}if {g.test(n[1], env)}; then'] + g.body([n[2]] + cs[i+1:], env, P, ps, ind + '  ') + [ind + 'else'] \
                    + g.body(([n[3]] if n[3] else g.bad('a condition with no other way')) + cs[i+1:], env, P, ps, ind + '  ') + [ind + 'fi']
            elif n[0] == 'call':
                if n[1] != P: g.bad(f'{P} becoming {n[1]}')
                up = [(k or ps[j][0], g.word(e, env)) for j, (k, e) in enumerate(n[2])]
                if len(up) > 1: L += [f'{ind}n{j}="{w}"' for j, (_, w) in enumerate(up)]; up = [(k, f'$n{j}') for j, (k, _) in enumerate(up)]
                return L + [f'{ind}{P}_{k}="{w}"' for k, w in up] + [ind + 'return 0']
            else: g.bad(n[0] + ' after what happened')
        g.bad('an end')
    def code(g):
        L = g.maps()
        for P, said in g.says.items():
            ps, ss = g.m.procs[P]; env = {n: (t, f'${{{P}_{n}}}') for n, t in ps}; hears, unasked = {}, []
            for b in [b for s in ss for b in ts.expand(s, [], [], [])]:
                guards, sums, a, cont = b
                if a is None: g.bad('a process becoming another at once')
                sv = dict(sums); e = dict(env); tests = [g.test(x, env) if not sv else None for x in guards]
                if a[1] in said:
                    if sums: g.bad(f'a sum in {a[1]}, which it says')
                    unasked.append((tests, [a] + cont, e)); continue
                eq = []
                for i, p in enumerate(a[2]):
                    if p[0] == 'id' and p[1] in sv and p[1] not in e: e[p[1]] = (sv[p[1]], f'${{{i + 2}}}')
                    else: eq.append(f'[ "${{{i + 2}-}}" = "{g.word(p, e)}" ]')
                if any(x not in e for x in sv): g.bad(f'a sum {a[1]} does not say')
                hears.setdefault(a[1], []).append((eq + [g.test(x, e) for x in guards], cont, e))
            t = small.Toks(g.opens[P]); t.next(); vals = small.seqto(t, ')') if t.got('(') else []
            L.append('\n'.join(f'{P}_{n}="{g.word(v, {})}"' for (n, _), v in zip(ps, vals)))
            def one(b, ind): return [f'{ind}if {" && ".join(b[0]) or ":"}; then'] + g.body(b[1], b[2], P, ps, ind + '  ') + [ind + 'fi']
            L.append(f'{P}_hears() {{\n  case $1 in')
            for a, bs in hears.items(): L += [f'    {a})'] + [x for b in bs for x in one(b, '      ')] + ['      ;;']
            L.append(f'  esac\n  echo "{P}: $* cannot be now" >&2\n  return 1\n}}')
            L.append(f'{P}_says() {{\n' + '\n'.join([x for b in unasked for x in one(b, '  ')] + ['  return 1']) + '\n}')
            L.append(f'''{P}_told=
{P}_tell() {{ {P}_told="${{{P}_told}}${{{P}_told:+;}}$*"; }}
{P}_run() {{
  {P}_tell "$@"
  while :; do
    if {P}_says; then continue; fi
    [ -n "${{{P}_told}}" ] || return 0
    {P}_now=${{{P}_told%%;*}}
    case ${{{P}_told}} in *";"*) {P}_told=${{{P}_told#*;}};; *) {P}_told=;; esac
    {P}_hears ${{{P}_now}} || return 1
  done
}}''')
        return '\n'.join(L) + '\n'

# ---- the check: every state the script reaches over the world, what it hears there and what it says, against the model
def check(d):
    g = Sh(d); src = LIB + g.code(); spec = open(d + '/spec.mcrl2').read(); world = re.split(r'(?:^|\n)(?=init )', open(d + '/world.mcrl2').read())[0]; ok = True
    def values(t):
        r = g.gen.res(t)
        if r == 'Bool': return ['true', 'false']
        if isinstance(r, tuple) and r[0] == 'FSet':
            out = ['']
            for v in values(r[1]): out += [(x + ' ' + v).strip() for x in out]
            return out
        return [c for c, fs, _ in g.structs[r]]
    for P, said in g.says.items():
        ps, ss = g.m.procs[P]; names = [n for n, _ in ps]; heard = {b[2][1] for s in ss for b in ts.expand(s, [], [], []) if b[2] and b[2][1] not in said}
        events = [()]; ev = []
        for a in sorted(heard):
            rows = [[a]]
            for t in (g.gen.args(g.m.acts[a]) if g.m.acts.get(a) else []): rows = [r + [v] for r in rows for v in values(t)]
            ev += rows
        order = [n for n, t in ps if g.isset(t)]
        def show(a, vs): return a + ('(' + ','.join('{' + ','.join(sorted(v.split())) + '}' if isset else v for v, isset in vs) + ')' if vs else '')
        ty = {a: [g.isset(t) for t in (g.gen.args(g.m.acts[a]) if g.m.acts.get(a) else [])] for a in g.m.acts}
        def key(st): return tuple(' '.join(sorted(v.split())) if n in order else v for n, v in zip(names, st))
        def run(todo):                                       # todo: (state, call)
            o = [src] + [f'{P}_{a}() {{ printf "%s" "{a}"; for x; do printf "\\037%s" "$x"; done; printf "\\036"; }}' for a in said]
            for st, call in todo:
                o.append('( ' + '; '.join(f'{P}_{n}="{v}"' for n, v in zip(names, st)) + f'; if {call} 2>/dev/null; then printf "\\035"; printf "%s\\037" ' + ' '.join(f'"${{{P}_{n}}}"' for n in names) + '; fi; printf "\\034" )')
            with tempfile.NamedTemporaryFile('w', suffix='.sh') as f:
                f.write('\n'.join(o)); f.flush(); r = subprocess.run(['sh', f.name], capture_output=True, text=True)
            return r.stdout.split('\x1c')[:-1]
        start = run([([''] * len(names), ':')]); init = subprocess.run(['sh'], input=src + 'printf "%s\\037" ' + ' '.join(f'"${{{P}_{n}}}"' for n in names), capture_output=True, text=True).stdout.split('\x1f')[:-1]
        ids = {key(init): 0}; todo = [init]; edges = []; fresh = [0]
        n_id = lambda: fresh.__setitem__(0, fresh[0] + 1) or fresh[0]
        while todo:
            jobs = [(st, f'{P}_says') for st in todo] + [(st, ' '.join([f'{P}_hears'] + [f'"{x}"' for x in e])) for st in todo for e in ev]
            res = run(jobs); new = []
            for i, (st, call) in enumerate(jobs):
                if '\x1d' not in res[i]: continue
                acts, to = res[i].split('\x1d'); to = to.split('\x1f')[:-1]; e = None if i < len(todo) else ev[(i - len(todo)) % len(ev)]
                labels = ([show(e[0], list(zip(e[1:], ty[e[0]])))] if e else []) + [show(x[0], list(zip(x[1:], ty[x[0]]))) for x in (a.split('\x1f') for a in acts.split('\x1e')[:-1])]
                if key(to) not in ids: ids[key(to)] = n_id(); new.append(to)
                at = ids[key(st)]
                for j, l in enumerate(labels):
                    nx = ids[key(to)] if j == len(labels) - 1 else n_id(); edges.append((at, l, nx)); at = nx
            todo = new
        t = tempfile.mkdtemp(); vals = re.search(rf'^open {P}(.*)$', open(d + '/faces.txt').read(), re.M)[1]
        open(t + '/m.mcrl2', 'w').write(world + '\n' + spec + f'\ninit {P}{vals};\n')
        for c in (['mcrl22lps', t + '/m.mcrl2', t + '/m.lps'], ['lps2lts', '-q', '--cached', t + '/m.lps', t + '/m.aut']):
            r = subprocess.run(c, capture_output=True, text=True)
            if r.returncode: raise SystemExit(r.stderr)
        def label(s):                                        # mCRL2's own, its sets sorted, no spaces
            def go(i):
                out, cur = [], ''
                while i < len(s):
                    c = s[i]
                    if c in '({[': a, i = go(i + 1); cur += c + ','.join(sorted(a) if c == '{' else a) + ')}]'['({['.index(c)]
                    elif c in ')}]': return [x for x in out + [cur] if x], i
                    elif c == ',': out.append(cur); cur = ''
                    elif c != ' ': cur += c
                    i += 1
                return [x for x in out + [cur] if x], i
            return go(0)[0][0]
        A, B = {}, {}
        for m in re.finditer(r'^\((\d+),"(.*)",(\d+)\)', open(t + '/m.aut').read(), re.M): A.setdefault(int(m[1]), {}).setdefault(label(m[2]), set()).add(int(m[3]))
        for a, l, b in edges: B.setdefault(a, {}).setdefault(l, set()).add(b)
        a0 = int(re.search(r'\((\d+)', open(t + '/m.aut').readline())[1]); seen = {(a0, 0)}; q = [(a0, 0)]; why = None
        for a, b in q:
            x, y = A.get(a, {}), B.get(b, {})
            if set(x) != set(y): why = f'model alone {sorted(set(x) - set(y))[:3]}, script alone {sorted(set(y) - set(x))[:3]}'; break
            for l in x:
                if len(x[l]) > 1 or len(y[l]) > 1: why = f'{l} leads to two states'; break
                p = (min(x[l]), min(y[l]))
                if p not in seen: seen.add(p); q.append(p)
            if why: break
        ok &= why is None; print('ok  ' if why is None else 'BAD ', g.name, P, f'{len(q)} states walked together', why or '', flush=True)
    return ok

def text(folders):
    code = ''.join(Sh(f).code() for f in folders); out = []
    for l in reversed(LIB.splitlines()):                     # of the library, what is used
        if re.search(rf'(?<![\w-]){l.split("(")[0]} ', code + ''.join(out)): out.insert(0, l + '\n')
    names = ', '.join(os.path.basename(os.path.abspath(f)) for f in folders)
    return f"# GENERATED from the models {names} by naima-codegen's sh_small.py: do not edit.\n" + ''.join(out) + code

if __name__ == '__main__':
    if len(sys.argv) < 3: raise SystemExit(__doc__)
    if sys.argv[1] == '--check': sys.exit(not all([check(d.rstrip('/')) for d in sys.argv[2:]]))
    if sys.argv[1] == '--into':
        s = open(sys.argv[2]).read(); parts = re.split(r'(?m)^(# </?machines>\n)', s)
        if parts[1::2] != ['# <machines>\n', '# </machines>\n']: raise SystemExit(f'{sys.argv[2]}: not one pair of lines # <machines> and # </machines>')
        open(sys.argv[2], 'w').write(parts[0] + parts[1] + text(sys.argv[3:]) + parts[3] + parts[4])
    else: open(sys.argv[1], 'w').write(text(sys.argv[2:]))
