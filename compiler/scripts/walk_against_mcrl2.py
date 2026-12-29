#!/usr/bin/env python3
"""The interpreter against the mCRL2 tools: walk_against_mcrl2.py [--seconds N] <compiler> <scratch folder> <model, role folder or cases.txt>...

A model is walked by the interpreter, and as the interpreter has it (`--joined`) by mcrl22lps and lps2lts; the two
transition systems must be strongly bisimilar. What is wanted is in the first line of the model:
  % same                       the same system, and no stop of the program; so is every role's folder
  % stops: TEXT | tool: WORD   the difference is wanted: our program stops saying TEXT, where the tools go on and say WORD
  % wrong L:C: TEXT            both refuse the model, and we say TEXT at line L, column C
  % note L:C: TEXT             the fault is in a `%!` line, which the tools read as a comment
  % refused L:C: TEXT          mCRL2 takes the model; this compiler does not, and says so
  % stops: TEXT | tools refuse     mCRL2 finds the same when it makes the process linear, and we when we walk it
Where the tools fail and our program stops too, both miss something that the world does not say: this is told apart.
A file `*.txt` holds many models with a line `---` between them, each with its first line.
Ends with 1 when something is not as wanted. The order inside a set and among words said at once is not compared: a set
is written in the order of its elements, which is ours to choose."""
import concurrent.futures, os, re, subprocess, sys
import bounded
from bounded import NOT_FINISHED, was_stopped

bounded.needed()

def sort_sets(s):
    """The elements of each innermost {..} in one order, then of those around them; and the words of a|b."""
    def one(m):
        out, deep, last = [], 0, 0
        t = m[1]
        for i, c in enumerate(t):
            deep += (c in '([\x01') - (c in ')]\x02')
            if c == ',' and not deep: out.append(t[last:i].strip()); last = i + 1
        out.append(t[last:].strip())
        return '\x01' + ', '.join(sorted(out)) + '\x02'
    while '{' in s:
        n = re.sub(r'\{([^{}]*)\}', one, s)
        if n == s: break
        s = n
    parts, deep, last = [], 0, 0
    for i, c in enumerate(s):
        deep += (c in '([\x01') - (c in ')]\x02')
        if c == '|' and not deep: parts.append(s[last:i]); last = i + 1
    parts.append(s[last:])
    return '|'.join(sorted(parts)).replace('\x01', '{').replace('\x02', '}')

def canon(path):
    lines = open(path).read().split('\n')
    out, seen = [lines[0]], {}
    for l in lines[1:]:
        m = re.match(r'\((\d+),"(.*)",(\d+)\)$', l)
        if m:
            w = seen.setdefault(m[2], None) or sort_sets(m[2]); seen[m[2]] = w
            out.append(f'({m[1]},"{w}",{m[3]})')
    open(path + '.c', 'w').write('\n'.join(out) + '\n')
    return seen.values()

def main():
    args, seconds = sys.argv[1:], 120
    if args[0] == '--seconds': seconds, args = int(args[1]), args[2:]
    compiler, scratch, models = args[0], args[1], args[2:]
    names = {}
    for f in [f for f in models if f.endswith('.txt')]:
        d = scratch + '/' + os.path.basename(f); os.makedirs(d, exist_ok=True); k = models.index(f); models[k:k+1] = own = []
        for n, text in enumerate(open(f).read().split('---\n')):
            p = f'{d}/{n + 1}.mcrl2'; open(p, 'w').write(text); own.append(p); names[p] = f'{os.path.basename(f)} {n + 1}'
        models[k:k] = own
    def run(out, *c):
        # To a file and not a pipe: lps2lts leaves something behind that would hold it open.
        with open(out, 'w') as f:
            try: code = subprocess.run(c, stdout=f, stderr=subprocess.STDOUT, timeout=seconds).returncode
            except subprocess.TimeoutExpired: return None
        if was_stopped(code): raise MemoryError
        return code
    def one(k):
        path = models[k]; d = f'{scratch}/{k}'; os.makedirs(d, exist_ok=True)
        t = lambda n: f'{d}/{n}'; text = lambda n: open(t(n), errors='replace').read()
        for f in os.listdir(d): os.remove(t(f))
        want = 'same'
        if os.path.isfile(path):
            want = re.match(r'% (.*)', open(path).readline()); want = want[1].strip() if want else 'same'
        with open(t('a.aut'), 'w') as o, open(t('a.err'), 'w') as e:
            try: ours = subprocess.run([compiler, 'walk', '--joined', t('m.mcrl2'), path], stdout=o, stderr=e, timeout=seconds).returncode
            except subprocess.TimeoutExpired: return False, 'ours: no end in time'
        if was_stopped(ours): raise MemoryError
        m = re.match(r'(wrong|refused|note) (\d+:\d+): (.*)', want)
        if m:
            tool = run(t('tool'), 'mcrl22lps', '-q', '-e', path) == 0
            said = text('a.aut')
            ok = f':{m[2]}: ' + ('refused: ' if m[1] == 'refused' else 'fault: ') in said and m[3] in said and tool == (m[1] != 'wrong')
            return ok, f'{want}' if ok else f'wanted {want!r}; the tools {"take" if tool else "refuse"} it, and we say:\n{said}'
        if ours: return False, 'ours: ' + text('a.aut')[:600]
        stops = text('a.err')
        for c in (['mcrl22lps', '-q', '-lregular2', t('m.mcrl2'), t('m.lps')], ['lps2lts', '-q', '--cached', t('m.lps'), t('b.aut')]):
            r = run(t('tool'), *c)
            if r and want.startswith('stops: ') and want.endswith(' | tools refuse'):
                return want[7:-15] in stops, want
            if r and 'undecided, ' in stops: return None, 'both stop: ' + stops.split('fault: ')[1].split('\n')[0]
            if r != 0: return False, f'tools: {c[0]} ' + ('no end in time' if r is None else text('tool')[:600])
        a, b = canon(t('a.aut')), canon(t('b.aut'))
        size = text('a.aut').split('\n')[0]
        m = re.match(r'stops: (.*?) \| tool: (.*)', want)
        if m:
            ok = m[1] in stops and m[2] in b and m[2] not in a
            return ok, want if ok else f'wanted {want!r}; ours: {stops}; the tools say {sorted(b)[:20]}'
        if stops: return False, 'ours stops:\n' + stops[:900]
        run(t('tool'), 'ltscompare', '-q', '-ebisim', t('a.aut.c'), t('b.aut.c'))
        ok = text('tool').strip().endswith('true')
        return ok, f'{size}, bisimilar' if ok else f'DIFFERENT: ours {size}, tools {text("b.aut").split(chr(10))[0].strip()}'
    def judged(k):
        try: return one(k)
        except MemoryError: return NOT_FINISHED, ''
    bad = both = unfinished = 0
    with concurrent.futures.ThreadPoolExecutor(2) as e:
        for path, (ok, said) in zip(models, e.map(judged, range(len(models)))):
            unfinished += ok == NOT_FINISHED; bad += ok is False; both += ok is None
            print('part' if ok == NOT_FINISHED else 'ok  ' if ok else 'both' if ok is None else 'BAD ', names[path] if path in names else os.path.basename(path.rstrip('/')) if os.path.isfile(path) else '/'.join(path.rstrip('/').split('/')[-2:]), '-', said or NOT_FINISHED)
    print(f'{len(models)} models, {bad} not as wanted' + (f', {both} where both stop for what the world does not say' if both else '') + (f', {unfinished} {NOT_FINISHED}' if unfinished else ''))
    return bad > 0

if __name__ == '__main__': sys.exit(main())
