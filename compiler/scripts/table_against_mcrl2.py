#!/usr/bin/env python3
"""The table of steps against the author's model, by the mCRL2 tools alone: table_against_mcrl2.py [--seconds N] <compiler> <scratch folder> <file or role>...

`compiler linear` prints the table of each machine as one linear process, beside the model that it was made of, both within the
world of the role. mcrl22lps and lps2lts walk the two, and ltscompare must find them strongly bisimilar. A line for each machine:
`same`; `BAD`; `part`, not finished: more than N seconds for one tool, or memory; `no`, nothing to compare, and why. Ends with 1
at a BAD. What the table says beside the steps is not seen here: who says a word, and in which order values are tried."""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
import bounded
from bounded import NOT_FINISHED, was_stopped

bounded.needed()

class Unfinished(Exception): pass

def main():
    args, seconds = sys.argv[1:], 120
    if args[0] == '--seconds': seconds, args = int(args[1]), args[2:]
    ours, scratch, roles = args[0], args[1], args[2:]

    def tool(log, *c):
        # To a file and not a pipe: lps2lts leaves something behind that would hold it open.
        with open(log, 'w') as f:
            try: code = subprocess.run(c, stdout=f, stderr=subprocess.STDOUT, timeout=seconds).returncode
            except subprocess.TimeoutExpired: raise Unfinished(f'{c[0]}: more than {seconds} s')
        if was_stopped(code): raise Unfinished(NOT_FINISHED)
        return code, open(log, errors='replace').read()

    def walked(path):
        """The transition system of a model; or what the tools have against it."""
        for c in (['mcrl22lps', '-lregular2', path + '.mcrl2', path + '.lps'], ['lps2lts', '--cached', path + '.lps', path + '.aut']):
            code, said = tool(path + '.log', *c)
            if code: return None, f'{c[0]}: ' + ([l for l in said.split('\n') if l.strip()] or [''])[-1][:200]
        return open(path + '.aut').readline().strip(), ''

    def machine(d, m):
        try:
            author, wrong = walked(f'{d}/{m}')
            if not author: return 'no  ', f"the author's model: {wrong}"
            table, wrong = walked(f'{d}/{m}.table')
            if not table: return 'BAD ', wrong
            _, said = tool(f'{d}/{m}.log', 'ltscompare', '-q', '-ebisim', f'{d}/{m}.aut', f'{d}/{m}.table.aut')
        except Unfinished as e: return 'part', str(e)
        return ('same', author) if said.strip().endswith('true') else ('BAD ', f'the author has {author}, the table {table}')

    def role(x):
        n, r = x; d = f'{scratch}/{n}'; os.makedirs(d, exist_ok=True); [os.remove(f'{d}/{f}') for f in os.listdir(d)]
        name = '/'.join(r.rstrip('/').split('/')[-2:])
        p = subprocess.run([ours, 'linear', r, d], capture_output=True, text=True)
        made = [l.split()[1] for l in p.stdout.split('\n') if l.startswith('made ')]
        why = next((l.strip()[:200] for l in p.stdout.split('\n') if ': fault' in l or ': refused' in l or l.startswith('no ')), 'no machine in it')
        return [(s, f'{name} {m}', t) for m in made for s, t in [machine(d, m)]] or [('no  ', name, why)]

    count = {}
    with ThreadPoolExecutor(2) as pool:
        for s, n, t in (l for lines in pool.map(role, enumerate(roles)) for l in lines):
            count[s.strip()] = count.get(s.strip(), 0) + 1
            print(f'{s} {n} - {t}', flush=True)
    print(', '.join(f'{k} {v}' for k, v in sorted(count.items())))
    return 'BAD' in count

if __name__ == '__main__': sys.exit(main())
