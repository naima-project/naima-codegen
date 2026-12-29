#!/usr/bin/env python3
"""The lines `in w(..) -> ..` of an older wiring as `event w(p: S)` and `w(p) -> ..`.

usage: in_to_event.py <wiring.txt> > <new file>

The wiring is only read. The sort of a value is that of the word, the key, the table, the event or the output that the row gives it to.
Where no row tells it, `?` stands there, which the compiler refuses, and a line on the error output names it. `door.opens` becomes
`door_opens`: one name."""
import os, re, sys

NAME = r"[A-Za-z_][A-Za-z_0-9']*"


def main():
    path = sys.argv[1]
    text = open(path).read()
    know = known(text, os.path.dirname(os.path.abspath(path)))
    events, order = {}, []
    for left, rest in rows(text):
        for word, values in words(left):
            if word not in events:
                events[word] = [None] * len(values)
                order.append(word)
            for k, v in enumerate(values):
                if k < len(events[word]):
                    events[word][k] = events[word][k] or told(v, rest, know)
    lines, done = [], False
    for line in text.split('\n'):
        if line.startswith('in ') and not done:
            lines += [declared(w, events[w]) for w in order] + ['']
            done = True
        lines.append(rewritten(line) if line.startswith('in ') else line)
    print('\n'.join(lines), end='')
    unknown = [w for w in order if None in events[w]]
    print(f"{len(order)} events, {len(unknown)} with a sort that no row tells: {', '.join(unknown)}", file=sys.stderr)


def declared(word, sorts):
    params = ', '.join(f"{'abcdefghijklm'[k]}: {s or '?'}" for k, s in enumerate(sorts))
    return f"event {word.replace('.', '_')}{f'({params})' if params else ''}"


def rewritten(line):
    left, arrow, rest = line[3:].partition('->')
    return re.sub(rf'(?<![\w.])({NAME})\.({NAME})', r'\1_\2', left) + arrow + rest


def rows(text):
    """Each `in` line with those that continue it, without comments: what is heard, and what is done."""
    for m in re.finditer(r'^in (.*(?:\n[ \t]+.*)*)', text, re.M):
        whole = ' '.join(l.split('%')[0].strip() for l in m[1].split('\n'))
        left, _, rest = whole.partition('->')
        yield left, rest


def words(text):
    """`a(x, y), b` as names with their values."""
    for one in split(text):
        m = re.match(rf'\s*({NAME}(?:\.{NAME})?)\s*(?:\((.*)\))?\s*$', one)
        if m:
            yield m[1], split(m[2]) if m[2] else []


def split(text):
    out, deep = [''], 0
    for c in text:
        deep += (c in '([{') - (c in ')]}')
        if c == ',' and not deep:
            out.append('')
        else:
            out[-1] += c
    return [o.strip() for o in out]


def known(text, folder):
    """The sorts of what each name is given: `name` for an event, an output and a table (its keys and its value), `machine[]` for its
    keys, `machine.word` for its words."""
    know = {}
    own = set(re.findall(rf'^(?:sort|rust) ({NAME})', text, re.M))
    models = re.search(r'^models (\S+)', text, re.M)
    models = os.path.join(folder, models[1] if models else '.')
    param = lambda p: p.partition(':')[2].strip()
    for name, params in re.findall(rf'^(?:event|output) ({NAME})\((.*?)\)\s*(?:%.*)?$', text, re.M):
        know[name] = [param(p) for p in split(params)]
    for name, keys, value in re.findall(rf'^table ({NAME})(?:\[(.*?)\])?: ([^%=\n]+)', text, re.M):
        know[name] = [param(p) for p in split(keys) if keys]
        know[name + '='] = [value.strip()]
    for name, keys, role in re.findall(rf'^({NAME})(?:\[(.*?)\])? = ([\w./-]+)\.{NAME}', text, re.M):
        know[name] = [param(p) for p in split(keys) if keys]
        for word, sorts in acts(os.path.join(models, role, 'spec.mcrl2')):
            know.setdefault(f'{name}.{word}', []).append([None if re.search(r'[-/.]', role) and '.' in qualified(s, 'r', own) else qualified(s, role, own) for s in sorts])
    return know


def acts(spec):
    text = re.sub(r'%.*', '', open(spec).read()) if os.path.isfile(spec) else ''
    for block in re.findall(r'\bact\b(.*?)(?=\b(?:act|proc|map|var|eqn|sort|cons|init)\b|$)', text, re.S):
        for one in block.split(';'):
            names, _, sorts = one.partition(':')
            for n in names.split(','):
                yield n.strip(), [s.strip() for s in sorts.split('#')] if sorts.strip() else []


def qualified(sort, role, own):
    plain = own | {'Bool', 'Nat', 'Pos', 'Int', 'Real', 'List', 'Set', 'FSet', 'Bag', 'FBag'}
    return re.sub(NAME, lambda m: m[0] if m[0] in plain else f'{role}.{m[0]}', sort)


def told(value, rest, know):
    """The sort of a name of the left, by the first place in the row that is given it alone."""
    if not re.fullmatch(NAME, value) or value == '_':
        return None
    for m in re.finditer(rf'({NAME})(\[[^\]]*\])?(?:\.({NAME}))?(\([^()]*(?:\([^()]*\)[^()]*)*\))?(\s*=(?!=)\s*({NAME})\s*(?:;|$|when\b))?', rest):
        name, keys, word, values, _, put = m.groups()
        for given, sorts in [(keys, [know.get(name, [])]), (values, know.get(f'{name}.{word}', []) if word else [know.get(name, [])]), (put, [know.get(name + '=', [])])]:
            given = split(given if given == put else given[1:-1]) if given else []
            for s in sorts:
                if value in given and len(s) == len(given):
                    return s[given.index(value)]
    return None


if __name__ == '__main__':
    main()
