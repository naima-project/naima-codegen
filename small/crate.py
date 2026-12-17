"""A crate around its machines, whole: its root, and a module for each wiring (docs/small.md, "the crate").

  python3 crate.py <folder of the wirings> <folder of what wire.py and small.py wrote> <prefix of the machines' files>

Writes <out>/<folder's name>/: lib.rs from crate.txt, one module for the wiring of the folder itself and one for each below it, with the
machines it joins beside it. crate.txt, a clause a line, a comment before the first one the crate's documentation:
  use PATH                              seen by whoever uses the crate (`pub use`)
  module NAME [private] | CLAUSE | ..   a module of those; `const N: T = v` and `file NAME = path` are clauses too
  machines NAME                         the module all the wirings' modules are in
  error NAME | CASE(type) "text" | CASE from type [= "text"] ..     what can go wrong; `from`: that error becomes this one; with a text alone, it says that
  from TYPE = CASE("text")              an error of another kind told as that case, {} being it
  tests NAME ..                         modules compiled for tests only
  under CFG: CLAUSE                     a clause of a build made so
"""
import os, re, sys
def clause(c, see='pub '):
    cfg = ''
    if c.startswith('under '): x, c = c[6:].split(': ', 1); cfg = f'#[cfg({x})]\n'
    k, r = c.split(None, 1)
    if k == 'use': return f'{cfg}{see}use {r};'
    if k == 'const': return f'{cfg}{see}const {r};'
    if k == 'file': n, p = r.split(' = '); return f'{cfg}#[path = "{p}"]\n{"mod" if see != "pub " else "pub mod"} {n};'
    raise SyntaxError(c)
def error(r):
    n, *cs = [x.strip() for x in r.split(' | ')]; o, say, fr, src = [], [], [], []
    for c in cs:
        t = re.search(r' "(.*)"$', c); c = c[:t.start()] if t else c
        if m := re.match(r'(\w+) from (.+)$', c): o.append(f'    {m[1]}({m[2]}),'); say.append(f'            Self::{m[1]}(e) => e.fmt(f),'); src.append(f'            Self::{m[1]}(e) => e.source(),'); fr.append(f'impl From<{m[2]}> for {n} {{ fn from(e: {m[2]}) -> Self {{ Self::{m[1]}(e) }} }}')
        else: m = re.match(r'(\w+)\((.+)\)$', c); o.append(f'    {m[1]}({m[2]}),'); say.append(f'            Self::{m[1]}(x) => write!(f, "{t[1]}", x),')
    src += ['            _ => None,'] if len(src) < len(cs) else []
    return '\n'.join([f'/// What can go wrong.\n#[derive(Debug)]\npub enum {n} {{', *o, '}', f'impl std::fmt::Display for {n} {{\n    fn fmt(&self, f: &mut std::fmt::Formatter<\'_>) -> std::fmt::Result {{\n        match self {{', *say, '        }\n    }\n}',
        f'impl std::error::Error for {n} {{\n    fn source(&self) -> Option<&(dyn std::error::Error + \'static)> {{\n        match self {{', *src, '        }\n    }\n}', *fr])
def root(text, name, err=['']):
    doc, o = [], []
    for l in re.sub(r'\n\s+\| ', ' | ', re.sub(r'(?m)(?<=\S)[ ]+% .*$', '', text)).split('\n'):
        if l.startswith('%'): doc += [] if o else ['//!' + l[1:]]; continue
        l = l.strip(); cfg = ''
        if not l: continue
        if l.startswith('under ') and l.split(': ', 1)[1].split()[0] not in ('use', 'const', 'file'): x, l = l[6:].split(': ', 1); cfg = f'#[cfg({x})]\n'
        k, r = l.split(None, 1)
        if k == 'module':
            h, *cs = [x.strip() for x in r.split(' | ')]; n, *how = h.split(); o.append(f'{cfg}{"" if how else "pub "}mod {n} {{\n' + '\n'.join('    ' + clause(c).replace('\n', '\n    ') for c in cs) + '\n}')
        elif k == 'machines': o.append(f'{cfg}pub mod {r};')
        elif k == 'error': err[0] = r.split()[0]; o.append(error(r))
        elif k == 'from': t, _, c = r.partition(' = '); m = re.match(r'(\w+)\((.*)\)$', c); o.append(f'{cfg}impl From<{t}> for {err[0]} {{ fn from(e: {t}) -> Self {{ Self::{m[1]}({"format!(" + m[2] + ", e)" if "{}" in m[2] else m[2]}) }} }}'.replace('from(e:', 'from(e:' if '{}' in m[2] else 'from(_:'))
        elif k == 'tests': o += [f'#[cfg(test)]\n#[path = "{p}"]\nmod {os.path.basename(p)[:-3]};' for p in r.split()]
        else: o.append(cfg + clause(l, 'pub ' if k != 'file' else ''))
    return '\n'.join(doc + ['// Written by crate.py from crate.txt. Do not edit.', *o]) + '\n'
def modules(src, out, pre, here):
    """Each wiring's module: what was written of it, and the machines it names."""
    quiet = '#![allow(missing_docs, missing_debug_implementations, unreachable_pub, clippy::pedantic, clippy::all, irrefutable_let_patterns, noop_method_call)]'
    def parts(d, up):
        fs = [f for f in ('world', 'joined', 'shell') if os.path.exists(f'{out}/{d}{f}.rs')]
        ms = sorted({m for f in fs for m in re.findall(rf'super::({pre}\w+)', open(f'{out}/{d}{f}.rs').read())})
        return [f'#[path = "{up}{d}{f}.rs"] pub mod {f};' for f in fs] + [f'#[path = "{up}{m}.rs"] pub mod {m};' for m in ms]
    top = ['// Written by crate.py from the wirings. Do not edit.', quiet, '#[path = "../fun.rs"] pub mod fun;', *parts('', '../')]
    for d in sorted(x for x in os.listdir(src) if os.path.exists(f'{src}/{x}/wiring.txt')):
        if re.search(r'^pure$', open(f'{src}/{d}/wiring.txt').read(), re.M): top.append(f'#[path = "../{d}/world.rs"] pub mod {d};'); continue
        top.append(f'#[path = "{d}.rs"] pub mod {d};'); open(f'{here}/{d}.rs', 'w').write('\n'.join(['// Written by crate.py from the wirings. Do not edit.', 'pub use super::fun;', *parts(d + '/', '../')]) + '\n')
    return '\n'.join(top) + '\n'
if __name__ == '__main__':
    src, out, pre = sys.argv[1:]; name = os.path.basename(src.rstrip('/')); here = f'{out}/{name}'; os.makedirs(here, exist_ok=True); t = open(f'{src}/crate.txt').read()
    open(f'{here}/lib.rs', 'w').write(root(t, name)); n = re.search(r'^machines (\w+)', t, re.M)[1]; open(f'{here}/{n}.rs', 'w').write(modules(src, out, pre, here))
