#!/usr/bin/env python3
"""That the comparisons notice a wrong interpreter, generator or library: breaks.py [--rust | --table | --whole] <scratch folder> [part of a name]..

A copy of the compiler is broken in one place, built, and asked the invented cases: against the mCRL2 tools; with `--rust`, the
Rust that it makes against its interpreter; with `--table`, the table of steps against the author's model, by the tools alone;
with `--whole`, a wiring as one model against its interpreter. Each break must be noticed. The compiler itself is not touched. Ends with 1 when
a break goes by unseen."""
import os, re, shutil, subprocess, sys
import bounded

bounded.needed()

BREAKS = [
    ('a set is less than itself', 'crates/meaning/src/order.rs', 'Ok(a.is_subset(b) && a != b)', 'Ok(a.is_subset(b))'),
    ('division rounds towards zero', 'crates/meaning/src/value.rs', 'if self.below { self.size.div_ceil(o) } else { self.size / o }', 'self.size / o'),
    ('words meet with different values', 'crates/meaning/src/rule.rs', ' && words[*k].1 == first.1', ''),
    ('a condition with two sides forgets the second', 'crates/meaning/src/step.rs', 'else { self.turn(1, b, env, look) }', 'else { vec![] }'),
    ('a map changed at a key keeps the old row', 'crates/meaning/src/eval.rs', 'm.rows.insert(k, Ok(v));', 'm.rows.entry(k).or_insert(Ok(v)); m.rows.pop_first();'),
    ('a search forgets the rows of a map', 'crates/meaning/src/solve.rs', 'keys.extend(m.rows.keys()', 'keys.extend(m.rows.keys().skip(1)'),
    ('a map made anew forgets what its key is compared with', 'crates/core_lang/src/elsewhere.rs', 'self.near.push(n);', 'let _ = n;'),
    ('elsewhere is taken for near', 'crates/core_lang/src/elsewhere.rs', 'Some(truth(e, false))', 'Some(truth(e, true))'),
    ('of two equations the first wins', 'crates/meaning/src/eval.rs', 'Some(o) if !self.same(o, &v, c.span)? =>', 'Some(o) if false && !self.same(o, &v, c.span)? =>'),
]

RUST = [
    ('of a word the values are not compared with the step', 'crates/rust/src/low/step.rs', 'let all = nest(self.what_came(s, came), then);', 'let _ = (self.what_came(s, came), nest(vec![], vec![])); let all = then;'),
    ('`<=` finds one less', 'crates/rust/src/low/look.rs', '*how == How::AtMost, vec![]', 'false, vec![]'),
    ('a condition that must be false must be true', 'crates/rust/src/low/step.rs', 'Do::If(c.clone(), vec![], then)', 'Do::If(c.clone(), then, vec![])'),
    ('the two ways after a step are exchanged', 'crates/rust/src/low/step.rs', 'Do::If(c.clone(), then(a), then(b))', 'Do::If(c.clone(), then(b), then(a))'),
    ('an equation forgets its condition', 'crates/rust/src/low/equation.rs', 'doors.extend(when.map(|w| where_(w.clone())));', 'let _ = when;'),
    ('of two equations the first wins', 'rt/src/lib.rs', 'Some(o) if !o.same(&v, at)? => stop(What::TwoEquations, at),\n', '\n'),
    ('a map changed at a key keeps the old row', 'rt/src/map.rs', 'self.rows.insert(k, Ok(v));', 'let _ = v;'),
    ('a difference below 0 is its size', 'rt/src/num.rs', 'Int::new(!b.below, b.size)), at)', 'Int::new(!b.below, b.size)).map(|n| Int::new(false, n.size)), at)'),
    ('what it says by itself is said once', 'rt/src/machine.rs', 'Did::GoesOn => said += 1,', 'Did::GoesOn => return Ok(()),'),
    ('a map made anew forgets what its key is compared with', 'crates/rust/src/print/body.rs', 'format!("keys.insert({}); ", self.own(e))', '{ self.own(e); String::new() }'),
    ('what a map has elsewhere is what it has at a row', 'rt/src/map.rs', 'Map { rows, rest: Rest::Same(far) }', 'let r: &BTreeMap<_, _> = &rows; let first = r.values().next().cloned(); Map { rows, rest: Rest::Same(first.unwrap_or(far)) }'),
    ('an answer is said unasked', 'crates/steps/src/make.rs', 'way.inside.is_empty() && is_same', 'false && is_same'),
]

MAKE, PLAN = 'crates/steps/src/make.rs', 'crates/steps/src/plan.rs'
TABLE = [
    ('`<=` finds one less', PLAN, '=> (How::AtMost, a, b)', '=> (How::Less, a, b)'),
    ('an equation is read as membership of what is below', PLAN, 'Op::Equal if from(a, b) => (How::Equal, a, b)', 'Op::Equal if from(a, b) => (How::Less, a, b)'),
    ('a test is lost', PLAN, 'self.out.push(Find::Test(self.todo.remove(k)))', 'drop(self.todo.remove(k))'),
    ('of `a || b` the second is not looked for', PLAN, 'v.iter().map(side)', 'v.iter().take(1).map(side)'),
    ('the other side of a condition has the condition too', MAKE, 'Item::When(c.clone(), false)', 'Item::When(c.clone(), true)'),
    ('after the word the two sides are exchanged', MAKE, 'Then::If(c.clone(), side(a), side(b))', 'Then::If(c.clone(), side(b), side(a))'),
    ('a word that follows at once is lost', MAKE, 'Then::Say(p.span, w.first().cloned(), Box::new(self.then(rest, p.span)))', 'self.then(rest, p.span)'),
    ('a process entered forgets what comes after it', MAKE, 'self.ways(&before(&def.body, rest)', 'self.ways(&before(&def.body, &[])'),
    ('a call keeps the old value', MAKE, '.map(|k| v[k].clone());\n                self.go', '.filter(|k| *k > 0).map(|k| v[k].clone());\n                self.go'),
    ('of a choice the last way is lost', MAKE, 'v.iter().for_each(|p| self.ways', 'v[..v.len() - 1].iter().for_each(|p| self.ways'),
    ('two places are one', MAKE, 'is_same(&p.left, &left)', 'p.left.len() == left.len()'),
    ('the end is a place where nothing happens', 'crates/steps/src/linear.rs', 'Then::End => String::new()', "Then::End => \" . delta\".into()"),
]

WIRINGS = lambda here: [([], ['kitchen', 'made', 'promised', 'twice/garden']), (['--outside', here + '/tests/shelf/given.mcrl2'], ['shelf']), (['--outside', here + '/tests/house/given.mcrl2'], ['house'])]
W = 'crates/whole/src/'
WHOLE = [
    ('what is done with no word is forgotten', W + 'machine.rs', 'format!("silent(if(p == {}, w, {put}))", h.none)', 'if h.none.is_empty() { String::new() } else { "silent(w)".into() }'),
    ('a word owed waits for the turn', W + 'machine.rs', 't.places[*p].of.is_none())', 'false)'),
    ('a table changed keeps the old row', W + 'world.rs', 'let put = with(h, format!("{}(w)[k -> v]", h.at)', 'let put = with(h, format!("{}(w)[k -> {}(w)(k)]", h.at, h.at)'),
    ('the greatest is found first', W + 'sort.rs', 'format!("pick(s) |> {name}(s - {{pick(s)}})")', 'format!("{name}(s - {{pick(s)}}) <| pick(s)")'),
    ('a condition that must be false must be true', W + 'search.rs', 'format!("if({c}, {none}, {then})")', 'format!("if({c}, {then}, {none})")'),
    ('of two rows only the first is run', W + 'row.rs', 'is.join(" ++ ")', 'is.remove(0)'),
    ('a target forgets its condition', W + 'row.rs', 'let when = mods.iter().take_while(|m| matches!(m, Mod::When(_))).count();\n        let conditions: Vec<String> = mods[..when]', 'let when = mods.iter().take_while(|m| matches!(m, Mod::When(_))).count();\n        let conditions: Vec<String> = mods[..0]'),
    ('the last step goes before the first', W + 'machine.rs', 'let Some((step, rest)) = steps.split_first()', 'let Some((step, rest)) = steps.split_last()'),
]


def main():
    rust, table, whole = ('--' + f in sys.argv for f in ('rust', 'table', 'whole')); args = [a for a in sys.argv[1:] if not a.startswith('--')]; only = args[1:]
    here = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); scratch = args[0]; copy = scratch + '/broken/compiler'
    unseen = 0
    for name, path, old, new in [('nothing broken', None, '', '')] + (RUST if rust else TABLE if table else WHOLE if whole else BREAKS):
        if only and not any(o in name for o in only): continue
        shutil.rmtree(copy, ignore_errors=True)
        # With the time of now: cargo makes anew what is newer than its last build.
        shutil.copytree(here, copy, ignore=shutil.ignore_patterns('target'), copy_function=shutil.copy)
        shutil.copy(here + '/../rust-toolchain.toml', scratch + '/broken/')
        if path:
            text = open(f'{copy}/{path}').read()
            if text.count(old) != 1: sys.exit(f'{path}: not once there: {old}')
            open(f'{copy}/{path}', 'w').write(text.replace(old, new))
        b = subprocess.run(['cargo', 'build', '--release', '-q', '--target-dir', scratch + '/broken/target'], cwd=copy, capture_output=True, text=True)
        if b.returncode: sys.exit(b.stderr[-2000:])
        cases = sorted(f'{here}/tests/core/{f}' for f in os.listdir(here + '/tests/core') if f.endswith('.mcrl2')) + [here + '/tests/role', here + '/tests/finds']
        checks = sorted(f'{here}/tests/checks/{f}' for f in os.listdir(here + '/tests/checks'))
        ways = [('walk_against_mcrl2.py', ['--seconds', '40'], cases + [f'{here}/tests/core/{f}.txt' for f in ('stops', 'wrong')])] if not rust else [('rust_against_interpreter.py', ['--seconds', '40', *f], cases + checks) for f in ([], ['--runs', '60'])]
        if table: ways = [('table_against_mcrl2.py', ['--seconds', '40'], cases + checks)]
        if whole: ways = [('whole_against_interpreter.py', ['--runs', '12', '--seconds', '40', *f], [f'{here}/tests/{t}/wiring.txt' for t in on]) for f, on in WIRINGS(here)]
        seen = []
        for script, flags, all in ways:
            r = subprocess.run([sys.executable, f'{copy}/scripts/{script}', *flags, scratch + '/broken/target/release/compiler', scratch + '/broken/work', *all], capture_output=True, text=True)
            if not r.stdout.strip(): sys.exit(r.stderr[-2000:])
            seen += re.findall(r'^BAD +(.*?) - ', r.stdout, re.M)
        wrong = bool(seen) if path is None else not seen
        unseen += wrong
        print('NO  ' if wrong else 'yes ', f'{name}: ' + (', '.join(seen) or 'all as wanted'), flush=True)
    return unseen > 0

if __name__ == '__main__': sys.exit(main())
