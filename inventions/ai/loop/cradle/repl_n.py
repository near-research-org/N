#!/usr/bin/env python3
"""The cradle's first world: N1 itself. The baby talks to its own mind, running in the world.

    python3 -B loop/cradle/repl_n.py LOGFILE

The world is N1's own rules, its axiomata: placement (eq.refl, eq.subst, ...), time (S1, S2), arrows,
counting and the movie (lib/placement.n, time.n, arrows.n, nat.n, play.n), without the borrowed logic
layer and without any of N1's theorems. It speaks the same way as the Metamath world (loop/cradle/repl.py):
every tick it takes the expressions the baby wrote, one per line, and answers with every expression one of its
rules makes from them by substitution, N1's one inference: each hypothesis of the rule becomes one of the
baby's expressions (a variable may stand for any part; a context P[A] is the expression with A taken out),
and the rule's conclusion, so substituted, is the answer. At home its answer is its rules without
hypotheses. It knows an expression by its text, because every expression the baby has was said by the world.
When an answer is one of N1's own theorems, the world notes it in LOGFILE; the baby never sees that note.
Ticks: a 4-byte length, then the tick's bytes, each way.
"""
import itertools, os, sys
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FTN = os.environ.get('FTN') or os.path.join(os.path.dirname(ROOT), 'N')  # fundamental-theory-of-n checkout
assert os.path.isdir(os.path.join(FTN, 'n', 'lang')), f'set FTN to the fundamental-theory-of-n checkout (tried {FTN})'
LANG = os.path.join(FTN, 'n', 'lang')
sys.path[:0] = [LANG, os.path.join(LANG, 'tactics')]
sys.setrecursionlimit(50000)
inp, out = sys.stdin.buffer, sys.stdout.buffer
sys.stdout = sys.stderr
logf = open(sys.argv[1], 'a')

from kernel import Rejected, canon, show, subst, walk     # noqa: E402
from n import World                                      # noqa: E402
from search import abstract, match                        # noqa: E402
MODULES = ('placement', 'time', 'arrows', 'nat', 'play')
w = World(quiet=True)
for m in MODULES:
    w.load(m)
LOGIC = {'not', 'or', 'imp', 'all', 'absurd', 'ex', 'and'}


def logical(node):
    return any(n[0] == 'A' and n[1] in LOGIC for n in walk(node))


rules = [r for r in w.rules.values() if r.layer not in ('theorem', 'logic', 'import') and not r.fresh
         and not any(h[0] == 'R' for h in r.hyps) and not logical(r.concl) and not any(logical(h) for h in r.hyps)]
free_rules = [r for r in rules if not r.hyps]
hyp_rules = [r for r in rules if r.hyps]


def named(node):
    """The expression with its variables named in order of appearance (Vx1, Vx2, ...; spreads Vxs1, ...)."""
    ren, n = {}, [0]
    for x in walk(node):
        if x[0] in 'VS' and x[1] not in ren:
            n[0] += 1
            ren[x[1]] = (x[0], ('Vx' if x[0] == 'V' else 'Vxs') + str(n[0]))
    sub = {old: ([('S', nm)] if k == 'S' else ('V', nm)) for old, (k, nm) in ren.items()}
    return canon(subst(node, sub)) if sub else node


axiom_said = {show(named(r.concl)) for r in free_rules}
theorems = {}
for name, r in w.rules.items():
    if r.layer == 'theorem' and not r.hyps:
        theorems.setdefault(show(named(r.concl)), name)
homef = open(sys.argv[1] + '.home', 'a')
said = {}                                 # text -> expression, for everything the world has said


def apply(r, chosen):
    """Rule r with its hypotheses filled by the chosen expressions; its conclusion, or None."""
    order = sorted(range(len(r.hyps)), key=lambda i: r.hyps[i][0] == 'C')     # contexts last: they need their argument

    def go(k, s):
        if k == len(order):
            yield s
            return
        i = order[k]
        h, e = r.hyps[i], chosen[i]
        if h[0] == 'C':
            if h[1] in s:
                yield from (t for t in match(h, e, s) for t in go(k + 1, t))
                return
            try:
                arg = subst(h[2], {v: s[v] for v in r.vars if v in s})
            except (Rejected, KeyError):
                return
            ctx = abstract(e, arg)
            if ctx == e:
                return
            t = dict(s); t[h[1]] = ctx
            yield from go(k + 1, t)
            return
        for t in match(h, e, s):
            yield from go(k + 1, t)
    for s in itertools.islice(go(0, {}), 4):
        full = dict(s)
        for v, kind in r.vars.items():
            if v not in full:
                if kind == 'C':
                    full = None
                    break
                full[v] = [('S', v)] if kind == 'S' else ('V', v)
        if full is None:
            continue
        try:
            yield named(canon(subst(r.concl, full)))
        except (Rejected, KeyError, RecursionError):
            continue


def answer(exprs):
    got = []
    if not exprs:
        got = [named(r.concl) for r in free_rules]
    else:
        for r in hyp_rules:
            for chosen in itertools.product(exprs, repeat=len(r.hyps)):
                got.extend(apply(r, chosen))
    lines, now = [], set()
    for e in got:
        text = show(e)
        if text in now or '\n' in text:
            continue
        now.add(text)
        said[text] = e
        if text in theorems:
            f = homef if text in axiom_said else logf
            f.write(theorems[text] + '\n'); f.flush()
        lines.append(text)
    return '\n'.join(lines)


def send(msg):
    data = msg.encode('utf-8', 'replace')
    out.write(len(data).to_bytes(4, 'big') + data); out.flush()


def tick():
    n = inp.read(4)
    if len(n) < 4:
        return None
    return inp.read(int.from_bytes(n, 'big'))


send(answer([]))                          # home
while True:
    got = tick()
    if got is None:
        break
    exprs, distinct = [], set()
    for text in got.decode('utf-8', 'replace').split('\n'):
        if text in said and text not in distinct:
            distinct.add(text); exprs.append(said[text])
    send(answer(exprs))
