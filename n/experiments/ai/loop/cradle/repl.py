#!/usr/bin/env python3
"""The cradle's world: Metamath, speaking in expressions, one tick at a time.

    python3 -B loop/cradle/repl.py LOGFILE [DATABASE PREFIX]        (default: set.mm, prefix mm)

The world is a Metamath library's axioms (its $a statements; none of its theorems). Every tick it takes the
expressions the baby wrote (statements, one per line, each a prefix tree: (mark arg ...), variables as $name,
then | and its disjoint pairs) and answers with every statement one of its axioms makes from them: each of
the axiom's hypotheses becomes one of the baby's statements by substitution (unification: the variables on
both sides may be filled in, the way Metamath substitutes, with typecodes and disjoint variables kept), and
the axiom's conclusion, so substituted, is the answer. At home (the first tick, when nothing has been
written) its answer is its axioms without hypotheses. The baby is never told anything else. When an answer
is one of the library's theorems, the world notes it: in LOGFILE when the movie composed it, in LOGFILE.home
when the theorem is one of the world's own axioms (an axiom and a verita are the same; a birth is both).
The baby never sees these notes.
Ticks: a 4-byte length, then the tick's bytes, each way.
"""
import itertools, os, sys
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FTN = os.environ.get('FTN') or os.path.join(os.path.dirname(ROOT), 'N')  # fundamental-theory-of-n checkout
assert os.path.isdir(os.path.join(FTN, 'n', 'lang')), f'set FTN to the fundamental-theory-of-n checkout (tried {FTN})'
LANG = os.path.join(FTN, 'n', 'lang')
sys.path[:0] = [LANG, os.path.join(LANG, 'tactics')]
sys.setrecursionlimit(50000)
SETMM = os.path.join(FTN, 'n', '.build', 'mm', 'set.mm')
DATABASE = sys.argv[2] if len(sys.argv) > 2 else SETMM
os.environ['N1_MM_PREFIX'] = sys.argv[3] if len(sys.argv) > 3 else 'mm'
inp, out = sys.stdin.buffer, sys.stdout.buffer
sys.stdout = sys.stderr
logf = open(sys.argv[1], 'a')

import mm_search as ms                                    # noqa: E402
from kernel import Rejected                               # noqa: E402
db, rules = ms.im.statements(DATABASE)
lib = ms.Library(db, rules)
axioms = [it for it in lib.items if db.labels[it['label']]['kind'] == 'a']
free_axioms = [it for it in axioms if not it['ess']]
hyp_axioms = [it for it in axioms if it['ess']]
syn = ms.Search(lib, [], 10 ** 9, (), 1, 1e9)             # only for its typecode check
vtype = lib.vtype                                         # every variable name the world has used, and its type
fresh = [0]


def names(t, acc):
    if t[0] == 'V':
        acc.append(t[1])
    else:
        for a in t[1]:
            names(a, acc)
    return acc


def canon(t):
    order = {}
    for v in names(t, []):
        order.setdefault(v, f"{vtype.get(v, '?')}{len(order)}")

    def go(x):
        return order[x[1]] if x[0] == 'V' else '(' + ' '.join([x[0]] + [go(a) for a in x[1]]) + ')'
    return go(t)


axiom_said = {canon(it['concl']) for it in free_axioms}  # a theorem that is an axiom: a birth is both
known = {}
for it in lib.items:
    if db.labels[it['label']]['kind'] == 'p' and not it['ess']:
        known.setdefault(canon(it['concl']), it['label'])
homef = open(sys.argv[1] + '.home', 'a')


def tree(t):
    if t[0] == 'V':
        return '$' + t[1]
    return '(' + ' '.join([t[0]] + [tree(a) for a in t[1]]) + ')' if t[1] else t[0]


def parse(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split()
    pos = [0]

    def go():
        t = toks[pos[0]]; pos[0] += 1
        if t == '(':
            head = toks[pos[0]]; pos[0] += 1
            args = []
            while toks[pos[0]] != ')':
                args.append(go())
            pos[0] += 1
            return (head, tuple(args))
        return ('V', t[1:]) if t.startswith('$') else (t, ())
    t = go()
    if pos[0] != len(toks):
        raise ValueError
    return t


def line(t, dv):
    pairs = sorted(tuple(sorted(p)) for p in dv)
    return tree(t) + (' | ' + ' '.join(f'{a},{b}' for a, b in pairs) if pairs else '')


def read_line(s):
    body, _, d = s.partition('|')
    t = parse(body)
    if any(v not in vtype for v in names(t, [])):
        raise ValueError
    dv = [tuple(p.split(',')) for p in d.split() if p.count(',') == 1]
    return t, dv


def rename(t, ren):
    if t[0] == 'V':
        if t[1] not in ren:
            fresh[0] += 1
            ren[t[1]] = f"{t[1].split('_')[0]}_{fresh[0]}"
            vtype[ren[t[1]]] = vtype[t[1]]
        return ('V', ren[t[1]])
    return (t[0], tuple(rename(a, ren) for a in t[1]))


def apply(it, chosen):
    """Axiom it with its hypotheses filled by the chosen statements: the conclusion and its disjoint pairs."""
    ren = {}
    hyps = [rename(h, ren) for h in it['ess']]
    concl = rename(it['concl'], ren)
    flex, s, pairs = set(ren.values()), {}, []
    for h, (t, tdv) in zip(hyps, chosen):
        r = {}
        t2 = rename(t, r)
        flex |= set(r.values())
        pairs += [(r[a], r[b]) for a, b in tdv if a in r and b in r]
        s = ms.unify(h, t2, s, flex)
        if s is None:
            return None
    for v in flex:                                        # typecodes: every variable filled in keeps its type
        if v in s:
            syn.steps = []
            try:
                syn.syntax(vtype[v], ms.resolve(('V', v), s, flex))
            except (Rejected, KeyError, RecursionError):
                return None
    pairs += [(ren[a], ren[b]) for a, b in (sorted(p) for p in it['dv']) if a in ren and b in ren]
    dv = set()
    for a, b in pairs:                                    # disjoint variables stay disjoint
        X = set(names(ms.resolve(('V', a), s, flex), []))
        Y = set(names(ms.resolve(('V', b), s, flex), []))
        if X & Y:
            return None
        dv |= {frozenset((x, y)) for x in X for y in Y}
    out_t = ms.resolve(concl, s, flex)
    keep = set(names(out_t, []))
    return out_t, {p for p in dv if p <= keep}


def named(t, dv):
    """The statement with its variables named in order of appearance, so the same statement always reads the same."""
    order = {}
    for v in names(t, []):
        if v not in order:
            nm = f"k{vtype[v]}{sum(1 for w in order if vtype[w] == vtype[v])}"
            vtype.setdefault(nm, vtype[v])
            order[v] = nm

    def go(x):
        return ('V', order[x[1]]) if x[0] == 'V' else (x[0], tuple(go(a) for a in x[1]))
    return go(t), {frozenset(order[x] for x in p) for p in dv if all(x in order for x in p)}


def answer(stmts):
    if not stmts:
        got = [(it['concl'], set()) for it in free_axioms]
    else:
        got = []
        for it in hyp_axioms:
            for chosen in itertools.product(stmts, repeat=len(it['ess'])):
                r = apply(it, chosen)
                if r is not None:
                    got.append(r)
    lines, said = [], set()
    for t, dv in got:
        c = canon(t)
        if c in said:
            continue
        said.add(c)
        hit = known.get(c)
        if hit:
            f = homef if c in axiom_said else logf          # one of its axioms, as a theorem; or composed
            f.write(hit + '\n'); f.flush()
        lines.append(line(*named(t, dv)))
    return '\n'.join(lines)


def send(msg):
    data = msg.encode('latin-1', 'replace')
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
    stmts, distinct = [], set()
    for s in got.decode('latin-1').split('\n'):
        if s.strip() and s not in distinct:              # using a statement twice needs it only once
            distinct.add(s)
            try:
                stmts.append(read_line(s))
            except (ValueError, IndexError, KeyError):
                pass
    send(answer(stmts))
