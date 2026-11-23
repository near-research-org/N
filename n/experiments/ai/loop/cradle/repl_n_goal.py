#!/usr/bin/env python3
"""N1's own world (loop/cradle/repl_n.py), with a seed.

    GOAL=drawn.bal python3 -B loop/cradle/repl_n_goal.py LOGFILE

Same rules and same one inference as repl_n.py. The difference: at home the world also says the seed, the
conclusion of the theorem GOAL, before its axioms. The world accepts the seed from the baby like anything it
said, but everything made from the seed is conditional (it assumed the seed). An expression stops being
conditional as soon as the world makes it without the seed. The goal counts as proved only when the world
makes it unconditionally.
LOGFILE: every one of N1's theorems the world makes, with the tick and whether it was conditional.
LOGFILE.goal: the tick at which the goal was first made unconditionally (and first made at all).
Without GOAL it is repl_n.py with the same log format, the unseeded arm.
"""
import array, hashlib, itertools, multiprocessing, os, sys
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FTN = os.environ.get('FTN') or os.path.join(os.path.dirname(ROOT), 'N')  # fundamental-theory-of-n checkout
assert os.path.isdir(os.path.join(FTN, 'n', 'lang')), f'set FTN to the fundamental-theory-of-n checkout (tried {FTN})'
LANG = os.path.join(FTN, 'n', 'lang')
sys.path[:0] = [LANG, os.path.join(LANG, 'tactics')]
sys.setrecursionlimit(50000)
inp, out = sys.stdin.buffer, sys.stdout.buffer
sys.stdout = sys.stderr
logf = open(sys.argv[1], 'a')
goalf = open(sys.argv[1] + '.goal', 'a')
CAP = int(os.environ.get('CAP', 0))           # 0: the world reads everything the baby says (a number: only that many)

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
GOAL = os.environ.get('GOAL')
goal_expr = named(w.rules[GOAL].concl) if GOAL else None
goal_text = show(goal_expr) if GOAL else None
said = {}                                 # text -> expression, for everything the world has said
conditional = set()                       # texts the world has only made from the seed so far
first_hit = {}                            # theorem text -> already logged as (unconditional?)
goal_done = set()
T = [1]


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


def note(text, cond):
    if text in theorems and text not in axiom_said:
        prev = first_hit.get(text)
        if prev is None or (prev and not cond):
            first_hit[text] = cond
            logf.write(f"{T[0]}\t{theorems[text]}\t{'conditional' if cond else 'proved'}\n"); logf.flush()
    if text == goal_text:
        key = 'conditional' if cond else 'proved'
        if key not in goal_done:
            goal_done.add(key)
            goalf.write(f"{T[0]}\t{GOAL}\t{key}\n"); goalf.flush()


def make(exprs):
    """exprs: (expression, conditional) pairs. What the rules make from them, each text once: [(text, e, cond)].
    Depends only on exprs, so it can be remembered and run on several cores."""
    got = []
    if not exprs:
        if GOAL:
            got.append((goal_expr, True))
        got += [(named(r.concl), False) for r in free_rules]
    else:
        for r in hyp_rules:
            # Only the expressions that could fill each hypothesis on their own: more bindings only rule more
            # out, so this drops no match and keeps the product's order (the answer is unchanged, only faster).
            cands = [exprs if h[0] == 'C' else [x for x in exprs if next(match(h, x[0], {}), None) is not None]
                     for h in r.hyps]
            for chosen in itertools.product(*cands):
                cond = any(c for _, c in chosen)
                got.extend((e, cond) for e in apply(r, [e for e, _ in chosen]))
    best = {}
    for e, cond in got:
        text = show(e)
        if '\n' in text:
            continue
        if text not in best or (best[text][1] and not cond):
            best[text] = (e, cond)
    return [(text, e, cond) for text, (e, cond) in best.items()]


ids, texts = {}, []                       # every line the world has said gets a number, in the order said
SEP = 0xFFFFFFFF                           # between flowers in what the baby sends


def record(made):
    """The world says what it made, in tick order: remember it, note theorems and the goal.
    The answer as line numbers, and the lines said for the first time (their text, in order)."""
    nums, new = [], []
    for text, e, cond in made:
        if text not in said:
            said[text] = e
            if cond:
                conditional.add(text)
        elif not cond:
            conditional.discard(text)
        note(text, text in conditional)
        if text not in ids:
            ids[text] = len(texts); texts.append(text); new.append(text)
        nums.append(ids[text])
    return nums, new


def heard(got):
    """The baby's flowers for one tick (line numbers, flowers separated by SEP), read one line from each in turn."""
    flowers, cur = [], []
    for x in array.array('I', got):
        if x == SEP:
            flowers.append(cur); cur = []
        else:
            cur.append(x)
    flowers.append(cur)
    exprs, distinct = [], set()
    for layer in itertools.zip_longest(*flowers):
        for x in layer:
            if x is not None and x not in distinct and (not CAP or len(exprs) < CAP):
                text = texts[x]
                distinct.add(x); exprs.append((said[text], text in conditional))
    return exprs


def send(nums, new):
    out.write(len(new).to_bytes(4, 'big'))
    for text in new:
        b = text.encode('utf-8', 'replace')
        out.write(len(b).to_bytes(4, 'big') + b)
    out.write(len(nums).to_bytes(4, 'big') + array.array('I', nums).tobytes())


def read(k):
    got = b''
    while len(got) < k:
        chunk = inp.read(k - len(got))
        if not chunk:
            return None
        got += chunk
    return got


# Protocol: the world speaks first (home). Then the baby sends blocks: a 4-byte count B, then B ticks (a 4-byte
# length and the tick's line numbers each); the world answers the B ticks in order, each as the lines said for
# the first time (text) and the answer's line numbers. A block's ticks only read flowers the world said before
# the block, so their answers do not depend on each other: they are made on WORKERS cores, each distinct input
# once (and never again: the world remembers which lines it answered), then said and noted in tick order.
WORKERS = int(os.environ.get('WORKERS', max(1, (os.cpu_count() or 2) // 2)))
memory = {}
send(*record(make([]))); out.flush()      # home: the seed first, then the axioms
pool = None
while True:
    n = read(4)
    if n is None:
        break
    block = [read(int.from_bytes(read(4), 'big')) for _ in range(int.from_bytes(n, 'big'))]
    # A tick's answer depends only on its lines and which of them are conditional: that is its key.
    keys = [hashlib.blake2b(b + bytes(x != SEP and texts[x] in conditional for x in array.array('I', b)),
                            digest_size=16).digest() for b in block]
    todo, seen_now = [], set()
    for k, b in zip(keys, block):
        if k not in memory and k not in seen_now:
            seen_now.add(k); todo.append((k, heard(b)))      # only new inputs are read into expressions
    del block
    if len(todo) > 1 and WORKERS > 1:
        if pool is not None:
            pool.terminate()
        pool = multiprocessing.get_context('fork').Pool(WORKERS)   # forked now, so it knows all that was said
        made = pool.map(make, [x for _, x in todo], chunksize=max(1, len(todo) // (4 * WORKERS)))
    else:
        made = [make(x) for _, x in todo]
    for (k, _), m in zip(todo, made):
        memory[k] = m
    for k in keys:
        T[0] += 1
        m = memory[k]
        if isinstance(m, tuple):           # a remembered answer: line numbers and conditions, packed
            m = [(texts[x], None, c) for x, c in zip(array.array('I', m[0]), m[1])]
        send(*record(m))
    for k, _ in todo:                      # once said, a remembered answer needs only its line numbers and conditions
        m = memory[k]
        if not isinstance(m, tuple):
            memory[k] = (array.array('I', [ids[t] for t, _, _ in m]).tobytes(), bytes(c for _, _, c in m))
    out.flush()
