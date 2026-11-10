#!/usr/bin/env python3
"""The adapter: set.mm's facts about counting, rewritten in N1's own vocabulary, so the loop can chain them.

    python3 -B loop/bridge_mm.py PATH/TO/set.mm

Only theorems N1's kernel checked in the set.mm import (n/lang/mm/checked.txt, same database digest) are
used, and only those whose every symbol is in the dictionary below. A theorem about complex, real, integer
or natural numbers stays true for the ticks (the positive whole numbers) when it only adds, multiplies,
compares and raises to tick powers, so the restriction is sound:
    A e. CC / RR / ZZ / NN0 / NN   ->  tick(A)              (as a hypothesis; as a conclusion only on tick terms)
    A = B                          ->  eq(A, B)
    ( A + B ), ( A x. B )          ->  plus(A, B), times(A, B)
    ( A ^ N )                      ->  pow(A, N)
    A <_ B, A < B                  ->  le(A, B), le((A), B)
    1, 2, ..., 9                   ->  (), (()), ...
    A =/= 0, 0 < A                 ->  dropped (always true of a tick)
    ( P /\ Q ) -> R                ->  hypotheses P, Q; conclusion R
Anything else (0 as a value, subtraction, division, sets, quantifiers, iff) leaves the theorem out.
Writes n/lang/lib/bridge_mm.n: each fact is a rule of layer import, naming its set.mm label.
"""
import os, sys
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LANG = os.path.join(ROOT, 'n', 'lang')
sys.path[:0] = [LANG, os.path.join(LANG, 'tactics')]
sys.setrecursionlimit(20000)
from kernel import app, canon, show, unapp      # noqa: E402
import import_mm as im                          # noqa: E402

NUMS = {f'c{k}': k for k in range(1, 10)}
SETS = {'cc', 'cr', 'cz', 'cn0', 'cn'}


class Skip(Exception):
    pass


def chain(k):
    t = ('P', ())
    for _ in range(k - 1):
        t = ('P', (t,))
    return t


def term(x, vs):
    """An mm class term on the fragment, as a native term."""
    if x[0] == 'V':
        vs.add(x[1])
        return x
    u = unapp(x) if x[0] == 'P' else None
    if not u:
        raise Skip
    f, a = u
    if f in NUMS and not a:
        return chain(NUMS[f])
    if f == 'co' and len(a) == 3:
        op = unapp(a[2])
        if op and not op[1] and op[0] in ('caddc', 'cmul', 'cexp'):
            l, r = term(a[0], vs), term(a[1], vs)
            return ('F', {'caddc': 'plus', 'cmul': 'times', 'cexp': 'pow'}[op[0]], (l, r))
    raise Skip


def ticks_of(t, out):
    if t[0] == 'V':
        out.add(t[1])
    elif t[0] == 'F':
        for a in t[2]:
            ticks_of(a, out)


def wff(x, vs, hyp):
    """A list of native formulas (empty when dropped)."""
    u = unapp(x) if x[0] == 'P' else None
    if not u:
        raise Skip
    f, a = u
    if f == 'wa' and len(a) == 2:
        return wff(a[0], vs, hyp) + wff(a[1], vs, hyp)
    if f == 'w3a' and len(a) == 3:
        return wff(a[0], vs, hyp) + wff(a[1], vs, hyp) + wff(a[2], vs, hyp)
    if f == 'wceq' and len(a) == 2:
        return [app('eq', [term(a[0], vs), term(a[1], vs)])]
    if f == 'wcel' and len(a) == 2:
        s = unapp(a[1])
        if s and not s[1] and s[0] in SETS:
            t = term(a[0], vs)
            if not hyp and t[0] != 'F' and t[0] != 'V' and t != chain(1) and t[0] != 'P':
                raise Skip
            return [app('tick', [t])]
        raise Skip
    if f == 'wne' and len(a) == 2 and hyp:
        z = unapp(a[1])
        if z and z[0] == 'cc0' and not z[1]:
            term(a[0], vs)
            return []
        raise Skip
    if f == 'wbr' and len(a) == 3:
        r = unapp(a[2])
        if r and not r[1]:
            z = unapp(a[0])
            if hyp and r[0] == 'clt' and z and z[0] == 'cc0' and not z[1]:
                term(a[1], vs)
                return []
            if r[0] == 'cle':
                return [app('le', [term(a[0], vs), term(a[1], vs)])]
            if r[0] == 'clt':
                return [app('le', [('P', (term(a[0], vs),)), term(a[1], vs)])]
        raise Skip
    raise Skip


def translate(hyps, concl):
    vs, hs = set(), []
    for h in hyps:
        u = unapp(h)
        if u and u[0] in ('class', 'wff', 'setvar') and len(u[1]) == 1:
            if u[0] != 'class':
                raise Skip
            continue
        hs += wff(h, vs, True)
    body = concl
    u = unapp(body)
    if u and u[0] == 'wi' and len(u[1]) == 2:
        hs += wff(u[1][0], vs, True)
        body = u[1][1]
    cs = wff(body, vs, False)
    if len(cs) != 1:
        raise Skip
    c = cs[0]
    if unapp(c)[0] == 'le':                  # le is closed in lib/nat.n: a bridged rule may not conclude it
        raise Skip
    if not any(n[0] == 'F' for h in hs + [c] for n in __import__('kernel').walk(h)):
        raise Skip                           # bare equality logic adds nothing N1 lacks
    have = {show(h) for h in hs}
    for v in sorted(vs):                     # every variable is a tick
        t = app('tick', [('V', v)])
        if show(t) not in have:
            hs.append(t)
            have.add(show(t))
    if show(c) in have:
        raise Skip
    return [canon(h) for h in hs], canon(c)


def main(path):
    db, rules = im.statements(path)
    receipt_digest = __import__('json').load(open(os.path.join(LANG, 'mm', 'receipt.json')))['sha256']
    if db.digest != receipt_digest:
        sys.exit(f"database digest {db.digest[:16]} is not the checked import's {receipt_digest[:16]}")
    checked = set(open(os.path.join(LANG, 'mm', 'checked.txt')).read().split())
    out, seen = [], set()
    for label in db.order:
        if label not in checked:
            continue
        r = rules[db.rule_name(label)]
        try:
            hs, c = translate(r.hyps, r.concl)
        except (Skip, Exception):
            continue
        key = (tuple(sorted(show(h) for h in hs)), show(c))
        if key in seen:
            continue
        seen.add(key)
        name = 'bridge.' + label.replace('-', '_')
        out.append(f"rule {name} (import): {', '.join(show(h) for h in hs)}{' ' if hs else ''}|- {show(c)}")
    head = ["-- Generated by loop/bridge_mm.py: set.mm theorems about counting, in N1's own vocabulary.",
            f"-- Source: set.mm sha256 {db.digest[:16]}..., each theorem checked by N1's kernel in the set.mm import",
            "-- (n/lang/mm/receipt.json). Restricted to the ticks by the dictionary in loop/bridge_mm.py; the",
            "-- restriction is the one step not re-derived in N1, so these are rules of layer import.",
            "module bridge_mm", "uses nat", ""]
    open(os.path.join(LANG, 'lib', 'bridge_mm.n'), 'w').write('\n'.join(head + out) + '\n')
    print(f"{len(out)} set.mm facts bridged into N1's vocabulary")


if __name__ == '__main__':
    main(sys.argv[1])
