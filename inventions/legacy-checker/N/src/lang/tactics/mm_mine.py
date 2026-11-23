"""Mine the lemmas inside checked proofs (untrusted search; the kernel checks each lemma standalone).

For each source theorem it computes every line of its proof, keeps the equations, inequalities and
O(1) facts that mention the number-theoretic functions (mu, Lambda, psi, theta, pi, characters) inside
sums or asymptotics, drops those that are already the statement of some theorem of the library (up to
renaming of variables), and takes each of the smallest out of the proof with `extract`: the steps it
rests on and the hypotheses it cites, checked by N1's kernel as a theorem of its own.

Usage: python3 -B tactics/mm_mine.py SET.MM [--per N] [--out mm/mined.json]
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, 'tactics'))
from kernel import Rejected, show, subst, unapp          # noqa: E402
import import_mm as im                                   # noqa: E402

FUNCS = {'cmu', 'cvma', 'cchp', 'ccht', 'cppi', 'cdchr', 'czeta'}
SHAPE = {'csu', 'co1'}
SOURCES = ['mudivsum', 'mulogsum', 'mulog2sum', 'vmadivsum', 'rplogsum', 'logdivsum', 'chebbnd1', 'chebbnd2',
           'chpchtlim', 'chtppilim', 'selberg', 'selberg2', 'selberg3', 'selberg4', 'selberg34r', 'pntrsumo1',
           'pntrlog2bnd', 'pntpbnd', 'pntibnd', 'pntlemp', 'pnt2', 'pnt3', 'pnt', 'dchrmusum', 'dchrvmasum',
           'dchrisumn0', 'dchrisum0', 'rpvmasum', 'dirith', 'musumsum', 'muinv', 'dvdsflsumcom']


def marks(t, acc=None):
    acc = set() if acc is None else acc
    if t[0] == 'P':
        for c in t[1]:
            if c[0] == 'A':
                acc.add(c[1])
            else:
                marks(c, acc)
    return acc


def shape(db, t, renames=None):
    """The statement with its variables renamed in order of appearance (for comparing up to renaming)."""
    out, ren = [], {}
    import re
    text = show(t)
    for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_.']*|[^A-Za-z_\s]", text):
        if tok[0].isupper():
            tok = ren.setdefault(tok, f"V{len(ren)}")
        out.append(tok)
    return ''.join(out)


def body(t):
    u = unapp(t)
    if u and u[0] == 'wi':
        return body(u[1][1])
    return t


def untrue(t):
    """t without leading ( T. -> ...) contexts."""
    u = unapp(t)
    while u and u[0] == 'wi' and unapp(u[1][0]) and unapp(u[1][0])[0] == 'wtru':
        t = u[1][1]
        u = unapp(t)
    return t


def trivial(t):
    """An equation whose two sides agree up to the order of a sum or product."""
    u = unapp(body(t))
    if not u or u[0] != 'wceq':
        return False
    a, b = u[1]
    if a == b:
        return True
    ua, ub = unapp(a), unapp(b)
    if ua and ub and ua[0] == ub[0] == 'co' and ua[1][2] == ub[1][2] and ua[1][0] == ub[1][1] and ua[1][1] == ub[1][0]:
        return True
    return False


def interesting(t):
    b = body(t)
    u = unapp(b)
    if not u:
        return False
    head = u[0]
    ms = marks(b)
    if not (ms & FUNCS) or not (ms & SHAPE):
        return False
    if head == 'wceq' or (head == 'wbr' and ({'clt', 'cle'} & marks(u[1][2]) if len(u[1]) > 2 else False)):
        return True
    if head == 'wcel' and 'co1' in marks(u[1][1]):
        return True
    return False


def mine(path, per=3, out=None):
    db, rules, checked, failed = im.run(path, 'cdj3i')
    known = {shape(db, untrue(r.concl)) for n, r in rules.items() if r.layer in ('theorem', 'metamath')}
    found, seen = [], set()
    for src in SOURCES:
        if db.rule_name(src) not in rules:
            continue
        hyps0, _, steps = db.steps(src)
        lines = {}
        for lab, rn, sub, refs in steps:
            lines[lab] = subst(rules[rn].concl, sub)
        cands = []
        for lab, x in lines.items():
            if im.is_syntax(x) or not interesting(x) or trivial(x):
                continue
            sh = shape(db, untrue(x))
            if sh in known or sh in seen:
                continue
            seen.add(sh)
            cands.append((len(show(x)), lab, x))
        cands.sort()
        took = 0
        for size, lab, x in cands:
            if took >= per or size > 700:
                break
            name = f"mm.{src}.{lab}"
            try:
                h, g, st = im.extract(db, rules, name, src, goal=x)
            except Rejected as e:
                print(f"  {name}: {str(e)[:150]}")
                continue
            took += 1
            ess = [db.unparse(y) for y in h if not im.is_syntax(y)]
            found.append(dict(name=name, source=src, statement='|- ' + db.unparse(g), hypotheses=ess,
                              steps=len(st), n1=show(g)))
            print(f"  {name} ({len(st)} steps, {len(ess)} hyps): |- {db.unparse(g)[:260]}")
    print(f"mined {len(found)} lemmas from {len(SOURCES)} proofs; each checked by N1's kernel standalone")
    if out:
        json.dump(dict(sha256=db.digest, lemmas=found), open(out, 'w'), indent=1, ensure_ascii=False)
    return found


if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('database')
    ap.add_argument('--per', type=int, default=3)
    ap.add_argument('--out')
    a = ap.parse_args()
    mine(a.database, a.per, a.out)
