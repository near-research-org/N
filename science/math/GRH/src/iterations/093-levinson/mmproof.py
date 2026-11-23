"""Write Metamath proofs from structured steps (untrusted helper; N1's kernel checks the result).

Each step names a set.mm assertion, the earlier steps (or hypotheses) cited for its essential
hypotheses in set.mm's order, and optionally its formula. The helper reads the substitution off by
matching the assertion's hypotheses and conclusion against the cited formulas (and the step's own
formula when given), builds the syntax proofs of the substituted terms from set.mm's grammar, and
writes a normal (uncompressed) Metamath proof. Nothing here is trusted: check.py hands the database
with the new theorems to N1's kernel (tactics/import_mm.py), which checks every step.

Usage: python3 -B mmproof.py SET.MM            writes levinson.mm next to this file from levinson_src.py
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'n1', 'lang', 'tactics'))
sys.path.insert(0, os.path.join(ROOT, 'n1', 'lang'))
sys.setrecursionlimit(100000)
import import_mm as im                      # noqa: E402
from kernel import subst, unapp, variables  # noqa: E402


def load(path):
    """set.mm as a Database, with its global $v and $f (the scope a file appended to it starts in)."""
    db = im.Database()
    db.read(path)
    db.index()
    globals_of(path, db)
    return db


class Writer:
    def __init__(self, db):
        self.db = db
        self.vtyp = {x['var']: x['typ'] for x in db.labels.values() if x['kind'] == 'f'}
        self.flabel = {}                       # N1 variable name -> the first (global) $f label declaring it
        for lab, x in sorted(((l, x) for l, x in db.labels.items() if x['kind'] == 'f'), key=lambda p: p[1]['seq']):
            self.flabel.setdefault(db.varname[(x['var'], x['typ'])], lab)

    def parse(self, text):
        toks = text.split()
        return self.db.line(toks[0], toks[1:], self.vtyp)

    def match(self, pat, t, s):
        if pat[0] == 'V':
            if pat[1] in s:
                return s if s[pat[1]] == t else None
            s = dict(s)
            s[pat[1]] = t
            return s
        up, ut = unapp(pat), unapp(t)
        if up is None or ut is None:
            return s if pat == t else None
        if up[0] != ut[0] or len(up[1]) != len(ut[1]):
            return None
        for a, b in zip(up[1], ut[1]):
            s = self.match(a, b, s)
            if s is None:
                return None
        return s

    def syntax(self, t):
        """RPN syntax proof of the term t."""
        if t[0] == 'V':
            return [self.flabel[t[1]]]
        lab, args = unapp(t)
        label, pat, argvars = self.db.by_mark[lab]
        out = []
        for a in args:
            out += self.syntax(a)
        return out + [label]

    def theorem(self, label, hyps, concl, steps):
        """hyps: [(label, '|- ...')]; steps: [(id, ref, [cited ids], '|- ...' or None)].
        Returns (essential hypothesis trees, conclusion tree, RPN proof)."""
        lines = {}
        rpn = {}
        for hl, text in hyps:
            lines[hl] = self.parse(text)
            rpn[hl] = [hl]
        for sid, ref, cites, text in steps:
            st = self.db.labels.get(ref)
            if st is None:
                raise ValueError(f"{label} step {sid}: unknown assertion {ref}")
            rh, rc, _ = self.db.statement(ref)
            kinds = [self.db.labels[h]['kind'] for h in st['hyps']]
            ess = [h for h, k in zip(rh, kinds) if k == 'e']
            if len(ess) != len(cites):
                raise ValueError(f"{label} step {sid}: {ref} has {len(ess)} hypotheses, {len(cites)} cited")
            s = {}
            for pat, c in zip(ess, cites):
                s = self.match(pat, lines[c], s)
                if s is None:
                    raise ValueError(f"{label} step {sid}: {ref}'s hypothesis does not match {c}: "
                                     f"{self.db.unparse(lines[c])}")
            if text is not None:
                goal = self.parse(text)
                s = self.match(rc, goal, s)
                if s is None:
                    raise ValueError(f"{label} step {sid}: {ref}'s conclusion does not match {text}")
            out, ci = [], 0
            for h, k in zip(st['hyps'], kinds):
                if k == 'f':
                    hs = self.db.labels[h]
                    v = self.db.varname[(hs['var'], hs['typ'])]
                    if v not in s:                   # not determined: the variable stands for itself
                        s[v] = ('V', v)
                    out += self.syntax(s[v])
                else:
                    out += rpn[cites[ci]]
                    ci += 1
            out.append(ref)
            for v in [x for x in variables(rc) if x not in s]:
                s[v] = ('V', v)
            got = subst(rc, s)
            if text is not None and got != self.parse(text):
                raise ValueError(f"{label} step {sid}: mismatch")
            lines[sid], rpn[sid] = got, out
        want = self.parse(concl)
        last = steps[-1][0]
        if lines[last] != want:
            raise ValueError(f"{label}: the last step proves {self.db.unparse(lines[last])}, not {concl}")
        return rpn[last]


def write(dbpath, src, out):
    sys.path.insert(0, HERE)
    import importlib
    S = importlib.import_module(src)
    db = load(dbpath)
    text = [S.HEADER]
    for th in S.THEOREMS:
        w = Writer(db)
        proof = w.theorem(th['label'], th['hyps'], th['concl'], th['steps'])
        body = ["${"]
        for d in th.get('dv', []):
            body.append(f"  $d {d} $.")
        for hl, h in th['hyps']:
            body.append(f"  {hl} $e {h} $.")
        body.append(f"  $( {th['comment']} $)")
        body.append(f"  {th['label']} $p {th['concl']} $=")
        line = "   "
        for tok in proof:
            if len(line) + len(tok) + 1 > 79:
                body.append(line)
                line = "   "
            line += " " + tok
        body.append(line + " $.")
        body.append("$}")
        block = '\n'.join(body) + '\n'
        text.append(block)
        # make the new theorem citable by the next ones: read it into the database
        add_block(db, block)
        print(f"{th['label']}: {len(proof)} proof tokens")
    open(out, 'w').write('\n'.join(text))
    print(f"wrote {out}")


def add_block(db, block):
    """Read one ${ ... $} block of new statements into the Database, so later theorems can cite it."""
    read_block(db, block)


def read_block(sub, text, db=None):
    """Database.read for a block appended at the end of set.mm: the top scope's floats are set.mm's global
    $f statements (those outside every ${ $})."""
    import re
    db = db or sub
    text = re.sub(r'\$\(.*?\$\)', ' ', text, flags=re.S)
    toks = text.split()
    scopes = [dict(vars=set(db.global_vars), floats=list(db.global_floats), ess=[], dvs=[])]
    i, n = 0, len(toks)
    seq = max(x['seq'] for x in db.labels.values())
    while i < n:
        t = toks[i]
        if t == '${':
            scopes.append(dict(vars=set(), floats=[], ess=[], dvs=[]))
            i += 1
            continue
        if t == '$}':
            scopes.pop()
            i += 1
            continue
        if t in ('$c', '$v', '$d'):
            j = toks.index('$.', i)
            if t == '$d':
                scopes[-1]['dvs'].append(toks[i + 1:j])
            i = j + 1
            continue
        label, kw = t, toks[i + 1]
        seq += 1
        if kw == '$e':
            j = toks.index('$.', i)
            sub.labels[label] = dict(kind='e', seq=seq, typ=toks[i + 2], expr=toks[i + 3:j])
            scopes[-1]['ess'].append(label)
            i = j + 1
            continue
        if kw == '$p':
            j = toks.index('$=', i)
            k = toks.index('$.', j)
            st = dict(kind='p', seq=seq, typ=toks[i + 2], expr=toks[i + 3:j], proof=toks[j + 1:k])
            sub.frame(st, scopes)
            sub.labels[label] = st
            sub.order.append(label)
            i = k + 1
            continue
        raise ValueError(f"cannot read {toks[i:i + 4]}")


def globals_of(path, db):
    """set.mm's global $v and $f (outside every ${ $}): the scope an appended file starts in."""
    import re
    text = open(path, encoding='utf-8').read()
    text = re.sub(r'\$\(.*?\$\)', ' ', text, flags=re.S)
    toks = text.split()
    depth, vs, fs = 0, set(), []
    i, n = 0, len(toks)
    while i < n:
        t = toks[i]
        if t == '${':
            depth += 1
        elif t == '$}':
            depth -= 1
        elif t in ('$c', '$v', '$d'):
            j = toks.index('$.', i)
            if t == '$v' and depth == 0:
                vs.update(toks[i + 1:j])
            i = j
        elif i + 1 < n and toks[i + 1] == '$f':
            if depth == 0:
                fs.append(t)
            i += 4
        elif i + 1 < n and toks[i + 1] in ('$e', '$a'):
            i = toks.index('$.', i)
        elif i + 1 < n and toks[i + 1] == '$p':
            i = toks.index('$.', toks.index('$=', i))
        i += 1
    db.global_vars, db.global_floats = vs, fs


if __name__ == '__main__':
    write(sys.argv[1], 'levinson_src', os.path.join(HERE, 'levinson.mm'))
