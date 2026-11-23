"""mmp: write Metamath proofs step by step, against set.mm; untrusted (N1's kernel checks the output).

A proof file (.mmp) holds theorems:

    theorem LABEL
      hyp LABEL.1 |- ...              (zero or more hypotheses)
      dv x y                          (optional extra disjoint pairs)
      assert |- ...                   (the statement)
      NAME: REF H1 H2 ... [|- EXPR]   (a step: an assertion of set.mm or of this file, its hypotheses
                                       cited by step names or hypothesis labels, h1, h2 = the hypotheses)
      ...                             (the last step must be the statement)
    qed

A step's expression may be left out when the cited lines fix every variable of REF. Variables that
neither the cited lines nor the expression fix can be given with  / A := expr  at the end of a step.
Syntax subproofs are generated from set.mm's grammar; disjoint pairs that a step needs are declared.
The output is Metamath text (compressed proofs) to be appended to set.mm, read by
n1/lang/tactics/import_mm.py and checked there by N1's kernel. Nothing here is trusted.

Usage: python3 -B mmp.py SET.MM IN.mmp OUT.mm
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LANG = os.path.join(HERE, '..', '..', '..', 'n1', 'lang')
sys.path.insert(0, LANG)
sys.path.insert(0, os.path.join(LANG, 'tactics'))
import import_mm                              # noqa: E402
from kernel import unapp                      # noqa: E402


class Fail(Exception):
    pass


def plain(t):
    """kernel tree -> ('V', name) | (mark, (args...))"""
    if t[0] == 'V':
        return t
    lab, args = unapp(t)
    return (lab, tuple(plain(a) for a in args))


def tvars(t, out):
    if t[0] == 'V':
        out.add(t[1])
    else:
        for a in t[1]:
            tvars(a, out)
    return out


def match(p, t, s):
    if p[0] == 'V':
        if p[1] in s:
            if s[p[1]] != t:
                raise Fail(f"{p[1]} would be both {s[p[1]]} and {t}")
        else:
            s[p[1]] = t
        return
    if t[0] == 'V' or p[0] != t[0] or len(p[1]) != len(t[1]):
        raise Fail("shapes differ")
    for a, b in zip(p[1], t[1]):
        match(a, b, s)


def sub(p, s):
    if p[0] == 'V':
        return s[p[1]]
    return (p[0], tuple(sub(a, s) for a in p[1]))


class Unifier:
    def __init__(self):
        self.s = {}
        self.n = 0

    def fresh(self, typ):
        self.n += 1
        return ('M', self.n)

    def walk(self, t):
        while t[0] == 'M' and t[1] in self.s:
            t = self.s[t[1]]
        return t

    def occurs(self, k, t):
        t = self.walk(t)
        if t[0] == 'M':
            return t[1] == k
        if t[0] == 'V':
            return False
        return any(self.occurs(k, a) for a in t[1])

    def unify(self, a, b):
        a, b = self.walk(a), self.walk(b)
        if a == b:
            return
        if a[0] == 'M':
            if self.occurs(a[1], b):
                raise Fail("occurs check")
            self.s[a[1]] = b
            return
        if b[0] == 'M':
            return self.unify(b, a)
        if a[0] == 'V' or b[0] == 'V' or a[0] != b[0] or len(a[1]) != len(b[1]):
            raise Fail("shapes differ")
        for x, y in zip(a[1], b[1]):
            self.unify(x, y)

    def resolve(self, t):
        t = self.walk(t)
        if t[0] in ('M', 'V'):
            return t
        return (t[0], tuple(self.resolve(a) for a in t[1]))

    def has_meta(self, t):
        if t[0] == 'M':
            return True
        if t[0] == 'V':
            return False
        return any(self.has_meta(a) for a in t[1])


class World:
    def __init__(self, path):
        self.db = import_mm.Database()
        self.db.read(path)
        self.db.index()
        self.vtyp = {}
        self.flab = {}
        # global floats: scan the outermost scope
        text = re.sub(r'\$\(.*?\$\)', ' ', open(path, encoding='utf-8').read(), flags=re.S)
        toks = text.split()
        depth = 0
        for i, t in enumerate(toks):
            if t == '${':
                depth += 1
            elif t == '$}':
                depth -= 1
            elif t == '$f' and depth == 0:
                lab, typ, var = toks[i - 1], toks[i + 1], toks[i + 2]
                self.flab[(var, typ)] = lab
                self.vtyp[var] = typ
        self.globalf = list(self.flab.values())
        self.globalf.sort(key=lambda l: self.db.labels[l]['seq'])
        self.n1name = {}                     # N1 variable name -> (token, typ)
        for (tok, typ), nm in self.db.varname.items():
            self.n1name[nm] = (tok, typ)
        self.pat = {}

    def parse(self, typ, toks, vtyp=None):
        t = self.db.line(typ, toks, vtyp or self.vtyp)
        return plain(t)

    def pattern(self, label):
        """(floating hyps [(N1var, typ)], essential hyps [tree], conclusion tree, dv pairs of N1 vars)"""
        if label in self.pat:
            return self.pat[label]
        st = self.db.labels.get(label)
        if st is None or st['kind'] not in ('a', 'p'):
            raise Fail(f"unknown assertion {label}")
        fl, es = [], []
        for h in st['hyps']:
            hs = self.db.labels[h]
            if hs['kind'] == 'f':
                fl.append((self.db.varname[(hs['var'], hs['typ'])], hs['typ']))
            else:
                es.append(self.parse(hs['typ'], hs['expr'], st['vtyp']))
        if st['typ'] != '|-':
            raise Fail(f"{label} is a syntax axiom")
        concl = self.parse('|-', st['expr'], st['vtyp'])
        dv = [tuple(self.db.varname[(x, st['vtyp'][x])] for x in p) for p in st['mpairs']]
        self.pat[label] = (fl, es, concl, dv)
        return self.pat[label]

    def show(self, t):
        if t[0] == 'M':
            return f"?{t[1]}"
        if t[0] == 'V':
            return self.n1name[t[1]][0]
        label, pat, argvars = self.db.by_mark[t[0]]
        return ' '.join(self.show(t[1][argvars.index(p[1])]) if isinstance(p, tuple) else p for p in pat)

    def unparse(self, t):
        if t[0] == 'V':
            return self.n1name[t[1]][0]
        label, pat, argvars = self.db.by_mark[t[0]]
        return ' '.join(self.unparse(t[1][argvars.index(p[1])]) if isinstance(p, tuple) else p for p in pat)

    # ---- adding a generated theorem to the database (so later theorems can cite it)
    def add_text(self, text):
        db = self.db
        text = re.sub(r'\$\(.*?\$\)', ' ', text, flags=re.S)
        toks = text.split()
        scopes = [dict(vars=set(), floats=list(self.globalf), ess=[], dvs=[])]
        i, n = 0, len(toks)
        seq = max(st['seq'] for st in db.labels.values())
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
            if t == '$d':
                j = toks.index('$.', i)
                scopes[-1]['dvs'].append(toks[i + 1:j])
                i = j + 1
                continue
            label, kw = t, toks[i + 1]
            seq += 1
            if kw == '$e':
                j = toks.index('$.', i)
                db.labels[label] = dict(kind='e', seq=seq, typ=toks[i + 2], expr=toks[i + 3:j])
                scopes[-1]['ess'].append(label)
                i = j + 1
                continue
            if kw == '$p':
                j = toks.index('$=', i)
                st = dict(kind='p', seq=seq, typ=toks[i + 2], expr=toks[i + 3:j])
                k = toks.index('$.', j)
                st['proof'] = toks[j + 1:k]
                scopes[0]['vars'] = set(self.vtyp)
                db.frame(st, scopes)
                db.labels[label] = st
                db.order.append(label)
                i = k + 1
                continue
            raise Fail(f"cannot read generated text at {toks[i:i + 4]}")


def compile_theorem(W, th):
    label = th['label']
    hyps = th['hyps']                     # [(label, toks)]
    hyp_tree = {}
    vtyp = W.vtyp
    for k, (hl, toks) in enumerate(hyps):
        hyp_tree[hl] = W.parse(toks[0], toks[1:])
        hyp_tree[f"h{k + 1}"] = hyp_tree[hl]
    alias = {f"h{k + 1}": hl for k, (hl, _) in enumerate(hyps)}
    goal = W.parse(th['assert'][0], th['assert'][1:])
    U = Unifier()
    lines = {}                            # step name -> tree (with metavariables)
    info = {}                             # step name -> (ref, refs, {N1var: term}, fl, pdv)
    for (name, ref, refs, expr, given, lineno) in th['steps']:
        try:
            fl, es, concl, pdv = W.pattern(ref)
            if len(refs) != len(es):
                raise Fail(f"{ref} has {len(es)} hypotheses, {len(refs)} cited")
            s = {}
            for v, typ in fl:
                s[v] = given[v] if v in given else U.fresh(typ)
            for r, p in zip(refs, es):
                if r in lines:
                    t = lines[r]
                elif r in hyp_tree:
                    t = hyp_tree[r]
                else:
                    raise Fail(f"unknown line {r}")
                try:
                    U.unify(sub(p, s), t)
                except Fail as e:
                    raise Fail(f"cited {r}:\n     {W.show(U.resolve(t))}\n   does not fit {ref}'s hypothesis\n     "
                               f"{W.show(U.resolve(sub(p, s)))}\n   ({e})")
            out = sub(concl, s)
            if expr is not None:
                try:
                    U.unify(out, expr)
                except Fail as e:
                    raise Fail(f"the expression does not fit {ref}'s conclusion\n     {W.show(U.resolve(out))}\n   ({e})")
            lines[name] = out
            info[name] = (ref, refs, s, fl, pdv, lineno)
        except Fail as e:
            raise Fail(f"{label}, step {name} (line {lineno}): {e}")
    last = th['steps'][-1][0]
    try:
        U.unify(lines[last], goal)
    except Fail as e:
        raise Fail(f"{label}: the last step is\n  |- {W.show(U.resolve(lines[last]))}\nnot the statement\n  |- {W.show(goal)}\n ({e})")
    dv = set()
    for name, (ref, refs, s, fl, pdv, lineno) in info.items():
        for v in list(s):
            s[v] = U.resolve(s[v])
            if U.has_meta(s[v]):
                raise Fail(f"{label}, step {name} (line {lineno}): {ref}'s variable {v} is not fixed: {W.show(s[v])}")
        for a, b in pdv:
            va, vb = tvars(s[a], set()), tvars(s[b], set())
            for x in va:
                for y in vb:
                    if x == y:
                        raise Fail(f"{label}, step {name}: {ref} needs {a}, {b} disjoint but both contain {x}")
                    dv.add(tuple(sorted((x, y))))
    for a, b in th.get('dv', []):
        dv.add(tuple(sorted((W.db.varname[(a, vtyp[a])], W.db.varname[(b, vtyp[b])]))))
    info = {k: (v[0], v[1], v[2], v[3]) for k, v in info.items()}
    # ---- proof DAG and compressed proof
    # mandatory hyps: floats of the variables in the statement and hypotheses, then the $e, in seq order
    mand = set()
    tvars(goal, mand)
    for hl, _ in hyps:
        tvars(hyp_tree[hl], mand)
    mandf = [W.flab[W.n1name[v]] for v in mand]
    mandf.sort(key=lambda l: W.db.labels[l]['seq'])
    mlabels = mandf + [hl for hl, _ in hyps]          # $e come after all global floats in seq order

    def syn_node(t, typ):
        return ('syn', typ, t)

    children = {}

    def syn_children(key):
        _, typ, t = key
        if t[0] == 'V':
            return W.flab[W.n1name[t[1]]], []
        lab, pat, argvars = W.db.by_mark[t[0]]
        st = W.db.labels[lab]
        args = [W.db.labels[h] for h in st['hyps'] if W.db.labels[h]['kind'] == 'f']
        kids = [syn_node(t[1][argvars.index(a['var'])], a['typ']) for a in args]
        return lab, kids

    def step_children(name):
        ref, refs, s, fl = info[name]
        kids = [syn_node(s[v], typ) for v, typ in fl]
        for r in refs:
            if r in info:
                kids.append(('step', r))
            else:
                kids.append(('hyp', alias.get(r, r)))
        return ref, kids

    def node(key):
        if key in children:
            return children[key]
        if key[0] == 'syn':
            if key[2][0] == 'V':
                lab = W.flab[W.n1name[key[2][1]]]
                children[key] = (lab, [])
            else:
                children[key] = syn_children(key)
        elif key[0] == 'step':
            children[key] = step_children(key[1])
        else:
            children[key] = (key[1], [])
        return children[key]

    uses = {}
    order = []
    stack = [('step', last)]
    seen = set()

    def visit(key):
        uses[key] = uses.get(key, 0) + 1
        if key in seen:
            return
        seen.add(key)
        lab, kids = node(key)
        for k in kids:
            visit(k)
    sys.setrecursionlimit(100000)
    visit(('step', last))
    reflabels = []
    refindex = {}
    for k, (lab, kids) in children.items():
        pass
    out = []
    saved = {}
    nsaved = [0]

    def num(lab):
        if lab in mlabels:
            return mlabels.index(lab) + 1
        if lab not in refindex:
            reflabels.append(lab)
            refindex[lab] = len(reflabels)
        return None

    items = []

    def emit(key):
        if key in saved:
            items.append(('S', saved[key]))
            return
        lab, kids = children[key]
        for k in kids:
            emit(k)
        items.append(('L', lab))
        if uses[key] > 1 and kids:
            items.append(('Z', None))
            nsaved[0] += 1
            saved[key] = nsaved[0]
    emit(('step', last))
    for kind, x in items:
        if kind == 'L':
            num(x)
    H, K = len(mlabels), len(reflabels)

    def enc(n):
        s = chr(ord('A') + (n - 1) % 20)
        n = (n - 1) // 20
        while n:
            s = chr(ord('U') + (n - 1) % 5) + s
            n = (n - 1) // 5
        return s
    letters = []
    for kind, x in items:
        if kind == 'L':
            letters.append(enc(mlabels.index(x) + 1 if x in mlabels else H + refindex[x]))
        elif kind == 'S':
            letters.append(enc(H + K + x))
        else:
            letters.append('Z')
    code = ''.join(letters)
    # ---- text
    tx = []
    tx.append('${')
    for a, b in sorted(dv):
        ta, tb = W.n1name[a][0], W.n1name[b][0]
        tx.append(f"  $d {ta} {tb} $.")
    for hl, toks in hyps:
        tx.append(f"  {hl} $e {' '.join(toks)} $.")
    if th.get('comment'):
        tx.append(f"  $( {th['comment']} $)")
    body = ' '.join(th['assert'])
    tx.append(f"  {label} $p {body} $=")
    pl = '( ' + ' '.join(reflabels) + ' ) '
    wrapped = []
    line = '    '
    for tok in pl.split() + [code[i:i + 70] for i in range(0, len(code), 70)]:
        if len(line) + len(tok) + 1 > 78:
            wrapped.append(line)
            line = '    '
        line += tok + ' '
    wrapped.append(line + '$.')
    tx += wrapped
    tx.append('$}')
    return '\n'.join(tx) + '\n', len([s for s in th['steps']])


def read_mmp(W, path):
    ths, cur = [], None
    comment = []
    for lineno, raw in enumerate(open(path, encoding='utf-8'), 1):
        line = raw.rstrip()
        s = line.strip()
        if not s:
            continue
        if s.startswith('#'):
            if cur is not None:
                cur.setdefault('notes', []).append(s[1:].strip())
            else:
                comment.append(s[1:].strip())
            continue
        if s.startswith('theorem '):
            cur = dict(label=s.split()[1], hyps=[], steps=[], dv=[], comment=' '.join(comment))
            comment = []
            continue
        if s == 'qed':
            ths.append(cur)
            cur = None
            continue
        if cur is None:
            raise Fail(f"line {lineno}: outside a theorem: {s}")
        if s.startswith('hyp '):
            parts = s.split()
            cur['hyps'].append((parts[1], parts[2:]))
            continue
        if s.startswith('dv '):
            parts = s.split()[1:]
            for a in range(len(parts)):
                for b in range(a + 1, len(parts)):
                    cur['dv'].append((parts[a], parts[b]))
            continue
        if s.startswith('assert '):
            cur['assert'] = s.split()[1:]
            continue
        m = re.match(r'^(\S+):\s+(\S+)(.*)$', s)
        if not m:
            raise Fail(f"line {lineno}: cannot read {s}")
        name, ref, rest = m.group(1), m.group(2), m.group(3)
        given = {}
        if ' / ' in rest + ' ':
            parts = (rest + ' ').split(' / ')
            rest = parts[0]
            for g in parts[1:]:
                if not g.strip():
                    continue
                v, e = g.split(':=')
                v = v.strip()
                toks = e.split()
                typ = W.vtyp[v]
                given[W.db.varname[(v, typ)]] = W.parse(typ, toks)
        expr = None
        if '|-' in rest:
            a, b = rest.split('|-', 1)
            refs = a.split()
            try:
                expr = W.parse('|-', b.split())
            except Exception as e:
                raise Fail(f"line {lineno}: {e}")
        else:
            refs = rest.split()
        cur['steps'].append((name, ref, refs, expr, given, lineno))
    return ths


def main(dbpath, inp, outp):
    W = World(dbpath)
    ths = read_mmp(W, inp)
    texts = [f"$( Generated by rh/iterations/095-mean-values/mmp.py from {os.path.basename(inp)}; "
             f"appended to set.mm and checked by N1's kernel (check.py). $)\n"]
    total = 0
    for th in ths:
        t, n = compile_theorem(W, th)
        W.add_text(t)
        texts.append(t)
        total += n
        print(f"  {th['label']}: {n} steps")
    open(outp, 'w').write('\n'.join(texts))
    print(f"wrote {outp}: {len(ths)} theorems, {total} written steps")


if __name__ == '__main__':
    try:
        main(*sys.argv[1:4])
    except Fail as e:
        print("FAIL:", e)
        sys.exit(1)
