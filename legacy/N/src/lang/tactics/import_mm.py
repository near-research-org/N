"""Import a Metamath database (set.mm) into N1 with its proofs: N1's kernel checks every step.

Metamath's only inference is substitution, as in N1, so a Metamath proof is an N1 proof once its
expressions are placements. The translation:
  expressions   parsed into trees with the database's own syntax axioms: a syntax axiom's label is a mark,
                and its arguments come in the order of its floating hypotheses (wi(Ph, Ps) for ( ph -> ps ))
  |- e          the line e (its tree)
  wff e         the line wff(e); likewise class(e), setvar(e): the syntax judgements, checked as lines
  $a            a rule, layer metamath (axioms, definitions, syntax axioms)
  $p            a theorem; its N1 proof is the Metamath proof step by step: each step names the assertion,
                gives its variables the trees read off the cited syntax lines, and cites the lines for its
                hypotheses, in Metamath's order
  $d            disjoint pairs (the kernel's condition on substitution)
  dummy $f      a dummy variable's syntax line comes from  mm.dummy.<type>: |- type(X) fresh X
  restate       a proof that ends on an earlier line restates it (mm.restate: X |- X)
Untrusted here: reading the database, the parser, the translation. Trusted: kernel.check_theorem, which
checks each theorem against the rules (the database's $a statements, as parsed) with no other prover.

Usage: python3 -B tactics/import_mm.py SET.MM [--upto LABEL] [--only LABEL ...] [--write MODULE N] [--note FILE]
                                         [--extra F.mm ...]
  --extra F ...  read these files of new theorems after the database (only $p, $e, $d: no new axiom,
                 constant or variable) and check them with the rest
  --only L ...   check only the theorems these need (their dependency cone), in database order
  --write M N    also write lib/M.n: the rules and the first N theorems as N1 text with full proofs
  --note FILE    with --write: FILE's lines go into the module's header comment
"""
import hashlib
import json
import os
import re
import sys
import time

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HERE)
from kernel import Rejected, Rule, app, check_theorem, show, subst, unapp   # noqa: E402

TYPES = ('wff', 'class', 'setvar')
PREFIX = os.environ.get('N1_MM_PREFIX', 'mm')        # rule-name prefix: one per database, so databases never clash
OUT = os.environ.get('N1_MM_OUT')                      # directory for --write (default lib/)


def sanitize(tok):
    return ''.join(c if c.isalnum() else f"_{ord(c):x}" for c in tok)


class Database:
    def __init__(self):
        self.labels = {}          # label -> statement dict
        self.order = []           # assertion labels in database order
        self.syntax = {}          # typecode -> [(label, pattern, argument variables)]
        self.varname = {}         # (token, typecode) -> N1 variable name
        self.marks = set(TYPES)
        self.by_mark = {}         # mark -> (label, pattern, argument variables): for printing back

    # ---------------- reading ----------------
    def read(self, path, upto=None, extra=()):
        text = open(path, encoding='utf-8').read()
        self.digest = hashlib.sha256(text.encode()).hexdigest()
        self.extra = []
        self.read_text(text, upto)
        self.base = len(self.order)            # the database's own assertions; later ones come from extra
        for x in extra:                       # further databases read after it, in its outermost scope
            more = open(x, encoding='utf-8').read()
            self.extra.append((os.path.basename(x), hashlib.sha256(more.encode()).hexdigest()))
            self.read_text(more, theorems_only=True)

    def read_text(self, text, upto=None, theorems_only=False):
        """Read statements. theorems_only (a file read after the database): only $p theorems with their
        hypotheses ($e), $d and scopes; a new axiom, constant or variable is refused."""
        text = re.sub(r'\$\(.*?\$\)', ' ', text, flags=re.S)
        toks = text.split()
        if not hasattr(self, 'outer'):
            self.outer, self.seq = dict(vars=set(), floats=[], ess=[], dvs=[]), 0
        scopes = [self.outer]
        i, n, seq = 0, len(toks), self.seq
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
            if theorems_only and t in ('$c', '$v'):
                raise ValueError(f"{t} in a file of theorems: only $p, $e and $d may be added")
            if t in ('$c', '$v', '$d'):
                j = toks.index('$.', i)
                if t == '$v':
                    scopes[-1]['vars'].update(toks[i + 1:j])
                elif t == '$d':
                    scopes[-1]['dvs'].append(toks[i + 1:j])
                i = j + 1
                continue
            label, kw = t, toks[i + 1]
            seq += 1
            if theorems_only and (kw in ('$a', '$f') or label in self.labels):
                raise ValueError(f"{label} {kw} in a file of theorems: only new $p, $e and $d may be added")
            if kw == '$f':
                typ, var = toks[i + 2], toks[i + 3]
                self.labels[label] = dict(kind='f', seq=seq, typ=typ, var=var)
                scopes[-1]['floats'].append(label)
                self.name_var(var, typ)
                i += 5
                continue
            if kw == '$e':
                j = toks.index('$.', i)
                self.labels[label] = dict(kind='e', seq=seq, typ=toks[i + 2], expr=toks[i + 3:j])
                scopes[-1]['ess'].append(label)
                i = j + 1
                continue
            if kw in ('$a', '$p'):
                j = toks.index('$=' if kw == '$p' else '$.', i)
                typ, expr = toks[i + 2], toks[i + 3:j]
                st = dict(kind=kw[1], seq=seq, typ=typ, expr=expr)
                if kw == '$p':
                    k = toks.index('$.', j)
                    st['proof'] = toks[j + 1:k]
                    j = k
                self.frame(st, scopes)
                self.labels[label] = st
                self.order.append(label)
                if kw == '$a' and typ != '|-':
                    self.add_syntax(label, st)
                i = j + 1
                if label == upto:
                    break
                continue
            raise ValueError(f"cannot read the database at {toks[i:i + 4]}")
        self.seq = seq

    def name_var(self, var, typ):
        if (var, typ) in self.varname:
            return
        if typ == 'wff':
            nm = sanitize(var)
            nm = nm[0].upper() + nm[1:]
        elif typ == 'setvar':
            nm = 'S' + sanitize(var)
        else:
            nm = var if var[0].isupper() and var.isalnum() else 'C' + sanitize(var)
        if nm in self.varname.values():
            nm = nm + '_' + typ
        self.varname[(var, typ)] = nm

    def frame(self, st, scopes):
        floats = [f for sc in scopes for f in sc['floats']]
        ess = [e for sc in scopes for e in sc['ess']]
        active = set().union(*(sc['vars'] for sc in scopes))
        mand = {x for x in st['expr'] if x in active}
        for e in ess:
            mand |= {x for x in self.labels[e]['expr'] if x in active}
        vtyp = {}
        for f in floats:
            vtyp[self.labels[f]['var']] = self.labels[f]['typ']
        hyps = [f for f in floats if self.labels[f]['var'] in mand] + ess
        hyps.sort(key=lambda h: self.labels[h]['seq'])
        pairs = set()
        for d in (d for sc in scopes for d in sc['dvs']):
            for a in range(len(d)):
                for b in range(a + 1, len(d)):
                    if d[a] != d[b]:
                        pairs.add(frozenset((d[a], d[b])))
        st.update(hyps=hyps, mand=mand, vtyp=vtyp, floats=floats, pairs=pairs,
                  mpairs={p for p in pairs if p <= mand})

    def add_syntax(self, label, st):
        args = [self.labels[h]['var'] for h in st['hyps'] if self.labels[h]['kind'] == 'f']
        pat = [(st['vtyp'][x], x) if x in st['mand'] else x for x in st['expr']]
        self.syntax.setdefault(st['typ'], []).append((label, pat, args))
        self.marks.add(self.mark(label))
        self.by_mark[self.mark(label)] = (label, pat, args)

    def types(self):
        return set(TYPES) | {st['typ'] for st in self.labels.values() if st['kind'] == 'f'}

    @staticmethod
    def mark(label):
        m = sanitize(label)
        return m if m[0].isalpha() and m[0].islower() else 'm' + m

    @staticmethod
    def rule_name(label):
        return PREFIX + '.' + label.replace('-', '_')

    # ---------------- parsing expressions into trees ----------------
    def index(self):
        self.first = {}
        for typ, prods in self.syntax.items():
            byc, byv = {}, []
            for p in prods:
                (byv if not p[1] or isinstance(p[1][0], tuple) else byc.setdefault(p[1][0], [])).append(p)
            self.first[typ] = (byc, byv)

    def parse(self, expr, typ, vtyp):
        memo = {}
        n = len(expr)

        def go(i, t):
            # memoized, with the seed grown to a fixpoint so left-recursive syntax (a postfix ' , say) parses
            key = (i, t)
            if key in memo:
                return memo[key]
            memo[key] = []
            while True:
                out = []
                tok = expr[i] if i < n else None
                if tok is not None and vtyp.get(tok) == t:
                    out.append((i + 1, ('V', self.varname[(tok, t)])))
                byc, byv = self.first.get(t, ({}, []))
                for label, pat, args in byc.get(tok, []) + byv:
                    for j, b in match(pat, 0, i, {}):
                        r = (j, app(self.mark(label), [b[x] for x in args]))
                        if r not in out:
                            out.append(r)
                if len(out) <= len(memo[key]):
                    return memo[key]
                memo[key] = out

        def match(pat, k, i, b):
            if k == len(pat):
                yield i, b
                return
            p = pat[k]
            if not isinstance(p, tuple):
                if i < n and expr[i] == p:
                    yield from match(pat, k + 1, i + 1, b)
                return
            for j, tree in go(i, p[0]):
                c = dict(b)
                c[p[1]] = tree
                yield from match(pat, k + 1, j, c)

        full = [tree for j, tree in go(0, typ) if j == n]
        if len(full) != 1:
            raise Rejected(f"{'no' if not full else len(full)} parses of {typ} {' '.join(expr)}")
        return full[0]

    def unparse(self, t):
        """A tree back in the database's own notation."""
        if t[0] == 'V':
            return self.token[t[1]]
        lab, args = unapp(t)
        label, pat, argvars = self.by_mark[lab]
        return ' '.join(self.unparse(args[argvars.index(p[1])]) if isinstance(p, tuple) else p for p in pat)

    @property
    def token(self):
        if not hasattr(self, '_token'):
            self._token = {nm: tok for (tok, typ), nm in self.varname.items()}
        return self._token

    def line(self, typ, expr, vtyp):
        """The N1 line for the statement 'typ expr'."""
        if typ == '|-':
            return self.parse(expr, 'wff', vtyp)
        return app(typ, [self.parse(expr, typ, vtyp)])

    # ---------------- rules and proofs ----------------
    def statement(self, label):
        st = self.labels[label]
        if 'n1' in st:
            return st['n1']
        hyps = []
        for h in st['hyps']:
            hs = self.labels[h]
            if 'n1' not in hs:
                if hs['kind'] == 'f':
                    hs['n1'] = app(hs['typ'], [('V', self.varname[(hs['var'], hs['typ'])])])
                else:
                    hs['n1'] = self.line(hs['typ'], hs['expr'], st['vtyp'])
            hyps.append(hs['n1'])
        if st['kind'] == 'a' and st['typ'] != '|-':
            args = [self.labels[h]['var'] for h in st['hyps'] if self.labels[h]['kind'] == 'f']
            concl = app(st['typ'], [app(self.mark(label), [('V', self.varname[(x, st['vtyp'][x])]) for x in args])])
        else:
            concl = self.line(st['typ'], st['expr'], st['vtyp'])
        dv = [tuple(sorted(self.varname[(x, st['vtyp'][x])] for x in p)) for p in st['mpairs']]
        st['n1'] = (hyps, concl, dv)
        return st['n1']

    def dv_all(self, st):
        return [tuple(self.varname[(x, st['vtyp'][x])] for x in p) for p in st['pairs']
                if all(x in st['vtyp'] for x in p)]

    def decompress(self, st):
        pf = st['proof']
        if pf[0] != '(':
            return [('L', x) for x in pf]
        k = pf.index(')')
        names = st['hyps'] + pf[1:k]
        letters = ''.join(pf[k + 1:])
        out, num = [], 0
        for c in letters:
            if c == 'Z':
                out.append(('Z', None))
            elif 'A' <= c <= 'T':
                num = num * 20 + (ord(c) - ord('A') + 1)
                out.append(('N', num))
                num = 0
            elif 'U' <= c <= 'Y':
                num = num * 5 + (ord(c) - ord('U') + 1)
            elif c == '?':
                raise Rejected("incomplete proof")
        return names, out

    def steps(self, label):
        """The N1 steps of a $p's proof (and the theorem's N1 statement)."""
        st = self.labels[label]
        hyps, concl, _ = self.statement(label)
        hline = {h: (f"h{i + 1}", hyps[i]) for i, h in enumerate(st['hyps'])}
        steps, stack, saved = [], [], []
        counter = [0]

        def emit(rule, sub, refs, out):
            counter[0] += 1
            lab = f"s{counter[0]}"
            steps.append((lab, rule, sub, refs))
            return lab, out

        def use(ref):
            if ref in hline:
                return hline[ref]
            r = self.labels.get(ref)
            if r is None:
                raise Rejected(f"{label}: unknown label {ref}")
            if r['kind'] == 'f':                           # a dummy variable's syntax line
                v = ('V', self.varname[(r['var'], r['typ'])])
                return emit(f"{PREFIX}.dummy.{r['typ']}", {'X': v}, [], app(r['typ'], [v]))
            if r['kind'] == 'e':
                raise Rejected(f"{label}: cites the hypothesis {ref} outside its scope")
            rh, rc, _ = self.statement(ref)
            k = len(rh)
            popped = stack[len(stack) - k:]
            del stack[len(stack) - k:]
            sub = {}
            for h, (lab, node) in zip(r['hyps'], popped):
                hs = self.labels[h]
                if hs['kind'] == 'f':
                    sub[self.varname[(hs['var'], hs['typ'])]] = node[1][1][1][1]
            return emit(self.rule_name(ref), sub, [lab for lab, _ in popped], subst(rc, sub))

        dec = self.decompress(st)
        if isinstance(dec, list):
            for _, ref in dec:
                stack.append(use(ref))
        else:
            names, codes = dec
            nh = len(st['hyps'])
            for kind, num in codes:
                if kind == 'Z':
                    saved.append(stack[-1])
                    continue
                if num <= len(names):
                    stack.append(use(names[num - 1]))
                else:
                    stack.append(saved[num - len(names) - 1])
        if len(stack) != 1:
            raise Rejected(f"{label}: the proof leaves {len(stack)} lines")
        if not steps or steps[-1][0] != stack[0][0]:        # the result is an earlier line: restate it
            emit(f'{PREFIX}.restate', {'X': stack[0][1]}, [stack[0][0]], stack[0][1])
        return hyps, concl, steps

    def cone(self, targets):
        need, todo = set(), list(targets)
        while todo:
            x = todo.pop()
            if x in need:
                continue
            need.add(x)
            st = self.labels[x]
            if st['kind'] == 'p':
                pf = st['proof']
                refs = pf[1:pf.index(')')] if pf[0] == '(' else pf
                todo += [r for r in refs if self.labels.get(r, {}).get('kind') in ('a', 'p')]
        return need


DUMMY = {t: Rule(f"{PREFIX}.dummy.{t}", [], app(t, [('V', 'X')]), 'metamath', fresh=['X']) for t in TYPES}
DUMMY['restate'] = Rule(f"{PREFIX}.restate", [('V', 'X')], ('V', 'X'), 'metamath')     # a line restated as the last


def run(path, upto=None, only=None, write=None, receipt=None, extra=(), note=None):
    t0 = time.time()
    db = Database()
    db.read(path, upto, extra)
    db.index()
    print(f"read {len(db.order)} assertions ({time.time() - t0:.0f}s); digest {db.digest[:16]}"
          + ''.join(f"; then {nm} (sha256 {d[:16]})" for nm, d in db.extra))
    keep = db.cone(only) if only else None
    added = set(db.order[db.base:])
    rules = dict((r.name, r) for r in DUMMY.values())
    for t in {st['typ'] for st in db.labels.values() if st['kind'] == 'f'} - set(TYPES):
        rules[f"{PREFIX}.dummy.{t}"] = Rule(f"{PREFIX}.dummy.{t}", [], app(t, [('V', 'X')]), 'metamath', fresh=['X'])
    checked, failed, nsteps = [], [], 0
    t1 = time.time()
    texts = []
    for label in db.order:
        if keep is not None and label not in keep:
            continue
        st = db.labels[label]
        name = db.rule_name(label)
        try:
            if st['kind'] == 'a':
                hyps, concl, dv = db.statement(label)
                rules[name] = Rule(name, hyps, concl, 'metamath', dv=dv, source='set.mm')
                if write:
                    texts.append(('a', name, hyps, concl, dv, None))
                continue
            hyps, concl, steps = db.steps(label)
            uses = check_theorem(name, hyps, concl, steps, rules, db.dv_all(st))
            _, _, dv = db.statement(label)
            rules[name] = Rule(name, hyps, concl, 'theorem', uses=uses, source='set.mm', dv=dv)
            checked.append(label)
            nsteps += len(steps)
            if label in added:
                print(f"  ok  {name}  ({len(steps)} steps): {st['typ']} {' '.join(st['expr'])}")
            if write and len([x for x in texts if x[0] == 'p']) < write[1]:
                texts.append(('p', name, hyps, concl, db.dv_all(st), steps))
        except (Rejected, KeyError, IndexError, ValueError) as e:
            failed.append((label, str(e).split('\n')[0][:300]))
            if len(failed) <= 5:
                print(f"  FAILED {label}: {str(e)[:500]}")
        if len(checked) % 2000 == 0 and checked and st['kind'] == 'p':
            print(f"  {len(checked)} theorems, {nsteps} steps, {time.time() - t1:.0f}s (at {label})", flush=True)
    extracted = []
    for name, source, gloss, text in EXTRACT:
        if source in rules and db.rule_name(source) in rules:
            pass
        if db.rule_name(source) not in rules:
            continue
        try:
            h, g, st = extract(db, rules, name, source, text)
            extracted.append(dict(name=name, source=source, gloss=gloss, metamath=text, n1=show(g), steps=len(st)))
            print(f"  extracted {name} from {source}: {len(st)} steps, checked")
        except Rejected as e:
            failed.append((name, str(e)[:300]))
            print(f"  FAILED extracting {name}: {str(e)[:300]}")
    dt = time.time() - t1
    print(f"N1 kernel: {len(checked)} theorems checked ({nsteps} steps, {dt:.0f}s); {len(failed)} failed; "
          f"{sum(1 for r in rules.values() if r.layer == 'metamath')} rules")
    if write:
        write_module(db, write[0], texts, note)
    if receipt:
        json.dump(dict(database=os.path.basename(path), sha256=db.digest, upto=upto, only=only,
                       extra=[dict(file=nm, sha256=d) for nm, d in db.extra],
                       theorems_checked=len(checked), steps=nsteps, seconds=round(dt),
                       failed=failed, rules=sum(1 for r in rules.values() if r.layer == 'metamath'),
                       extracted=extracted, checked=checked), open(receipt, 'w'), indent=0)
    return db, rules, checked, failed


def statements(path, upto=None):
    """The database's assertions as N1 rules, statements only (for search and play). Their proofs are
    not re-checked here; `run` checks them (see mm/receipt.json)."""
    db = Database()
    db.read(path, upto)
    db.index()
    rules = dict((r.name, r) for r in DUMMY.values())
    for label in db.order:
        st = db.labels[label]
        h, c, dv = db.statement(label)
        layer = 'metamath' if st['kind'] == 'a' else 'theorem'
        rules[db.rule_name(label)] = Rule(db.rule_name(label), h, c, layer, dv=dv, source='set.mm')
    return db, rules


def write_module(db, module, texts, note=None):
    out = [f"-- Generated by tactics/import_mm.py from set.mm (sha256 {db.digest[:16]}...): Metamath's",
           "-- axioms and definitions as rules (layer metamath) and its first theorems with their proofs,",
           "-- step for step, as N1 proofs. N1's kernel checks every proof below; no other prover is called.",
           "-- Lines: |- e is the tree of e; wff e is wff(e) (class, setvar likewise). Marks are the",
           "-- database's syntax-axiom labels; arguments follow its floating-hypothesis order.",
           ] + [f"-- {x}".rstrip() for x in (note or '').splitlines()] + [
           f"module {module}", "mark " + ' '.join(sorted(db.marks)), "",
           ] + [f"rule {PREFIX}.dummy.{t} (metamath): |- {t}(X) fresh X" for t in sorted(db.types())] + [
           f"rule {PREFIX}.restate (metamath): X |- X", ""]

    def dvtext(dv):
        return (" disjoint " + ', '.join(f"{a} {b}" for a, b in sorted(dv))) if dv else ''
    for kind, name, hyps, concl, dv, steps in texts:
        head = f"{', '.join(show(h) for h in hyps)} |- {show(concl)}" if hyps else f"|- {show(concl)}"
        if kind == 'a':
            out.append(f"rule {name} (metamath): {head}{dvtext(dv)}")
            continue
        out.append(f"theorem {name}: {head}{dvtext(dv)}")
        out.append("proof")
        for lab, rule, sub, refs in steps:
            vals = '; '.join(f"{k} := {show(v)}" for k, v in sub.items())
            out.append(f"  {lab}: {rule}" + (f" {{{vals}}}" if sub else '') + (f" ({', '.join(refs)})" if refs else ''))
        out.append("qed")
        out.append("")
    path = os.path.join(OUT or os.path.join(HERE, 'lib'), module + '.n')
    open(path, 'w').write('\n'.join(out) + '\n')
    print(f"wrote {path}")


TARGETS = [
    ('mm.rh.zeta', "RH: every zero of zeta right of the line Re s = 0 lies on Re s = 1/2 (zeta as set.mm's df-zeta)",
     "|- A. s e. ( CC \\ { 1 } ) ( ( ( zeta ` s ) = 0 /\\ 0 < ( Re ` s ) ) -> ( Re ` s ) = ( 1 / 2 ) )"),
    ('mm.rh.mertens', "RH in Mertens' form (Littlewood 1912): for every e > 0, sum_{n<=x} mu(n) = O(x^(1/2+e))",
     "|- A. e e. RR+ ( x e. RR+ |-> ( sum_ n e. ( 1 ... ( |_ ` x ) ) ( mmu ` n ) / ( x ^c ( ( 1 / 2 ) + e ) ) ) ) e. O(1)"),
    ('mm.rh.clock', "RH in clock form (085): for every e > 0, sum_{n<=x} {x/n} mu(n) = O(x^(1/2+e)); by "
     "mm.clock.positions this is x sum_{n<=x} mu(n)/n - 1",
     "|- A. e e. RR+ ( x e. RR+ |-> ( sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( ( x / n ) - ( |_ ` ( x / n ) ) ) x. ( mmu ` n ) ) "
     "/ ( x ^c ( ( 1 / 2 ) + e ) ) ) ) e. O(1)"),
    ('mm.pnt.clock', "the ladder's middle rung, C(x) = o(x): equivalent to the prime number theorem (mm.pnt is "
     "checked; the equivalence is classical and not yet derived in N1), so this target is provable",
     "|- ( x e. RR+ |-> ( sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( ( x / n ) - ( |_ ` ( x / n ) ) ) x. ( mmu ` n ) ) / x ) ) ~~>r 0"),
    ('mm.rh.clock.lambda', "RH in the births' clock form: for every e > 0, sum_{n<=x} Lambda(n) {x/n} = (1 - gamma) x + "
     "O(x^(1/2+e)) (by mm.lambda.clock.positions this is x sum Lambda(n)/n - log floor(x)!; classical, with Stirling)",
     "|- A. e e. RR+ ( x e. RR+ |-> ( ( sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( Lam ` n ) x. ( ( x / n ) - ( |_ ` ( x / n ) ) ) ) "
     "- ( ( 1 - gamma ) x. x ) ) / ( x ^c ( ( 1 / 2 ) + e ) ) ) ) e. O(1)"),
    ('mm.zeta.line1', "the positivity rung on the line Re s = 1: zeta(1 + it) is not 0 for real t != 0 (Hadamard and "
     "de la Vallee Poussin 1896, from 3 + 4 cos + cos 2 = 2(1 + cos)^2 >= 0); provable, not in set.mm",
     "|- A. t e. RR ( t =/= 0 -> ( zeta ` ( 1 + ( _i x. t ) ) ) =/= 0 )"),
    ('mm.grh.mertens', "GRH for Dirichlet L-functions, twisted Mertens form: for every modulus q, character c mod q "
     "and e > 0, sum_{n<=x} c(n) mu(n) = O(x^(1/2+e))",
     "|- A. q e. NN A. c e. ( Base ` ( DChr ` q ) ) A. e e. RR+ ( x e. RR+ |-> ( sum_ n e. ( 1 ... ( |_ ` x ) ) "
     "( ( c ` ( ( ZRHom ` ( Z/nZ ` q ) ) ` n ) ) x. ( mmu ` n ) ) / ( x ^c ( ( 1 / 2 ) + e ) ) ) ) e. O(1)"),
]
EXTRACT = [
    ('mm.whole.universe', 'mudivsum',
     "the whole-universe identity (native whole.universe): sum_{n<=x} floor(x/n) mu(n) = 1",
     "|- ( ( x e. RR+ /\\ 1 <_ x ) -> sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( |_ ` ( x / n ) ) x. ( mmu ` n ) ) = 1 )"),
    ('mm.clock.positions', 'mudivsum',
     "the clock positions (085): x sum_{n<=x} mu(n)/n = sum_{n<=x} {x/n} mu(n) + 1",
     "|- ( ( x e. RR+ /\\ 1 <_ x ) -> sum_ n e. ( 1 ... ( |_ ` x ) ) ( x x. ( ( mmu ` n ) / n ) ) = "
     "( sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( ( x / n ) - ( |_ ` ( x / n ) ) ) x. ( mmu ` n ) ) + 1 ) )"),
]


def extract(db, rules, name, source, text=None, goal=None):
    """A line inside a checked proof, made a theorem of its own: the steps it rests on, with the variables
    it mentions given their syntax lines as hypotheses. The kernel checks the result like any theorem."""
    from kernel import variables
    st = db.labels[source]
    vtyp = {x['var']: x['typ'] for x in db.labels.values() if x['kind'] == 'f'}
    if goal is None:
        toks = text.split()
        goal = db.line(toks[0], toks[1:], vtyp)
    hyps0, _, steps = db.steps(source)
    lines = {f"h{i + 1}": h for i, h in enumerate(hyps0)}
    for lab, rn, sub, refs in steps:
        lines[lab] = subst(rules[rn].concl, sub)
    target = next((lab for lab, x in lines.items() if x == goal), None)
    if target is None:
        raise Rejected(f"no line of {source} is {text}")
    by = {lab: (lab, rn, sub, refs) for lab, rn, sub, refs in steps}
    need, todo = set(), [target]
    while todo:
        x = todo.pop()
        if x in need or x not in by:
            continue
        need.add(x)
        todo += by[x][3]
    rev = {nm: (tok, typ) for (tok, typ), nm in db.varname.items()}
    cited = {r for lab in need for r in by[lab][3] if r in lines and r.startswith('h')}
    keep = [hyps0[i] for i in range(len(hyps0)) if f"h{i + 1}" in cited and not is_syntax(hyps0[i])]
    stated = set(variables(goal))
    for h in keep:
        stated |= set(variables(h))
    order = {db.varname[(db.labels[f]['var'], db.labels[f]['typ'])]: db.labels[f]['seq'] for f in st['floats']}
    vs = sorted(stated, key=lambda v: order.get(v, 0))
    hyps = [app(rev[v][1], [('V', v)]) for v in vs] + keep
    hl = {h: f"h{i + 1}" for i, h in enumerate(hyps)}
    old = {f"h{i + 1}": h for i, h in enumerate(hyps0)}
    out = []
    for lab, rn, sub, refs in steps:
        if lab not in need:
            continue
        if rn.startswith('mm.dummy.') and app(rn.split('.')[-1], [sub['X']]) in hl:
            alias = hl[app(rn.split('.')[-1], [sub['X']])]
            out.append((lab, 'mm.restate', {'X': lines[lab]}, [alias]))
            continue
        new_refs = []
        for r in refs:
            if r in old and old[r] in hl:
                new_refs.append(hl[old[r]])
            elif r in old:                          # a syntax line of a variable the lemma no longer states
                u = unapp(old[r])
                d = f"d.{r}"
                if d not in {x[0] for x in out}:
                    out.append((d, f"mm.dummy.{u[0]}", {'X': u[1][0]}, []))
                new_refs.append(d)
            else:
                new_refs.append(r)
        out.append((lab, rn, sub, new_refs))
    if out[-1][0] != target:
        out.append(('last', 'mm.restate', {'X': goal}, [target]))
    dv = db.dv_all(st)
    uses = check_theorem(name, hyps, goal, out, rules, dv)
    rules[name] = Rule(name, hyps, goal, 'theorem', uses=uses, source=f'set.mm, inside {source}',
                       dv=[p for p in dv if set(p) <= stated])
    return hyps, goal, out


def lines_of(path, source):
    """The provable lines inside a theorem's proof, in the database's notation (for choosing what to extract)."""
    import contextlib
    import io
    with contextlib.redirect_stdout(io.StringIO()):
        db, rules, checked, failed = run(path, source, [source])
    hyps0, _, steps = db.steps(source)
    out = []
    for lab, rn, sub, refs in steps:
        x = subst(rules[rn].concl, sub)
        if not is_syntax(x):
            out.append((lab, '|- ' + db.unparse(x)))
    return out


def extract_text(path, source, text, name='mm.extracted'):
    """Take the line 'text' out of source's proof as a theorem of its own; the kernel checks it."""
    import contextlib
    import io
    with contextlib.redirect_stdout(io.StringIO()):
        db, rules, checked, failed = run(path, source, [source])
    h, g, st = extract(db, rules, name, source, text)
    print(f"{name}: taken out of {source}'s proof and checked by N1's kernel ({len(st)} steps)")
    for x in h:
        if not is_syntax(x):
            print(f"  hypothesis  |- {db.unparse(x)}")
    print(f"  statement   |- {db.unparse(g)}")
    return h, g, st


def is_syntax(h):
    u = unapp(h)
    return bool(u) and u[0] in TYPES and len(u[1]) == 1


EXTRACT.append(
    ('mm.clock.bound', 'mudivsum',
     "the first rung of the ladder: the clock-position sum is O(x), (x |-> C(x)/x) in O(1)",
     "|- ( T. -> ( x e. RR+ |-> ( sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( ( x / n ) - ( |_ ` ( x / n ) ) ) x. "
     "( mmu ` n ) ) / x ) ) e. O(1) )"))
EXTRACT.append(
    ('mm.twisted.whole.universe', 'dchrmusum2',
     "the twisted whole-universe identity with reach weights (086): for a Dirichlet character X, "
     "sum_{d<=x} (X(d) mu(d)/d) sum_{m<=x/d} X(m)/m = X(1)/1",
     "|- ( ( ph /\\ ( x e. RR+ /\\ 1 <_ x ) ) -> sum_ d e. ( 1 ... ( |_ ` x ) ) ( ( ( X ` ( L ` d ) ) x. "
     "( ( mmu ` d ) / d ) ) x. ( seq 1 ( + , F ) ` ( |_ ` ( x / d ) ) ) ) = ( ( X ` ( L ` 1 ) ) / 1 ) )"))

EXTRACT.append(
    ('mm.lambda.clock.positions', 'vmadivsum',
     "the births' clock positions: x sum_{n<=x} Lambda(n)/n - log floor(x)! = sum_{n<=x} (Lambda(n)/n x - Lambda(n) "
     "floor(x/n)), and each summand is Lambda(n) {x/n}",
     "|- ( x e. RR+ -> ( ( sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( Lam ` n ) / n ) x. x ) - ( log ` ( ! ` ( |_ ` x ) ) ) ) = "
     "sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( ( ( Lam ` n ) / n ) x. x ) - ( ( Lam ` n ) x. ( |_ ` ( x / n ) ) ) ) )"))
EXTRACT.append(
    ('mm.lambda.clock.bound', 'vmadivsum',
     "the births' clock positions are at most psi(x): sum_{n<=x} Lambda(n) {x/n} <= sum_{n<=x} Lambda(n)",
     "|- ( x e. RR+ -> sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( ( ( Lam ` n ) / n ) x. x ) - ( ( Lam ` n ) x. ( |_ ` ( x / n ) ) ) ) "
     "<_ sum_ n e. ( 1 ... ( |_ ` x ) ) ( Lam ` n ) )"))

NEIGHBOURS = ['musum', 'mudivsum', 'dchrmusum', 'mulogsum', 'selberg', 'pnt', 'dirith', 'basel', 'zetacvg']


def write_targets(db, module):
    """RH and GRH as N1 targets in the database's vocabulary, parsed with its grammar."""
    vtyp = {st['var']: st['typ'] for st in db.labels.values() if st['kind'] == 'f'}
    out, marks, body = [], set(TYPES), []
    from kernel import walk
    for name, gloss, text in TARGETS:
        toks = text.split()
        tree = db.line(toks[0], toks[1:], vtyp)
        marks |= {n[1] for n in walk(tree) if n[0] == 'A' and not n[1].startswith('#')}
        body += [f"-- {gloss}", f"--   Metamath: {text}", f"target {name}: |- {show(tree)}", ""]
    body += ["-- Neighbours checked by N1's kernel in the same import (statements as in set.mm):"]
    for lab in NEIGHBOURS:
        st = db.labels[lab]
        body.append(f"--   mm.{lab}: {st['typ']} {' '.join(st['expr'])}")
    out = [f"-- Generated by tactics/import_mm.py from set.mm (sha256 {db.digest[:16]}...).",
           "-- RH and GRH stated in set.mm's vocabulary, parsed with set.mm's own grammar. The vocabulary's",
           "-- definitions (df-zeta, df-mu, df-dchr, df-o1, ...) are rules of the import, used by the 31,212",
           "-- theorems N1's kernel checked there. Targets are stated, never rules. The equivalences between the",
           "-- zeta form, the Mertens form and the clock form are classical (Littlewood; partial summation with",
           "-- the prime number theorem); they are not in set.mm.",
           f"module {module}", "mark " + ' '.join(sorted(marks)), ""] + body
    path = os.path.join(OUT or os.path.join(HERE, 'lib'), module + '.n')
    open(path, 'w').write('\n'.join(out) + '\n')
    print(f"wrote {path}")


if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('database')
    ap.add_argument('--upto')
    ap.add_argument('--only', nargs='*')
    ap.add_argument('--write', nargs=2, metavar=('MODULE', 'N'))
    ap.add_argument('--receipt')
    ap.add_argument('--extra', nargs='*', default=[], help='files of new $p theorems read after the database')
    ap.add_argument('--note', metavar='FILE', help='with --write: lines for the module header comment')
    ap.add_argument('--targets', metavar='MODULE', help='write RH/GRH targets in set.mm vocabulary to lib/MODULE.n')
    a = ap.parse_args()
    if a.targets:
        db = Database()
        db.read(a.database, a.upto)
        db.index()
        write_targets(db, a.targets)
        sys.exit(0)
    run(a.database, a.upto, a.only, (a.write[0], int(a.write[1])) if a.write else None, a.receipt, a.extra,
        open(a.note).read() if a.note else None)
