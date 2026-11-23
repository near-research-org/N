"""Write new set.mm theorems from proof worksheets (untrusted): the kernel checks what it writes.

A worksheet lists a theorem's steps in Metamath notation; this tool fills in what Metamath proofs
leave implicit (the substitution of each step, every syntax line) and writes ordinary Metamath $p
statements with compressed proofs. Nothing it writes is trusted: `import_mm.py SET.MM --extra OUT.mm`
reads the file after set.mm (only $p, $e and $d may be added there: no axiom, constant or variable)
and N1's kernel checks every step, down to set.mm's axioms.

Worksheet:
  theorem NAME                   a new theorem
    comment TEXT                 (optional) its Metamath comment
    dv x y z                     (optional, repeatable) disjoint variables
    hyp NAME.1 |- ...            (optional, repeatable) hypotheses
    goal |- ...                  the statement
    STEP LABEL REF ... : |- ...  a step: the assertion LABEL applied to earlier steps or hypotheses,
                                 in the order of LABEL's own hypotheses; its substitution is read off
    STEP ? REF ... : |- ...      a step found by search (mm_search.py, depth 3) from the lines so far
  end
The last step must be the goal. Lines starting with # are comments.

Usage: python3 -B tactics/mm_asm.py SET.MM WORKSHEET OUT.mm
"""
import os
import sys
import time

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, 'tactics'))
from kernel import Rejected, Rule, check_theorem, subst   # noqa: E402
import import_mm as im                                   # noqa: E402
import mm_search as ms                                   # noqa: E402


def parse_worksheet(path):
    out, cur, abbrev = [], None, {}

    def expand(ws):
        res = []
        for x in ws:
            res += expand(abbrev[x]) if x in abbrev else [x]
        return res
    for raw in open(path, encoding='utf-8'):
        line = raw.strip()
        if not line or line.startswith('#'):
            continue
        w = line.split()
        if w[0] == 'let':                   # let @NAME TOKENS: an abbreviation, expanded where @NAME appears
            abbrev[w[1]] = w[2:]
            continue
        w = expand(w)
        if w[0] == 'theorem':
            cur = dict(name=w[1], dv=[], hyps=[], steps=[], comment=None)
            abbrev = {k: v for k, v in abbrev.items() if k.startswith('@@')}
            continue
        if w[0] == 'end':
            out.append(cur)
            cur = None
            continue
        if w[0] == 'comment':
            cur['comment'] = line[len('comment'):].strip()
        elif w[0] == 'dv':
            cur['dv'].append(w[1:])
        elif w[0] == 'hyp':
            cur['hyps'].append((w[1], w[2:]))
        elif w[0] == 'goal':
            cur['goal'] = w[1:]
        else:
            k = w.index(':')
            cur['steps'].append(dict(name=w[0], label=w[1], refs=w[2:k], expr=w[k + 1:]))
    return out


def encode(n):
    """Metamath's compressed-proof number for n >= 1."""
    n -= 1
    s = chr(ord('A') + n % 20)
    n //= 20
    while n:
        n -= 1
        s = chr(ord('U') + n % 5) + s
        n //= 5
    return s


def add_item(lib, db, label, rule):
    st = db.labels[label]
    floats = [(db.varname[(db.labels[h]['var'], db.labels[h]['typ'])], db.labels[h]['typ'])
              for h in st['hyps'] if db.labels[h]['kind'] == 'f']
    kinds = [db.labels[h]['kind'] for h in st['hyps']]
    ess = [lib.T.dec(h) for h, kd in zip(rule.hyps, kinds) if kd == 'e']
    concl = lib.T.dec(rule.concl)
    item = dict(label=label, name=rule.name, order=len(db.order) - 1, floats=floats, kinds=kinds, ess=ess,
                concl=concl, dv=rule.dv, spec=ms.structure(concl))
    lib.items.append(item)
    lib.by_head.setdefault(ms.key(concl), []).append(item)
    lib.by_label[label] = item
    if concl[0] == 'wi' and concl[1][1][0] != 'V' and not ess:
        lib.consequent.setdefault(ms.key(concl[1][1]), []).append(item)


def assemble(db, rules, lib, th, depth=3, seconds=20.0):
    name = th['name']
    head = ['${']
    head += [f"  $d {' '.join(d)} $." for d in th['dv']]
    head += [f"  {h} $e {' '.join(e)} $." for h, e in th['hyps']]
    stmt = f"  {name} $p {' '.join(th['goal'])} $= ? $."
    db.read_text('\n'.join(head + [stmt, '$}']), theorems_only=True)
    st = db.labels[name]
    hyps, concl, dv = db.statement(name)
    rn = db.rule_name(name)
    vtyp = dict(st['vtyp'])
    T = lib.T
    srch = ms.Search(lib, hyps, len(db.order) - 1, db.dv_all(st), depth, seconds, fanout=80)
    known = {}
    for i, h in enumerate(st['hyps']):
        if db.labels[h]['kind'] == 'e':
            known[h] = (f"h{i + 1}", hyps[i])
    last = None
    for step in th['steps']:
        toks = step['expr']
        line = db.line(toks[0], toks[1:], vtyp)
        refs = []
        for r in step['refs']:
            if r not in known:
                raise Rejected(f"{name}/{step['name']}: unknown reference {r}")
            refs.append(known[r])
        goal = T.dec(line)
        if step['label'] == '?':
            for lab, tree in refs:
                srch.lines.setdefault(T.dec(tree), lab)
            got = None
            srch.deadline = time.time() + seconds
            try:
                for d in range(1, depth + 1):
                    srch.failed = {}
                    got = srch.prove(goal, d)
                    if got:
                        break
            except TimeoutError:
                got = None
            if got is None:
                raise Rejected(f"{name}/{step['name']}: the search found no proof of {' '.join(toks)}")
            lab = got
        else:
            it = lib.by_label.get(step['label'])
            if it is None:
                raise Rejected(f"{name}/{step['name']}: no assertion {step['label']}")
            if len(it['ess']) != len(refs):
                raise Rejected(f"{name}/{step['name']}: {step['label']} has {len(it['ess'])} hypotheses, "
                               f"given {len(refs)}")
            s = {}
            for h, (_, tree) in zip(it['ess'], refs):
                s = ms.match(h, T.dec(tree), s)
                if s is None:
                    break
            if s is not None:
                s = ms.match(it['concl'], goal, s)
            if s is None:
                raise Rejected(f"{name}/{step['name']}: {step['label']} does not match")
            missing = [v for v, _ in it['floats'] if v not in s]
            if missing:
                raise Rejected(f"{name}/{step['name']}: {step['label']} leaves {missing} open")
            if not srch.dv_ok(it, s):
                print(f"  warning: {name}/{step['name']}: {step['label']} needs disjoint variables")
            syn = {v: srch.syntax(t, s[v]) for v, t in it['floats']}
            out, fi, ei = [], 0, 0
            for kd in it['kinds']:
                if kd == 'f':
                    out.append(syn[it['floats'][fi][0]])
                    fi += 1
                else:
                    out.append(refs[ei][0])
                    ei += 1
            lab = srch.emit(it['name'], {v: s[v] for v, _ in it['floats']}, out)
            srch.lines[goal] = lab
        known[step['name']] = (lab, line)
        last = (lab, line)
    if last is None or last[1] != concl:
        raise Rejected(f"{name}: the last step is not the goal")
    steps = list(srch.steps)
    if not steps or steps[-1][0] != last[0]:
        steps.append(('last', 'mm.restate', {'X': concl}, [last[0]]))
    check_theorem(rn, hyps, concl, steps, rules, db.dv_all(st))     # a first check; the import re-checks it
    proof = compress(db, st, steps, last[0])
    st['proof'] = proof
    rules[rn] = Rule(rn, hyps, concl, 'theorem', dv=dv, source='worksheet')
    add_item(lib, db, name, rules[rn])
    text = head
    if th['comment']:
        text = [f"  $( {th['comment']} $)"] if False else text
    body = wrap(proof)
    com = [f"  $( {th['comment']} $)"] if th['comment'] else []
    return '\n'.join(head + com + [f"  {name} $p {' '.join(th['goal'])} $="] + body + ['$}']), len(steps)


def compress(db, st, steps, final):
    by = {lab: (rule, sub, refs) for lab, rule, sub, refs in steps}
    floats = {}
    for f in db.outer['floats']:
        x = db.labels[f]
        floats.setdefault(db.varname[(x['var'], x['typ'])], f)
    hyp_num = {f"h{i + 1}": i + 1 for i in range(len(st['hyps']))}
    names, num = [], {}
    uses = {}
    for lab, (rule, sub, refs) in by.items():
        for r in refs:
            uses[r] = uses.get(r, 0) + 1

    def label_of(lab):
        rule, sub, refs = by[lab]
        if rule.startswith(f'{im.PREFIX}.dummy.'):
            return floats[sub['X'][1]]
        lbl = rev[rule]
        return lbl

    rev = {db.rule_name(x): x for x in db.order}
    codes, saved = [], {}
    nh = len(st['hyps'])
    order = []

    def visit(lab):
        if lab in hyp_num:
            codes.append(('H', hyp_num[lab]))
            return
        if lab in saved:
            codes.append(('S', saved[lab]))
            return
        rule, sub, refs = by[lab]
        if rule == f'{im.PREFIX}.restate':
            visit(refs[0])
            return
        for r in refs:
            visit(r)
        lbl = label_of(lab)
        if lbl not in num:
            num[lbl] = len(names)
            names.append(lbl)
        codes.append(('L', num[lbl]))
        if uses.get(lab, 0) > 1:
            saved[lab] = len(saved)
            codes.append(('Z', None))

    sys.setrecursionlimit(100000)
    visit(final)
    letters = []
    for kind, k in codes:
        if kind == 'H':
            letters.append(encode(k))
        elif kind == 'L':
            letters.append(encode(nh + 1 + k))
        elif kind == 'S':
            letters.append(encode(nh + len(names) + 1 + k))
        else:
            letters.append('Z')
    return ['('] + names + [')'] + [''.join(letters)]


def wrap(proof, width=79):
    lines, cur = [], '    '
    k = proof.index(')')
    for tok in proof[:k + 1]:
        if len(cur) + len(tok) + 1 > width:
            lines.append(cur.rstrip())
            cur = '    '
        cur += tok + ' '
    letters = proof[-1]
    lines.append(cur.rstrip())
    cur = '    '
    for c in letters:
        if len(cur) >= width:
            lines.append(cur)
            cur = '    '
        cur += c
    lines.append(cur + ' $.')
    return lines


def main(path, worksheet, out):
    t0 = time.time()
    db, rules, lib = ms.library(path)
    print(f"library ready ({time.time() - t0:.0f}s)")
    texts = []
    for th in parse_worksheet(worksheet):
        try:
            text, n = assemble(db, rules, lib, th)
        except Rejected as e:
            print(f"  FAILED {th['name']}: {str(e)[:2000]}")
            break
        print(f"  assembled {th['name']} ({n} N1 steps, kernel pre-check ok)")
        texts.append(text)
    open(out, 'w').write('\n\n'.join(texts) + '\n')
    print(f"wrote {out}: {len(texts)} theorem(s)")


if __name__ == '__main__':
    main(*sys.argv[1:4])
