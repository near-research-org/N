#!/usr/bin/env python3
"""Negative tests for the Swift N1 kernel: tamper with an export, confirm n1check rejects it.

  python3 -I test_negative.py [EXPORT.json]

It uses only json and subprocess and never imports the Python kernel. Without EXPORT.json it runs
the Python front end (`python3 -B ../n.py export`) into a temporary directory. It builds n1check if
needed. Each case edits a copy of the export: an existing proof (wrong substitution, a fresh variable
in the statement, distinct on equal placements, a rule-premise discharged by the wrong theorem), or
an appended theorem. It then checks that the target is REJECTED for the expected reason, and that
the positive controls pass. Exit code 0 iff every case behaves as expected.
"""
import copy
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, 'n1check')
SOURCES = [os.path.join(HERE, f) for f in ('N1Kernel.swift', 'main.swift', 'Stream.swift')]


# ---- nodes, in the export's encoding ----
def A(n): return ['A', n]
def V(n): return ['V', n]
def S(n): return ['S', n]
def H(k): return ['H', k]
def U(x): return ['U', x]
def P(*kids): return ['P', list(kids)]
def app(label, *args): return P(A(label), *[P(A('#%d' % (i + 1)), a) for i, a in enumerate(args)])
def eq(a, b): return app('eq', a, b)
def imp(a, b): return app('imp', a, b)
def all_(body): return app('all', body)
def not_(a): return app('not', a)
def or_(a, b): return app('or', a, b)


def unfold_mark(name):
    """The spec's unfolding of a mark: (() tail ((()))), tail nesting the chains of its code points."""
    def chain(n):
        x = P()
        for _ in range(n):
            x = P(x)
        return x
    tail = P()
    for ch in reversed(name):
        tail = P(chain(ord(ch)), tail)
    return P(P(), tail, P(P(P())))


def reverse_petals(n):
    """The same placement written with every placement's petals in reverse order."""
    if n[0] == 'P':
        return ['P', [reverse_petals(c) for c in reversed(n[1])]]
    return n


def theorem(name, hyps, concl, steps):
    return {'name': name, 'layer': 'theorem', 'fresh': [], 'hyps': hyps, 'concl': concl, 'steps': steps}


def step(label, rule, subst, refs=()):
    return {'label': label, 'rule': rule, 'subst': subst, 'refs': list(refs)}


def thm_ref(name, extras):
    return {'thm': name, 'extras': extras}


# ---- the export ----
def entry(ex, name):
    for r in ex['rules']:
        if r['name'] == name:
            return r
    raise SystemExit(f"test setup: no {name} in the export")


def first_step(ex, pred):
    """(theorem, step) for the first step satisfying pred(theorem, step)."""
    for r in ex['rules']:
        for st in r.get('steps', []):
            if pred(r, st):
                return r, st
    raise SystemExit("test setup: no step of the wanted shape in the export")


def fresh_rules(ex):
    return {r['name']: r['fresh'] for r in ex['rules'] if r['fresh']}


# ---- cases: each edits ex in place and returns (target theorem, 'REJECTED' or 'ok', substring) ----
def wrong_substitution(ex):
    """eq.trans: eq.subst {A := B; B := C; P := eq(A, _)} (h2, h1); P := eq(C, _) breaks hypothesis 2."""
    t = entry(ex, 'eq.trans')
    st = t['steps'][0]
    assert st['rule'] == 'eq.subst' and 'P' in st['subst'], "test setup: eq.trans changed"
    st['subst']['P'] = eq(V('C'), H(0))
    return 'eq.trans', 'REJECTED', 'line h1 is not hypothesis 2 of eq.subst'


def fresh_in_statement(ex):
    """The first step using a rule with fresh variables: put that step's fresh variable in the statement."""
    fr = fresh_rules(ex)
    t, st = first_step(ex, lambda r, s: s['rule'] in fr)
    var = sorted(fr[st['rule']])[0]
    val = st['subst'][var]
    if val and val[0] == 'V':
        name, mention = val[1], eq(val, val)
    else:                                   # a spread variable's value: [["S", name]]
        name, mention = val[0][1], eq(P(val[0]), P(val[0]))
    t['hyps'].append(mention)               # an extra (unused) hypothesis mentioning the fresh variable
    return t['name'], 'REJECTED', f"fresh {name} occurs in the theorem's statement"


def distinct_equal(ex):
    t, st = first_step(ex, lambda r, s: s['rule'] == 'distinct')
    st['subst']['B'] = copy.deepcopy(st['subst']['A'])
    return t['name'], 'REJECTED', 'distinct: the placements are equal'


def distinct_reordered(ex):
    """The same placement with its petals written in another order is equal (placements are unordered)."""
    t, st = first_step(ex, lambda r, s: s['rule'] == 'distinct')
    st['subst']['B'] = reverse_petals(st['subst']['A'])
    return t['name'], 'REJECTED', 'distinct: the placements are equal'


def premise_wrong_theorem(ex):
    """The first or.elim step: swap the theorems that discharge its two cases."""
    t, st = first_step(ex, lambda r, s: s['rule'] == 'or.elim' and s['refs'][1] != s['refs'][2])
    st['refs'][1], st['refs'][2] = st['refs'][2], st['refs'][1]
    return t['name'], 'REJECTED', 'is not premise 2 of or.elim'


def dv_proof_dropped(ex):
    """The first theorem with disjoint pairs, with its pairs removed: a step by a disjoint rule fails."""
    ts = [r for r in ex['rules'] if r['layer'] == 'theorem' and r.get('proof_dv')]
    if not ts:
        return None
    t = ts[0]
    t.pop('dv', None)
    t.pop('proof_dv')
    return t['name'], 'REJECTED', 'declared disjoint'


def dv_statement_dropped(ex):
    """The first theorem with disjoint pairs as a rule, claiming none: they must be those of its proof."""
    ts = [r for r in ex['rules'] if r['layer'] == 'theorem' and r.get('dv')]
    if not ts:
        return None
    ts[0]['dv'] = []
    return ts[0]['name'], 'REJECTED', "the theorem's disjoint pairs must be those of its proof"


def appended(name, hyps, concl, steps, verdict, reason, extra=(), needs=(), dv=None):
    def case(ex):
        have = {r['name'] for r in ex['rules']}
        if any(n not in have for n in needs):
            return None
        ex['rules'].extend(extra)
        t = theorem(name, hyps, concl, steps)
        if dv:
            t['dv'] = t['proof_dv'] = dv
        ex['rules'].append(t)
        return name, verdict, reason
    case.__doc__ = f"appended theorem {name}"
    return case


def ded_by_ax5(name, dv, verdict, reason):
    """ded discharged by mm.ax_5 (wff(Ph), setvar(Sx) |- wi(Ph, wal(Ph, Sx)), disjoint Ph Sx) with the
    extra line setvar(Sx). Without the pair declared, Ph := wceq(cv(Sx), cv(Sy)) would later give
    x = y -> all x x = y."""
    ax5 = app('wi', V('Ph'), app('wal', V('Ph'), V('Sx')))
    return appended(name, [app('setvar', V('Sx'))], imp(app('wff', V('Ph')), ax5),
                    [step('1', 'ded', {'A': app('wff', V('Ph')), 'B': ax5}, [thm_ref('mm.ax_5', ['h1'])])],
                    verdict, reason, needs=['mm.ax_5'], dv=dv)


GENERAL = appended('pos.generalize', [], all_(eq(H(0), H(0))),
                   [step('1', 'eq.refl', {'A': V('Y')}),
                    step('2', 'all.intro', {'P': eq(H(0), H(0)), 'X': V('Y')}, ['1'])], 'ok', '')
FRESH_IN_VALUE = appended('neg.fresh.value', [], all_(eq(H(0), H(0))),
                          [step('1', 'eq.refl', {'A': V('Y')}),
                           step('2', 'all.intro', {'P': eq(V('Y'), H(0)), 'X': V('Y')}, ['1'])],
                          'REJECTED', 'fresh Y occurs in the value of P')


def petal_case(name, extra_line_var, step_name, verdict, reason):
    """petal.induct whose step theorem takes an extra line eq(W, W) of the proof as a hypothesis."""
    w = V(extra_line_var)
    helper = theorem(step_name, [eq(V('Y'), V('Y')), eq(P(S('Xs')), P(S('Xs'))), eq(w, w)],
                     eq(P(S('Xs'), V('Y')), P(S('Xs'), V('Y'))),
                     [step('1', 'eq.refl', {'A': P(S('Xs'), V('Y'))})])
    steps = [step('1', 'eq.refl', {'A': P()}),
             step('2', 'eq.refl', {'A': w}),
             step('3', 'petal.induct', {'P': eq(H(0), H(0)), 'Y': V('Y'), 'Xs': [S('Xs')], 'Z': V('Z')},
                  ['1', thm_ref(step_name, ['2'])])]
    return appended(name, [], eq(V('Z'), V('Z')), steps, verdict, reason, extra=[helper])


CASES = [
    ("wrong substitution (tampered proof)", wrong_substitution),
    ("fresh variable in the statement (tampered proof)", fresh_in_statement),
    ("distinct on equal placements (tampered proof)", distinct_equal),
    ("distinct on the same placement written in another order", distinct_reordered),
    ("rule-premise discharged by the wrong theorem (tampered proof)", premise_wrong_theorem),
    ("distinct: a mark and its unfolding are the same placement",
     appended('neg.distinct.unfold', [], not_(eq(A('eq'), unfold_mark('eq'))),
              [step('1', 'distinct', {'A': A('eq'), 'B': unfold_mark('eq')})],
              'REJECTED', 'distinct: the placements are equal')),
    ("distinct: control, two different marks",
     appended('pos.distinct', [], not_(eq(A('eq'), A('not'))),
              [step('1', 'distinct', {'A': A('eq'), 'B': A('not')})], 'ok', '')),
    ("distinct needs ground placements",
     appended('neg.distinct.var', [], not_(eq(V('X'), A('eq'))),
              [step('1', 'distinct', {'A': V('X'), 'B': A('eq')})], 'REJECTED', 'distinct needs ground placements')),
    ("generalization: control", GENERAL),
    ("fresh variable in another value of the step", FRESH_IN_VALUE),
    ("a context value with a hole beyond its arity",
     appended('neg.context.holes', [], all_(eq(H(0), H(0))),
              [step('1', 'eq.refl', {'A': V('Y')}),
               step('2', 'all.intro', {'P': eq(H(1), H(0)), 'X': V('Y')}, ['1'])],
              'REJECTED', 'context P may bind only its own holes')),
    ("fresh variable in an extra hypothesis line",
     petal_case('neg.fresh.extra', 'Y', 'neg.fresh.extra.step', 'REJECTED', 'fresh Y occurs in an extra hypothesis')),
    ("extra hypothesis line without the fresh variable: control",
     petal_case('pos.fresh.extra', 'W', 'pos.fresh.extra.step', 'ok', '')),
    ("rule-premise discharged by a rule with fresh variables",
     appended('neg.premise.fresh', [or_(V('A'), V('B'))], V('C'),
              [step('1', 'or.elim', {'A': V('A'), 'B': V('B'), 'C': V('C')}, ['h1', 'all.intro', 'all.intro'])],
              'REJECTED', 'all.intro has fresh variables')),
    ("a theorem with a rule-premise hypothesis",
     appended('neg.theorem.premise', [{'rule_premise': {'hyps': [V('A')], 'concl': V('B')}}], imp(V('A'), V('B')),
              [step('1', 'ded', {'A': V('A'), 'B': V('B')}, ['h1'])],
              'REJECTED', "a theorem's hypotheses are statements")),
    ("a rule variable left unassigned",
     appended('neg.missing', [], imp(A('a'), imp(A('b'), A('a'))),
              [step('1', 'ax1', {'A': A('a')})], 'REJECTED', 'missing B')),
    ("a line that is not the hypothesis",
     appended('neg.hyp', [A('a')], A('b'),
              [step('1', 'mp', {'A': A('a'), 'B': A('b')}, ['h1', 'h1'])], 'REJECTED', 'line h1 is not hypothesis 2 of mp')),
    ("the last line is not the statement",
     appended('neg.last', [], imp(A('a'), A('a')),
              [step('1', 'ax1', {'A': A('a'), 'B': A('b')})], 'REJECTED', 'the last line is not the statement')),
    ("a value with a loose hole",
     appended('neg.loose', [], eq(A('a'), A('a')),
              [step('1', 'eq.refl', {'A': H(0)})], 'REJECTED', 'A has a loose hole')),
    ("a term variable given a merge: (()*) has no petals, so not(eq((), ())) would follow",
     appended('neg.term.merge', [], not_(eq(P(), P())),
              [step('1', 'petal.not.home', {'X': U(P()), 'Xs': []})], 'REJECTED', 'X must be one term')),
    ("a term variable given a spread: not(eq((Ys...), ())) is false for Ys empty",
     appended('neg.term.spread', [], not_(eq(P(S('Ys')), P())),
              [step('1', 'petal.not.home', {'X': S('Ys'), 'Xs': []})], 'REJECTED', 'X must be one term')),
    ("a term variable given a role mark",
     appended('neg.term.role', [], eq(A('#1'), A('#1')),
              [step('1', 'eq.refl', {'A': A('#1')})], 'REJECTED', 'A cannot be a role mark')),
    ("disjoint pairs removed from a proof that needs them (tampered proof)", dv_proof_dropped),
    ("a theorem claiming fewer disjoint pairs than its proof (tampered statement)", dv_statement_dropped),
    ("a disjoint pair whose values share a variable",
     appended('neg.dv.shared', [app('wff', V('X')), app('setvar', V('X'))], app('wi', V('X'), app('wal', V('X'), V('X'))),
              [step('1', 'mm.ax_5', {'Ph': V('X'), 'Sx': V('X')}, ['h1', 'h2'])],
              'REJECTED', 'mm.ax_5 needs Ph and Sx disjoint; both hold X', needs=['mm.ax_5'])),
    ("a rule-premise discharged by a theorem whose disjoint pair is not declared",
     ded_by_ax5('neg.dv.discharge', None, 'REJECTED', 'mm.ax_5 needs Ph and Sx declared disjoint')),
    ("the same with the pair declared: control", ded_by_ax5('pos.dv.discharge', [['Ph', 'Sx']], 'ok', '')),
]


def build():
    if not os.path.exists(BIN) or any(os.path.getmtime(s) > os.path.getmtime(BIN) for s in SOURCES):
        print(f"building {BIN}")
        subprocess.run(['swiftc', '-O', '-o', BIN] + SOURCES, check=True)


def run(ex, tmp):
    path = os.path.join(tmp, 'case.json')
    with open(path, 'w') as f:
        json.dump(ex, f)
    p = subprocess.run([BIN, path], capture_output=True, text=True)
    return p.returncode, p.stdout


def verdict_of(out, name):
    """('ok' | 'REJECTED' | None, the message) for theorem `name` in n1check's output."""
    lines = out.splitlines()
    for i, line in enumerate(lines):
        if line.startswith(f"  ok        {name}  ("):
            return 'ok', ''
        if line.startswith(f"  REJECTED  {name}: "):
            msg = [line]
            for more in lines[i + 1:]:
                if more.startswith('  ok ') or more.startswith('  REJECTED ') or more.startswith('axioms trusted'):
                    break
                msg.append(more)
            return 'REJECTED', '\n'.join(msg)
    return None, ''


def main(argv):
    build()
    with tempfile.TemporaryDirectory() as tmp:
        if argv:
            export = argv[0]
        else:
            export = os.path.join(tmp, 'export.json')
            subprocess.run([sys.executable, '-B', os.path.join(os.path.dirname(HERE), 'n.py'), 'export', export], check=True)
        with open(export) as f:
            base = json.load(f)
        code, out = run(base, tmp)
        total = sum(1 for r in base['rules'] if r['layer'] == 'theorem')
        good = code == 0 and out.count('\n  ok        ') + out.startswith('  ok') == total
        print(f"{'PASS' if good else 'FAIL'}  the untampered export: exit {code}, {total} theorems")
        failures = 0 if good else 1
        skipped = 0
        for title, case in CASES:
            ex = copy.deepcopy(base)
            got_case = case(ex)
            if got_case is None:
                skipped += 1
                print(f"SKIP  {title}: the export lacks what it needs")
                continue
            target, want, reason = got_case
            order = [r['name'] for r in ex['rules'] if r['layer'] == 'theorem']
            code, out = run(ex, tmp)
            got, msg = verdict_of(out, target)
            before = order[:order.index(target)]
            clean_before = all(verdict_of(out, n)[0] == 'ok' for n in before)
            if want == 'ok':
                ok = got == 'ok' and code == 0
            else:
                ok = got == 'REJECTED' and reason in msg and code == 1 and clean_before
            failures += not ok
            print(f"{'PASS' if ok else 'FAIL'}  {title}: {target} {got or 'missing'}"
                  + (f"  [{msg.split(': ', 1)[1].splitlines()[0]}]" if got == 'REJECTED' else ''))
            if not ok:
                print(f"      expected {want}" + (f" with '{reason}'" if reason else '') + f", exit {code}")
                if got == 'REJECTED':
                    print('      ' + msg.replace('\n', '\n      '))
        ran = len(CASES) + 1 - skipped
        print(f"{ran - failures} of {ran} cases as expected" + (f" ({skipped} skipped)" if skipped else ''))
        return 0 if failures == 0 else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
