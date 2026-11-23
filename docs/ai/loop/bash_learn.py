#!/usr/bin/env python3
"""The bash baby: N1 learns the algebra of an operation from running it.

    python3 -B loop/bash_learn.py OUT_DIR

1. Run bash for every input on a clock of size m: (a + b) mod m and (a * b) mod m.
2. Hardcode each observation as a fact (layer import: taken from outside, from bash).
3. Try candidate laws (commutative, associative, identity, absorbing, distributive, m-fold sum is home, ...).
   A law that holds on every observation gets an N1 proof: each case from the observed facts, then one
   induction per variable over the clock's elements. N1's kernel checks every proof.
"""
import itertools, os, subprocess, sys
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FTN = os.environ.get('FTN') or os.path.join(os.path.dirname(ROOT), 'N')  # fundamental-theory-of-n checkout
assert os.path.isdir(os.path.join(FTN, 'src', 'lang')), f'set FTN to the fundamental-theory-of-n checkout (tried {FTN})'
LANG = os.path.join(FTN, 'src', 'lang')
out = sys.argv[1]
os.makedirs(out, exist_ok=True)

def observe(m):
    script = f'for a in $(seq 0 {m - 1}); do for b in $(seq 0 {m - 1}); do echo "$a $b $(( (a + b) % {m} )) $(( (a * b) % {m} ))"; done; done'
    rows = subprocess.run(['bash', '-c', script], capture_output=True, text=True, check=True).stdout.split('\n')
    add, mul = {}, {}
    for row in rows:
        if row.strip():
            a, b, s, p = map(int, row.split())
            add[a, b], mul[a, b] = s, p
    return {'add': add, 'mul': mul}

def module(m, tables):
    A, M = f'add{m}', f'mul{m}'
    name = {'add': A, 'mul': M}
    E = [f'e{i}' for i in range(m)]
    lines = [f"-- The bash baby on the {m}-clock: bash computed every (a + b) mod {m} and (a * b) mod {m};",
             "-- each observation is a fact (layer import), and the laws below are proved from them by N1's kernel.",
             f"module bash_clock{m}", "uses placement",
             f"mark el{m} " + ' '.join(E), f"function {A} {M}"]
    for i in range(m):
        lines.append(f"rule el{m}.e{i} (library): |- el{m}(e{i})")
    lines.append(f"inductive el{m} by " + ', '.join(f'el{m}.e{i}' for i in range(m)))
    for op in ('add', 'mul'):
        for (a, b), c in sorted(tables[op].items()):
            lines.append(f"rule obs.{name[op]}.e{a}.e{b} (import): |- eq({name[op]}(e{a}, e{b}), e{c})")
    lines.append('')
    return lines, name

def ev(t, tables):                      # value of a ground term on the clock
    if isinstance(t, int): return t
    op, x, y = t
    return tables[op][ev(x, tables), ev(y, tables)]

def show_t(t, name):
    return f'e{t}' if isinstance(t, int) else f'{name[t[0]]}({show_t(t[1], name)}, {show_t(t[2], name)})'

def subst_t(t, env):
    if isinstance(t, str): return env[t]
    if isinstance(t, int): return t
    return (t[0], subst_t(t[1], env), subst_t(t[2], env))

def normalize(lhs, tables, name, steps, tag):
    """Lines proving eq(lhs, value): rewrite the innermost operation with its observed fact, repeatedly."""
    L = show_t(lhs, name)
    cur_lab = f'{tag}r'; steps.append(f"  {cur_lab}: eq.refl {{A := {L}}}")
    t = lhs; k = 0
    def innermost(t, path=()):
        if isinstance(t, int): return None
        for i in (1, 2):
            p = innermost(t[i], path + (i,))
            if p is not None: return p
        return path
    def replace(t, path, val):
        if not path: return val
        lst = list(t); lst[path[0]] = replace(t[path[0]], path[1:], val); return tuple(lst)
    def get(t, path):
        return t if not path else get(t[path[0]], path[1:])
    while not isinstance(t, int):
        path = innermost(t); node = get(t, path)
        v = tables[node[0]][node[1], node[2]]
        k += 1
        o = f'{tag}o{k}'; steps.append(f"  {o}: obs.{name[node[0]]}.e{node[1]}.e{node[2]}")
        hole = replace(t, path, 'HOLE')
        P = show_t_h(hole, name)
        new = replace(t, path, v)
        s = f'{tag}s{k}'
        steps.append(f"  {s}: eq.subst {{A := {show_t(node, name)}; B := e{v}; P := eq({L}, {P})}} ({o}, {cur_lab})")
        t, cur_lab = new, s
    return cur_lab, t

def show_t_h(t, name):
    if t == 'HOLE': return '_0'
    if isinstance(t, int): return f'e{t}'
    return f'{name[t[0]]}({show_t_h(t[1], name)}, {show_t_h(t[2], name)})'

def prove_law(law, lhs, rhs, vars_, m, tables, name, lines):
    """Base case for every assignment, then one induction per variable (innermost first)."""
    el = f'el{m}'
    for vals in itertools.product(range(m), repeat=len(vars_)):
        env = dict(zip(vars_, vals))
        L, R = subst_t(lhs, env), subst_t(rhs, env)
        steps = []
        a, v1 = normalize(L, tables, name, steps, 'a')
        b, v2 = normalize(R, tables, name, steps, 'b')
        assert v1 == v2
        steps.append(f"  j1: eq.symm {{A := {show_t(R, name)}; B := e{v2}}} ({b})")
        steps.append(f"  j2: eq.trans {{A := {show_t(L, name)}; B := e{v1}; C := {show_t(R, name)}}} ({a}, j1)")
        lines += [f"theorem {law}.{'.'.join(f'e{x}' for x in vals)}: |- eq({show_t(L, name)}, {show_t(R, name)})",
                  "proof"] + steps + ["qed", ""]
    def show_v(t, fixed):          # term with fixed vars as elements, the rest as N1 variables
        if isinstance(t, str): return f'e{fixed[t]}' if t in fixed else t
        if isinstance(t, int): return f'e{t}'
        return f'{name[t[0]]}({show_v(t[1], fixed)}, {show_v(t[2], fixed)})'
    for depth in range(len(vars_) - 1, -1, -1):            # induct on vars_[depth], earlier ones fixed
        for prefix in itertools.product(range(m), repeat=depth):
            fixed = dict(zip(vars_, prefix))
            v = vars_[depth]; rest = vars_[depth + 1:]
            hyps = [f'{el}({x})' for x in (v,) + tuple(rest)]
            P = f'eq({show_v(lhs, fixed)}, {show_v(rhs, fixed)})'
            Ind = P.replace(f'({v},', '(_0,').replace(f' {v})', ' _0)').replace(f'({v})', '(_0)')
            cases = []
            for i in range(m):
                nm = f"{law}.{'.'.join(f'e{x}' for x in prefix + (i,))}"
                cases.append(nm + (f"[{', '.join(f'h{j + 2}' for j in range(len(rest)))}]" if rest else ''))
            head = f"{law}" + ('.' + '.'.join(f'e{x}' for x in prefix) if prefix else '')
            lines += [f"theorem {head}: {', '.join(hyps)} |- {P}", "proof",
                      f"  c1: {el}.induct {{Ind := {Ind}; Z1 := {v}}} (h1, {', '.join(cases)})", "qed", ""]

def candidates(m, tables):
    x, y, z = 'X', 'Y', 'Z'
    laws = []
    for op in ('add', 'mul'):
        laws.append((f'{op}.comm', (op, x, y), (op, y, x), [x, y]))
        laws.append((f'{op}.assoc', (op, (op, x, y), z), (op, x, (op, y, z)), [x, y, z]))
        for e in range(m):
            laws.append((f'{op}.identity.e{e}', (op, x, e), x, [x]))
            laws.append((f'{op}.absorbs.e{e}', (op, x, e), e, [x]))
        laws.append((f'{op}.idempotent', (op, x, x), x, [x]))
    laws.append(('distrib', ('mul', x, ('add', y, z)), ('add', ('mul', x, y), ('mul', x, z)), [x, y, z]))
    t = x
    for _ in range(m - 1): t = ('add', x, t)
    laws.append((f'sum{m}.is.home', t, 0, [x]))                # x + x + ... (m times) = 0: the clock comes home
    return laws

def holds(lhs, rhs, vars_, m, tables):
    return all(ev(subst_t(lhs, dict(zip(vars_, vals))), tables) == ev(subst_t(rhs, dict(zip(vars_, vals))), tables)
               for vals in itertools.product(range(m), repeat=len(vars_)))

report = []
for m in (2, 3, 5, 6):
    tables = observe(m)
    lines, name = module(m, tables)
    learned, rejected = [], []
    for law, lhs, rhs, vs in candidates(m, tables):
        if holds(lhs, rhs, vs, m, tables):
            prove_law(f'{law}', lhs, rhs, vs, m, tables, name, lines); learned.append(law)
        else:
            rejected.append(law)
    path = os.path.join(out, f'bash_clock{m}.n')
    open(path, 'w').write('\n'.join(lines) + '\n')
    chk = subprocess.run([sys.executable, '-B', 'n1.py', 'check', f'bash_clock{m}'], cwd=LANG,
                         env={**os.environ, 'N1_PATH': os.path.abspath(out)}, capture_output=True, text=True)
    status = (chk.stdout.strip().splitlines() or chk.stderr.strip().splitlines() or ['?'])[-1]
    report.append((m, learned, rejected, status))
    print(f"{m}-clock: bash observed {2 * m * m} facts (e.g. 2 + 2 = {tables['add'].get((2, 2), '-')}); "
          f"learned {len(learned)} laws: {', '.join(learned)}", flush=True)
    print(f"   kernel: {status}", flush=True)
