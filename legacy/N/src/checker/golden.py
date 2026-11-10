#!/usr/bin/env python3
"""The golden gate: every kernel-checked proof must get the same verdict from the Python kernel and
from the Bend checker (src/checker/check.bend); and corrupted proofs must be rejected by both.

    python3 -B src/checker/golden.py [--negatives N] [--no-build]

Writes src/checker/out/golden.terms, src/checker/out/negatives.terms and src/checker/out/report.json.
"""
import json
import os
import random
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'out')
BEND = os.path.expanduser('~/.bend/bin/bend')
sys.path.insert(0, HERE)
sys.setrecursionlimit(100000)
import shim                        # noqa: E402
from kernel import Rejected       # noqa: E402


def build():
    os.makedirs(os.path.join(HERE, 'build'), exist_ok=True)
    exe = os.path.join(HERE, 'build', 'check')
    r = subprocess.run([BEND, os.path.join(HERE, 'check.bend'), '-o', exe], capture_output=True, text=True)
    if r.returncode != 0 or not os.path.exists(exe):
        sys.exit('bend build failed:\n' + r.stdout + r.stderr)
    return exe


def run_bend(exe, path, mode=None):
    cmd = [exe, path] + ([mode] if mode else [])
    t0 = time.perf_counter()
    r = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.perf_counter() - t0
    if r.returncode != 0:
        sys.exit(f'bend run failed ({r.returncode}):\n{r.stdout[-2000:]}{r.stderr[-2000:]}')
    lines = r.stdout.strip().splitlines()
    return lines[0] if lines and not lines[0].startswith('work') else '', dt


def encode(jobs):
    enc = shim.Enc(shim.Names())
    order = []
    for j in jobs:
        enc.reset()
        for k, x in j['events']:
            if k == 'rule':
                enc.rule(x)
            else:
                enc.thm(x)
                order.append((j['name'], x))
    return enc, order


# ---------------- negatives: corrupt a recorded proof, ask both kernels

def corrupt(thm, kind, rng):
    """Return (steps, concl) of a corrupted copy, or None if this kind does not apply."""
    steps = [list(s) for s in thm['steps']]
    concl = thm['concl']
    rules = shim.rules_at(thm)
    if kind == 'citation':                     # cite another rule (same premise count when possible)
        cands = [i for i, s in enumerate(steps) if s[1] in rules]
        if not cands:
            return None
        i = rng.choice(cands)
        want = len(rules[steps[i][1]].hyps)
        names = [n for n, r in rules.items() if n != steps[i][1] and len(r.hyps) == want] or \
                [n for n in rules if n != steps[i][1]]
        steps[i][1] = rng.choice(names)
    elif kind == 'substitution':               # change one variable's value
        cands = [(i, v) for i, s in enumerate(steps) for v, val in s[2].items() if not isinstance(val, list)]
        if not cands:
            return None
        i, v = rng.choice(cands)
        sub = dict(steps[i][2])
        sub[v] = ('P', (sub[v],))              # wrap it in one more placement
        steps[i][2] = sub
    elif kind == 'order':                      # swap a step with the next one, which cites it
        cands = [i for i in range(len(steps) - 1)
                 if any((r == steps[i][0]) or (isinstance(r, tuple) and steps[i][0] in r[1]) for r in steps[i + 1][3])]
        if not cands:
            return None
        i = rng.choice(cands)
        steps[i], steps[i + 1] = steps[i + 1], steps[i]
    elif kind == 'conclusion':                 # alter the statement
        concl = ('P', (concl, ('P', ())))
    elif kind == 'reference':                  # cite a different line as a premise
        cands = [i for i, s in enumerate(steps) if any(not isinstance(r, tuple) for r in s[3])]
        labels = [s[0] for s in steps] + [f"h{k+1}" for k in range(len(thm['hyps']))]
        if not cands or len(labels) < 2:
            return None
        i = rng.choice(cands)
        refs = list(steps[i][3])
        j = rng.choice([k for k, r in enumerate(refs) if not isinstance(r, tuple)])
        others = [l for l in labels if l != refs[j]]
        refs[j] = rng.choice(others)
        steps[i][3] = refs
    return [tuple(s) for s in steps], concl


def py_verdict(thm, steps, concl):
    try:
        shim.admit(thm['name'], thm['hyps'], concl, steps, shim.rules_at(thm), thm['dv'])
        return True
    except Rejected:
        return False
    except (KeyError, TypeError, AttributeError, IndexError) as e:   # the kernel crashed: not a verdict
        return f'crash: {type(e).__name__}'


def negatives(jobs, n, seed=1):
    rng = random.Random(seed)
    pool = [(j, x) for j in jobs for k, x in j['events'] if k == 'thm' and x['ok'] and len(x['steps']) >= 2]
    rng.shuffle(pool)
    kinds = ['citation', 'substitution', 'order', 'conclusion', 'reference']
    out = []
    for idx, (j, thm) in enumerate(pool):
        if len(out) >= n:
            break
        kind = kinds[len(out) % len(kinds)]
        got = corrupt(thm, kind, rng)
        if got is None:
            continue
        steps, concl = got
        out.append(dict(job=j['name'], thm=thm, kind=kind, steps=steps, concl=concl,
                        py=py_verdict(thm, steps, concl)))
    return out


def encode_negatives(negs):
    """Each negative case runs in its own context: the rules the theorem saw, then the corrupted theorem."""
    enc = shim.Enc(shim.Names())
    for c in negs:
        enc.reset()
        for r in shim.rules_at(c['thm']).values():
            enc.rule(r)
        enc.thm(c['thm'], steps=c['steps'], concl=c['concl'])
    return enc


def main(argv):
    nneg = int(argv[argv.index('--negatives') + 1]) if '--negatives' in argv else 40
    os.makedirs(OUT, exist_ok=True)
    t0 = time.time()
    jobs = shim.lib_job() + shim.bank_jobs() + shim.round_jobs()
    collect = time.time() - t0
    enc, order = encode(jobs)
    gpath = os.path.join(OUT, 'golden.terms')
    nwords = shim.write_stream(gpath, enc)
    exe = os.path.join(HERE, 'build', 'check') if '--no-build' in argv else build()

    verdicts, t_full = run_bend(exe, gpath)
    _, t_dec = run_bend(exe, gpath, 'decode')
    py = [x['ok'] for _, x in order]
    bend = [c == '1' for c in verdicts]
    same = sum(1 for a, b in zip(py, bend) if a == b) if len(bend) == len(py) else 0
    diverge = [(order[i][0], order[i][1]['name'], py[i], bend[i]) for i in range(min(len(py), len(bend))) if py[i] != bend[i]]
    py_secs = sum(x['secs'] for _, x in order)

    per = {}
    for (jname, x), b in zip(order, bend):
        p = per.setdefault(jname, [0, 0, 0])
        p[0] += 1
        p[1] += x['ok']
        p[2] += (x['ok'] == b)

    # Python again, warm and outside the loader: the same admit() over the same inputs
    py_re = 0.0
    for _, x in order:
        rules = shim.rules_at(x)
        t1 = time.perf_counter()
        try:
            shim.ORIG_CHECK(x['name'], x['hyps'], x['concl'], x['steps'], rules, x['dv'])
        except Rejected:
            pass
        py_re += time.perf_counter() - t1

    negs = negatives(jobs, nneg)
    npath = os.path.join(OUT, 'negatives.terms')
    shim.write_stream(npath, encode_negatives(negs))
    nv, _ = run_bend(exe, npath)
    neg_rows = []
    for c, v in zip(negs, nv):
        neg_rows.append(dict(job=c['job'], theorem=c['thm']['name'], corruption=c['kind'],
                             python=c['py'], bend=(v == '1')))
    neg_same = sum(1 for r in neg_rows if r['python'] == r['bend'])
    neg_both_reject = sum(1 for r in neg_rows if r['python'] is False and r['bend'] is False)

    proved_files = [(j['name'], f) for j in jobs for f in j.get('files', [])]
    report = dict(
        theorems=len(py), python_accepts=sum(py), bend_accepts=sum(bend), identical=same,
        bend_verdicts_returned=len(bend), divergences=diverge[:50],
        steps=sum(len(x['steps']) for _, x in order),
        jobs=[dict(job=k, theorems=v[0], python_ok=v[1], identical=v[2]) for k, v in per.items()],
        load_failures={j['name']: j['failed'] for j in jobs if j['failed']},
        proved_files=dict(total=len(proved_files), loaded=sum(1 for _, (t, ok) in proved_files if ok)),
        negatives=dict(cases=len(neg_rows), identical=neg_same, both_reject=neg_both_reject, rows=neg_rows),
        timing=dict(python_kernel_secs=py_secs, python_recheck_secs=py_re,
                    ratio_recheck_over_bend=py_re / max(1e-9, t_full - t_dec), bend_full_secs=t_full, bend_decode_only_secs=t_dec,
                    bend_check_secs=t_full - t_dec, ratio_python_over_bend=py_secs / max(1e-9, t_full - t_dec),
                    stream_words=nwords, collect_secs=collect),
    )
    json.dump(report, open(os.path.join(OUT, 'report.json'), 'w'), indent=1, default=str)
    print(json.dumps({k: v for k, v in report.items() if k not in ('jobs', 'negatives')}, indent=1, default=str))
    print('negatives', {k: v for k, v in report['negatives'].items() if k != 'rows'})
    for r in neg_rows:
        if r['python'] != r['bend'] or r['python'] is not False:
            print('  negative', r)
    return 0 if (same == len(py) and neg_same == len(neg_rows)) else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
