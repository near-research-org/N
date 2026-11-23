#!/usr/bin/env python3
"""The research loop's labeller: N1's kernel and N1's own auto prover, and nothing else.

    python3 -B loop/check.py loop/rounds/NNN-name

Each candidates/*.n module in the round holds births: definitions, rules marked as new, and targets.
- The module must load. The kernel checks every theorem in it, and every target must be well formed.
  A module that does not load is REJECTED, with the kernel's message.
- Each target is offered to N1's auto prover (tactics/prove.py) for LOOP_SECONDS seconds (default 20).
  A top-level imp(A, B) is read as hypothesis A for goal B.
  - Proved: PROVED-BY-N1, and the proof is saved as proved/<target>.n (already checked by the kernel).
  - Each target is also attacked: its free variables are set to small ticks, and the auto prover tries
    to prove the negation of each instance. A proved negation is REFUTED: a kernel-checked counterexample,
    saved as refuted/<target>.n.
  - A target that uses a symbol its module declares but no rule defines is UNDEFINED: there is nothing
    to prove or refute until the symbol has defining rules.
  - Otherwise: OPEN. Labels are not a filter: every birth reaches Pedro.
Writes LABELS.md in the round folder. Nothing here edits N1's library.
"""
import glob
import os
import shutil
import signal
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FTN = os.environ.get('FTN') or os.path.join(os.path.dirname(ROOT), 'N')  # fundamental-theory-of-n checkout
assert os.path.isdir(os.path.join(FTN, 'src', 'lang')), f'set FTN to the fundamental-theory-of-n checkout (tried {FTN})'
LANG = os.path.join(FTN, 'src', 'lang')
sys.path.insert(0, LANG)
sys.path.insert(0, os.path.join(LANG, 'tactics'))
import itertools                     # noqa: E402
import re                            # noqa: E402
from kernel import app, show, subst, unapp, variables   # noqa: E402
from n import World                 # noqa: E402
from prove import Prover             # noqa: E402

SECONDS = int(os.environ.get('LOOP_SECONDS', '20'))


class Timeout(Exception):
    pass


def world(candidates):
    roots = [candidates, os.path.join(ROOT, 'lib')]
    banks = os.path.join(os.path.dirname(os.path.abspath(candidates)), 'banks')
    if os.path.isdir(banks):
        roots.append(banks)
    try:
        return World(quiet=True, roots=roots)
    except TypeError:                 # an N1 without module roots: load from a temporary copy of the library
        tmp = tempfile.mkdtemp(prefix='n1-loop-')
        for f in glob.glob(os.path.join(LANG, 'lib', '*.n')) + glob.glob(os.path.join(ROOT, 'lib', '*.n')) + glob.glob(os.path.join(banks, '*.n')) + glob.glob(os.path.join(candidates, '*.n')):
            shutil.copy(f, tmp)
        w = World(quiet=True)
        w.lib = tmp
        return w


def split(statement):
    hyps = []
    while True:
        u = unapp(statement) if statement[0] == 'P' else None
        if u and u[0] == 'imp' and len(u[1]) == 2:
            hyps.append(u[1][0])
            statement = u[1][1]
        else:
            return hyps, statement


def attempt(w, name, statement, seconds=None):
    hyps, goal = split(statement)
    seconds = seconds or SECONDS

    def alarm(*_):
        raise Timeout()
    old = signal.signal(signal.SIGALRM, alarm)
    signal.alarm(seconds)
    try:
        p = Prover(w)
        return p.texts if p.prove(name + '.byn1', hyps, goal) else None
    except Timeout:
        return None
    except Exception:                 # the prover is untrusted; any failure just leaves the target open
        return None
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, old)


TICKS = [('P', ()), ('P', (('P', ()),)), ('P', (('P', (('P', ()),)),))]   # (), (()), ((()))


def undefined(w, module, statement):
    """Symbols the module declares that no rule or theorem concludes anything about."""
    text = open(w.library.sources[module] if hasattr(w, 'library') else os.path.join(w.lib, module + '.n')).read()
    declared = set()
    for kw in ('mark', 'function'):
        for line in re.findall(rf'^{kw}\s+(.*)$', text, re.M):
            declared |= set(line.split('--')[0].split())
    used = set(re.findall(r'([A-Za-z_][A-Za-z0-9_.]*)\(', show(statement)))
    concluded = set()
    for r in w.rules.values():
        concluded |= set(re.findall(r'([A-Za-z_][A-Za-z0-9_.]*)\(', show(r.concl)))
    return sorted((declared & used) - concluded)


def refute(w, name, statement):
    """Try to prove the negation of small instances; return (instance, proof texts) or None."""
    free = sorted(v for v, kind in variables(statement).items() if kind == 'V')[:3]
    for values in itertools.islice(itertools.product(TICKS, repeat=len(free)), 12):
        inst = subst(statement, dict(zip(free, values))) if free else statement
        texts = attempt(w, name + '.refuted', app('not', [inst]), seconds=max(2, SECONDS // 5))
        if texts:
            return inst, texts
        if not free:
            break
    return None


def label(round_dir, module):
    """Label one module's targets; run in its own process so modules cannot leak names into each other."""
    candidates = os.path.join(round_dir, 'candidates')
    rows = []
    if True:
        w = world(candidates)
        try:
            w.load(module)
        except Exception as e:        # the kernel's rejection, or a parse error
            rows.append((module, 'REJECTED', '', str(e).splitlines()[0][:200]))
            return rows
        targets = [(n, st) for n, (m, st) in w.targets.items() if m == module]
        if not targets:
            rows.append((module, 'LOADS', '', 'no targets'))
        for name, statement in targets:
            texts = attempt(w, name, statement)
            if texts:
                os.makedirs(os.path.join(round_dir, 'proved'), exist_ok=True)
                with open(os.path.join(round_dir, 'proved', name + '.n'), 'w') as f:
                    f.write('\n'.join(texts))
                rows.append((module, 'PROVED-BY-N1', name, f'proved/{name}.n'))
                continue
            missing = undefined(w, module, statement)
            if missing:
                rows.append((module, 'UNDEFINED', name, 'no defining rules: ' + ', '.join(missing)[:150]))
                continue
            try:
                found = refute(w, name, statement)
            except Exception:        # an instance the kernel cannot form is no counterexample
                found = None
            if found:
                os.makedirs(os.path.join(round_dir, 'refuted'), exist_ok=True)
                with open(os.path.join(round_dir, 'refuted', name + '.n'), 'w') as f:
                    f.write('\n'.join(found[1]))
                rows.append((module, 'REFUTED', name, 'counterexample: ' + show(found[0])[:140]))
            else:
                rows.append((module, 'OPEN', name, show(statement)[:160]))
    return rows


def main(round_dir):
    import json
    import subprocess
    rows = []
    for path in sorted(glob.glob(os.path.join(round_dir, 'candidates', '*.n'))):
        module = os.path.basename(path)[:-2]
        out = subprocess.run([sys.executable, '-B', os.path.abspath(__file__), '--one', round_dir, module],
                             capture_output=True, text=True)
        try:
            rows += [tuple(r) for r in json.loads(out.stdout.strip().splitlines()[-1])]
        except Exception:
            rows.append((module, 'REJECTED', '', (out.stderr.strip().splitlines() or ['no output'])[-1][:200]))
    with open(os.path.join(round_dir, 'LABELS.md'), 'w') as f:
        f.write(f"# Labels\n\nN1's kernel and auto prover ({SECONDS} s per target). Labels, not a filter: every birth stays with Pedro.\n\n")
        f.write('| module | status | target | note |\n| --- | --- | --- | --- |\n')
        for r in rows:
            f.write('| ' + ' | '.join(x.replace('|', '\\|') for x in r) + ' |\n')
    for r in rows:
        print(f"{r[1]:13s} {r[0]}  {r[2]}  {r[3]}")


if __name__ == '__main__':
    if sys.argv[1] == '--one':
        import json
        print(json.dumps(label(sys.argv[2], sys.argv[3])))
    else:
        sys.exit(main(sys.argv[1]))
