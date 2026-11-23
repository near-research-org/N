"""Thin wrapper over loop/check.py's pieces (unmodified): timed, isolated attempts.
The Prover's theorems pass through kernel.check_theorem before they are returned."""
import os, signal, sys, time, json
N = '/Users/pedroantoniovillanuevajuarez/Developer/Near/N'
sys.path.insert(0, os.path.join(N, 'loop'))
import check                       # noqa: E402  (unmodified harness: split, World, Prover)
from check import split, Prover, World   # noqa: E402

class Timeout(Exception): pass

def world(cand, module):
    w = World(quiet=True, roots=[cand]); w.load(module); return w

def targets(w, module):
    return [(n, st) for n, (m, st) in w.targets.items() if m == module]

def attempt(w, name, statement, seconds, keep=False):
    """Returns (texts or None, elapsed). keep=False restores the rule table (no in-run banking)."""
    hyps, goal = split(statement)
    snap = dict(w.rules)
    def alarm(*_): raise Timeout()
    old = signal.signal(signal.SIGALRM, alarm)
    signal.setitimer(signal.ITIMER_REAL, seconds)
    t0 = time.time(); texts = None
    try:
        p = Prover(w)
        texts = p.texts if p.prove(name + '.byn1', hyps, goal) else None
    except Timeout:
        texts = None
    except Exception:
        texts = None
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old)
    dt = time.time() - t0
    if not keep or texts is None:
        w.rules.clear(); w.rules.update(snap)
    return texts, dt
