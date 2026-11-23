#!/usr/bin/env python3
"""Watch N1's auto prover (tactics/prove.py) work on one target: every goal it opens and whether it closed.
    python3 -B loop/watch_prover.py MODULE TARGET"""
import os, sys
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FTN = os.environ.get('FTN') or os.path.join(os.path.dirname(ROOT), 'N')  # fundamental-theory-of-n checkout
assert os.path.isdir(os.path.join(FTN, 'src', 'lang')), f'set FTN to the fundamental-theory-of-n checkout (tried {FTN})'
LANG = os.path.join(FTN, 'src', 'lang')
sys.path[:0] = [LANG, os.path.join(LANG, 'tactics')]
from kernel import show, unapp
from n import World
import prove as pv
mod, target = sys.argv[1], sys.argv[2]
w = World(quiet=True); w.load(mod)
st = next(s for n, (m, s) in w.targets.items() if n.endswith(target))
hyps = []
while True:
    u = unapp(st) if st[0] == 'P' else None
    if u and u[0] == 'imp' and len(u[1]) == 2: hyps.append(u[1][0]); st = u[1][1]
    else: break
depth = [0]
orig = pv.Prover.prove
def traced(self, name, hs, goal, d=None):
    pad = '  ' * depth[0]
    print(f"{pad}goal {name}: {', '.join(show(h)[:60] for h in hs)} |- {show(goal)[:150]}", flush=True)
    depth[0] += 1
    r = orig(self, name, hs, goal, d)
    depth[0] -= 1
    print(f"{pad}  -> {'PROVED' if r else 'not closed'}", flush=True)
    return r
pv.Prover.prove = traced
print(f"N1 prover on {target}: {len(w.rules)} facts loaded", flush=True)
r = pv.Prover(w).prove(target, hyps, st)
print('RESULT:', 'PROVED, kernel-checked' if r else 'OPEN: no move closed it', flush=True)
