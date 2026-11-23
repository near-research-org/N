"""Handedness by composition (Pedro, 2026-11-05): the first spin is left or right; spins of one hand compose
in step (strength ~ N), so the leading hand pulls harder on each new birth. Births pick a hand with
probability ~ strength^q. q = 1: the pull is just proportional; q > 1: the leader's edge grows.
Run many universes of 20000 births, each starting with ONE left spin; record the final left share.
"""
import numpy as np
rng = np.random.default_rng(0)
def universe(q, births=20000):
    L, R = 1, 0
    for _ in range(births):
        pl = L**q/(L**q + R**q) if R else (1.0 if q > 1 else L/(L + 1))
        if rng.random() < pl: L += 1
        else: R += 1
    return L/(L + R)
for q in (1.0, 1.5, 2.0):
    sh = np.array([universe(q) for _ in range(300)])
    print(f"q = {q}: final left share  mean {sh.mean():.2f}, spread {sh.std():.2f};  fully one hand (>99%) in {np.mean((sh > .99) | (sh < .01))*100:.0f}% of universes;"
          f" the first spin's hand wins in {np.mean(sh > 0.5)*100:.0f}%")
