"""Greedy matching, most constrained first: large-glyph positive words get first pick
of chain neighbours; then everyone else uses toggles, then chain."""
import sys
import numpy as np
from pairing import sieve, describe

def run(N, h, data, chain_first_for_big=True):
    spf, lpf, lam, core = data
    used = np.zeros(N + 1, dtype=bool)
    pos = [W for W in range(1, N + 1) if lam[W] == 1]
    root = int(np.sqrt(N))
    big = [W for W in pos if lpf[W] > root]
    rest = [W for W in pos if lpf[W] <= root]
    left = []
    def chain(W):
        for j in range(1, h + 1):
            for t in (W - j, W + j):
                if 1 <= t <= N and lam[t] == -1 and not used[t]:
                    return t
        return 0
    def toggles(W):
        for t in (W // lpf[W] if W > 1 else 0, W // spf[W] if W > 1 else 0, 2 * W if 2 * W <= N else 0):
            if t and not used[t]:
                return t
        return 0
    for W in big:
        t = (chain(W) or toggles(W)) if chain_first_for_big else (toggles(W) or chain(W))
        if t: used[t] = True
        else: left.append(W)
    for W in rest:
        t = toggles(W) or chain(W)
        if t: used[t] = True
        else: left.append(W)
    return np.array(left, dtype=np.int64)

if __name__ == "__main__":
    for N in [int(x) for x in sys.argv[1:]] or [10**4, 10**5, 10**6]:
        data = sieve(N)
        for h in (2, 4, 8, 16):
            left = run(N, h, data)
            print(f"h={h:>2}  " + describe(N, left, data))
