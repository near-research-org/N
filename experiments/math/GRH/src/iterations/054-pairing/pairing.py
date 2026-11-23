"""Asymmetric pairing: inject positive (even-direction) words into negative ones by local
moves, and study the positive words left unmatched.

One-sided RH needs #unmatched positives ≪ N^(1/2+ε) for a rule whose leftovers can be
described without knowing L(N). Dream: leftovers ⊆ near-see-through words.

Moves (each flips direction, so it always lands on a negative word):
  down-big   W ↦ W / (largest glyph)       (remove the largest glyph)
  down-small W ↦ W / (smallest glyph)
  up-◆       W ↦ 2W            (if ≤ N)
  chain      W ↦ nearest free negative word within distance h (chain steps)
Rules try moves in a fixed order and take the first free target."""
import sys
import numpy as np

def sieve(N):
    spf = np.zeros(N + 1, dtype=np.int64)
    for p in range(2, int(N ** 0.5) + 1):
        if spf[p] == 0:
            idx = np.arange(p * p, N + 1, p)
            m = spf[idx] == 0
            spf[idx[m]] = p
    r = np.arange(N + 1)
    spf[spf == 0] = r[spf == 0]
    lam = np.ones(N + 1, dtype=np.int8); lam[0] = 0
    lpf = np.ones(N + 1, dtype=np.int64)
    core = np.ones(N + 1, dtype=np.int64)      # squarefree part (class)
    for n in range(2, N + 1):
        p = spf[n]; q = n // p
        lam[n] = -lam[q]
        lpf[n] = max(p, lpf[q])
        core[n] = core[q] // p if core[q] % p == 0 else core[q] * p
    return spf, lpf, lam, core

def run(N, order, h, data):
    spf, lpf, lam, core = data
    used = np.zeros(N + 1, dtype=bool)
    left = []
    for W in range(1, N + 1):
        if lam[W] != 1:
            continue
        target = 0
        for mv in order:
            if mv == "down-big" and W > 1:
                t = W // lpf[W]
                if not used[t]: target = t
            elif mv == "down-small" and W > 1:
                t = W // spf[W]
                if not used[t]: target = t
            elif mv == "up" and 2 * W <= N:
                t = 2 * W
                if not used[t]: target = t
            elif mv == "chain":
                for j in range(1, h + 1):
                    for t in (W - j, W + j):
                        if 1 <= t <= N and lam[t] == -1 and not used[t]:
                            target = t; break
                    if target: break
            if target:
                break
        if target:
            used[target] = True
        else:
            left.append(W)
    return np.array(left, dtype=np.int64)

def describe(N, left, data):
    spf, lpf, lam, core = data
    L = int(lam[1:N + 1].sum())
    n = len(left)
    if n == 0:
        return f"N={N:>8} L={L:>6} unmatched=0"
    sq = int(np.sum(core[left] == 1))
    small = int(np.sum(core[left] <= 6))
    big = int(np.sum(lpf[left] > np.sqrt(N)))
    return (f"N={N:>8} L={L:>6} unmatched={n:>7} ({n/np.sqrt(N):6.2f}·√N)  "
            f"see-through {sq/n:5.1%}  class≤6 {small/n:5.1%}  has glyph>√N {big/n:5.1%}")

if __name__ == "__main__":
    Ns = [int(x) for x in sys.argv[1:]] or [10**4, 10**5, 10**6]
    rules = {
        "toggles only (down-big, down-small, up)": (["down-big", "down-small", "up"], 0),
        "toggles, then chain h=2": (["down-big", "down-small", "up", "chain"], 2),
        "toggles, then chain h=8": (["down-big", "down-small", "up", "chain"], 8),
        "chain h=2, then toggles": (["chain", "down-big", "down-small", "up"], 2),
        "up-◆ first, then down, then chain h=4": (["up", "down-big", "down-small", "chain"], 4),
    }
    for N in Ns:
        data = sieve(N)
        print(f"--- N = {N}")
        for name, (order, h) in rules.items():
            left = run(N, order, h, data)
            print(f"  {name:42s} " + describe(N, left, data))
