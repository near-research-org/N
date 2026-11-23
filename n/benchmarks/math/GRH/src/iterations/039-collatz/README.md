# 039 — Collatz in N

**Problem.** If N is even, halve it. If N is odd, replace it with 3N + 1. The
conjecture: every N reaches 1.

**The two steps in N:**
- odd step: `→N→N→N→1` (3N + 1, pure clicks);
- even step: `↻τN↺1τ2` (N/2, pure spins).

**Collatz words** ([words.py](words.py)). With T(n) = n/2 or (3n+1)/2, the
first k moves form a two-letter word.

> positions on `↻kτ2` (mod 2^k) ≅ words of length k

The correspondence is one-to-one, and numbers in the same position share the
word. Checked for k = 1…16. This is Terras's 1976 theorem.

**What it gives.** A word with a odd steps out of k multiplies by about
3^a/2^k. Most words have about k/2 odd steps, so the share of positions that
fall tends to 100% as k grows (Terras).

**Where it stalls.** At every depth there is a bad word: the all-odd word, at
position 2^k − 1, rises for k steps. Following a bad word forever means
sitting at an infinite position on `τ2`, and one exists: −1, which T maps to
itself. Collatz says no ordinary positive number ever sits on such a path. The
full turn of positions is exact; a single number is the open part. That is
the same wall as in 031–037.

## Status

Finite Collatz-word records. Same-residue determination was later certified
in [043](../043-collatz-positions/README.md); termination of every orbit remains open.
