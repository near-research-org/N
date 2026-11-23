# 034 — A matching that works exactly

**Inside each number.** Take a non-square n. Some gear appears an odd number of
times in its word. Toggling one copy of that gear pairs every divisor of n with
another divisor of the opposite arrow. For example, the divisors of 12 pair as
(1, 3), (2, 6), (4, 12). Checked for every non-square up to 3000.

For a square, every gear appears an even number of times, so one divisor stays
unpaired. The squares are the see-through numbers (030).

**Summed up to N.** Each number contributes 0, or 1 if it is a square. So

  Σ_{d ≤ N} walk(N/d) = number of squares up to N = ⌊√N⌋.

Checked exactly for N = 10, 100, …, 10⁶: 3, 10, 31, 100, 316, 1000. (This is
the classical identity Σ_{d|n} λ(d) = 1 if n is a square, 0 otherwise.)

**What it gives.** The √N in RH is exactly the squares: the only cards the
matching cannot pair. The walk is also recursive:

  walk(N) = ⌊√N⌋ − Σ_{d ≥ 2} walk(N/d).

**Where it stops.** RH says walk(N) itself stays within about √N. The matching
gives that only for the folded total. Showing that the other terms
Σ_{d ≥ 2} walk(N/d) do not add up beyond √N is the open part.

## Status

N/prose divisor pairing and finite checks. The exact universal folded
identity was later certified in [041](../041-glyph-bridge/SquaresUnmatched.lean).
It does not bound the unfolded walk.
