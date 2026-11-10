# 037 — Exact counts up to a cutoff (Codex's test)

Every count below keeps the same p and the same cutoff N. Script:
[counts.py](counts.py).

1. **One gear.** #{n ≤ N : p | n} = ⌊N/p⌋. The error against N/p is below 1.
2. **Two gears** (3 and 5). Each of the four classes (both, 3 only, 5 only,
   neither) is within 1 of its expected count, for every N < 3000.
3. **k gears.** Count the numbers up to N that avoid the first k gears, and
   take the largest error over N ≤ 10⁵:

   | k | full turn | largest error | trivial bound 2^k |
   | --- | --- | --- | --- |
   | 2 | 6 | 0.67 | 4 |
   | 4 | 210 | 1.51 | 16 |
   | 6 | 30030 | 3.55 | 64 |
   | 8 | 9699690 | 8.65 | 256 |
   | 10 | 6.5·10⁹ | 18.47 | 1024 |
   | 12 | 7.4·10¹² | 32.33 | 4096 |

   The error grows, but much more slowly than 2^k, even once the full turn is
   far larger than N. Most of the per-class errors cancel. The trivial bound
   does not explain that cancellation.

4. **Gears up to √N.** The numbers that avoid every gear up to √N are exactly 1
   and the primes in (√N, N]. The product of single-gear factors predicts
   N·Π(1 − 1/p):

   | N | actual | gear product | ratio |
   | --- | --- | --- | --- |
   | 10⁴ | 1205 | 1203 | 1.0015 |
   | 10⁵ | 9528 | 9652 | 0.9872 |
   | 10⁶ | 78331 | 80965 | 0.9675 |

   The ratio tends to e^γ/2 ≈ 0.8905 (Mertens' product theorem together with
   the prime number theorem).

## What the tests show

- With few gears, the counts are exact up to 1 per class. That is native in N
  (the Chinese remainder theorem).
- With many gears, the errors partly cancel. That is a real effect, and it is
  smaller than the trivial bound.
- With gears up to √N, the one-gear-at-a-time prediction is **wrong by a
  constant factor**: gears are not independent at the cutoff. Any law that
  works below a full turn has to produce this correction. The naive
  independence heuristic in 032 cannot be extended to this scale.
- The correction factor contains e^γ: Euler's constant arises from the same
  gear products as the e-equation.

## Where the prediction goes wrong ([overflow.py](overflow.py))

The gear product secretly sums over every combination of gears up to √N,
including combinations whose combined size exceeds N. Those cannot fit inside
the cutoff. Splitting the gap:

| N | actual | prediction | gap | overflowing combinations | rounding inside N |
| --- | --- | --- | --- | --- | --- |
| 10⁴ | 1205 | 1203.2 | −1.8 | +53.2 | −55.0 |
| 10⁵ | 9528 | 9651.9 | +123.9 | +531.7 | −407.7 |
| 10⁶ | 78331 | 80965.3 | +2634.3 | +5283.7 | −2649.5 |

- The prediction still counts gear combinations bigger than N. Their full
  turns do not fit, but they keep their weight. They carry the gap, and the
  rounding inside N cancels part of it.
- These overflowing combinations are made only of small gears (smooth
  numbers). Standard math understands their counts (the Dickman and Buchstab
  functions), and that is where e^γ/2 comes from. So this part of the wall is
  classically explained.
- For RH's arrows, the same split leaves a signed sum over combinations just
  above N. Its signs are the arrows again, and that part is not explained.

## Status

Finite Python records with classical asymptotic interpretations. The signed
cutoff estimate needed for
