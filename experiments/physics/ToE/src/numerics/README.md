# Numerics

## 001 — Prime sticks against quantum spin (`prime_sticks.py`, output `prime_sticks.txt`)

One stick per prime p: length p^(−1/2), turning at speed log p. These are the Euler factors of ζ
on the critical line. The combined stick is read against heads at angle θ, and the share of
heads is the share of time spent nearer heads. Time is equidistributed because the log p are
independent over ℚ, which is unique factorization. The target is quantum spin's cos²(θ/2), and
each model is fitted at its best stick angle α.

| model | max error against cos²(θ/2) |
| --- | --- |
| one stick on a circle (the single cone) | 0.114 |
| sum of prime sticks, 1 / 3 / 10 / 46 / 303 primes | 0.103 / 0.040 / 0.035 / 0.034 / 0.034 |
| ratio of two prime-stick sums over disjoint primes, 10 / 46 / 303 primes | 0.009 / 0.005 / 0.004 |

- **The sum stalls at 3.4%.** By Bohr–Jessen, a sum of independent spinning sticks becomes
  Gaussian, and its tails are too thin.
- **The ratio converges toward an exact match.** Its limit is the Student t distribution with 2
  degrees of freedom. That distribution reproduces cos²(θ/2) exactly, at cot α = √2, so
  α = arctan(1/√2) = 35.26°. This angle is the complement of 54.74° = arccos(1/√3), the cone
  angle of spin-½ in the textbook vector model. Both come from √2 and √3. The relation is
  unexplained and may be a coincidence.

**Limits.**
- **Single-spin statistics alone do not defy any no-go theorem:** a hidden-variable model can
  reproduce them (Bell, 1966). The real test is two linked spins: correlation −cos(a − b), and
  CHSH reaching 2√2. That needs influence that does not travel, which is the instantaneous force
  (held point 2 of the forces draft).
- **The reading rule is a choice:** normalization by the root mean square, and a ratio of sums
  over disjoint primes.

## 002 — All the primes, and why ½ (`all_primes.py`, `sigma_sweep.py`)

**All the primes** (`all_primes.txt`; noise floor 0.07–0.12%):

| version | 303 primes | 2,262 primes | 9,592 primes |
| --- | --- | --- | --- |
| ratio of sums | 0.37% | 0.30% | 0.32% |
| ratio of Euler products | 44.6% | 43.2% | 42.4% |

- **Sum, not product.** The spins combine additively: as the logarithm of the Euler product, not
  as the product.
- **Numerically the sum stalls near 0.3%.** Its deviation from the limit shrinks roughly like
  1/log log P, far too slowly for any computation to show.
- **In the limit of all primes it is exact (proof sketch).**
  1. The log p are independent over ℚ (unique factorization), so in time the sticks act as
     independent uniform phases (Kronecker–Weyl, Bohr–Jessen).
  2. Σ 1/p diverges, so each normalized sum is asymptotically Gaussian (Lindeberg central limit
     theorem), and the magnitude of the complex one is Rayleigh.
  3. Disjoint primes give independent sums, so the ratio tends to Student t with 2 degrees of
     freedom.
  4. That distribution gives cos²(θ/2) exactly at cot α = √2.

**Why ½** (`sigma_sweep.txt`, 2,262 primes). Stick length p^(−σ):

| σ | 0.50 | 0.60 | 0.75 | 1.00 |
| --- | --- | --- | --- | --- |
| max error | 0.30% | 0.69% | 1.53% | 3.33% |

For σ > ½ the spread Σ p^(−2σ) stays finite, so the sums never become Gaussian and the error
cannot vanish. For σ ≤ ½ it diverges and the limit is exact. So the exact quantum single-spin
law appears exactly from the critical line leftward, with ½ as the boundary. This concerns the
distribution of the sticks, not the zeros of ζ: it is a boundary shared with RH, not RH.

## 003: where the ½ comes from (`spin-force/half.py`, `half.txt`)

**Setup.** A point moves with velocity v. Keep only the turning (divergence-free) part of that
motion. It spreads over all of space as (2/3)v at the point plus (3n(n·v) − v)/(4πy³) at
distance y. Sum its 1/distance pull over infinite space (Gauss quadrature, split at y = r), and
divide by the plain 1/r pull.

| direction | ratio | prediction |
| --- | --- | --- |
| across the motion | 0.500000 | ½ |
| along the motion | 1.000000 | 1 |

Stable from 100 to 400 nodes. So the turning part pulls as ½(v + n(n·v))/r: the frame-dragging
term with its ½, from geometry alone. This is Darwin's identity, checked numerically; the
reading as an instantaneous spin force is Pedro's.
