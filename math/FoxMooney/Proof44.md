# Fox–Mooney Conjecture 4.4: proof and formalization

**Status: proved in Lean for all primes p and q.** The final declaration is
`PrimeSquare.General.fox_mooney_conjecture_4_4` in `FoxMooney.lean`; its only
axioms are `propext`, `Classical.choice`, and `Quot.sound`.

Sections 1–5 give a shorter auxiliary argument using Sondow's published bound
and exact external certificates. The final section describes the fully
kernel-checked Lean route: it proves its own prime-interval bound, covers a
larger finite remainder, and assumes neither Sondow's theorem nor Python output.

**Claim.** For all primes p and q, the zero-divisor graph of
Z/pZ × Z/q²Z admits a prime labeling.

Sources:

- [Fox–Mooney, Conjecture 4.4](https://combinatorialpress.com/cn-articles/volume-236/on-prime-labelings-of-zero-divisor-graphs/).
- [Sondow, Ramanujan Primes and Bertrand's Postulate](https://arxiv.org/abs/0907.5232),
  American Mathematical Monthly 116 (2009), 630–635; revised preprint v2.
  For every integer k ≥ 1, the kth Ramanujan prime satisfies
  `R_k < 4 k log(4k)`. Its defining property is that every real x ≥ R_k
  has at least k primes in the interval `(x/2, x]`.

## 1. Exact graph

Only nonzero zero-divisors are vertices. Adjacency means **distinct** vertices
whose product is zero; a self-square of zero is not a loop.

Partition the vertices into:

| Block | Elements | Size |
| --- | --- | --- |
| A0 | (0,b), with q not dividing b | q(q−1) |
| A1 | (0,b), with b a nonzero multiple of q modulo q² | q−1 |
| B0 | (a,0), with a nonzero modulo p | p−1 |
| B1 | (a,b), with a nonzero and b a nonzero multiple of q | (p−1)(q−1) |

All edges are exactly A0–B0, A1–B0, A1–B1, and the edges between distinct
vertices of A1. The first coordinate is a field, so there are no edges
between two B vertices. This description remains valid when p = q.

There are

    M = q(p+q−1)−1

vertices. A prime labeling uses exactly the integers 1 through M.

## 2. Two vertex covers

Both `A0 ∪ A1` and `A1 ∪ B0` are vertex covers. Their sizes are q²−1 and
p+q−2. Put

    k = min(q²−2, p+q−3).

The smaller cover has k+1 vertices. If there are k primes in `(M/2,M]`,
label that cover by 1 and those primes, in any order. Assign the remaining
labels arbitrarily to the other vertices. A prime r > M/2 is coprime to
every other label in 1..M, since its only positive multiple in that interval
is r itself. Thus every edge has coprime labels.

By Sondow's bound, this construction works whenever

    M ≥ 4k log(4k).

## 3. Every q ≥ 37

We have `k ≥ 1`, `k < q²`, and

    M − qk ≥ 2q−1 > 0.

For x ≥ 37, the function `f(x) = x − 4 log(4x²)` has derivative
`1 − 8/x > 0`. Also `f(37) > 0`. The latter uses this exact rational
certificate, rather than a decimal approximation:

    sum from j=0 through 9 of (37/4)^j / j!
      = 548824974777001 / 95126814720
      > 5476 = 4·37².

The positive Taylor series gives `exp(37/4) > 5476`, hence
`4 log(4·37²) < 37`. Therefore for all q ≥ 37,

    4k log(4k) < 4k log(4q²) < qk < M.

This covers every p in this range of q.

## 4. Remaining q and sufficiently large p

The primes q < 37 are precisely those in the following table. Let
`K = q²−2`, `B` be its listed threshold, and `M0 = q(B+q−1)−1`.

| q | B | Taylor degree d |
| --- | --- | --- |
| 2 | 8 | 5 |
| 3 | 30 | 6 |
| 5 | 80 | 9 |
| 7 | 135 | 11 |
| 11 | 257 | 14 |
| 13 | 323 | 13 |
| 17 | 460 | 16 |
| 19 | 532 | 15 |
| 23 | 680 | 16 |
| 29 | 912 | 17 |
| 31 | 992 | 16 |

Each row has the exact rational certificate

    sum from j=0 through d of (M0/(4K))^j / j! > 4K.

It follows that `4K log(4K) < M0`. For p ≥ B, M ≥ M0, so the vertex-cover
construction using `A0 ∪ A1` works. `general.py` verifies every rational
inequality with Python's exact `Fraction` arithmetic. No floating-point
comparison is used.

## 5. The complete finite remainder

There are exactly 821 prime pairs with q in the table and p < B(q).
`general.py` constructs and checks an explicit labeling for every pair.

- 181 use the cover `A0 ∪ A1`.
- 554 use the cover `A1 ∪ B0`.
- The remaining 86 use the factor-word construction below.

For a cover certificate, the program selects the first k primes in `(M/2,M]`.
For a factor-word certificate:

1. Label A1 by 1 and the first q−2 primes in `(M/2,M]`.
2. Take the first h primes as a factor alphabet S. The 86 choices of h are
   stored explicitly in `SMOOTH_CERTIFICATES` in `general.py`; h ≤ 5.
3. Label A0 with the first q(q−1) available integers greater than 1 whose
   prime factors all belong to S.
4. Label B0 with the first p−1 available integers greater than 1 whose prime
   factors all lie outside S.
5. Assign all remaining labels to B1.

The A0–B0 edges have coprime labels because their factor words have disjoint
alphabets. All edges incident on A1 are handled by 1 and the large primes.

This includes the previously known q=2 and q=3 families; the finite verification
does not import or assume their proofs from Fox–Mooney. Exactly five exceptions
have q=3, thirteen have q=5, nineteen have q=7, twenty-five have q=11, and
twenty-four have q=13. No other q in the table needs this second construction.
The largest of these 86 graphs has 2,508 vertices, at (p,q)=(181,13).

The complete 821-pair certificate stream assigns 6,467,104 labels. Verification
checks the exact four block sizes, the permutation of 1..M, disjoint prime
supports across A0–B0 and A1–(B0∪B1), and pairwise coprimality inside A1.
These are every edge class from Section 1, including the distinctness condition
inside A1. The stream SHA-256 is

    0fa1c44e156f92fc45ee643a97ae504f36510dc4ac765069c0e6bb7ff310a2e6

## Reproduce the finite certificates

From the `constructions/` directory:

```sh
python3 -B general.py
python3 -B general.py --pair 181 13
python3 -B general.py --all-json
```

The first command verifies all 821 pairs and all rational thresholds. The second
prints the complete four label lists for a chosen finite pair. The third prints
the complete certificate stream for every finite pair, followed by the summary.
The script writes no files. The hardcoded exception data, deterministic selection
rules, and verified thresholds determine every label uniquely.

## The independent Lean route

The formal proof uses the same graph and two-cover construction, but does
not assume Sondow's theorem. `IntervalBound.lean` proves, for n ≥ 8192,

    n log(4) / 6 < #{primes in (n,2n]} log(2n).

It bounds the prime factors of the central binomial coefficient, following
the elementary proof of Bertrand's postulate. The logarithmic overhead is
bounded explicitly at 8192 and thereafter by concavity.

For q ≥ 128, put n = floor(M/2). Then n ≥ 8192, 2n ≥ qk, and k < q².
Monotonicity of log(x)/x, together with

    36 log(q) < q log(4),

gives k log(2n) < n log(4)/6. Thus the upper half of 1..M contains enough
primes for the cover. `GeneralBounds.lean` proves these inequalities.

For each prime q < 128, put K = q²−2 and choose t ≥ 14 with
6tK ≤ 2^t. `TailBounds.lean` proves that every M ≥ 2^t has at least K
upper-half primes. `FiniteBounds.lean` supplies the explicit choices of t
and the sufficient cutoff B(q) = floor((2^t+q)/q)−q+1.

There are 36,054 prime pairs below these cutoffs. `formal_cases.py` supplies
1,202 prime-interval certificates and contiguous per-q partitions of the
entire finite parameter range. They share 60,792 distinct prime witnesses.
The only prime pairs in the gaps are the same 86 factor-alphabet exceptions;
`GeneralExceptions.lean` proves all of those. `Coverage.lean` proves
that validated partitions and interval certificates give all the required
labelings. `CoverPrimes.lean` checks primality and strict ordering of every
witness; `IntervalCertificates.lean` checks every interval; `FiniteCases.lean`
checks that the intervals and exceptional pairs cover the entire finite
parameter domain. `FoxMooney.lean` combines these with both infinite ranges
and transfers the result to the actual ring graph.

All generated data is checked inside the kernel using `decide +kernel` and
proved soundness lemmas. Small chunks control memory use; their combination
is itself proved. There are no added axioms or admitted cases.

N1's prime-word viewpoint supplies the finite factor-alphabet construction.
The vertex-cover and analytic prime-count arguments are additional standard
mathematics, not a claim that the current Bend N1 executable proved them.
