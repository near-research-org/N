# A prime labeling for three fields

**Claim.** For any primes p and q, the zero-divisor graph of Fₚ × Fₚ × Fq admits a prime labeling. This is Fox–Mooney Conjecture 4.3. The argument below uses a published prime-interval inequality and a finite, reproducible integer calculation. The N scope checks a counting identity used in the inequality. [Fox and Mooney, Section 4](https://combinatorialpress.com/cn-articles/volume-236/on-prime-labelings-of-zero-divisor-graphs/) · [Sondow, Theorem 2](https://arxiv.org/abs/0907.5232)

## The covers

Write a = p − 1 and b = q − 1. Each vertex has nonzero entries in a nonempty proper subset of the three coordinates. The three singleton supports have sizes a, a, b. The supports 12, 13, 23 have sizes a², ab, ab. Two vertices are adjacent exactly when their supports are disjoint, since each coordinate ring is a field. This description also applies when p = q.

There are M = a² + 2a + (2a + 1)b vertices. The three singleton blocks form a vertex cover of size s = 2a + b because any two supports of size two intersect. The vertices with third coordinate zero form another cover of size t = a² + 2a because any two vertices outside it share coordinate 3.

Put k = min(s,t) − 1. If there are k primes in (M/2,M], label the smaller cover with 1 and k such primes. Assign the remaining labels arbitrarily. Every edge has an endpoint whose label is coprime to every other label. This reuses the cover construction in [the proof of 4.4](Proof44.md).

## A finite reduction valid for every p and q

Sondow's bound on the kth Ramanujan prime guarantees enough interval primes whenever M ≥ 4k log(4k), with natural logarithms. Here k ≥ 1.

If a ≥ 128, then M > as/2 ≥ ak/2. Indeed, 2M − as = 4a + 3ab + 2b, the identity in [TripleCoverCount.conjecture.n](native/TripleCoverCount.conjecture.n). Also k < (a + 1)². For x ≥ 128 the function x/2 − 4 log(4(x+1)²) is increasing, since its derivative is 1/2 − 8/(x+1). At 128 it is positive because 4·129² < (8/3)¹² < exp(12), giving 4 log(4·129²) < 48 < 64. Therefore M > 4k log(4k).

For a < 128 and b ≥ 64p, we have k < p² ≤ 128², so 4 log(4k) < 48 by the same exponential bound. Moreover M ≥ (2a+1)b ≥ 64(2a+1)(a+1) > 64(a²+2a) > 64k. This covers the second infinite range.

It remains to check prime pairs p ≤ 128 and q ≤ 64p. These inclusive bounds cover every pair left by the two inequalities.

## The finite certificates

The [checker](constructions/triple_fields.py) enumerates every prime in both ranges and counts primes up to M and up to floor(M/2) by the sieve of Eratosthenes. Among 14,980 pairs, 14,940 meet the cover criterion. For each of the remaining 40 it constructs a bijection and checks the gcd on every adjacent pair of labels.

For the construction, place 1 and the s−1 largest primes at most M on the singleton supports, in coordinate order. They are pairwise coprime. Each remaining label may occupy a two-coordinate block if it is coprime to all labels of the complementary singleton block. Group labels by their allowed blocks and use a flow to fill the three block capacities. Finally, independently of how the flow chose the assignment, check each block size, check that the sorted labels equal 1 through M, and check the gcd on each disjoint pair of blocks. These checks succeed for each exceptional pair. This completes the finite case and hence the claim.

From this directory, reproduce the finite proof with Python 3 and its standard library.

```sh
python3 constructions/triple_fields.py
```

| Repeated field size p | Exceptional q count |
| --- | ---: |
| 2 | 1 |
| 3 | 5 |
| 5 | 9 |
| 7 | 14 |
| 11 | 5 |
| 13 | 3 |
| 17 | 2 |
| 19 | 1 |

The graph argument and analytic reduction are written mathematics. The finite verification runs in Python. A full Lean kernel verification of Conjecture 4.3 and independent mathematical review remain outstanding.
