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

| Repeated field size p | Exceptional q for the two-cover test |
| --- | --- |
| 2 | 2 |
| 3 | 2, 3, 5, 7, 11 |
| 5 | 2, 3, 5, 7, 11, 13, 17, 19, 23 |
| 7 | 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43 |
| 11 | 2, 3, 5, 7, 11 |
| 13 | 2, 3, 5 |
| 17 | 2, 3 |
| 19 | 2 |

## A second check of the cutoff and the exceptional pairs

Counting all ring elements, then removing the units and the zero tuple, gives M = p²q − (p−1)²(q−1) − 1 = (2p−1)q + p(p−2). The two cover sizes in field coordinates are s = 2p + q − 3 and t = p² − 1, so k = min(s,t) − 1 < p².

For p ≥ 96, the identity 2M − ps = (3p−2)q − p > 0 gives M > pk/2. Also p/2 > 8 log(2p) throughout this range. At p = 96 this follows from 192 < (5/2)⁶ < exp(6), and the difference p/2 − 8 log(2p) has positive derivative for p ≥ 96. Thus M > 4k log(4k).

For p < 96 and q ≥ 48p, the direct count gives M ≥ pq ≥ 48p². Since 2p < 192 < exp(6), we again have 4 log(4k) < 8 log(2p) < 48. This covers the second infinite range, leaving only p < 96 and q < 48p.

The [second implementation](constructions/audit_triple_fields.py) enumerates these 6,834 ordered prime pairs by trial division. It counts interval primes by subtracting the number at most floor(M/2) from the number at most M. Its list of failures matches the original implementation pair for pair, as recorded above.

For each of the 40 pairs, it reserves the same singleton labels and checks the existence of a completion by Hall's marriage theorem. Treat the empty slots in the three pair blocks as one side of a bipartite graph, with remaining labels on the other. For each of the seven nonempty choices of blocks, the union of their usable labels contains at least as many elements as their total slot count. These seven inequalities suffice because slots in the same block have identical neighbors. Hall's theorem fills all slots, and the two sides have equal size, so every remaining label is used exactly once.

```sh
python3 constructions/audit_triple_fields.py
```

Both implementations use exact integer arithmetic. The proof has a second derivation and computational cross-check. External peer review and full Lean kernel formalization remain outstanding.

## A cutoff using the existing kernel-checked prime estimates

The earlier 4.4 development supplies [logarithmic_capacity](lean/GeneralBounds.lean) and [interval_prime_count_log_lower](lean/IntervalBound.lean). Their combination gives a route to a formal proof of the infinite range here. The specialization below is an ordinary mathematical argument awaiting kernel replay.

Put n = ⌊M/2⌋. It suffices to find a real r ≥ 128 such that k ≤ r² and rk ≤ 2n, with n ≥ 8192 and k ≥ 1. The first estimate gives 12k log(2n) < 2n log 4. The second gives n log 4 / 6 < π((n,2n]) log(2n), where π((n,2n]) counts the primes in that interval. Dividing by the positive log(2n) gives more than k primes there. Every integer in (n,2n] exceeds M/2, even when M is odd.

* For p ≥ 256 and q < p, take r = p/2. We have k < 3p ≤ r². The identity 2M − ps = (3p−2)q − p ≥ 2 gives rk ≤ M−1 ≤ 2n.
* For p ≥ 256 and q ≥ p, take r = p. We have k < p² and M−1 − p(s−1) = (p−1)q − p² + 2p − 1 ≥ p−1. Again rk ≤ 2n. In both cases p(p−2) alone exceeds 16384.
* For p < 256 and q ≥ max(8192,256p), take r = 256. We have k < p² ≤ r² and M ≥ pq ≥ 256p². Then M−1 ≥ rk, and M ≥ 16384.

The remaining region has 171,151 ordered prime pairs. The exact sieve finds 171,111 interval covers and the same 40 exceptional labelings. From this package, run `python3 constructions/triple_fields.py --kernel-cutoff` to reproduce the larger calculation.
