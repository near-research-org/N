# 026 — Artin's primitive root conjecture in N1

A quick test of what N1 shows on a problem smaller than RH.

**Conjecture (Artin, 1927).** 2 is a primitive root mod p for infinitely many
primes p. The predicted share of such primes is Artin's constant
A = Π_q (1 − 1/(q(q−1))) = 0.3739…

It is open. Hooley (1967) proved it assuming a generalized RH, and Heath-Brown
(1986) proved that at least one of 2, 3 and 5 works.

## In N1

- The nonzero residues mod p form one ring of size p − 1, with word W_{p−1}
  (carry composition).
- Choose a generator g. Then 2 is the notch log_g 2 of that ring.
- **Artin in N1:** log_g 2 is a generating notch of ring p − 1, which is
  `Generates (p−1) (log_g 2)` from Notches.lean.
- By carry composition, a notch generates exactly when its digit in every prime
  ring τq of W_{p−1} is away from home. The τq digit of log 2 is at home exactly
  when 2 is a q-th power mod p.

## Checked on the 148,932 odd primes up to 2·10⁶

| quantity | value |
| --- | --- |
| share of p where 2 generates | 0.37429 |
| average share of generating notches in ring p − 1, φ(p−1)/(p−1) | 0.37404 |
| Artin's constant A | 0.37396 |
| τq digit of log 2 at home, given q divides p − 1, for q = 2, 3, 5, 7 | 0.4994, 0.3332, 0.1994, 0.1427 (1/q: 0.5, 0.3333, 0.2, 0.1429) |

So 2 lands on a generating notch as often as a random notch does, and its
digit in each prime ring is at home with probability 1/q.

## The shape is RH's shape

- **One ring at a time is proved.** For each fixed q, the chance that the τq
  digit is at home is exactly 1/q in the limit (Chebotarev, unconditional).
- **All rings at once is the gap.** Artin needs the digits to behave
  independently across infinitely many τq simultaneously. That needs uniform
  control over all q, which is GRH.

This is the same split as the RH notch picture: exact within a ring, no known
reason across rings.

## Heath-Brown's escape, in N1

Choose primes p whose word W_{p−1} has very few rings, all of them huge
(p − 1 = 2·q·r with q and r large, by a Chen-type sieve). With only a few rings
there are only a few digits to check, so the problem across rings disappears.
That is why one of 2, 3 and 5 can be proved to work.

## Attempt: prove it with N1

Split the prime rings τq of W_{p−1} by size:

- **Small rings** (q up to a power of log p). The digit of log 2 is at home
  with chance 1/q, proved unconditionally (effective Chebotarev).
- **Large rings** (q > √p · log p). Swap viewpoints: if the digit is at home,
  the doubling orbit is shorter than √p, so p is a ring in the word of 2^m − 1
  for some m < √p. Those words have few rings, which settles this range
  unconditionally.
- **Medium rings** (everything in between). Neither tool works. Brun–Titchmarsh
  counts p with q | p − 1 but loses the extra factor 1/q, and that loss
  accumulates over all q. The classical conditional route uses GRH.

**Result:** N1 locates the gap exactly at medium rings. It does not close it.

**Hint for RH:** M(N) has the same three ranges. In the identities that split
Σμ, small factors are exact and large factors swap viewpoints (the hyperbola
trick). The hard part is the bilinear sums with factors of medium size. That is
the same medium-ring gap, and it is what the C = 1 work is up against.

**For RH this escape is not available.** M(N) adds up every n ≤ N, so there is
no freedom to keep only the short words. That difference may be the most useful
thing N1 shows here.

## Status

Classical Artin interpretation and finite numerical records. There is no local
Lean certification or proof of the missing full-family cancellation.
