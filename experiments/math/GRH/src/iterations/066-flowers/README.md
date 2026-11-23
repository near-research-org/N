# 066 — Flowers: arithmetic already lives in N

[N](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/docs/N.md) has only 𝒩, at the center, with what is around it, and centers around
centers. Call one such shape a **flower**. Nothing in a flower is ordered or labeled.

## Flowers are the counting numbers

The bracket text form of N1 writes a center as `( … )`, with its contents around it in any order.

| flower | count |
| --- | --- |
| `()` | 1, a lone center: 𝒩 as its own isomorph |
| `(())` | 2 |
| `((()))` | 3 |
| `(()())` | 4 |
| `(((())))` | 5 |
| `((())())` | 6 |
| `((()()))` | 7 |
| `(()()())` | 8 |

Every flower is exactly one count, and every count is exactly one flower. This is a known
bijection (Matula 1968, Göbel 1980) between unordered unlabeled rooted trees and the positive
integers. `flowers.py` builds it and reads it back for 1–16.

## What N gives for free

- **Merging two flowers at their center is multiplication.** 6 and 10 merge into 60; 7 and 7 into
  49. Composition is a single act, as N says.
- **A new center around a flower is the prime it indexes.** Around 1 is 2, around 2 is 3, around
  3 is 5, around 4 is 7, around 10 is 29. Primes are not axioms: a prime is a flower with exactly
  one thing around its center.
- **The FTM is the shape itself.** A flower's center has its prime factors around it, each
  written as the flower of its index. Nothing has to be proved to factor; it is read off.

## What N does not give for free: the next one

| n | flower | n + 1 | flower |
| --- | --- | --- | --- |
| 7 | `((()()))` | 8 | `(()()())` |
| 8 | `(()()())` | 9 | `((())(()))` |
| 15 | `(((()))(()))` | 16 | `(()()()())` |
| 16 | `(()()()())` | 17 | `(((()())))` |

One more gives an unrelated flower. Multiplication and primes are moves on flowers, while +1 is
not. This is 040's split in its purest form: composition is native, the chain is not, and
distributivity is the only bridge. RH asks how the next one threads through the flowers, for
example how often the center has an even number of things around it (direction) along the chain.

## Only 𝒩: two orders on the same flowers

The bracket form uses one symbol only: every flower is 𝒩 arranged with more 𝒩. So each flower
can be read two ways:

- **how many 𝒩 it uses** (its size), which is N's own order;
- **its place on the chain** (its count).

### Sizes, in N's own order (`two_orders.py`, exact)

- **The size is an integer logarithm.** Merging adds sizes (less the shared center), and a center
  around a flower adds one. So size − 1 is completely additive, like log. But it is not monotone:
  the first break is 15 (six 𝒩) against 16 (five). Compare 057: log is the only additive
  monotone. Size has the additivity and lacks the monotonicity.
- **Along the chain, the mean size of the first x flowers is about 1.3·log x** (1.448 at 10², 1.301
  at 2·10⁶, slowly falling). So size classes are like digits: blocks of the chain that grow
  exponentially.
- **Flowers per size:** 1, 1, 2, 4, 9, 20, 48, 115, … (rooted trees). In N's order everything is
  exactly computable.

### The arrow in each order

The arrow is whether the center has an even or odd number of things around it, which is λ.

| order | the arrow walk |
| --- | --- |
| N's own: by size | **no balance at all.** Each size class leans ↺ by a fixed share. Size 25: −299,687,241 out of 2,067,174,645 flowers, −14.5%. Exact, from x·Π_m (1 + x^m)^(−a_m). |
| the chain | balances to the square scale: this is RH |

So the balance RH asks for is not in the flowers, and not in N's own order. It is a property of
the chain's order alone.

### The arrow of growth, and the chain as one line through it

- **N's own arrow is growth by one 𝒩.** Put one more lone 𝒩 around any center. This is a
  relation between flowers, with nothing borrowed: the "arrow that is there", as in category
  theory, where the flowers are the objects and growth steps are the arrows.
- **The chain respects it (N proof).**
  - Growing at the center merges in a lone 𝒩, which is ×2: later.
  - Growing inside a petal makes that petal later. A center around a later flower is a later
    prime, so the whole flower is later.
  - Record (`growth.py`): no growth step moves a flower earlier, for every flower up to 3000. For
    example, 6 grows to 9, 10, 12 or 14.
- **So the chain is one way of laying all flowers in a single line that never runs against
  growth** (a linear extension).
  - Ordering by size is another such line, and its arrow walk leans 14.5%.
  - Beurling systems (050) are others, where RH-type balance can fail.

**RH, in N:** among all the lines through the flowers that never run against growth, the chain is
one along which the center's parity balances to the square scale. The question N now asks is
what singles the chain out among those lines. Within N, the only candidate is the joining law
(distributivity), which is not a move on flowers.

## What singles out the chain: the one line where counting and composition agree

Lay all flowers in a line. Each flower gets a **place**: how many flowers come before it, plus one.

**Theorem (N proof).** Exactly one line has both of these properties, and it is the chain.
1. **The place of a merge is the grid of the places.** Merging F and G at the center lands at
   place(F) × place(G). Counting and composition agree.
2. **A center around keeps the order.** If F comes before G, then (F) comes before (G).

**Proof.**
- By 1, places multiply under merging, so place is a multiplicative bijection from flowers to the
  counting numbers. The merge-irreducible flowers are the one-petal flowers (F). They must land
  exactly on the irreducible places, the primes.
- Places increase along the line, so the j-th one-petal flower lands on the j-th prime.
- By 2, the j-th one-petal flower is (G) for the j-th flower G overall.
- So place((G)) = the place(G)-th prime, and place of a merge is the product. That is Matula's
  numbering, which is the chain.

The size order fails 1. Beurling systems fail it too: their sizes multiply, but their places do
not.

**Lean** ([AgreeingLine.lean](AgreeingLine.lean), `./build.sh AgreeingLine.lean`, standard
axioms only). Flowers are any commutative monoid M where every element is the merge of exactly
one multiset of one-petal flowers c y.
- `agreeing_line`: on a line pos : M ≃* ℕ+ that keeps the order under c, place(c x) is the
  (place x)-th prime.
- `agreeing_line_unique`: there is at most one such line.

That the chain is such a line, which is existence, is Matula's numbering together with unique
factorization. It is not formalized here.

**RH, sharpened.** Along the unique line where counting and composition agree, the parity of
the center balances to the square scale. The chain is not an extra ingredient. It is where the
two readings of 𝒩 meet, which is distributivity, stated inside N.

**What is still open.** The agreeing line is a global fixed point: one more along it is never a
local change of the flower. So its parity cannot be read off flower by flower.

**The one rule of placement used here:** every 𝒩 except the first sits around exactly one other,
so flowers are trees. Without that rule, placement gives general graphs, which are more than
arithmetic. That is open.

## Status

N/prose arguments and finite Matula–Göbel records are retained.
`AgreeingLine.lean` historically checks the characterization and uniqueness
of a line under its explicit monoid, factorization and order assumptions.
The birth construction is certified in [078](../078-birth-certificate/README.md);
full equivalence on arbitrary unordered shapes and parity cancellation remain separate.
No RH bound is proved.
