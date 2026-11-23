# 075 — The birth rule: one rule of space that makes +1, merging and primes

Pedro, 2026-11-04: the missing piece is N's inference rules (the space layer of
[N.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/docs/N.md)). Use the newest N, 𝒩 and its placement, and write those rules with
what physics has taught us. This is a first candidate.

## The rule (candidate rule of space)

Ingredients taken from the physics: sequential time, everything updates at once
(instantaneous), spins, and births.

> **Time is ticks.** At every tick, every center advances one click, all at once. A center born at
> tick b comes home every b ticks, and deeper every b², b³, … ticks.
>
> **Where nothing comes home, a center is born.** At a tick where no center comes home, a new
> center is born at that tick. It is drawn around the flower of the number of births so far.
>
> **The flower of a tick** is the merge of the drawings of the centers that come home at it,
> counted with depth.

Nothing else is assumed: no numbers, no primes, no multiplication.

## What it makes

**R1 (`birth.py`).** The flower the rule produces at tick n equals n's 066 flower (Matula–Göbel),
built independently by factoring, for all 20,000 ticks checked. For example, tick 12 is
`((())()())`, tick 13 is `(((())()))` and tick 30 is `(((()))(())())`.

**N proof sketch.** By induction on ticks:
- **A tick where nothing comes home is not a joint homecoming of earlier centers,** so it is a new
  center: a prime.
- **A center born at b comes home exactly at multiples of b.** This is the period law: counting
  clicks.
- **The flower of a tick lists its home centers with depth,** which is factorization; placement is
  unordered, with multiplicity.
- **A birth is drawn around the flower of the birth count.** That is Matula–Göbel's wrap: the k-th
  prime is a new center around flower k.

So in this space:
- **+1 is a tick;**
- **merging is a joint homecoming:** the tick of a merge is the product of the ticks, by the
  period law;
- **a new center around is a birth.**

**The agreeing line (066) is no longer a named rule. It is what the birth rule draws.** Its
uniqueness is already in Lean (`agreeing_line_unique`). Proposal for the checker (067): replace
the named hole "agreeing line" with this rule.

**The one interaction is a birth.** Whether a birth happens at a tick depends on every center at
once. In the physics reading, it is a global, instantaneous coupling among spins, and it is the
only thing that couples them.

## RH in this space

- **The arrow of a tick** is the product of the flips of the centers that come home (027 rule 5).
  That is λ; the class arrow is μ.
- **The walk** is the tally of arrows over the first N ticks. RH: the walk is ≲ N^(½).

**R2 (`birth.py`, N = 10⁶).** Take only the centers born up to y, and tally the product of their
flips over the first N ticks:

| y | log₁₀ of the joint period | (tally − independent expectation)/√N |
| --- | --- | --- |
| 2 to 17 | ≤ 5.7 | between −0.08 and +0.05 |
| 19, 23 | 7.0, 8.3 | +0.20, +0.22 |
| 101 | 38 | +3.8 |
| 1,009 | 418 | −24.3 |
| 100,003 | 43,298 | +41.0 |
| 300,007 | 129,880 | +64.8 |
| **all centers** | | **−0.53** (walk = −530) |

What the table shows:
- **Finite-depth center states are independent over their complete joint period.** This is the
  Chinese remainder theorem. The table's logged product of primes is only the first-depth
  period: the λ record includes deeper returns and is not periodic with that product.
  A depth-K truncation for p has period p^K; its local mean tends to (p−1)/(p+1).
  The limiting independent expectation in the table is a comparison, not an exact
  initial-window identity.
- **Partial collections are far out of balance.** The first N ticks see only an exponentially
  small piece of the joint period. Partial collections deviate by up to 65 √N.
- **At this cutoff the complete collection balances much better.** With every center born by
  tick N included, the tally is back to 0.53 √N. This record does not prove such balance for
  arbitrary cutoffs, or exclude every useful partial collection.

**The balance RH asks for must handle a growing collection.** A fixed finite collection has a
positive long-run mean, so it cannot supply the full square-root bound as N grows. The record
does not exclude methods using a carefully chosen cutoff together with the correction from
later centers. The analogy with the pull of all particles remains a physics interpretation.
- **Known as** the parity problem of sieve theory (Selberg). Partial sieving cannot tell λ = +1
  from λ = −1.
- **A constraint on a particular proof strategy.** Bounding each intermediate tally separately
  loses the later cancellations visible here. An argument adding centers one at a time is
  still possible if it keeps the signed correction terms; 078 gives their exact identity.

## The bridge this points to

**In physics,** the pull of the whole infinite universe is undefined until a rule says how the
complete sum is taken (Seeliger; physics O4). For a prime universe, bridge 004 found that the
natural rule is ζ's.

**Here,** the walk balances only for the complete collection of centers.

**The guess:** the rule for summing the whole universe's pull and the reason the complete
collection of centers balances are the same rule of space. That is the next thread.

## Stuck

- **A rule about the whole placement at once.** "All centers born by tick N, together" is the
  object that balances. N1 needs a rule about it, not about centers one by one.
- **Available:** exact complete-cycle averages for finite-depth states (the period law).
  **Recorded:** large initial-window discrepancies for some partial collections (R2).
  **Open:** the required bound for the full walk, which is RH.

## Later record: births against independent centers (Mertens)

- **The record.** Near tick n, births happen less often than independent centers would predict.
  Independence predicts Π_{p≤√n}(1 − 1/p). The measured ratio is 0.930, 0.892 and 0.894 at
  n = 10⁴, 10⁶ and 10⁸, against e^γ/2 = 0.8905 (Mertens' third theorem).
- **What it means.** The centers are measurably not independent within the window: births are
  rarer, by a fixed factor. This is known, and it is the same window effect as R2.

## Status

N/prose birth construction and finite records R1/R2, with the later Mertens
comparison above. [078](../078-birth-certificate/README.md) subsequently
certified births, home depths and generated drawings in Lean. Those generation
theorems do not prove a uniform walk bound; the full cancellation claim remains open.
