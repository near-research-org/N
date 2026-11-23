# 054 — Asymmetric pairing (Codex's suggestion)

The one-sided kernel only needs an injection from positive (even-direction) words into
negative ones that misses few positive words. Unmatched negatives are free. A useful
rule must leave positive words that can be described without knowing L(N); the dream
is that they are near-see-through.

## Rules tested ([pairing.py](pairing.py), [scarce_first.py](scarce_first.py))

Each move flips direction: remove the largest glyph, remove the smallest, add ◆, or
take the nearest free negative word within chain distance h. The rules are greedy,
taking the first free target in a fixed order.

| rule | N = 10⁴ | 10⁵ | 10⁶ |
| --- | --- | --- | --- |
| toggles only | 16.2·√N | 52.3·√N | — |
| toggles, then chain h = 8 | 2.4·√N | 8.4·√N | — |
| large-glyph words first, chain h = 16 | 3.5·√N | 12.3·√N | 40.3·√N |

## Result: negative

- **Leftovers grow linearly in N** for every local rule. The ratio to √N grows by
  about √10 per decade.
- **They are not see-through.** Their share falls toward 0 (0.5% at 10⁶).
- **Chain reach helps only like 1/√h.** That is the random-walk size of local
  imbalance, the same law the tuples agent found. Reaching √N would need h ≈ N, which
  is the walk itself.

## The structure behind it: fiber bias

The multiples of a glyph P form a copy of the words up to N/P with every direction
flipped. The walk leans negative at every scale (the see-through bias, about
−0.69·√(N/P), 046), so each P-fiber carries about 0.69·√(N/P) more positive words than
negative ones. For P > √N that sums to roughly N/log N excess positive words, which
toggles cannot place. They must cross fibers by chain steps, and local chain steps
only cancel like a random walk.

The see-through bias that makes the global walk lean safely negative is exactly what
creates local surpluses of positive words in every large-glyph fiber.

## Where it stops

A global maximum matching does reach the floor with chain steps h ≤ 5 up to 10⁷
(050-swarm/tuples). So good injections exist, but they are found by global search,
and certifying one (a Hall condition) contains RH as its largest case. No local rule
with describable leftovers was found. The pairing road closes unless a rule uses
global structure, such as periodicity across many glyphs at once.

## Status

Finite matching experiments. No local or global rule with a proved uniform
square-root-scale leftover bound was found.
