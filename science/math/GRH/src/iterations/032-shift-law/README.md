# 032 — The shift law: how the arrow changes under →1

## The law (exact)

- N's word is the gears on which N sits at **home**.
- N + 1's word is the gears on which N sits **one click before home** (`←1`).

They are the same gears read at two positions. On one gear, the two positions
exclude each other, which is why N and N + 1 never share a gear (027). Gears
turn independently (Chinese remainder theorem).

## Finite gears: checked exactly

Count each gear up to three passes (p, p², p³), and average (arrow of N) ×
(arrow of N + 1) over one full period of the gears used:

| gears | exact average | product of the single-gear factors |
| --- | --- | --- |
| 2 | −1/2 | −1/2 |
| 2, 3 | 1/54 | 1/54 |
| 2, 3, 5 | 41/6750 | 41/6750 |

The average is exactly the product of the single-gear factors, so the gears
act independently. For large p each factor is about 1 − 4/p, so the product
goes to 0 as gears are added:

| gears up to | product |
| --- | --- |
| 13 | 0.0014 |
| 97 | 0.0002 |
| 997 | 0.00004 |
| 9973 | 0.00001 |

This holds only for finitely many gears, averaged over their full period. It
does not show that the arrows of N and N + 1 are unrelated on average up to a
cutoff N. That would need the two limits (more gears, and an initial interval
instead of a full period) to be exchanged, and that exchange is not proved
(Codex review, 2026-11-03).

## Where it stops

The average above runs over a full period of the gears, which is the product of
their sizes and far larger than N. The true question averages only up to N.
That cutoff stops a full period from fitting, and it is the same "all gears at
once" wall seen in RH, Artin and Goldbach (031).

In standard terms this is Chowla's conjecture: the sum of λ(n)λ(n+1) up to x is
small compared with x. Tao (2016) proved the logarithmically averaged version.

**Update (047).** The OpenAI library proves it with a log saving,
Σ λ(n)λ(n+1) ≪ x/(log x)^c. It is wired into N as `shift_law` in
[047 Unconditional.lean](../047-walk-to-rh/Unconditional.lean), with standard
axioms only. The shift law holds on average; the cutoff wall for the full walk
(RH) remains.

## One gear at a time, for each problem

The law gives each problem an exact prediction, built as a product of
single-gear factors over a full turn:

| problem | product of gear factors | against the data |
| --- | --- | --- |
| RH walk | arrows average to 0 | each factor is exact; the cutoff is the gap |
| Artin | Artin's constant Π(1 − 1/(p(p−1))) = 0.374 | 0.3743 of primes up to 2·10⁶ (026) |
| Goldbach | the Hardy–Littlewood factor Π(p−1)/(p−2) over gears of N | 127/144, 905/948, 810/834, 1417/1456 at 10⁴, 30030, 10⁵, 2·10⁵ |
| Collatz | the first k steps depend only on N's position on `τ2→k` | share of odd positions forced to drop: 0.69, 0.75, 0.79, 0.82 at k = 5, 10, 15, 20, rising towards 1 (Terras) |

Each classical prediction is the one-gear-at-a-time law. Each stall is the same:
moving from a full turn of the gears to a cutoff at N.

## Status

Finite-period records and classical interpretations. Passing from complete
periods to the required cutoffs is not proved here. The later imported
ordinary two-point shift law is in [047](../047-walk-to-rh/README.md).
