# 030 — Seeing the arrow with pairs

Sieves see which gears are in a word (full cycles, rule 5). They are provably
blind to the arrow that comes out (rule 8): this is Selberg's parity problem.
This note tests whether pairs, read as "for any …, there is …", can see the
arrow.

## Squares are see-through (rule 9)

`↻2τN` spins N's train twice. Every flip happens twice, so the turn
comes out unflipped. So the arrow of d·N·N is the arrow of d, whatever N is.

## Pairs make neighbours

A Pell equation links d·x² and e·y² so that they differ by 1. Their arrows are
fixed by d and e alone, and Pell equations have infinitely many solutions.

| pair | neighbours (first cases) | arrows |
| --- | --- | --- |
| x² − 2y² = 1 | (8, 9), (288, 289), (9800, 9801), … | ← → |
| x² − 2y² = −1 | (1, 2), (49, 50), (1681, 1682), … | → ← |
| x² − 6y² = 1 | (24, 25), (2400, 2401), (235224, 235225), … | → → |
| 2x² − 3y² = −1 | (2, 3), (242, 243), (23762, 23763), … | ← ← |

All four arrow patterns for neighbours occur infinitely often, and each is
forced by a pair, not found by searching. These are known elementary results;
the N view is the reason they work: squares are transparent to the arrow.

## Where it stops

This fixes arrows only on very thin sets: squares times a constant, linked by
Pell equations. RH needs the arrows of all numbers to balance. Thin sets are
the reason the method works, and the reason it does not reach RH. Breaking
parity on a dense set is still the open problem.

## Status

Classical Pell-based N/prose constructions on thin sets; no local Lean
certificate. A dense-set or full-walk cancellation estimate remains open.
