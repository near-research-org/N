# 078 — Certifying births; locating the scale-transfer gap

Read against [GOAL-RH](../../GOAL-RH.md), [075](../075-birth-rule/README.md)
and [076](../076-whole-universe/README.md). This step leaves the separate migration
and Claude's physics experiments untouched.

## N1 statement and proof

**Initialization is part of the rule:** tick 1 has the lone flower and no centers.
Birth testing starts at tick 2. Otherwise the first gap would create a period-1
center and prevent every later birth.

1. Before a tick, keep the centers already born. A center comes home exactly when
   its period divides the tick. This is the period rule.
2. Inductively, the old centers are exactly the earlier prime periods. At a
   composite tick, a smaller prime period comes home. At a prime tick no old
   period comes home. Therefore the gap test births exactly the prime centers.
   Primality is a proved interpretation of the process, not its definition.
3. Count a home center once for every depth at which it comes home. The resulting
   multiset is the tick's prime-factor multiset. Merging adds these depths, so
   the tick of a merge is the product of the ticks.
4. At birth number k, wrap the earlier flower at tick k. Since k is smaller than
   the birth tick, this drawing is well-founded. Induction identifies it with
   the Matula–Göbel flower from 066.

Laws used: sequential ticks, divisibility/period law, depth multiplicity,
unordered placement, and the birth rule. The arithmetic interpretation uses
unique prime factorization. This does not derive arithmetic from bare 𝒩 alone.

**A necessary distinction:** simultaneous homecoming of periods a and b repeats
after lcm(a,b). It gives their product only when they are coprime. The product
law for arbitrary flowers comes from *adding depth multiplicities*, not from
ignoring repeated centers.

## What a birth changes

Keep a finite collection S of centers. A tick's class arrow is the product of
the local arrows: +1 when a center is away, −1 when it comes home once, and 0
when it comes home at least twice deep. Denote its tally by G_S(N).

For a new prime center p outside S, an old arrow is unchanged on multiplying
its tick by p. Inserting p changes its local factor to

    1 − 2·[p divides the tick] + [p² divides the tick].

Sum by its first and second homecomings. The exact birth-update identity is

    G_(S∪{p})(N) = G_S(N) − 2 G_S(⌊N/p⌋) + G_S(⌊N/p²⌋).

This is an elementary sieve identity in the birth notation. It is not a new
cancellation estimate. A birth need not preserve the tally's squared size:
at the fixed cutoff N=5, centers {2,3} give tally 0; adding center 5 gives
tally −2, increasing its square from 0 to 4.

## The exact obstacle to the proposed conservation transfer

[Scale.md](Scale.md) derives the finite-cycle averages and the resulting
obstruction. Finite-center class arrows stabilize at each fixed ordinary tick,
but do **not** converge in the invariant square norm of the tick odometer.
Consequently its norm preservation cannot simply be passed to an all-center
arrow observable. A reversible rule by itself also does not exclude growing
modes.

For y ≥ √N, let G_y retain only centers born by y. Every later center appearing
before N comes home only once, with a cofactor no larger than y. Thus

    M(N) = G_y(N) − 2 Σ_(1≤m≤⌊N/y⌋) μ(m) (π(⌊N/m⌋) − π(⌊y⌋)).

This gives a concrete target for the numerical team: study the **joint error**
of these two terms. Separate upper bounds discard the cancellation being sought.
An N^(1/2+ε) bound for their difference, for every ε>0, remains the missing
estimate; writing the identity does not prove that bound.

## Status

- N derivations: the birth/process invariant, depth interpretation, and finite
  birth-update and cutoff identities above.
- Lean 4.34.1 accepts [Birth.lean](Birth.lean), including:
  `birth_iff_prime`, `homes_eq_factors`, `homes_product`, `home_depths_add`,
  `birth_rank_lt`, `birthFlower_eq_matulaFlower`, `birthFlower_one`, and
  `birthFlower_prime`. All eight printed axiom sets are exactly
  `propext`, `Classical.choice`, `Quot.sound`; there is no `sorry`.
- `bash build.sh` rechecks the existing 067 placement kernel and this file with
  one Lean thread and a 4096 MB limit. Its log and matching source hashes are in
  ignored `.build/`. Source SHA256 for `Birth.lean`:
  `bcfc05cec77291d4bbe7461ce08039edcd7c6320cbe0af53a7a0afc33cb70b90`.
- Analytic facts in Scale.md are explicitly separated from the finite identities.
- The birth-update and cutoff identities are N/prose derivations here; the Lean
  file certifies the generation and drawing theorems, not those tally identities.
- No new numerical scan, no cosmological prediction, and no proof of RH.
- Equality of generated drawings with Matula–Göbel drawings is certified. A full
  bijection on unordered flower shapes and integration of the birth rule into
  the 067 certificate checker remain separate work.
