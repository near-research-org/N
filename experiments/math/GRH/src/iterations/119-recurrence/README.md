# 119: the universe returning near itself implies RH (Bagchi's direction)

## Statement

- `StrongRecurrence`: on every closed disk in ½ < Re s < 1 and for every ε > 0, ζ(s + iτ) is ε-close
  to ζ(s) on the whole disk for a positive proportion of shifts τ ∈ [0, T] (the universe comes back
  near itself, with positive frequency over turning time).
- `Carlson`: for each σ > ½, the zeros with Re ≥ σ and |Im| ≤ T number o(T).

    RH_of_recurrence : StrongRecurrence → Carlson → RiemannHypothesis

Axioms `propext`, `Classical.choice`, `Quot.sound` only.

## Proof (Lean)

- `Rouche.lean`, `rouche_light`: if |f − g| < |g| on a circle and g vanishes inside, f vanishes in the
  closed disk. Proof: otherwise g/f is holomorphic with Re > ½ on the circle; the maximum modulus
  principle applied to e^{−g/f} forces Re g/f ≥ ½ inside, impossible where g = 0.
- `Recurrence.lean`: an off-line zero ρ is isolated; on a small circle around it |ζ| ≥ m > 0. Each
  good shift τ (|ζ(s + iτ) − ζ(s)| < m on the disk) carries a zero to height ≈ Im ρ + τ (Rouché).
  A positive proportion of shifts then forces ≫ T zeros right of ½ up to height T, against Carlson.
  Zeros left of ½ mirror to the right.

## The hypotheses

- **Carlson is temporary:** it is a theorem (Carlson 1920), proved with mean values (the tool of
  118), not yet formalized here.
- **StrongRecurrence is the open part:** it is equivalent to RH (Bagchi 1981). Voronin's universality
  (proved) gives the same recurrence toward every zero-free target; ζ itself is a valid target exactly
  when it has no zeros in the strip.

## Where strong recurrence comes from (and a correction)

Bagchi's argument for "RH ⇒ strong recurrence" has three ingredients:

1. the finite clock returns: for any finite set of births, the phases τ·log p return near home for a
   positive proportion of τ (Kronecker; the log p are independent by unique factorization);
2. Bagchi–Voronin: the shifts ζ(s + iτ) on a disk are distributed like the random Euler product, and
   they come near every zero-free target with positive frequency (proved; a large formalization);
3. ζ itself is a zero-free target on the disk.

Ingredient 3, for every disk in the strip, is RH itself. An earlier note proposed instead "the tail of
births is small at now" (partial Euler products close to ζ at τ = 0): that is false, since for ζ the
partial Euler products do not converge to ζ inside the strip even under RH (the pole at s = 1 adds a
growing correction). On this route the open part is therefore exactly RH, not a weaker statement.

Formalization in progress: Carlson's theorem (folder 120-carlson) and the finite clock returning
(folder 121-kronecker).

## Status

Lean-checked: StrongRecurrence ∧ Carlson ⇒ RH. Carlson pending formalization; StrongRecurrence
open (equivalent to RH). RH is not proved here.
