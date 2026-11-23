# 115: heat time, and why merging pins it at now

## Known facts used (not formalized)

- **De Bruijn–Newman.** Heat ξ for time t (H_t: Riemann's Φ multiplied by e^{tu²}). There is a
  constant Λ with: every zero of H_t is real iff t ≥ Λ. RH ⇔ Λ ≤ 0.
- **Polymath15 (2019):** Λ ≤ 0.22. **Rodgers–Tao (2018):** Λ ≥ 0. So if RH holds, Λ = 0: the
  clock never reverses at heat time 0 and reverses at every colder time. Now is the edge.
- At heat time t the Dirichlet weights become b_t(n) = exp((t/4)(log n)²) (Polymath15's
  approximation of H_t by Σ b_t(n) n^{-s}).

## Proved in Lean (`HeatTime.lean`, standard axioms only)

- `multiplicative_iff`: b_t(mn) = b_t(m)·b_t(n) for all m, n ≥ 1 **iff t = 0**;
- `cross_term`: b_t(mn) = b_t(m)·b_t(n)·exp((t/2)·log m·log n), so the failure of merging is exactly
  the cross term between the two births' logs.

**So the births compose by merging (an Euler product) only at heat time now.**

## Step 1: the chain's hole with heat time

The hole cannot be restated as "P4 at heat time t" in the birth framework: for t ≠ 0 there are no
births (no Euler product, by `multiplicative_iff`), so no explicit formula with primes and no square
built from births. Heat-time positivity for t ≠ 0 lives only on the zero side. What does hold:
the zero-side clock of H_t never reverses for t ≥ 0.22 (Polymath15), and RH is the same at t = 0.
The family does not shrink the hole; it shows the movie exists only at t = 0.

## Step 2: what pins heat time at now

- **Merging pins it** (proved above): the births exist as births only at t = 0.
- **The edge is a theorem:** colder than now, the clock reverses (Λ ≥ 0, Rodgers–Tao).
- **Open:** does merging force the clock not to reverse at now? Without merging it can fail: the
  Davenport–Heilbronn function has ζ's mirror symmetry, no Euler product, and zeros off the line.
  "Mirror + merging ⇒ no reversal" is the Riemann hypothesis for the Selberg class (GRH form): open.

In N's terms: now is the only heat time at which the births merge, and it is exactly the edge of
reversal (if RH). Merging is necessary; whether it is sufficient is the open content.

## How far merging alone goes (`Merging.lean`, Lean, standard axioms only)

- `merging_region`: no zero of ζ on σ ≥ 1 (Mathlib). This is merging plus a square law: the Euler
  product's log has nonnegative coefficients, and 3 + 4cos θ + cos 2θ = 2(1 + cos θ)² ≥ 0.
- **Mirror + merging is not enough.** The twin T_a(s) = Λ(s + a)·Λ(s − a):
  - `twin_mirror`: T_a(1 − s) = T_a(s), ζ's mirror symmetry;
  - `twin_merging`: for Re s > 1 + |a| its ζ-part is a product of Euler products (births merge);
  - `twin_offline`: for a ≠ 0, any nontrivial zero of ζ gives T_a a zero off Re s = ½.
- **What the twin breaks: the equal split per birth.** Its birth p carries the weights p^(−a) and
  p^a around p^(−½); `equal_split_iff`: they agree iff a = 0. ζ's births split equally: each birth's
  energy equals its spin rate (E = ħω at σ = ½, the RH flag in the physics notes). In the standard
  language this is the Ramanujan condition that puts ζ in the Selberg class.

**So the precise open statement is: mirror + merging + equal split per birth ⇒ the clock never
reverses** (RH for the Selberg class). Each ingredient is necessary: drop merging and
Davenport–Heilbronn fails; drop the equal split and the twin fails (proved here).

## Status

Lean-checked: merging holds only at heat time 0; merging's proved region σ ≥ 1; the twin shows
mirror + merging is not enough without the equal split per birth. The de Bruijn–Newman facts are cited, not
formalized. RH is not proved here.
