# Proposal: ε, the base of growth, built from the births

Written at Pedro's request on 2026-11-10. `FTN.lean` is unchanged; this is a
proposal for how the foundation can name the base without importing it.

`Epsilon.lean` (standard axioms only; the limit uses the prime number theorem
from `n/experiments/math/GRH/src/iterations/093-ftm/MuPNT.lean`):

- `N.ε`: defined as the limit of the t-th root of FTN's product (every lift up
  to t, multiplied). No exponential appears in the definition.
- `ε_eq`: that limit exists and equals the usual base, 2.718…
- `eps_hasDerivAt`, `base_hasDerivAt`, `eps_unique`: a base b changes at
  log b times itself, and ε is the only base that is its own rate of change.
- `ball_eq_eps`: a ball is `ε^(i·τ·t/p)`.
- `product_eq_eps`: the product is `ε^ψ(t)`.
- `swayAt_iff_eps`: the sway's law written in powers of ε. The growth rate that
  `FTN.lean` calls ε is written δ there.

`root_of_product.py` → `root-results.txt`: the root of the product numerically.

Build needs `MuPNT` and the PrimeNumberTheoremAnd library on `LEAN_PATH`.

## Does the whole slow down? (supernova check)

`slowing_vs_supernovae.py` → `slowing-results.txt`, run as
`python3 slowing_vs_supernovae.py n/experiments/physics/ToE/src/suite/data/pantheon_plus.dat`.
Same 1580 Pantheon+ rows and diagonal-error fit as `n/experiments/physics/ToE/src/suite/cosmology.py`;
it reproduces that script's 773 (coasting) and 1331 (matter only).

Growth laws size ~ age^n: n = 1 (the whole keeps pace) gives χ² 773; slowing
(n < 1) is worse; the best single power is n ≈ 1.39 with χ² 686, against 681
for the standard model with dark energy. Size ~ number of balls (t/ln t at an
age of 2^128 ticks) gives 780. This is a fit of assumed growth laws, not a
prediction derived from FTN.
