# 100 — The surface growing × turning

From 099: the two-time square (ticking × growing) has the right Γ_λ · Δ = Λ(λ) but a curve's
Riemann–Roch, because ticking is 0-dimensional. N's physics names a second continuous reading of
time, **turning** (MODEL §1: the phase clocks, birth p turning at speed log p; RH's time τ; "in
turning time the conserved rates are the heights of ζ's zeros"). Turning is the frequency dual of
growing. The candidate surface is the phase space **growing × turning**, coordinates (u, τ): u the
size, τ the rhythm. Growing by n stretches sizes and shrinks rhythms, (u, τ) ↦ (n u, τ/n): the flow
of H = uτ.

## Test 2: the quadratic term — present

The surface has two continuous directions, so the number of states in a region grows like its area:
χ(nD) grows like n², and the quadratic term is the area. The Riemann–von Mangoldt count of zeros up
to height T is such an area, under the hyperbola uτ = T with cutoffs:
(T/2π) log(T/2π) − T/2π + 7/8. That is the ruler's (archimedean, Gamma) part of Weil's pairing.
**So the quadratic term exists, and its smooth part is Weil's archimedean term.** The births enter
as corrections from closed orbits (test 1).

## Test 1: Γ_n · Δ — off by n/(n − 1)

A closed orbit of growing by n = p^k has length log p, and the trace (Lefschetz) formula on a real
phase space divides it by |det(1 − M)|^(1/2) with M = diag(n, 1/n) (`Stability.lean`, Lean, standard
axioms):

- `det_one_sub`: |det(1 − M)| = (n − 1)²/n;
- `sqrt_det`: its square root is (n − 1)/√n, so the orbit weighs log p · √n/(n − 1);
- `weight_ratio`: against Weil's log p · n^(−1/2), the ratio is **n/(n − 1)**.

So the real phase space weighs every birth slightly too much: by 2 at n = 2, by 1.5 at n = 3,
tending to 1 for large n. **Fails exactly, by n/(n − 1).**

## What fixes the weight: ticking

In Weil's explicit formula read as a trace formula (Connes), the closed orbit of p^k sits at the
place p, where the denominator is the p-adic |1 − p^k|_p = 1, not the real (n − 1)/√n. The p-adic
place is N's p-clock, ticking. So:

- **growing × turning** supplies the quadratic term (area) and the archimedean part of the pairing;
- **ticking** (each p-clock) supplies the correct weight of the birth p's orbits (099's selectivity,
  and the factor 1 instead of n/(n − 1)).

The surface that passes both tests carries all three readings of time: growing × turning at the
ruler, and each p-clock with its dual at p. That is the adelic phase space, where Connes's trace
formula lives; its positivity is equivalent to RH.

## Status

Test 2 passes (quadratic term = area; smooth part = Weil's archimedean term). Test 1 fails by exactly
n/(n − 1) on the real surface (Lean); the p-adic clocks remove the discrepancy. Positivity on the
combined surface remains RH. RH is not proved here.
