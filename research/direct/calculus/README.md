# Calculus in ε: the rate and the total

Written 2026-11-10. Proposal; `FTN.lean` is unchanged. No RH proof is claimed.

`Calculus.lean` (standard axioms only):

- `N.rate f t`: how fast f is changing at time t.
- `N.total f a b`: f added up over continuous time from a to b.
- `N.TotalFinite f a`: the total of f from a over all later time is finite.
- `rate_eps`, `total_eps`: ε is its own rate and its own total.
- `total_rate`, `rate_total`: the rate and the total undo each other.
- `total_turn`: a whole turn of τ totals zero.
- `birthAt_iff_total`: the births' law is one total being finite.

Its RH target fails with exactly one goal, for every δ > 0:

    TotalFinite (fun t => (birthHeight ⌊t⌋₊ − t) ^ 2 / t ^ (2 + 2 * δ)) 1

## Numerical evidence (not proof)

`total_evidence.py` → `total-evidence-results.txt`: partial totals of that
exact integrand up to T = 10⁷ for δ = 0, 0.01, 0.05, 0.1, 0.25. For δ > 0 the
growth per factor of 10 in T shrinks (0.0017 at δ = 0.25, 0.145 at δ = 0.1);
at δ = 0 the total keeps growing by about 3 per factor of 10.

`total_error.py` → `total-error-results.txt`: the plain total of the error,
∫₁ˣ (height − t) dt, divided by x^(3/2). It stays between −0.92 and −0.71 for
the births and between −0.20 and +0.02 for the full product up to 10⁷. That
single-power form is classical but is not connected to RH in Lean here.

Build needs `research/direct/births` and `research/direct/epsilon` first.
