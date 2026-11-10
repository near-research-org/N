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

## The gap with no discount: the births' total (2026-11-10, later)

`TotalLaw.lean`, `BirthTotal.lean`, `RHTotal.lean` (standard axioms only):

- `M_eq_total`: for Re s > 1, the transform of the error is (s + 1) times the
  transform of its total. The total is traded for the rate across the jumps at
  the lifts, using the right-hand rate.
- `RH_of_total`: if the product's error, added up from 1 to t, stays within
  C·t^(3/2), the Riemann Hypothesis follows.
- `abs_A_sub_Ab_le`: later lifts add at most a t^(3/2) share to the total.
- `RH_of_birthTotal`, `N.RH_of_birthTotalLaw`: the same from the births alone.

`RHTotal.lean` is the RH target. It fails with exactly one goal:

    ∃ C, ∀ t ≥ 1, |total (fun x => birthHeight ⌊x⌋₊ − x) 1 t| ≤ C * t ^ (3/2)

There is no δ and no discount. `Calculus.lean` now holds only the definitions
and the earlier `birthAt_iff_total`; its δ-form target is superseded by this.
Numerics for this exact quantity are in `total-error-results.txt`: the births'
total over t^(3/2) stays between −0.92 and −0.71 up to 10⁷.

Build order: `127-boom-bust` chain, `TotalLaw`, `BirthTotal`; then with
`research/direct/births` and `research/direct/epsilon`: `Calculus`, `RHTotal`.
