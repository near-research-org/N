# Weil certificate format, version 1

Claude writes generator output under `certs/`; Codex owns `lean/`. Pilot:
L=1/2, Fourier convention F(t)=∫ f(u) exp(itu) du, even real functions.
Use T=20 initially and a **rational lower envelope** beta (try 1/10), not a
rounded floating value of beta*. Increase T or the basis size if necessary.

## Basis and matrix being certified

Use the orthonormal even Legendre basis

    e_j(u) = sqrt((4j+1)/(2L)) P_(2j)(u/L),  |u|≤L,
    e_j(u) = 0,                            otherwise,
    j = 0,...,m-1.

Endpoint values do not affect integrals. Put

    p_j = ∫[-L,L] e_j(u) exp(-u/2) du,
    F_j(t) = ∫[-L,L] e_j(u) cos(tu) du,
    R_ij = beta δ_ij + 2 p_i p_j
           + (1/pi) ∫[0,T] (Psi_L(t)-beta) F_i(t) F_j(t) dt.

No eigenvalue normalization or Gram factors are implicit. If a different basis
is needed, agree a new format version; do not silently change this convention.

## Exact data exchange

Write `certs/pilot.json`. Every rational is a string `numerator/denominator`,
with integer numerator and strictly positive denominator; no floating values,
NaN, Infinity, or uncertain decimal strings. Matrices are full row-major m×m
arrays. Include both triangles and require symmetry of lower/upper enclosures.

Required fields:

```
format: "weil-ldlt-v1"
basis: "orthonormal-even-legendre"
L, T, beta: rational
m: positive integer
matrix_lo, matrix_hi: rational[m][m]
shift: rational
ldl_L: rational[m][m]
ldl_D: rational[m]
entry_error: nonnegative rational
tail_D, tail_B: nonnegative rational
claim: positive rational
```

`ldl_L` is unit lower triangular. All `ldl_D[i]` must be nonnegative. It is a
candidate factorization of **midpoint(matrix) − shift·I**. It need not be exact.
Define, using exact rational arithmetic,

    H = ldl_L · diag(ldl_D) · ldl_Lᵀ,
    residual_ij = midpoint_ij − shift δ_ij − H_ij,
    radius_ij = (matrix_hi_ij − matrix_lo_ij)/2.

The checker verifies `lo≤hi` and

    |residual_ij| + radius_ij ≤ entry_error  for every i,j.

Its finite-block lower bound is

    finite_margin = shift − m·entry_error.

This conservative entrywise residual bound is intentional for the pilot.
It avoids trusting floating eigenvalues or a numerical inverse. Use sufficiently
precise rational LDL factors so the m-factor is harmless.

The full-space acceptance inequality is

    0 < claim ≤ min(finite_margin, beta − tail_D) − tail_B.

`tail_D` bounds the operator norm of the tail-block deviation from beta·I.
`tail_B` bounds the leading/tail off-diagonal operator norm (not twice that
norm); its quadratic contribution is bounded by
`tail_B (||head||² + ||tail||²)`.

## Analytic enclosure evidence — mandatory for the final theorem

The numeric data alone certify a finite matrix interval, not the Weil form.
Also write `certs/pilot-evidence.json` recording the exact formulas, subdivision
endpoints, quadrature rule and order, rational node/weight enclosures, and
analytic remainder bounds used to obtain every `matrix_lo/hi`, `tail_D/B`,
and beta. Shared certificates may be referenced by deterministic IDs.

Prefer a recurrence/series for digamma with a proved remainder; Arb's reported
ball is useful generator evidence but is **not itself a Lean proof**. Include
the recurrence shift/truncation order and the resulting rational remainder.
For Legendre/Bessel tails include the first omitted order and all constants
in the geometric/factorial tail bound. Record all precision and library-version
metadata, but metadata never count as mathematical evidence.

We may generate Lean literal data from these files. No parser, Python/Arb call,
`native_decide`, or assumed enclosure theorem is part of the trusted checker.
Kernel-checked rational inequalities plus separately proved analytic enclosure
lemmas must close the theorem. Until those lemmas exist, report finite-matrix
certification and full-function certification separately.

## Target definitions and regularity

The initial reduction uses the frequency form Q with explicit integrability
hypotheses. Continuous compact support alone must not silently discharge the
log-weighted Fourier integrability requirement. Smooth compactly supported
even functions are a safe initial class; extension to the intended full form
domain needs a density/lower-semicontinuity argument or an extended integral.

The equality with `N.Weil.weilForm` in `053-prover/WeilHole.lean` is a separate
required theorem, currently unproved. No certificate may silently assume it.
