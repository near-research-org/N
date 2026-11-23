# Certified exponent scoreboard

**Paused at Pedro’s request.** Record-chasing agents and compiler jobs are stopped. The checked results below are preserved; no improved zero-free exponent was proved.

These are scalar comparison certificates, **not a new zero-free theorem**.
The missing input is still the proposed analytic improvement to the actual
common-character detector count.

`Scoreboard.lean` defines precisely the 049 functions D, P, J, the count loss,
`R = 1 − δ + share · loss`, and the central nonprincipal exponent. The parameter
`share` is the fraction of loss retained; it is unrelated to the Liouville function.

## Proved in Lean

| Loss retained | Certified statement |
|---|---|
| Every share q ∈ [0,1] | Explicit feasible upper certificate B(q) = 13/15 + q/120, with κ = 3/4. This curve is not claimed optimal. |
| 1 | The original balanced central system, with its moment compatibility condition, forces B ≥ Liu's algebraic boundary. |
| ≤ 99/100 | Exact parameters below give central E < −1/1,000,000 throughout 0 ≤ δ ≤ 5/6, 0 ≤ x ≤ 1/2, at B = 0.874875. |
| 0 | The relaxed central endpoint is exactly B = 13/15, attained at b = 0, ℓ = 1/5. |

`ParameterCurve.lean` proves the all-share curve by exact convex interpolation
between the density endpoint and the original 7/8 parameters. Its central margin
is E ≤ −q/10000. `BaselineCertificate.lean` supplies the exact q = 1 endpoint.
The stronger special 99% certificate below improves on this linear curve.

The exact rational 99% certificate uses

```text
κ = 3/4,  b = 247/2000,  ℓ = 1003/6000,
B = 11/12 − ℓ/4 = 34995/40000 = 0.874875.
```

The moment parameter κ = 3/4 is already justified by the existing 7/8 result;
it does not assume the proposed improved boundary. The certificate also checks
positive lengths, ℓ < l_x,l_y, and ℓ/h > 1/5. It does not recheck every noncentral
contour estimate or produce the new count hypothesis.

`RationalCertificate.lean` clears a positive denominator and obtains a quadratic
in δ. A negative leading coefficient and negative discriminant follow from
positive-coefficient polynomials in 1/2 − x. This proves the uniform margin exactly,
without sampling or approximate arithmetic.

`SystemLowerBound.lean` adapts Liu's scalar argument: the three affine comparison
constraints yield a positive-weight certificate; compatibility of the moment
parameter forces the fixed-point bound. It proves the isolated cubic root is unique
and encloses the boundary exactly between
0.874957019420098946 and 0.874957019420098947.
`Scoreboard.original_system_lower_bound` derives the needed balanced constraints
from the actual central exponent at the critical class.

`CountGain.lean` proves the two rebalancing steps and the exact target:

```text
raw inverse-branch saving η = ρ · δ · (1 − x) / 2
⇒ optimized count saving = ρ · loss.
```

It also proves the interpolated detector lengths preserve their basic bounds and
make the three count branches equal. For removal ρ = 1/100, η = δ(1−x)/200;
at x = 1/2 this is δ/400. This is an algebraic implication about a supplied saving,
not a proof that the mixed moment supplies one.

## Where it stops

The 99% certificate uses the improved count formula on the whole class rectangle.
A saving proved only near the critical class would require a piecewise certificate
using the old count outside that neighborhood; that patch is not formalized here.

The 1% count improvement remains unproved. Consequently the certificate at
0.874875 cannot yet be applied to 048 to obtain a new walk bound. The endpoint
13/15 is a floor of the nonnegative-loss interpolation, not a barrier to stronger
counts than the density-hypothesis-shaped bound. At share zero, b = 0 is a relaxed
endpoint, while Liu's analytic constructions require strict conditions.

The most promising next step is the actual amplified mixed moment near the worst
split, with raw saving δ(1−x)/200, followed by verification of the unchanged
noncentral estimates at the explicit rational parameters above.

## Rebuild

```sh
N/research/math/rh/iterations/050-swarm/codex-scoreboard/build.sh
```

Uses Lean 4.34.1 and the existing openai-slice dependencies. Override `N_LEAN` or
`N_SLICE` if needed. Outputs stay under the ignored local `.build/`.
All final axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`;
there are no `sorry` terms or extra axioms.

Source: Liu, arXiv:2610.12234v2, §§18,29–34; scalar lower-bound proof adapted from
[`PartIV.lean`, commit 46d612c2](https://github.com/liubaiying101/Improved-zero-free-half-planes-for-the-quasi-Riemann-hypothesis/blob/46d612c2b63a163665ef560afca1965f7c8f434b/PartIV.lean).

## Status

Paused research front. Historical Lean scalar certificates quantify what
an improved detector count would imply. The analytic improvement remains
a hypothesis; there is no new zero-free record.
