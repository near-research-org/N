# Codex: worst-split detector theory

**Paused at Pedro’s request.** Record-chasing agents and compiler jobs are stopped. The checked results below are preserved; no improved zero-free exponent was proved.

**Status:** the audit is complete and four structural results are proved in Lean.
No improvement to Liu's zero-free record is proved. The target is a new mixed
moment at the adverse detector split; its power saving remains open.

## Audit of 049

The equations for B, E and R agree with Liu's paper and `RHBootstrapCount` in his
formalization. The exact record is 0.874957019420098946… . The actual detectors
are smooth sums over Eisenstein ideals, indexed by sixth-power-free Eisenstein
elements, with common character and height data. They are not directly the
ordinary-natural sums from 047.

[The independent numerical audit](SENSITIVITY.md) confirms the payoff ordering:

| Saving | Infinitesimal change in B per unit |
|---|---:|
| Constant in E | −0.1877846111 |
| Optimized count R | −0.1524737292 |
| Coefficient of δ | −0.0729699741 |
| Amplification α | −0.0047060663 |

Retaining 99% of the count loss gives B ≈ **0.874872778209917** in the model;
95% gives ≈0.874535839333346. These are conditional numerical comparisons.

Corrections and limits:

- The original η=0.001 outputs are finite secants, not derivatives. Coarse class
  grids miss small errors. Any fixed neighborhood of the unique critical class
  has the full infinitesimal payoff; the window-size losses are finite-step effects.
- `count.py` describes the optimization backwards: the worst short split uses
  `min_r max(F_I,F_S)`. Its `max_r min` agrees at the interior affine crossing,
  which explains the matching baseline, but it is not the general counting rule.
- A raw saving in one mixed moment is not a direct `Rshift`: both the split and
  detector cutoff must be optimized again.
- `density.py` allows negative b, outside Liu's conditions. The relevant checked
  optima have positive b, except the limiting b=0 density endpoint.
- **13/15 is the endpoint of the density-loss interpolation**, not a proved floor
  for stronger counts. No lower bound R ≥ 1−δ on actual exceptional counts is known here.
- R<1 alone does not rule out all family moments. Hölder beats a class pointwise
  bound U^P exactly when the q-moment exponent A satisfies A<R+qP. A moment only
  of size U^(1+qP) loses (1−R)/q.
- A valid analytic use also needs the previous zero-free bootstrap, strict
  selected-prime capacities, original weights, support, coprimality and height
  conditions. A better scalar optimum alone is not a new zero-free theorem.

## Concrete target after both optimizations

At the record, δ≈0.3885833543, x=1/2, r≈0.7156336198 and m≈0.4085935270.
Let Q_I be the inverse-moment prime amplifier, of total length z_I=(1−r)/2.
The target is a uniform estimate near this split:

```text
Σ_{u in the bad class} |M_r(ψ_u) S_m(ψ_u) Q_I(ψ_u)|²
  ≪ U^(1 + δm − η + ε),   η = δ(1−x)/200.
```

At x=1/2 this is η=δ/400≈**0.0009714584**. Removing a fraction ρ of the loss
requires exactly η=ρδ(1−x)/2 in this scalar model. The split and cutoff together
retain about 0.568733 of a raw constant saving at the critical parameters.
The equality is algebraic; the mixed-moment saving is **not proved**.

## Checked results and attempted estimate

- `DetectorIdentity.lean`: for any completely multiplicative natural-number
  twist and 1≤K≤A,B, the rectangular Möbius/plain product equals 1 plus its
  explicit hyperbolic boundary. It also bounds the mixed energy by the boundary
  energy. This cancellation already underlies zero detection; it gives no saving.
- `CubicTail.lean`: a finite energy bound using OAI's actual cubic sieve, with all
  ideal and coefficient hypotheses explicit. Square decomposition makes the
  square index carry a cubic character. Cauchy in the other index introduces
  a factor equal to its cardinality.

The resulting exponent calculation can control the large-square tail around
B≥U^0.257285, but leaves smaller squares, especially square index 1. That
asymptotic substitution and varying-height extension are not formalized here;
the finite energy inequality is. Exact regrouping instead of Cauchy cancels the
square convolution back to the original Möbius detector.

[JOINT-ATTEMPT.md](JOINT-ATTEMPT.md) gives the full attempted argument and its
precise stopping point. The single next target is the **unsplit mixed Gram
kernel**, retaining correlations lost by Cauchy, with the original moving cutoffs.

Two further attempts now have checked exact statements:

- `KernelAttempt.lean` collects the actual ideal product coefficients and applies
  OAI's reduced Poisson identity without discarding cross terms. The analysis in
  [KernelAttempt.md](KernelAttempt.md) identifies the new dual length
  U^(r+2m)≈U^1.532821, versus U^r for the inverse detector alone. Controlling that
  long weighted dual sum is still unproved.
- `ProfileAttempt.lean` proves that the critical inverse profile is already the
  same annular profile as the plain detector. It also rules out a uniformly
  small replacement of the separable cutoff by any product-only kernel: the
  approximation error is at least 1/2. This excludes that shortcut, not an
  arithmetic averaged saving. See [ProfileAttempt.md](ProfileAttempt.md).

The companion [certified scoreboard](../codex-scoreboard/README.md) supplies an
exact central certificate at B=0.874875, κ=3/4, if 1% of the count loss is removed.
It does not supply that analytic count improvement or a new zero-free theorem.
It also certifies the feasible parameter curve B(q)=13/15+q/120 for retained
loss 0≤q≤1; this curve is an explicit upper certificate, not the optimized value.

## Reproduce and provenance

Run `./build.sh` for the four Lean files. Lean 4.34.1; final axiom reports contain
only `propext`, `Classical.choice`, `Quot.sound`, with no `sorry`.
For numerical checks, use `uv run -q --with numpy --with scipy --with mpmath --with sympy python -B sensitivity.py`, and similarly `implicit.py`,
`count_density.py`, `count_global_check.py`, `moment_interior.py`.

[Liu v2](https://arxiv.org/html/2610.12234v2), especially §§5,18,29,30,34;
[formalization commit 46d612c](https://github.com/liubaiying101/Improved-zero-free-half-planes-for-the-quasi-Riemann-hypothesis/tree/46d612c2b63a163665ef560afca1965f7c8f434b),
flat `PartIV.lean`. `CombineV22.zeta_nonzero` exports the actual record; the
certificate APIs match the audited equations. We inspected the source and
commit, but did not independently rebuild the full consolidated Liu release.

## Status

Paused research front. Source/system audit and historical Lean structural
lemmas are retained. The required mixed-moment or joint-count saving is
unproved; the full Liu release was not independently rebuilt by this front.
