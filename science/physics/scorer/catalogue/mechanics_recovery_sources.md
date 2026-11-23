# Newtonian and special-relativistic benchmarks

`mechanics_recovery.json` adds two independent tests with explicit reference
predictions. These cover particular regimes, not all classical mechanics.

[Hoyle et al. (2004)](https://arxiv.org/html/hep-ph/0405262v2), Table XIII,
gives a signed Yukawa amplitude at a specified range. The interval is 95%
confidence, so the harness retains it with unknown Gaussian standard deviation.
The existing 2020 range-limit row is a different experiment and parameterization.
Newtonian gravity predicts zero additional amplitude; this is a quantitative
conditional comparison, with a `partial` verdict pending its likelihood.

[Botermann et al. (2014)](https://arxiv.org/html/1409.7951v1), Eq. (4), supplies
the Ives–Stilwell result. Table I identifies one-sigma errors. Its reference
pull is approximately −0.652. Measurement calibrations are disclosed as nuisance
inputs, not new fundamental parameters. The
[erratum](https://doi.org/10.1103/PhysRevLett.114.239902) does not alter this result.

Neither row substitutes for a general derivation of Newton's equations or SR.
The older muon rows still lack a recovered beam-calibration uncertainty.

Status: sourced empirical comparisons; Newtonian full likelihood and general
layer recovery are not claimed.
