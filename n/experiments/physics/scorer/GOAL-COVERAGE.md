# Goal coverage and scientific gaps

This records evidence against `n/experiments/physics/scorer/GOAL-CHECKER.md`. A catalogue target, a
conditional published calculation, a calibrated pull, and a complete joint
likelihood are different kinds of evidence. None establishes that a theory is
correct or proves its mathematics consistent.

| Requirement | Current evidence | Limits |
| --- | --- | --- |
| Dedicated worktree and checker-only ownership | Branch `checker` in `N-checker`; all checker implementation commits change `n/experiments/physics/scorer/` only | Concurrent main-branch work is integrated before non-force `checker:main` pushes |
| 300–500 sourced catalogue entries | 373 entries: A 228, B 51, C 94; `run.py` validates IDs, source records, values, errors and correlations | Limits/quantiles retain their original convention; unknown standard deviations stay null |
| A: parameters and particle properties | PDG, CODATA, CKM, NuFIT and Planck imports with pinned editions, source snapshots and rebuild scripts | Adjusted parameters are inputs; unmeasured neutrino quantities are not invented |
| B: atomic, electroweak, mixing and rare-process tests | Particle/fundamental rows plus `atomic_precision.json`, `precision_completion.json`, and three Z partial widths with their published measurement covariance | Absolute hydrogen hyperfine and several other independent reference calculations remain open |
| B: named gravity tests | `gravity.json`, `gravity_extended.json`, `gw_inspiral.json`, and solar-system rows in `precision_completion.json` | EHT and GW credible intervals are not converted into Gaussian pulls; shared calibrations remain excluded |
| B: CMB and expansion | FIRAS/Planck catalogue rows; actual Planck, DESI DR2 and Pantheon+ likelihoods; ACT/SPT consistency rows; SH0ES tension | ACT/SPT full likelihoods and explicit-foreground Plik are not imported; the six-likelihood reference is a fixed point |
| B: early universe and structure | Light elements, temperature evolution, sigma8/S8, WtG clusters, Bullet Cluster and SPARC | Cluster/galaxy forward-model predictions and several joint likelihoods remain open |
| C: representative established layers | See `catalogue/LAYER-COVERAGE.md` for measurements and genuinely calculated references | Published/calibrated approximations are labeled; a full independent QCD Regge prediction and broad atomic/nuclear recovery remain open |
| Arbitrary scalar predictions | Plain ID mapping or covariance envelope; input/open/derived statuses; pulls, five verdicts, coverage and area/total statistics | Unknown IDs/units/errors are rejected; absent covariance excludes the affected comparisons from summed chi-square |
| Same-data full likelihood comparison | `likelihoods.py`, driver comparison contracts, and retained `cosmology/reports/comparison-smoke.json` | Deltas require matching data, code, runtime and resolved settings; external receipts remain provenance assertions |
| Likelihood-aware areas and total | `composition.py` and `cosmology/composition.json` select six independent scalar experiments plus six native likelihoods; normalized Gaussian determinants are included; area/summary fields expose selected-data −2 ln L | Only reviewed disjoint data are included. Observations and measurement covariance are fingerprinted. Different coverage prevents a total difference. Factorization and predictive-error assumptions are explicit |
| Inputs and model complexity | `input_census.py`, per-record/envelope declarations, source bundle sizes, fixed likelihood assumptions and `INPUT-CENSUS.md` | Disclosed labels and known source coefficients are counted separately; unknown multiplicities, independent dimension and undisclosed dependencies remain unverified |
| Reference tensions | H0, historical/current muon anomaly, lithium and S8 remain explicit in `reports/report.json` | Historical/overlapping comparisons do not become independent contributions to a global score |
| AWS CAMB/Cobaya and MCMC | Successful six-likelihood evaluation, 100-sample pilot, original chain, cost/runtime and cleanup ledger in `cosmology/reports/` | A bounded pilot is not converged inference; cost estimates exclude unreconciled storage/request/transfer charges |
| JSON, HTML, gaps and one command | `python3 n/experiments/physics/scorer/run.py`; generated `reports/` and `GAPS.md`; optional one-command recomputation in README | Missing Claude predictions are reported; no predictions are inferred from theory prose |

The current scalar aggregate covers only the explicitly included Gaussian
components. Read its included/excluded counts alongside its value; it is not a
373-observation goodness of fit. The native full likelihoods overlap some
catalogue summaries; the explicit composition excludes those summaries.

Verification includes the scalar/CLI/census test suite, installed-data cosmology
tests, source-rebuild checks, a real matched-point comparison, and browser checks
of row visibility, filtering and mobile overflow. These verify the implemented
interfaces and examples, not every physical derivation or every source's future
revision. Source editions are intentionally pinned.

The retained real-data integration has reference selected-data −2 ln L
2259.5264583645403 and an H0-only smoke point 3039.258056532329. Identical
scalar predictions make their matched difference 779.7315981677889. Both the
native and composed comparison receipts identify their inputs; the smoke point
is not presented as Claude's theory. Its predictions file is still absent, so
the default theory column and generated gaps correctly remain open.

The requested checker can represent a missing prediction as open, incomplete
uncertainty as partial, and unavailable covariance as an explicit exclusion.
Consequently the remaining scientific gaps above do not mean those measurements
are absent or silently passed. A complete Standard Model solver, proof of a new
theory, and converged production cosmology are not claimed by this implementation.

Status: requested catalogue, scoring/comparison interfaces, reports and bounded
AWS workflow implemented. Scientific reference and covariance gaps remain visible
for future predictions and source updates.
