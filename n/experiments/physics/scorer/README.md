# The big N checker

A sourced observation catalogue and an offline scorer for the reference (Standard
Model + GR + standard cosmology) and any theory's predictions. This implements
[GOAL-CHECKER](GOAL-CHECKER.md) entirely inside `n/experiments/physics/scorer/`.

From the repository root, with Python 3.9 or later:

```sh
python3 n/experiments/physics/scorer/run.py
```

This reads the active [observation suite](observations.json) in file order and
writes the scorecard, JSON report and gaps under `.build/physics-observations/`.
It requires no network or installed packages. Supply
`--predictions` to score a model's outputs against the active measurements.

An active row gives the experimental setup, the reported reading and its
uncertainty. A primary paper's measured line center may include ordinary
calibration and statistical reduction, which the row records. Adjusted
constants, fitted law parameters, model-derived limits and historical
theory comparisons belong in the historical catalogue. A new experiment
enters the active suite when its apparatus and reported outcome are sourced.
The suite introduces one photon on a beam splitter, then the electron and
proton in separate traps, then those constituents bound as hydrogen. The two
trap observations are independent. Hydrogen starts with the ground-state
transition before the transitions involving excited states. Each
`prerequisites` entry names earlier observations that introduce the relevant
systems and readouts. The ordering uses no earlier measured value as a model input.

Replay the historical catalogue and its archived predictions explicitly:

```sh
python3 n/experiments/physics/scorer/run.py --catalogue n/experiments/physics/scorer/catalogue
```

To score another file or explicitly score only the reference:

```sh
python3 n/experiments/physics/scorer/run.py --predictions /path/to/predictions.json
python3 n/experiments/physics/scorer/run.py --reference-only
python3 -m unittest discover -s n/experiments/physics/scorer/tests -v
```

## Catalogue checkpoints

The first pushed checkpoint has 228 Part A entries: 192 PDG particle masses, widths and
lifetimes, and 36 constants, mixing and cosmology quantities. These are pinned
source editions, including PDG 2026, CODATA 2022, NuFIT 6.0 and Planck 2018.
The goal's roughly 26 SM parameters are not a unique counting convention: neutrino
absolute masses, ordering, and Majorana phases are not invented from oscillation
fits. CKM uses four Wolfenstein coordinates instead of redundant angle coordinates.
Planck H0, Omega_Lambda and Lambda are linked derived fit summaries, not three
additional cosmology parameters.

Source records and limitations are in
[particle provenance](catalogue/particles.json),
[constants provenance](catalogue/fundamentals_sources.md), and
[mixing/cosmology provenance](catalogue/mixing_cosmology_sources.md).
Each row has a source URL, year, uncertainty, units, an explicit reference status,
and correlation metadata. Raw source snapshots or selected original source rows
are retained. Schemes, scales, confidence intervals and model assumptions matter:
PDG quark-mass 90% intervals are converted to 1σ using the PDG-stated factor 1.645;
limits retain their confidence and never become Gaussian detections.

Rebuild the snapshots and check the pinned PDG import:

```sh
python3 n/experiments/physics/scorer/scripts/import_constants.py
python3 n/experiments/physics/scorer/scripts/import_mixing_cosmology.py
uv run --python 3.12 --with pdg==2026.0 python n/experiments/physics/scorer/scripts/import_pdg.py --check
```

The first two commands use checked-in source rows/transcriptions. Their source
notes explain refresh and verification. PDG refresh uses its official Python API
and bundled edition; `--check` checks the snapshot without writing it. Source
edition changes require review, not an automatic replacement of old results.

## Prediction contract

Use the exact catalogue IDs and units:

```json
{
  "particle.electron.mass": {
    "value": 0.51099895069,
    "uncertainty": null,
    "status": "derived",
    "units": "MeV",
    "note": "Illustrative value only, not a theory derivation; uncertainty remains unknown."
  }
}
```

`derived` means calculated by the theory; `input` means fitted or supplied;
`open` means no rule yet. Missing IDs become open. Unknown IDs and unit mismatches
are errors. `uncertainty: null` means unknown, while `0` means an explicit exact
prediction. A null uncertainty cannot earn a calibrated pull. Optional `input_ids`
records shared parameter dependencies; aliases must use the canonical ID of the
same physical parameter. The report gives both input-row and unique declared
input/dependency counts. It is not a definitive parameter census and does not
count undisclosed parameters. Measurement-conditioned nuisance inputs must be
noted as such. See [the full interchange contract](catalogue/FORMAT.md).

The [input inventory](INPUT-CENSUS.md) separately labels fundamental coordinates,
calibrations, likelihood nuisances and unclassified dependencies. It includes the
Planck calibration amplitude when an evaluation is attached, and flags unresolved
relations such as G_F versus the muon lifetime and H0 versus the acoustic scale.
Candidate files may explicitly classify their own inputs. No count is presented
as a verified independent parameter dimension or evidence of a simpler theory.

## What the score means

- Pull = (prediction − measurement) / quadrature of their quoted uncertainties.
  Asymmetric intervals use the sides toward each other; this is a local Gaussian
  approximation, not a reconstruction of a likelihood. Circular quantities wrap.
- Pass: |pull| ≤ 2; partial: 2 < |pull| ≤ 5; fail: |pull| > 5. A matching input row
  is “pass with input.” No prediction is open. Unknown errors, unmeasured values,
  and one-sided bounds without likelihoods are partial, with the reason shown.
- Input rows are excluded from predictive χ². Rows with unresolved correlations
  or an unavailable joint likelihood show marginal diagnostics only. Full supplied
  Gaussian covariance is used once, with optional theory covariance. Known
  prediction errors are otherwise treated as independent of the measurement.
- Totals and area scores state how many observations contributed. No contributing
  rows means `null`, not zero. Cross-area joint components are not allocated
  arbitrarily to areas. No p-value, degrees of freedom, or theory ranking is inferred.
- A separate **selected-data −2 ln L** appears in each area and the total. The
  [composition policy](cosmology/composition.json) combines the six native
  cosmology likelihoods with six explicitly identified independent laboratory and
  gravity observations. Other scalar scores are retained in their original
  report and excluded from this composition. The policy binds the observation
  records and likelihood contract; changed data/settings require a reviewed policy.
- Symmetric Gaussian components include `log(det(2π C))` as well as χ², with
  combined measurement/prediction covariance C. This matters when candidate
  prediction uncertainties differ. Asymmetric or wrapped marginal pulls do not
  silently become normalized Gaussian densities. Absolute density values depend
  on catalogue units and may be negative; they are not universal χ² variates.
  A total difference requires identical included observations, units and native
  likelihood contracts. A model with predictive covariance between the listed
  scalar experiments and cosmology needs a different joint likelihood/policy.
- Coverage is the fraction declared derived, even when errors are unknown. It is
  separate from successful or statistically scored coverage.

Copying a fitted number into the reference is not an independent prediction.
An open reference row means this checker lacks a quantitative, uncertainty-qualified
calculation; it does not claim the reference theory cannot predict the quantity.
In particular a zero residual for an SM free parameter proves nothing about the SM.

## Precision tests, layers and compute

Parts B and C now add precision tests, dated historical and current tensions,
35 AME2020 binding energies per nucleon and 40 evaluated NIST atomic ionization
energies, plus representative layer tests. Subsequent imports add hydrogen
spectroscopy, CKM unitarity, solar-system gravity, GW inspiral phase, structure,
QCD running and independent lattice/two-electron calculations. The generated
report gives the current entry and part counts.
This is not 300 independent degrees of freedom. Shared datasets, alternate eras
and equivalent parameterizations remain linked.

See [precision sources](catalogue/PRECISION-SOURCES.md),
[gravity sources](catalogue/GRAVITY-SOURCES.md),
[additional gravity sources](catalogue/gravity_extended_sources.md),
[atomic precision sources](catalogue/atomic_precision_sources.md),
[Z partial-width sources](catalogue/electroweak_widths_sources.md),
[atomic sources](catalogue/LAYERS-SOURCES.md),
[nuclear sources](catalogue/NUCLEI-SOURCES.md), and
[the layer coverage inventory](catalogue/LAYER-COVERAGE.md). Additional provenance
covers [precision tests](catalogue/precision_completion_sources.md),
[GW phase tests](catalogue/gw_inspiral_sources.md),
[structure and ACT/SPT](catalogue/STRUCTURE-SOURCES.md),
[lattice mass splittings](catalogue/layer_recovery_sources.md),
[QCD running and Regge](catalogue/QCD-RUNNING-REGGE-SOURCES.md),
[two-electron calculations](catalogue/atomic_recovery_sources.md),
[mechanics/relativity](catalogue/mechanics_recovery_sources.md), and
[conditional deuteron recovery](catalogue/nuclear_recovery_sources.md), and
[helium-4 binding](catalogue/nuclear_binding_reference_sources.md).
Many nuclear and atomic rows remain targets with reference status open. An
imported published calculation is distinguished from a freshly recomputed solver.
The numerical entry target alone establishes no layer recovery.
The [goal coverage audit](GOAL-COVERAGE.md) maps each requirement to its evidence
and identifies the remaining reference and likelihood work.

```sh
python3 n/experiments/physics/scorer/scripts/import_layers.py --check
python3 n/experiments/physics/scorer/scripts/import_nuclei.py --check
```

The reference report displays the H0, S8 and conditional no-depletion lithium
differences. Muon g−2 explicitly keeps the approximately 4.2σ historical comparison
separate from the approximately 0.6σ comparison using the 2025 theory update.
These correlated/conditional diagnostics are not silently added to global χ².

Six joint likelihoods now evaluate at a documented flat ΛCDM reference point:
Planck low-ℓ TT/EE, foreground-marginalized high-ℓ TTTEEE and lensing, DESI DR2
BAO, and Pantheon+ with covariance. Native components and the reviewed combined
score appear alongside the scalar χ²; overlapping Planck parameter summaries
are excluded. It is a fixed
point, not a combined-data best fit or a converged posterior.

To recompute the likelihoods and regenerate the whole report in one command
(requires `uv`; first run installs pinned packages and verifies downloaded data):

```sh
python3 n/experiments/physics/scorer/run.py --catalogue n/experiments/physics/scorer/catalogue --recompute-cosmology
```

To compare another model's evaluated cosmology likelihoods, supply its receipt:

```sh
python3 n/experiments/physics/scorer/run.py --predictions /path/to/predictions.json \
  --recompute-cosmology --theory-likelihood-report /path/to/result.json
```

The scalar prediction mapping cannot by itself supply CMB spectra or a distance
history. Evaluate a model through a compatible Cobaya theory provider using the
[cosmology driver](cosmology/README.md), then attach that evaluation. Both sides
appear in JSON/HTML and missing components appear in `GAPS.md`. Differences are
reported only when both receipts identify the same verified data, resolved
likelihood settings, likelihood implementation and numerical library versions.
Legacy receipts without that contract remain viewable but cannot authorize a
likelihood difference. The comparison checks declared provenance; it does not
authenticate arbitrary external calculations. Fixed-point differences exclude
priors and imply neither a best fit nor a model ranking. They are never added to
overlapping scalar catalogue scores.

`--composition-policy /path/to/policy.json` supplies an explicit alternative
data-selection/factorization policy. With a custom catalogue there is no automatic
composition policy; unavailable totals remain null. The parent report exposes
`selected_data_minus2_loglike` in model summaries and areas, with complete
component/exclusion details under `likelihood_statistics` and `composed_likelihoods`.

See [cosmology](cosmology/README.md) for exact releases, SHA-256 data manifest,
assumptions, retained results and the bounded MCMC pilot. The checker-owned
[AWS overlay](cosmology/cloud/README.md) reuses N's Terranix infrastructure without
editing shared N1 files. The completed 100-sample AWS pilot and two cleaned startup failures are recorded in
[the run ledger](cosmology/reports/aws-runs.json), with source hashes, runtime and
explicitly scoped cost estimates. The worker self-terminated and all temporary
resources were removed. A pilot is not a convergence claim.

Status: requested 300+ entry catalogue across A/B/C, scoring/report interfaces and
bounded AWS workflow implemented and checked. Temporary AWS resources were removed.
Open reference calculations, unavailable covariance and incomplete theory coverage
remain explicit in the report; no N1 consistency proof, fresh-kernel verification
or converged production cosmology is claimed.
