# Cosmology likelihoods

This adds likelihood evaluation for a representative flat ΛCDM reference point.
It does not replace CMB observations with Planck's fitted parameter summaries or
add diagonal errors for BAO and supernovae. It runs separately from the catalogue's
marginal-pull report to prevent double counting the same evidence.

```sh
nix develop .#cosmology --command cosmology-python physics/scorer/cosmology/run.py --install
```

The command checks the pinned data manifest and writes its result beneath
`checker/work/cosmology-evaluation/`. The root Nix flake supplies Python 3.12
and generates the project manifest from `uv.lock`. The first download may take
several minutes. All six installed likelihoods use
pinned releases; every downloaded source file is verified against the checked-in
SHA-256 manifest before evaluation. The code versions and exact dependencies are
locked in `uv.lock` (Cobaya 3.6.2, CAMB 1.6.6).

`--record-data` is a maintainer operation for an intentional first import or reviewed
source update. It replaces the expected file hashes and must not be used to bypass
a mismatch. Evaluation and sampling outputs also record the config hash, lock
hash, data manifest hash, timestamps, runtime, and package versions.

Manifest integrity checks run without the science environment:

```sh
python3 -m unittest discover -s physics/scorer/cosmology/tests -v
```

## Evaluating another point

```sh
nix develop .#cosmology --command cosmology-python physics/scorer/cosmology/run.py \
  --point '{"H0":70}' --label 'LCDM H0=70 candidate point' \
  --output checker/work/cosmology-candidate
```

`--point` accepts a JSON object containing finite numeric values for **sampled**
parameters. It rejects unknown names, fixed parameters, booleans, arrays and
nonfinite values. Unspecified sampled parameters must have scalar numeric `ref`
values; distribution-valued refs require an explicit point. `--config` selects a
different Cobaya YAML model, and `--label` supplies its display name. A custom
configuration receives a generic conditioning description. The receipt inventories
sampled values and priors, fixed values, and derived values using Cobaya's parameter
categories; it does not infer which parameters are fundamental or nuisance.

The driver writes a failed receipt for an out-of-prior point, an empty or nonfinite
likelihood result, or an evaluation exception, and closes the initialized model.
Point overrides are available in evaluation mode; the bounded sampler uses its
configured reference distribution and seed.

New evaluation receipts contain a `comparison_contract` for the supported native
Planck, DESI DR1/DR2 BAO and Pantheon+ readers. It binds the verified manifest hash,
the initialized likelihood options and merged dataset settings, every scientific
input file used by those readers, the complete installed Cobaya Python/YAML tree
hash, and exact Cobaya/NumPy/SciPy versions. The settings also record getdist and
pandas versions. The default six readers consume 40 scientific files. Installation
root paths are normalized; diagnostics (`speed`, `stop_at_error`, `debug`, `timing`)
are omitted. Data selection, cuts, covariance, calibration and marginalization
settings remain part of identity.

The supported reader adapters follow the pinned
[Cobaya data loader](https://github.com/CobayaSampler/cobaya/blob/v3.6.2/cobaya/likelihoods/base_classes/DataSetLikelihood.py),
[CMB reader](https://github.com/CobayaSampler/cobaya/blob/v3.6.2/cobaya/likelihoods/base_classes/cmblikes.py),
[Plik-lite reader](https://github.com/CobayaSampler/cobaya/blob/v3.6.2/cobaya/likelihoods/base_classes/planck_pliklite.py),
[BAO reader](https://github.com/CobayaSampler/cobaya/blob/v3.6.2/cobaya/likelihoods/base_classes/bao.py),
and Pantheon+ reader linked below. Custom likelihood code, unsupported readers,
files outside the verified manifest, recursive dataset includes, or environment
expansion make the contract unavailable with an explicit reason; successful
evaluation alone does not establish comparability. Theory backend settings and
sampled point values are intentionally separate from likelihood identity, allowing
different predictions to be scored against the same likelihood. Priors are
reported separately and are excluded from the summed likelihood statistic.

Legacy receipts remain viewable but cannot establish this comparison contract.
Changing the conditioning point alone is a point comparison, not a fitted-model
comparison or a significance claim. The parent harness accepts `--likelihood-report`
and `--theory-likelihood-report` for separate, compatible likelihood receipts.

The optional cached-data integration checks initialize real likelihoods and test
scientific-setting changes, external-path rejection, and exact file coverage:

```sh
CHECKER_COSMOLOGY_INTEGRATION=1 nix develop .#cosmology --command \
  cosmology-python -m unittest discover -s physics/scorer/cosmology/tests -v
```

## Data and assumptions

| Likelihood | Source release | Treatment |
| --- | --- | --- |
| Planck 2018 low-ℓ TT and EE | `planck_native_data` v1 | Native low-ℓ likelihoods, not Gaussian parameter summaries |
| Planck 2018 high-ℓ TTTEEE | `planck_native_data` v1 | Plik-lite full binned-spectrum covariance, with foreground nuisance marginalization |
| Planck 2018 lensing | `planck_supp_data_and_covmats` v2.1 | Native lensing likelihood and supplied covariance |
| DESI DR2 BAO | `bao_data` v2.6 | Joint BAO measurement covariance |
| Pantheon+ | `sn_data` v1.8 | Full magnitude covariance; zHD > 0.01; analytically marginalized absolute magnitude |

The package's exact likelihood names and data commits are in `lcdm.yaml`, `run.py`
and `data-manifest.json`. Primary references and implementation documentation:

- [Cobaya 3.6.2 release](https://github.com/CobayaSampler/cobaya/releases/tag/v3.6.2)
  explicitly supports CAMB 1.6.6.
- [Planck likelihood implementation](https://github.com/CobayaSampler/cobaya/blob/v3.6.2/docs/likelihood_planck.rst):
  Plik-lite marginalizes foreground nuisance parameters. It is not the full
  explicit-foreground Plik likelihood. The Planck calibration parameter has a
  Gaussian prior 1 ± 0.0025 and is evaluated at 1 at the smoke point.
- [BAO implementation](https://github.com/CobayaSampler/cobaya/tree/v3.6.2/cobaya/likelihoods/bao):
  DR2 is used; DR1 is an alternative, never an additional independent dataset.
- [Pantheon+ implementation](https://github.com/CobayaSampler/cobaya/blob/v3.6.2/cobaya/likelihoods/sn/pantheonplus.py):
  this selection does not include SH0ES calibration. Its original
  [data release](https://github.com/PantheonPlusSH0ES/DataRelease) is distinct from
  the suite's diagonal-error approximation.
- [Planck 2018 VI, Table 2](https://arxiv.org/abs/1807.06209): the configuration's
  starting values are representative posterior means. They are not a best fit to
  this combined dataset. The reference fixes spatial curvature to zero, total
  neutrino mass to 0.06 eV with one massive species, and N_eff to 3.046; CAMB's
  lens-potential accuracy is 1 and its nonlinear correction is `mead`.

The reported `minus2_loglike` can include dataset-specific additive constants.
It is not a universal χ² distribution, goodness-of-fit probability, or independent
validation of the data used to set the reference point. The sum uses the selected
likelihoods' usual factorization, with their internal covariance treatment. It
must not be combined with the catalogue's overlapping Planck, S8, BAO or Pantheon
summary rows. The parent report's [explicit composition policy](composition.json)
instead selects six distinct laboratory/gravity experiments and includes their
normalized Gaussian densities. It records the inference of independence and the
conditional-error assumptions. The area/total fields are selected-data −2 ln L,
not universal chi-square variates; no cross-area covariance component is allocated
arbitrarily to one area. Different scalar coverage prevents a total comparison.

## Bounded inference and AWS

```sh
nix develop .#cosmology --command cosmology-python physics/scorer/cosmology/run.py \
  --mode mcmc --max-samples 100 --output checker/work/cosmology-pilot
```

This is a reproducible, seeded MCMC **pilot**. Reaching 100 accepted samples does
not establish convergence. The driver reports `convergence_claim: false`; the
chain and progress files must be inspected before any inference. Production
inference needs multiple chains, sufficient effective sample sizes and convergence
diagnostics, plus a reviewed likelihood/model choice.

The cosmology overlay in the root flake imports `legacy/N/src/cloud/nix/worker.nix`, replaces only
its asserted job invocation, and preserves its encrypted storage, private IAM,
SSM-only access and independent shutdown deadline. It does not edit shared N1
infrastructure. Preparation creates a separate state directory under
`checker/work/cloud`; no existing worker stack is applied or destroyed.

`--compute-hourly-usd` records a process-runtime compute estimate. For the
Spot pilot, the supplied $0.1785/hour is the verified on-demand price ceiling,
not the actual time-varying Spot rate. Total EC2 billing
starts at instance launch and includes bootstrap; the cloud ledger must separately
record lifecycle runtime, the verified hourly rate, disk/public-IP cost and any
network or storage charges. A failed or unfinished run remains a failed/pending
result, never a successful reference test.

The local fixed-point evaluation completed on 2026-11-04 (America/Matamoros).
[The retained result](reports/reference-local.json) records all six likelihoods,
verified release metadata, source hashes and a 1.72-second warm evaluation.
The initial installation plus evaluation took 25.8 seconds. Local AWS charge: $0.
The driver reproduces the summed −2 log likelihood, 2446.778303151163, with the
additive-constant caveats above.

## Completed AWS pilot

On 2026-11-05 (America/Matamoros), the one-time Spot worker evaluated all six
likelihoods and saved 100 MCMC samples after discarding 20 accepted burn-in steps.
The fixed-point evaluation, including data installation, took 19.0 seconds; the
sampling pilot took 140.4 seconds. The AWS statistic is 2446.778305266975, differing
from macOS/ARM by 0.00000212 with identical config, driver, Python lock and data
hashes. [The AWS reference result](reports/reference-aws.json) and the original
local result remain preserved without retrofitted comparison metadata.

[The pilot files](reports/pilot-aws/result.json) retain the chain and configuration.
They explicitly claim no convergence; no R−1 result was produced by this short
run. The worker uploaded its artifacts, terminated itself, and all 15 temporary
stack resources were removed. Durable source archives and results remain private.

[The run ledger](reports/aws-runs.json) records all three attempts, including two
cleaned startup failures. For the successful worker, a conservative observed
lifecycle window gives about $0.01018 for Spot compute, 80 GiB gp3 and IPv4;
retained S3/request/transfer charges are separate and billing is not yet reconciled.
The completed snapshot used pinned science packages but fetched Nix's registry
Bash helper. The ledger records that caveat; the next-run configuration pins the
helper too and is not retroactively attributed to this completed run.

## Matched comparison receipt

A fresh local evaluation from the current driver is retained as
[reference-contract.json](reports/reference-contract.json) and is the default
`reference.json` snapshot. It records actual resolved settings and verified file
identities; its statistic is 2446.778303151163. No AWS resources were needed for
this evaluation.

[candidate-point-smoke.json](reports/candidate-point-smoke.json) changes only H0
from 67.36 to 70 within the same LCDM family. It gives 3226.509901318952, with
matching comparison contracts and a difference of 779.7315981677889.
[The comparison receipt](reports/comparison-smoke.json) records that integration
test and its input hashes, including a composed reference total 2259.5264583645403
and smoke total 3039.258056532329. Their difference is unchanged because the six
[scalar fixture predictions](reports/comparison-scalar-smoke.json) are held fixed.
Gaussian normalization constants can be negative in the stated physical units;
the totals have no universal goodness-of-fit interpretation.
This is neither Claude's theory nor a fitted alternative.
Both receipts retain their own local process runtime and zero cloud compute charge.

Reproduce the side-by-side integration check without downloading data:

```sh
python3 physics/scorer/run.py \
  --predictions physics/scorer/cosmology/reports/comparison-scalar-smoke.json \
  --likelihood-report physics/scorer/cosmology/reports/reference-contract.json \
  --theory-likelihood-report physics/scorer/cosmology/reports/candidate-point-smoke.json \
  --output checker/work/comparison-smoke --gaps checker/work/comparison-smoke/GAPS.md
```

Status: local and AWS likelihood evaluations and a bounded sampling pilot completed.
Full explicit-nuisance Plik and converged cosmological inference are not claimed.
