# Catalogue interchange, version 1

Each JSON file is an object with `schema_version: 1`, `entries: [...]`, and optional
`covariance_groups: [...]`. IDs must be unique across files. Files are read offline.

An entry has `id`, `area`, `part` (A/B/C), `quantity`, `value` (number or null),
`uncertainty`, `units`, `source` (`citation`, `year`, `url`, optional `locator`),
`tests`, `reference`, and `correlated_with` (list of IDs).

`uncertainty` is null (unknown), a nonnegative number (one standard deviation), or
`{"minus": number, "plus": number}`. Optional `statistical` and `systematic` fields
preserve source components; the top-level uncertainty is their published total.
Never invent errors for a range or limit.

Optional `reported_interval: {minimum, maximum, kind}` preserves a finite ordered
interval with its convention in `kind` (for example, "90% credible interval").
Optional `reported_uncertainty: {minus, plus, kind}` preserves nonnegative quoted
errors whose standard-deviation interpretation is unknown. The report displays
these fields, but neither is silently substituted for `uncertainty` in a pull.

Optional positive finite `period` declares a circular measurement in the same units.
Residuals wrap into `[-period/2, period/2)`; the half-period tie maps negative.
Gaussian phase scoring is only a local approximation, not a circular likelihood.

Optional `physical_domain` gives inclusive `minimum` and/or `maximum` bounds on
the encoded quantity, in its units (for example `{"minimum": 0}` for an absolute
difference). Bounds must be finite, and minimum must not exceed maximum. Every
numeric measured, reference or theory value must lie in this domain, including
values supplied with status `open` or unknown uncertainty. A null open prediction
has no numeric value to validate. The domain constrains central values, not error
bar endpoints; it is not a likelihood or a claim of a truncated Gaussian model.

`kind` defaults to `measurement`; alternatives are `upper_limit`, `lower_limit`,
and `unmeasured`. Limits preserve `confidence_level` (fraction, if published).
`note` records assumptions, schemes, scales, caveats and provenance decisions.
Use `likelihood_group` to mark data requiring a joint likelihood; absent covariance
or a full likelihood these rows have diagnostic marginal pulls only, no summed chi-square.

`reference` uses the prediction shape: `value`, `uncertainty`, `status`
(`derived`, `input`, `open`), `note`, plus `source`. Optional `input_ids` identifies
shared free parameters. Fitted values copied from the observation are `input`,
never `derived`. No available quantitative reference calculation means `open`.
`input_ids` on a derived prediction discloses dependencies without converting that
prediction to a fitted datum. Status `input` rows are excluded from chi-square.

Covariance group shape: `id`, `ids` (ordered entry IDs), `matrix` (measurement
covariance in those entries' units), `source`. Supported only for symmetric Gaussian
errors. Prediction uncertainty is added on the diagonal unless its joint covariance
is supplied separately by the predictions document. Unresolved cross-group
correlations exclude affected groups from the total.
Measurement and combined covariance must be positive definite. A prediction
covariance may be positive semidefinite (for example, two perfectly correlated
predictions from one uncertain input); zero-variance rows must have zero covariance.
Validation uses a scale-normalized floating-point tolerance for this PSD check.
Available symmetric Gaussian components also report normalized −2 ln L, including
the determinant of the combined covariance. Wrapped/asymmetric marginal pulls do
not receive that density interpretation.

Predictions can be the plain ID-to-prediction mapping specified in GOAL-CHECKER,
or `{"predictions": {...}, "covariance_groups": [...]}`. Missing IDs are open;
unknown IDs, nonfinite numbers and invalid statuses are errors. Units are exactly
the catalogue units; an optional `units` field must agree.

An envelope may also contain `input_metadata`, mapping input IDs to
`{category, note}`. Categories are `fundamental`, `calibration`, `nuisance` or
`unclassified`; the nonempty note explains the model-specific role. This annotates
declared dependencies, not independent parameter dimension. See `../INPUT-CENSUS.md`.
Individual prediction/reference records can carry the same metadata. An optional
positive-integer `source_parameter_count` preserves a declared coefficient bundle
size with its provenance; conflicting declarations are rejected. Unknown bundle
multiplicities remain unknown, separate from the count of declared input labels.

Native likelihood receipts and optional composition policies are separate CLI
inputs. A policy binds the likelihood contract, selected observation records and
measurement covariance groups, identifies disjoint data and records the
factorization assumptions. The report exposes selected-data area/total −2 ln L
alongside the original scalar chi-square. See `../cosmology/composition.json`.

Status: infrastructure contract; covariance and likelihood support are reported explicitly.
