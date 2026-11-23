# Input inventory and its limits

`input_census.build_input_census(catalogue, predictions=None,
likelihood_evaluation=None)` returns a JSON-ready inventory of disclosed inputs.
The catalogue can be its complete document or an entries list. Omitting
`predictions` inventories each entry's reference. Otherwise supply the same plain
prediction mapping or envelope that the scalar scorer accepts.

The result always says `complete: false` and `independent_parameter_count: null`.
It does not establish which theory uses fewer independent parameters. A disclosed
input label, an independent model coordinate, a calibration measurement, a nuisance
parameter and a fitted degree of freedom are different things.

`catalogue_declared_input_count` and `catalogue_input_ids` reproduce the scalar
scorer's contract: union the `input_ids` of non-open predictions, using the entry ID
as fallback for an `input` row without a nonempty list. Open or missing predictions
contribute no inputs. A derived row that omits `input_ids` receives a disclosure
warning; its absence does not mean the calculation uses zero inputs. An explicit
empty list records the author's declaration but is not independently verified.

`inputs` records each ID, category, classification basis and all declarations that
use it. `category_counts` and `declared_inventory_count` include these IDs from both
scalar predictions and an optional likelihood evaluation, including reported fixed
coordinates. They therefore have a
different scope from `catalogue_declared_input_count`. No subtotal is labeled an
independent parameter count.

The four categories are:

- `fundamental`: a conventional reference-model parameter coordinate, including
  measured quantities used instead of equivalent Lagrangian coordinates. This
  does not assert independence or that a candidate theory treats it as fundamental.
- `calibration`: an empirical normalization or correction used by a calculation.
- `nuisance`: an explicitly identified likelihood or experimental nuisance.
- `unclassified`: no explicit role is known. Prefixes such as `particle.` and
  `cosmology.` do not imply a category.

The complete canonical role map is the public
`CANONICAL_CLASSIFICATIONS` dictionary in `input_census.py`. Its calibration
classifications follow the catalogue notes: the empirical hadronic correction,
rest-muon lifetime, Rydberg normalization, CMB temperature, and supplied nuclear
properties and hyperfine calibration in the atomic calculations. The conventional
parameter list is explicit, not inferred from row status or an ID prefix. The
map is a role vocabulary; the original catalogue sources remain the evidence for
the measurements and their use.

A prediction envelope or individual prediction/reference record may provide an
`input_metadata` mapping with a candidate-specific classification. For example:

```json
{
  "predictions": {
    "some.catalogue.id": {
      "value": 1, "uncertainty": 0, "status": "derived",
      "note": "Calculation description", "input_ids": ["my.scale"]
    }
  },
  "input_metadata": {
    "my.scale": {
      "category": "fundamental",
      "note": "Declared length scale supplied to this candidate theory."
    }
  }
}
```

Metadata overrides the canonical category and is labeled `prediction_metadata`;
it is an author declaration, not a verified independence claim. Explicit categories
for the same ID must agree across records and the envelope; conflicts are rejected
rather than resolved by order or silently overridden. Different notes are allowed:
`classification_declarations` retains every note and its originating row or
envelope. An optional `source` uses the catalogue citation/year/URL structure and
is copied into that declaration; otherwise the originating prediction's source is
retained when available. Metadata alone does not add an input. Unused metadata produces a warning.
Open rows contribute neither inputs nor classification declarations.

`source_parameter_count` is an optional positive integer in each input's metadata.
It describes a stated multiplicity, such as the 40 fitted coefficients represented
by `nuclear.av18.nn_parameter_set`. It is preserved with its source and is distinct
from the number of role labels. Conflicting explicit multiplicities for one ID are
rejected. Boolean, zero, negative, fractional and null declarations are invalid;
omit the field when the multiplicity is unknown.

Each output input has `source_parameter_count` (integer or null) and
`parameter_count_basis`. Explicit metadata takes precedence. Every physical
quantity in the explicit canonical map is a scalar coordinate and counts as one;
an actually reported numeric scalar likelihood coordinate also counts as one.
Other labels have unknown multiplicity: neither a role name nor a classification
such as `calibration` is enough to assume one. A string or unevaluated expression
does not establish an unknown coordinate's scalar count.

`source_parameter_tally.known_declared_coefficients` sums only those known
multiplicities once per ID. The tally lists `known_count_input_ids` and
`unknown_count_input_ids`, and whether all listed IDs have counts. Its overall
`complete` remains false. It is a partial sum across disclosed roles, **not** a
total input dimension or a lower bound on independent model complexity: roles can
reuse calibrations, alternative coordinates can overlap, and additional inputs
can still be omitted. The AV18 bundle therefore contributes 40 to this subtotal
while contributing one to the label count. Unknown bundles contribute no invented
number and remain listed as unknown.

`inventory_disclosures` preserves a record's optional `input_inventory_complete`
boolean and `input_inventory_omissions` list with its ID. These remain author
declarations (`independently_verified: false`), and never change the overall
incomplete status. The nuclear recovery row uses this mechanism for its enumerated
EFT calibrations and unenumerated form-factor/normalization inputs.

Existing `nuisance_inputs` strings are preserved with their originating row IDs.
Identical strings are grouped for readability. Their `nuisance_label_count` is
separate: one phrase may bundle several quantities, and different phrases may
refer to the same quantity. It cannot supply a nuisance-parameter dimension.

For likelihood receipts declaring Cobaya in `versions`, the public exact-name
map `COBAYA_PARAMETER_IDS` relates `ombh2`, `omch2`, `tau`, `As` and `ns` to their
catalogue IDs. `H0` has its own ID and `A_planck` is an explicit calibration nuisance.
`mnu` and `omk` map to the neutrino-mass sum and curvature coordinate. When a
receipt contains `parameter_inventory.fixed`, those supplied values are included
alongside `point` with `kind: fixed` or `kind: sampled_point` and their reported
values. A parameter cannot be declared both fixed and sampled. Fixed values are
assumptions, not fitted or independent dimensions; for example fixing curvature
to zero specifies spatial flatness rather than adding a free fit parameter.

Other names, or names from an unidentified engine, remain unclassified even when
their scalar multiplicity is known. Derived output coordinates and priors are not
silently counted as additional inputs. Legacy receipts lacking the inventory keep
a warning that fixed inputs may be missing. Even with it, marginalized nuisances,
fixed backend options and hidden calibrations can be absent, so all inventories
remain incomplete.

Known overlaps produce warnings without merging or subtracting IDs:

- `weak.fermi_constant` and `particle.muon.lifetime`: the catalogue records that
  G_F is extracted from lifetime with electroweak/QED inputs. Two labels can reuse
  calibration information.
- `cosmology.H0` and `cosmology.theta_mc_100`: alternative reference coordinates,
  related through the cosmological model rather than an unconditional alias.
- Rydberg constant, alpha and electron mass: the reference identity
  R∞ = α² m_e c/(2h) prevents interpreting all three labels as independent.

A defensible complexity comparison additionally needs each model's independent
parameter basis, fixed assumptions, calibration provenance and nuisance treatment.
This inventory exposes that missing information instead of assigning an invented
number of free parameters.
