# PDG Part A provenance

The frozen import contains **192** masses, total widths and lifetimes from the
2026 Review of Particle Physics: 185 two-sided summaries and seven limits. It
samples established particle families from the light hadrons through bottomonium
and heavy baryons. It does not pad the catalogue with antiparticle copies,
alternative units, or hundreds of branching fractions. Magnetic moments and
charge radii belong to the separate CODATA import.

The source is `pdg==2026.0`, bundled database edition 2026, released May 30, 2026.
The catalogue and lossless selected records in `sources/pdg-summaries.json` record
the database SHA-256, source citation and the CC BY 4.0 attribution. Each observation
links its PDG property identifier. The database/API version pins its source even
if the live property page later changes. Refresh and verify from the repository root:

```sh
uv run --python 3.12 --with pdg==2026.0 python checker/scripts/import_pdg.py
uv run --python 3.12 --with pdg==2026.0 python checker/scripts/import_pdg.py --check
```

The importer reads the official [Python API](https://pdgapi.lbl.gov/doc/pythonapi.html)
in pedantic mode. It explicitly selects property IDs and requires one unambiguous
summary. K-short uses the CPT-assuming result, identified by its comment. The
selection fails closed on unsupported ranges, missing numbers or missing errors;
it never synthesizes a lifetime from a width or vice versa.

Errors retain the two source sides and their already-applied PDG scale factor.
For the five quark masses, the source prints **90% confidence intervals**, despite
the familiar ± notation. Dividing their errors by 1.645 reverses the stated PDG
construction to recover scaled one-standard-deviation errors; the original
interval and confidence level remain in the record. Mass schemes are explicit:
MSbar at 2 GeV for u/d/s, MSbar at their own mass for c/b, and direct-reconstruction
mass for the top. See the [quark summary](https://pdg.lbl.gov/2026/tables/rpp2026-sum-quarks.pdf)
and [quark review §60.4](https://pdg.lbl.gov/2026/reviews/rpp2026-rev-quark-masses.pdf).

Six bottomonium masses have a second parent-Upsilon uncertainty printed in the
source but absent from the API's numeric error fields. The importer explicitly
checks these published components and combines them in quadrature. It retains
the historical parent-mass evaluation, without silently substituting today's
parent mass. The shared parent error is flagged as correlated. See, for example,
the [χb0(1P)](https://pdg.lbl.gov/2026/listings/rpp2026-list-chi-b0-1P.pdf)
and [χb0(2P)](https://pdg.lbl.gov/2026/listings/rpp2026-list-chi-b0-2P.pdf) listings.

The correlation flags are conservative: same-particle line-shape properties,
quark-mass determinations, CODATA inputs, and explicitly shared bottomonium parent
masses are withheld from a naïve independent sum. PDG fit-type `FC` alone does
**not** mean that two different rows share data. Such fitted summaries without
imported covariance are separately marked unresolved. Correlation review is
incomplete; these flags are not a claim to provide the full PDG covariance.

Reference masses that calibrate free Standard Model parameters are `input` (11
rows), using canonical catalogue IDs to avoid counting aliases twice. Most other
reference calculations are explicitly `open`: an observation is not a Standard
Model calculation. Three independent electroweak determinations are imported:
W mass and width from the [2026 W review, page 3](https://pdg.lbl.gov/2026/reviews/rpp2026-rev-w-mass.pdf)
(excluding both W measurements from the fit), and Z width from the indirect
column of [EW Table 10.5](https://pdg.lbl.gov/2026/reviews/rpp2026-rev-standard-model.pdf).
The source fit's parameter selection is preserved, and its results are not
summed as independent χ² terms against rows used by that fit.

The Higgs width has a published 4.1 MeV benchmark at exactly 125 GeV with a 1.37%
error in the [Higgs review, page 19](https://pdg.lbl.gov/2026/reviews/rpp2026-rev-higgs-boson.pdf).
Its source benchmark is preserved, but the scoring uncertainty remains **null**:
we have not reevaluated the width or propagated the mass uncertainty at the
catalogue's 125.13 GeV. It must remain partial, and the on/off-shell coupling
assumption of the measured width is disclosed.

Status: sourced Part A data and literature reference predictions; hadronic reference
calculations, full covariance, and current-mass Higgs-width propagation remain pending.
