# Atomic and chemical layer sources

`layers.json` contains 40 evaluated first-ionization energies. It covers every
neutral atom from helium through krypton, plus Cs, Ba, Au, Hg and Pb: periodic shell
structure and representative heavy atoms with stronger relativistic corrections.
There is one physical quantity per atom. These are not duplicate unit conversions
or already-listed particle masses.

The source is [NIST ASD v5.12 (2024)](https://physics.nist.gov/PhysRefData/ASD/ionEnergy.html),
queried as neutral `H-U I`, CSV, eV, with explicit uncertainty and bibliography
fields. The precise query is recorded in the importer and each entry. The original
CSV is `sources/nist-asd-neutral-ionization-v5.12.csv` (SHA-256
`ba0431617d201c005cb6458d83ddfb531fc5af203e12113cbc2350ae03e73b0a`).
Downloaded November 4, 2026, America/Matamoros; the NIST server's UTC citation date
is November 5. NIST's own output identifies version 5.12 and publication year 2024.
Each entry preserves the original decimal strings and ASD bibliographic IDs.

The [ASD ionization help](https://physics.nist.gov/PhysRefData/ASD/Html/iehelp.html)
explains the flags: square brackets denote semiempirical estimates, parentheses
purely theoretical values. Both are excluded. In particular, the extremely precise
hydrogen value is theoretical and is not admitted as an experimental test of the
same theory. All selected rows have a published numerical uncertainty. The
[ASD uncertainty convention](https://physics.nist.gov/PhysRefData/ASD/Html/lineshelp.html)
states that its uncertainties are intended at one standard deviation. The importer
uses these directly; it does not estimate uncertainty from significant figures.

Shared ASD bibliographic IDs are flagged as possible correlations. This is a
conservative warning about shared evaluation/source data, not an assertion that
all results in one paper have nonzero covariance. No covariance matrix is supplied,
so these rows cannot be combined as independent measurements in a chi-square sum.
No cross-paper covariance is inferred from the common NIST publication alone.

All reference rows are `open`: the evaluated data are not independent calculations
of many-electron atomic structure. The catalogue currently supplies targets; an
actual quantified atomic/QED prediction must be imported before it establishes
reference coverage of this layer.

Rebuild offline:

```sh
python3 checker/scripts/import_layers.py
python3 checker/scripts/import_layers.py --check
```

`--refresh` fetches the official query, but rejects changed source bytes until the
new version and values have been reviewed and the pinned hash explicitly updated.
The original snapshot is left unchanged if that validation fails.

Status: sourced observations and reproducible import; quantitative reference
atomic-structure calculations pending.
