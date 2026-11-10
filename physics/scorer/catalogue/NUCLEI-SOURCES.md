# AME2020 nuclear binding observations

`nuclei.json` supplies 35 Part C entries, one tabulated binding energy per nucleon
for each selected isotope. The selection spans few-body systems (including the
deuteron), light nuclei, the iron/nickel binding maximum, shell closures, heavier
stable nuclei and actinides. It does not duplicate total binding energies or atomic
masses as additional entries.

The source is M. Wang, W. J. Huang, F. G. Kondev, G. Audi and S. Naimi,
[The AME 2020 atomic mass evaluation (II). Tables, graphs and references,
Chinese Physics C 45, 030003 (2021)](https://doi.org/10.1088/1674-1137/abddaf),
Table I. The evaluation methodology is in
[Part I, Chinese Physics C 45, 030002 (2021)](https://doi.org/10.1088/1674-1137/abddb0).
The [AMDC release page](https://amdc.impcas.ac.cn/web/masseval.html) identifies the
machine-readable tables, and the [IAEA-hosted mass table](https://www-nds.iaea.org/amdc/ame2020/mass_1.mas20.txt)
provides the unrounded values used here. The publication is licensed CC BY 3.0;
its authors, title, journal and DOI are retained in each entry.

The release's internal timestamp is 3 March 2021, 22:41. The full downloaded file
has SHA-256 `e8599c6d7f724fac91934e59f1b9de8fb8f63e820f4b39456b790665ed2a3307`.
`sources/ame2020_selected.json` stores its header and the 35 selected lines without
changing their fixed-width text, together with original one-based line numbers.
The selected raw lines also have a digest pinned in the importer. No network is
needed for normal scoring or regeneration.

From the repository root:

```sh
python3 checker/scripts/import_nuclei.py --check
```

Without `--check`, the importer rewrites `nuclei.json` from the stored extract.
`--refresh` downloads the full official source, verifies its pinned hash and
recreates the extract and catalogue. A changed official file is rejected for
review rather than silently updating the measurements.

The fixed-width parser follows the Fortran layout in the file header. Each entry
preserves the original decimal strings, value, published one-standard-deviation
uncertainty, Z, N, A and origin flag. No selected B/A value or error carries `#`,
which AME uses for values informed by extrapolation rather than purely experimental
data. No precision is inferred from the displayed digits.

The AME B/A convention is `[Z M(1H) + N M(n) − M(A,Z)] c² / A`, using atomic
masses. A prediction must use that same convention; substituting a bare nuclear
mass deficit without accounting for electron binding would change the observable.
Errors are copied from AME rather than reconstructed by treating the component
mass errors as independent.

All selected entries share the `ame2020_mass_adjustment` likelihood group and
list one another as potentially correlated. AMDC publishes covariance information,
but transformation to this binding-energy subset, including the common hydrogen
and neutron standards, has not yet been imported. The harness therefore excludes
these rows from aggregate χ², even if a theory provides predictions.

No independent numerical Standard Model calculation is supplied for this set.
Every reference row is explicitly `open`; the observation is not copied into the
reference. In particular, an empirical nuclear interaction fitted to the deuteron
binding energy would have to mark that datum as an input rather than an independent
prediction.

Status: sourced Part C nuclear observations; reference calculations and joint
covariance remain open. No claim of complete nuclear layer recovery is made.
