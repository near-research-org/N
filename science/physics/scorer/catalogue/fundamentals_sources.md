# Fundamental constants: provenance and interpretation

`fundamentals.json` contains 17 Part A rows. Rebuild offline with
`python3 checker/scripts/import_constants.py`. Refresh the twelve selected CODATA
source rows with `python3 checker/scripts/import_constants.py --refresh`.
The importer requires the upstream header to remain **2022 CODATA adjustment**;
an edition change requires manual review. The generated JSON records the SHA-256
of `codata2022-selected.txt`, so source-row changes are visible in the diff.

Sources checked on 2026-11-04 (America/Matamoros):

| Data | Source | Locator |
| --- | --- | --- |
| G, alpha(0), G_F, Rydberg, three nuclear charge radii, five nuclear moments | [NIST CODATA 2022 complete listing](https://physics.nist.gov/cuu/Constants/Table/allascii.txt) | Exact row names preserved in `codata2022-selected.txt` |
| Fermi-definition electroweak vacuum value | [PDG 2025 axion review](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-axions.pdf) and CODATA G_F | p. 1, v = (sqrt(2) G_F)^(-1/2) |
| alpha_s(m_Z²) = 0.1180 ± 0.0009 | [PDG 2025 QCD review](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-qcd.pdf) | Eq. 9.25, p. 42, revised August 2025 |
| sin²(theta_hat_W)(m_Z) = 0.23122 ± 0.00006 | [PDG 2025 electroweak review](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-standard-model.pdf) | Table 10.2, p. 23; PDF updated 15 April 2026 |
| Delta_alpha_had^(5)(m_Z²) = 0.02758 ± 0.00010 | [PDG 2025 electroweak review](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-standard-model.pdf) | Table 10.5, p. 33, experimental-input column |
| Approximate absolute strong-CP bound | [PDG 2025 axion review](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-axions.pdf) | Sec. 89.2.1, p. 1 |

The CODATA numbers are adjusted values, not independent raw measurements. The
published combined standard errors are preserved; a statistical/systematic split
is not fabricated. Charge radii are converted from metres to femtometres. Magnetic
moments use the nuclear magneton, `mu_N`; sign conventions follow CODATA.
The SI-defined constants c, h, e and k_B are deliberately omitted as numerical
observations: their SI values are definitions, not additional measured parameters.

The shared CODATA adjustment is conservatively marked as a likelihood group,
with links to the PDG rows that reuse CODATA masses. The covariance has not yet
been imported, so these rows cannot contribute to an independent-error total.
G and G_F are separate from that group. G_F and v link to the muon lifetime and
lepton masses; v is the same information re-expressed, with first-order propagated
uncertainty, and not an extra fitted input.

The MSbar weak angle is the two-loop inference from the measured electroweak
inputs specified by PDG Table 10.2, not the direct effective-angle measurement
or the global-fit column in Table 10.5. The catalogue and reference share the
same inference, so it earns no independent predictive credit. Its dependencies
include the empirical hadronic running-alpha input, distinct from alpha(0).
That input is counted as a calibration, not an extra fundamental Lagrangian
parameter. Source values are preserved without substituting later PDG masses;
the direct top-mass dependency carries a scheme/interpretation caveat. The QCD average
includes electroweak data and lattice inputs; these dependencies are disclosed.
No full electroweak or QCD-average likelihood is supplied in this milestone.

The strong-CP row is the approximate, hadronic-model-dependent bound on the
**magnitude** of theta_bar. It is not a signed Gaussian datum. PDG does not assign
a precise confidence level to this rounded inferred bound; the catalogue does
not invent one. The reference chooses theta_bar = 0 as a free input. A later
neutron-EDM row must share its correlation/likelihood group.

Nuclear radii and magnetic moments have reference status `open`: this means
the checker has not yet supplied an uncertainty-qualified SM/nuclear calculation.
It does not mean those theories cannot describe the observables. Rydberg and the
Fermi vacuum value are marked input because replaying the same adjusted inputs
cannot independently test their defining relations.

Status: sourced Part A data and reproducible import; joint covariance and independent
nuclear reference calculations remain pending.
