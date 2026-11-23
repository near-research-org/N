# Mixing and cosmology provenance

`python3 checker/scripts/import_mixing_cosmology.py` regenerates the 19 entries
offline from the source transcription in that script. Sources were checked on
2026-11-04. These are pinned editions, not a claim to track the latest fit.

- CKMfitter method: Ceccucci, Ligeti and Sakai, *CKM Quark-Mixing Matrix*,
  PDG 2025 update, [Eq. (12.26), PDF page 12](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-ckm-matrix.pdf).
  The four Wolfenstein coordinates encode CKM angles and the CP phase without
  counting redundant parameterizations as additional measurements. The fit uses
  the CKMfitter method cited in references 6 and 111 of the review. Equation
  (12.28) gives the equivalent standard angle/phase parameterization, which is
  not counted again here.
- NuFIT 6.0: Esteban et al., JHEP 12 (2024) 216,
  [Table 1, PDF page 8](https://arxiv.org/pdf/2410.05380).
  Selected column: **IC24 with SK atmospheric data, normal ordering**. All six
  quoted intervals refer to that ordering's local best fit. Angles, rather than
  their squared sines, are stored once. The Dirac phase is periodic modulo 360
  degrees; its likelihood is strongly non-Gaussian. No absolute neutrino masses,
  Majorana phases, or ordering significance are inferred from these six numbers.
- Planck Collaboration, *Planck 2018 results VI*, A&A 641 (2020) A6,
  [Table 2, PDF page 16 and section 3.2, page 17](https://arxiv.org/pdf/1807.06209v4).
  Selected column: **TT,TE,EE+lowE+lensing**, baseline Plik, 68% intervals. The six
  base parameters are supplemented by H0, Omega_Lambda and Lambda. The scalar
  amplitude is converted from 10^9 A_s; Lambda retains the source's natural-unit
  eV² convention. The source distinguishes theta_MC (approximation) from the
  exact theta_star; this catalogue uses theta_MC. The model fixes total neutrino
  mass to 0.06 eV and assumes spatial flatness.

Every reference row is **input**: these values were inferred by fitting the
reference framework to the same underlying data. In particular H0, Omega_Lambda,
and Lambda share the six cosmology input IDs and add no independent free inputs.
They are not independent successful predictions. All rows in each source fit are
cross-linked and assigned a likelihood group. No covariance matrix was invented;
until joint likelihoods are installed, only explicitly labelled marginal
diagnostics are available. These model-conditional CMB parameter summaries do
not constitute a general test of a different cosmological theory.

Status: sourced catalogue infrastructure; full joint likelihoods remain pending.
