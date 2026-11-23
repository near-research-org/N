# Atomic and particle precision addendum

Six rows add missing precision coverage without adding duplicate radii or masses.
The electron anomaly is **one observation** with two alternative historical
reference calibrations. The Rb2020 calibration is the scored reference; Cs2018
is preserved in `reference_alternatives.cs2018_history` and in the table below,
without increasing the observation or coverage denominator. The shared data
remain excluded from summed χ². Every limit retains its confidence level and
has no invented Gaussian uncertainty.

## Electron magnetic anomaly

[Fan et al., PRL 130, 071801 (2023), Eq. 6](https://cfp.physics.northwestern.edu/documents/2023MeasurementElectronMangeticMoment.pdf)
measures `g/2=1.00115965218059(13)`. Subtracting one gives
`a_e=0.00115965218059 ± 1.3e-13` without loss of numerical precision.

The reference values come from **one consistent 2021 calculation snapshot**:
[Laporta, “Climbing the mountain: the electron g−2,” slide 5, December 10, 2021](https://agenda.infn.it/event/28554/contributions/148215/attachments/86994/116052/laporta_ettore.pdf).
Its numbers, in units of `1e-12`, are:

| Independent α calibration | a_e | α error | Five-loop QED error | Hadronic error |
| --- | ---: | ---: | ---: | ---: |
| Cs 2018 | 1159652181.606 | 0.228 | 0.011 | 0.012 |
| Rb 2020 | 1159652180.254 | 0.093 | 0.011 | 0.012 |

Each marginal error combines those three components in quadrature. With the
2023 observation the prediction-minus-observation pulls are approximately
**+3.864σ** (Cs) and **−2.091σ** (Rb). The α inputs are the independent recoil
measurements of [Parker et al. (2018)](https://doi.org/10.1126/science.aap7706)
and [Morel et al. (2020)](https://doi.org/10.1038/s41586-020-2964-7), not an α
inferred from the electron anomaly or the combined CODATA adjustment.

This observation’s reference comparisons are labeled historical because the tenth-order QED contribution was
revised in [Aoyama et al., PRD 111, L031902 (2025)](https://doi.org/10.1103/PhysRevD.111.L031902).
Updating that calculation is a remaining task; neither number is advertised as
the current electron discrepancy. Canonical `input_ids` name the same physical
parameters used elsewhere, while `alpha_input` preserves the actual independent
calibration used here.

## Neutron beam versus bottle

The row is the **experimental difference**, not a fitted absolute-lifetime
prediction. It subtracts [Musedinovic et al., PRC 111, 045501 (2025)](https://journals.aps.org/prc/abstract/10.1103/PhysRevC.111.045501)
`877.83 ±0.22(stat) +0.20/-0.17(syst) s` from
[Yue et al., PRL 111, 222501 (2013)](https://arxiv.org/abs/1309.2623v2)
`887.7 ±1.2(stat) ±1.9(syst) s`. The result is **9.87 s**. For independent methods,
statistical and systematic contributions add in quadrature. Because the bottle
term is subtracted, its upper error contributes to the difference's lower error.
The common-lifetime null has a marginal pull of **−4.354σ**.

The published journal abstract reports **877.83 s**; the earlier
[arXiv version](https://arxiv.org/abs/2409.05560) and the PDG listing use **877.82 s**.
This catalogue explicitly pins the journal value rather than silently averaging
versions. The [PDG neutron listing](https://pdg.lbl.gov/2026/listings/rpp2026-list-n.pdf)
describes the method disagreement. Its Part A average uses the bottle data, so
this contrast must not be counted independently of that average. The null tests
method agreement after ordinary corrections; it is not a computation of neutron
lifetime from CKM and axial parameters.

## Dipole moments, proton decay and hydrogen

- [Roussy et al., Science 381, 46 (2023)](https://jila-pfc.colorado.edu/sites/default/files/2023-08/eEDM_Science_2023.pdf):
  `|d_e| < 4.1e-30 e cm` at 90% confidence. This folded-Gaussian limit assumes
  `C_S=0`; it is not the joint bound allowing an electron-nucleon coupling.
- [Abel et al., PRL 124, 081803 (2020), Eq. 7](https://arxiv.org/abs/2001.11966):
  `|d_n| < 1.8e-26 e cm` at 90% confidence. The signed result and its statistical
  and systematic errors remain in metadata. The strong-CP-angle constraint
  shares this evidence. Both EDM reference computations remain open.
- [Takenaka et al., PRD 102, 112011 (2020)](https://arxiv.org/abs/2010.16098v2):
  `τ/B(p→e⁺π⁰) > 2.4e34 years` at 90% confidence is represented equivalently by
  a partial-rate upper bound `B/τ < 1/(2.4e34) yr^-1`. The renormalizable SM
  reference rate is zero for this ΔB=1 channel; the symmetry assumption is
  discussed by [Bas i Beneito et al., PRD 113, 055021 (2026)](https://journals.aps.org/prd/abstract/10.1103/dlq2-9yl8).
  This is a channel-specific constraint, not the inclusive proton lifetime.
- [Matveev et al., PRL 110, 230801 (2013)](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.110.230801):
  hydrogen `1S–2S = 2466061413187018 ±11 Hz`. No independent reference prediction
  is imported: a calculation using constants fitted to that spectroscopy needs
  the fit covariance or a fit excluding this datum.

Status: sourced precision observations and dated marginal comparisons; current electron
QED update, independent hydrogen/EDM calculations, and full likelihoods remain pending.
