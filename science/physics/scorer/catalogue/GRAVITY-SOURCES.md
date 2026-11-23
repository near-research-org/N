# Gravity benchmarks: source and scoring decisions

`gravity.json` contains 11 published benchmarks checked against primary sources on
2026-11-04. This is a selected set, not a claim to contain every current gravity result.

- **MICROSCOPE:** [Touboul et al. (2022)](https://arxiv.org/abs/2209.15487),
  final titanium/platinum result. Statistical and systematic errors are retained
  separately. The diagnostic total uses their quadrature, explicitly assuming an
  independent Gaussian systematic scale. GR's composition-dependent parameter is zero.
- **Gravity Probe B:** [Everitt et al. (2011)](https://arxiv.org/abs/1105.3456),
  Tables II–III. Both joint drift measurements are retained, with published total
  one-sigma errors and statistical components. The two directions share the
  experiment's covariance. Published nominal GR rates have no quoted theoretical
  error: `null` is preserved, so they remain partial rather than receiving invented
  statistical precision. Their missing cross-covariance also prevents a joint χ².
- **Hulse–Taylor:** [Weisberg and Huang (2016)](https://arxiv.org/abs/1606.02744),
  section 5.2 and Table 3. Use the corrected orbital-decay ratio, not the uncorrected
  period derivative. Its uncertainty already incorporates the comparison; the
  reference ratio one is exact by construction. The prediction is conditional on
  orbital/mass inference and the Galactic correction.
- **Double Pulsar timing:** [Kramer et al. (2021)](https://arxiv.org/abs/2112.06795),
  Table V and equation (48). The decay, Shapiro-shape and Einstein-delay ratios use
  published 68% errors. Their mass estimates come from the remaining timing
  parameters. They share observations and fitted parameters; marginal pulls are
  displayed, but no independence or full joint likelihood is asserted.
- **Double Pulsar spin:** [Breton et al. (2008)](https://arxiv.org/abs/0807.2644),
  page 5, Table 1 and notes 22/24. Preserve the asymmetric 68% observational interval
  and the published mass-propagated GR uncertainty. Conservatively link it with the
  timing tests because their reference calculations share orbital/mass inputs.
- **S2 precession:** [GRAVITY Collaboration (2022)](https://arxiv.org/abs/2112.07478),
  section 4. Select the single-S2 updated-zero-point fit. Do not add the overlapping
  2020 detection or the four-star fit as independent measurements. The GR scale
  parameter equals one; orbit, mass, distance and reference-frame parameters are
  nuisance inputs, not fundamental theory constants.
- **Cassini:** [Bertotti, Iess and Tortora (2003)](https://doi.org/10.1038/nature01997),
  abstract, with the one-sigma convention verified on the first slide of the
  [author presentation](https://www.oca.eu/Mignard/Grex/Presentations_pdf/Grex04_B_Bertotti.pdf).
  Store the signed measurement of gamma minus one. The GR value is zero.
- **GW170817 propagation:** [Abbott et al. (2017)](https://arxiv.org/abs/1710.05834),
  section 4.1 and equation (1). One conservative absolute-speed bound represents the
  published asymmetric interval; its original endpoints remain in metadata. It
  depends on a 0–10 s emission-lag assumption. It is neither a Gaussian uncertainty
  nor a confidence interval with a specified probability. Compatibility with the
  bound is partial, and it never contributes a Gaussian χ².

`reference.nuisance_inputs` records contextual fitted quantities without counting
orbital initial conditions as additional fundamental constants. Normalized pulsar
comparisons are conditional tests: a theory altering the timing/mass inference
needs a new forward fit, not only a different ratio inserted into this table.

Status: sourced numerical benchmarks with explicit approximations; shared
covariances, raw-data likelihoods and some theory uncertainties remain pending.
