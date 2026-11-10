# Part B precision additions and coverage audit

Checked against `docs/GOAL-CHECKER.md` on 2026-11-05. The six rows in
`precision_completion.json` cover named tests missing from the earlier catalogue.
They do not assert that Part B, or the reference's predictive coverage, is complete.

| Observable | Measurement | Reference | Treatment |
| --- | --- | --- | --- |
| Hydrogen hyperfine-resolved Lamb interval | 909871.7 ± 3.2 kHz | 909874.2 ± 0.3 kHz | Premeasurement QED calculation; shared calibrations prevent aggregate scoring |
| Hydrogen ground hyperfine interval | 1420405751.768 ± 0.002 Hz | Open | Independent absolute QED/proton-structure calculation not imported |
| First CKM row norm | 0.9983 ± 0.0007 | 1 exactly in three-generation SM | Decay extractions share radiative, lattice and global-fit inputs |
| VLBA solar deflection, γ − 1 | −0.0002 ± 0.0003 | 0 in GR | One independent measurement; local Gaussian approximation to quoted 68% fit interval |
| Mercury ephemeris/perihelion, β − 1 | −0.000143 ± 0.000147 | 0 in GR | Unconstrained fit, with Cassini/solar dependencies preserved |
| CMB temperature-redshift exponent β | 0.009 ± 0.017 | 0 for adiabatic evolution | One Planck cluster fit; shared maps and temperature calibration |

## Primary sources and uncertainty decisions

- **Lamb shift:** [Bezginov et al., Science 365, 1007 (2019)](https://doi.org/10.1126/science.aau7807),
  Table 1 and final result discussion; [accessible original paper](https://indico.cern.ch/event/865272/attachments/1947055/3230507/1007.full.pdf).
  The observable is the directly measured 2S1/2(F=0)–2P1/2(F=1) interval. Its classic
  Lamb-shift counterpart, 1057.8298(32) MHz, is a hyperfine-corrected transformation
  of the same measurement, not another datum. The source's 3.2 kHz total is kept;
  rounded components are preserved without recalculating it.
  [Horbatsch and Hessels, Phys. Rev. A 93, 022513 (2016)](https://arxiv.org/html/1601.01057),
  Table VII, predicts that same resolved interval and labels errors as one standard
  deviation. Its muonic-H radius is 0.84087(39) fm. Its Rydberg calibration uses
  Parthey 2011 spectroscopy and measured hyperfine intervals, not the later 2019
  target or the catalogue's Matveev 2013 central value. Canonical input IDs identify
  physical quantities while the calibration metadata pins the historical inputs.

- **Hydrogen hyperfine:** [Hellwig et al., IEEE Trans. Instrum. Meas. IM-19, 200 (1970)](https://tf.nist.gov/general/pdf/13.pdf),
  page 200 abstract. The original scan visibly gives 2 × 10⁻³ Hz, explicitly one
  sigma; OCR alone misreads the exponent. The two determinations share NBS-III
  cesium calibration and are not counted twice. The Horbatsch-Hessels tables fix
  this interval from experiment. Modern calculations that infer the proton Zemach
  radius from ordinary-H hyperfine splitting do not become independent predictions
  of that same interval; see [Ruth et al., equations 13–16](https://arxiv.org/html/2406.18738v2).
  The reference stays open instead of copying the observation or dropping proton
  structure from the precision comparison.

- **CKM unitarity:** [PDG 2025 Vud/Vus review](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-vud-vus.pdf),
  Eq. (67.21) and §67.3, quotes the first-row sum and its rounded total uncertainty.
  The separate 0.0006 and 0.0004 contributions are from Vud² and Vus², not
  statistical/systematic components. The published sum is not recomputed from
  rounded individual elements. Eq. (67.2) supplies the exact unitary reference.
  The extraction assumes Standard Model radiative corrections, nuclear structure,
  lattice kaon inputs and muon normalization; its global-fit overlap is explicit.

- **Light bending:** [Fomalont et al., Astrophys. J. 699, 1395 (2009)](https://arxiv.org/abs/0904.3992),
  abstract, §§IV–V and Table 5. Subtracting one from γ changes neither its error
  nor its confidence level. The four overlapping analyses become one published
  result. Its quoted symmetric 68% interval is used only as a local Gaussian
  approximation, with source, corona and troposphere nuisance assumptions retained.
  These VLBA data are distinct from Cassini's Shapiro-delay observations.

- **Mercury perihelion:** [Genova et al., Nature Communications 9, 289 (2018), author manuscript](https://ntrs.nasa.gov/api/citations/20180000952/downloads/20180000952.pdf),
  Results p.10, lines 225–230, gives the unconstrained β result. The paper defines
  fit errors using the least-squares covariance and discusses agreement with GR at
  one sigma. The tighter metric/Nordtvedt-constrained solution is deliberately not
  used. The unconstrained result still propagates Cassini's γ uncertainty, fixes
  solar spin and has near-unit β–J2 correlation. No independent Gaussian treatment
  of those shared inputs is claimed, and ephemeris sensitivity bounds are not
  converted to Gaussian errors.

- **T(z):** [Hurier et al., Astron. Astrophys. 561, A143 (2014)](https://arxiv.org/abs/1311.4694v3),
  §7.2, Eq. (15), Table 5 and Figure 7. This is the 813-cluster, 18-bin Planck-only
  exponent, with a flat prior and T0 fixed to 2.726 K. The symmetric fit error and
  the figure's one/two-sigma convention support a local one-sigma approximation;
  it is not an independently reconstructed likelihood. The molecular-absorption
  combination is not another row. Shared Planck maps, FIRAS temperature calibration
  and correlated bandpass treatment are recorded. β = 0 tests adiabatic scaling,
  conditional on photon conservation and fixed constants.

## Remaining named Part B coverage

The catalogue already represents electron/muon anomalies, 1S–2S, proton/deuteron
radii, W/Z masses and widths, weak mixing, neutrino oscillations, neutron lifetime,
proton decay, EDMs, Shapiro delay, Gravity Probe B, both named pulsar systems,
GW170817 speed, an EHT shadow, S2 precession, MICROSCOPE, CMB temperature and
distortions, SH0ES, light-element abundances and S8. Relevant masses, radii and
mixing parameters live in Part A and are not duplicated here. The cosmology driver
supplies Planck, DESI DR2 BAO and Pantheon+ likelihoods, so separate independent
scalar copies would double-count evidence.

The explicit named families still lacking catalogue coverage are:

1. **GW inspiral phase:** the existing graviton-dispersion bound does not substitute
   for the requested inspiral-phase test.
2. **Cluster masses:** these SZ temperature-evolution rows do not test cluster mass
   measurements or a mass-function likelihood.
3. **The Bullet Cluster.**
4. **Galaxy rotation curves from SPARC.**

The requested **ACT/SPT** source complement is also absent from the installed CMB
likelihoods. Its mention by the T(z) paper does not constitute ACT/SPT data ingestion.

Presence is separate from predictive completeness: ground-state H hyperfine,
hydrogen 1S–2S, electron/neutron EDMs, the EHT shadow and CMB distortion bounds
still have open numerical references in the catalogue. Many fitted Part A numbers
are inputs. Shared covariance and full likelihoods remain necessary wherever the
report labels a marginal pull as diagnostic only.

Status: six sourced observations added; five conditional numerical references and
one explicit open reference. No claim that a theory has passed all Part B tests.
