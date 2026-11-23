# Precision and tension benchmarks

`precision.json` contains twelve Part B rows transcribed from the sources below.
Checked on 2026-11-04. These are dated benchmarks, not an exhaustive claim about the
latest value of every observable. IDs keep historical measurements distinct.

| Entries | Measurement source and locator | Reference source and locator |
| --- | --- | --- |
| `cosmology.H0_shoes_2022` | [Riess et al. 2022](https://arxiv.org/abs/2112.04510v3), abstract: 73.04 ± 1.04 km s⁻¹ Mpc⁻¹, including systematics | [Planck2018 VI](https://arxiv.org/html/1807.06209v4), Table 2 baseline TT,TE,EE+lowE+lensing: 67.36 ± 0.54 |
| `qed.muon_anomaly_2021_history` | [Abi et al. 2021](https://arxiv.org/abs/2104.03281), BNL+FNAL Run-1 world average | [TI2020](https://muon-gm2-theory.illinois.edu/white-paper-20/), Eq. 8.12 |
| `qed.muon_anomaly_2025` | [Aguillard et al. 2025](https://muon-g-2.fnal.gov/result2025.pdf), abstract, final world average | [TI2025](https://muon-gm2-theory.illinois.edu/white-paper-25/), Eq. 9.4 |
| `cosmology.S8_kids1000_2021_history` | [Asgari et al. 2021](https://doi.org/10.1051/0004-6361/202039070), Table 3 COSEBIs MAP + PJ-HPD | Planck2018 VI Table 2 baseline: 0.832 ± 0.013 |
| `cosmology.S8_kids1000_metacal_2026` | [Yoon et al. 2026](https://arxiv.org/abs/2510.01122v2), abstract, version 2 November 2026 | Same Planck baseline |
| `cosmology.lithium7_plateau_no_depletion` | [PDG2025 BBN](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-bbang-nucleosynthesis.pdf), Eq. 24.4 | [Yeh et al. 2022](https://arxiv.org/html/2207.13133v2), Eq. 22 |
| `cosmology.deuterium_pdg2025`, `cosmology.helium4_pdg2025` | PDG2025 BBN Eqs. 24.2 and 24.3 | [Yeh et al. 2022](https://arxiv.org/html/2207.13133v2), Eqs. 20 and 19 |
| `cosmology.N_eff_planck_bao` | Planck2018 VI abstract and conclusions: 68% interval 2.99 ± 0.17 (Table 4 instead gives 95% intervals) | [Bennett et al. 2021](https://arxiv.org/abs/2012.02726v3), abstract: 3.0440 ± 0.0002 |
| `cosmology.cmb_temperature` | [Fixsen2009](https://arxiv.org/abs/0911.1955), combined literature value | Empirical normalization input |
| `cosmology.cmb_mu_abs_limit`, `cosmology.cmb_y_abs_limit` | [Fixsen et al. 1996](https://arxiv.org/abs/astro-ph/9605054), abstract, 95% absolute-amplitude limits | Open quantitative reference calculation |

The muon anomaly values in both collaboration tables are scaled by 10⁻¹¹. The
stored values are dimensionless. The 2021 comparison is approximately 4.22σ;
TI2025 versus the final 2025 world average is approximately 0.60σ. They share
experimental data. TI2025 changes the hadronic-vacuum-polarization prescription;
it does not establish agreement among all HVP methods.

The two KiDS rows use the same survey and different shape analyses. The historical
PJ-HPD interval is not a Gaussian standard deviation. The displayed pulls
(approximately 2.67 and 1.80) are local approximations, not substitutes for the
published multidimensional tension statistics.

Lithium is an explicitly conditional diagnostic. Stellar destruction can change
the surface abundance; PDG consequently describes it as a lower bound on the
primordial abundance. The displayed 4.72σ difference assumes no depletion and
is excluded from the summed χ². This is not a verdict on fundamental physics.

All three light-element references use the 2022 updated calculation of Yeh,
Shelton, Olive and Fields, section 2.1: D/H = (2.506 ± 0.083) × 10⁻⁵,
Yp = 0.2467 ± 0.0002, and Li/H = (4.96 ± 0.70) × 10⁻¹⁰. These are the
fixed-N_nu=3 predictions with published one-sigma errors, using the Planck
`base_yhe_plikHM_TTTEEE_lowl_lowE_post_lensing` chain, updated deuterium rates,
and neutron lifetime 878.4 ± 0.5 s. The light-element observations are not fitted
to produce those predictions. The chain lets helium vary rather than enforcing
BBN, and so differs from the Part A six-parameter baseline; the shared CMB data
remain correlated. Contextual nuclear-rate and neutron-lifetime inputs are
recorded as `nuisance_inputs`; they are not yet a complete input inventory.

All cosmology summaries require joint likelihoods or prediction covariances and
are excluded from an independent χ² total. Planck-derived H₀/S₈ predictions and
BBN share cosmological inputs. The Planck N_eff extension also reuses baseline
CMB data. The two FIRAS limits are retained as limits, with no invented Gaussian
errors; standard cosmology's small physical distortions are not replaced by exact
zero. The present CMB temperature is an input.

Status: sourced numerical benchmark infrastructure; joint likelihoods, complete
input dependencies, locally executable BBN calculations and several quantitative reference
predictions remain pending.
