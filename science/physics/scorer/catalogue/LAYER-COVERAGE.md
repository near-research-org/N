# Established-layer coverage

A large observation count is not a proof that an established layer has been
recovered. This inventory distinguishes available targets from quantitative
reference calculations. Part C targets supplement, rather than duplicate, the
particle-property catalogue in Part A.

| Layer | Available targets | Remaining work |
| --- | --- | --- |
| Newtonian mechanics | A short-range inverse-square/Yukawa range search; a fixed-range amplitude in `mechanics_recovery.json` with the well-defined Newtonian prediction alpha = 0 | The published amplitude confidence interval is retained without converting it into a standard deviation. These test a specified additional force, not every Newtonian dynamical regime. |
| Special relativity | Stored positive- and negative-muon lifetimes; a calibrated Ives–Stilwell optical Doppler identity with exact SR prediction zero | The optical test has a calibrated pull. Original muon beam calibration and covariance are still required for lifetime pulls. |
| Quantum mechanics | A historical Aspect CHSH correlation experiment | The apparatus-specific prediction must retain its non-Gaussian systematic range; more modern tests and other quantum phenomena remain. |
| Thermodynamics/statistical mechanics | FIRAS blackbody-distortion limits (Part B: `cosmology.cmb_mu_abs_limit`, `cosmology.cmb_y_abs_limit` in `precision.json`) and Quinn–Martin absolute Stefan–Boltzmann radiometry (Part C) | Full spectral likelihood and a temperature-series test of the Stefan–Boltzmann exponent are not yet supplied. |
| QED | Orthopositronium decay | One precision prediction does not establish all QED limits or atomic radiative corrections. |
| QCD | Four independently calculated lattice QCD+QED hadron mass splittings; three five-loop running-coupling predictions from an independent lattice boundary; a leading-trajectory Regge curvature target | Lattice and running comparisons are conditional on disclosed calibration inputs. No independent QCD prediction of the Regge curvature has been imported. Shared uncertainties prevent a naive sum of these pulls. |
| Nuclear physics | 35 AME2020 binding energies per nucleon; an independent conditional helium-4 GFMC binding prediction; a deuteron-shape calculation tested through D2 hyperfine coupling | Mixed/partial error budgets are displayed without Gaussian pulls. Nuclear-force calibration inputs are disclosed. Other binding predictions and transformed AME covariance remain open. |
| Atomic/chemical structure | 40 NIST ASD first-ionization energies; independent two-electron helium dynamic-polarizability and metastable-ionization calculations | The tune-out benchmark has a diagnostic pull. Ionization keeps the published uncertainty components without inventing a Gaussian total. General many-electron and chemical calculations remain open. |

The detailed provenance and limitations are in `LAYERS-SOURCES.md`,
`NUCLEI-SOURCES.md`, `LAYER-TESTS-SOURCES.md`, `mechanics_recovery_sources.md`,
`layer_recovery_sources.md`, `QCD-RUNNING-REGGE-SOURCES.md` and
`atomic_recovery_sources.md`, `nuclear_recovery_sources.md` and
`nuclear_binding_reference_sources.md`. The report must keep unresolved
predictions visible; an observed quantity is never promoted into a reference
prediction merely because the established theory qualitatively explains it.

Status: representative observations and selected empirical comparisons; full
layer recovery and several joint likelihoods remain pending.
