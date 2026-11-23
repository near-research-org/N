# Representative layer tests

`layer_tests.json` contains six hand-curated benchmarks. They are deliberately dated
historical results, not a claim to contain the latest result in every field. Source values
were checked against the linked primary papers or official evaluations. Source-year and
method differences must survive future updates; a new experiment should get a new ID.

| IDs | Evidence and interpretation |
| --- | --- |
| `mechanics.yukawa_range_alpha1.eotwash2020` | [Lee et al. (2020)](https://arxiv.org/abs/2002.11761), abstract: a 95% range exclusion at fixed gravitational-strength amplitude. Newtonian gravity sets the extra amplitude to zero, leaving its range unidentified. Reference remains open for this parameterization; lambda=0 is not invented. |
| `relativity.muon_*_storage_lifetime.bailey1977` | [Bailey et al. (1977)](https://doi.org/10.1038/268301a0), abstract, directly provides both lifetimes and rounded gamma=29.33. Numerical reference is gamma times `particle.muon.lifetime` from the imported PDG snapshot, converted from seconds to microseconds. Beam-distribution/calibration errors are unavailable here, so reference uncertainty is null and the score stays partial. Shared apparatus correlations are flagged. This avoids mixing the Nature values with the different combined number quoted in later reviews. |
| `quantum.chsh.aspect1982` | [Aspect, Grangier and Roger (1982)](https://journals.aps.org/prl/pdf/10.1103/PhysRevLett.49.91), p.93, Eqs.(4–6). Observation 2.697±0.015 has a stated counting standard deviation. The apparatus-specific prediction is 2.70; the paper's ±0.05 describes a bound on effects of detector variations, not a stated one-sigma distribution. Preserve the range in `published_systematic_range`, leave reference sigma null. Neither the ideal maximum nor a fit to the correlation data substitutes for this prediction. Fair-sampling/static-setting limitations remain stated. |
| `qed.orthopositronium_decay_rate.kataoka2009` | [Kataoka et al.](https://arxiv.org/abs/0809.1594), section 4/Fig.4, gives the four-experiment combination 7.0401±0.0007 us^-1 with correlations accounted for by the authors. Do not substitute the single new experiment's asymmetric systematic errors. [Adkins (2005)](https://arxiv.org/abs/hep-ph/0506213), Eq.(1), gives 7.039979(11) us^-1 including the two-loop and then-known higher-logarithmic terms. The historical theory truncation estimate is used as a Gaussian approximation, disclosed in the reference note. Alpha and electron mass are declared dependencies. |
| `thermodynamics.stefan_boltzmann.quinn_martin1985` | [Cohen and Taylor (1987)](https://pml.nist.gov/cuu/pdf/1986RMP.pdf), Eq.(2.19), converts the original [Quinn–Martin 1985](https://doi.org/10.1098/rsta.1985.0058) electrical-substitution calorimetry from NPL watts to SI watts: 5.66959(76)e-8 W m^-2 K^-4. This is an observed radiation normalization, not a duplicate of a theoretical constant. Reference is the Planck-law integral `2*pi**5*k_B**4/(15*h**3*c**2)` using exact revised-SI values, matching [NIST CODATA 2022](https://physics.nist.gov/cgi-bin/cuu/Value?sigma). The historical 134 ppm error dominates the later unit-realization changes. |

FIRAS blackbody-distortion bounds are represented once in Part B by
`cosmology.cmb_mu_abs_limit` and `cosmology.cmb_y_abs_limit` in
`precision.json`; they are not duplicated here. Their reference calculations
remain open, and the full spectral likelihood is pending.

The numerical reference for the two muon rows depends on the pinned particle snapshot;
refreshing that snapshot requires recomputing `29.33 * tau_mu_seconds * 1e6`. The observation
values stay unchanged. The Stefan–Boltzmann reference is computed from exact h=6.62607015e-34
J s, k_B=1.380649e-23 J/K, c=299792458 m/s, without assigning uncertainties to unit definitions.

The two source-supported Gaussian comparisons currently give pulls −0.173 (positronium)
and +1.032 (radiometry). Bell and SR entries disclose missing calibrated prediction
uncertainties. No broad recovery theorem for quantum mechanics, Newtonian mechanics,
statistical mechanics or relativity follows from a representative benchmark.

Still missing here: an independent alpha_s-running calculation; a quantitative Regge
benchmark; a full blackbody spectrum likelihood; and a temperature-series test of the
Stefan–Boltzmann exponent. Part A hadron masses, nuclear binding energies and atomic
ionization energies supply other layers' observations, but unavailable reference
calculations stay open.

Status: sourced empirical benchmarks and conditional numerical comparisons; complete layer
recovery and full likelihoods remain pending.
