# Z partial-width benchmarks

Sources checked 2026-11-05. These rows pin the final 2006 LEP extraction and a
separately calculated 2018 SM benchmark; they are not presented as a new fit or
as the newest luminosity reanalysis.

[LEP/SLD final report](https://arxiv.org/pdf/hep-ex/0509008), Table 7.1,
provides 83.985 ± 0.086 MeV per massless charged-lepton species, 1744.4 ± 2.0 MeV
hadronic, and 499.0 ± 1.5 MeV invisible, assuming charged-lepton universality.
The last quantity is obtained by subtraction. The three published correlation
coefficients are converted to a covariance matrix without inventing additional
precision. Shared total-width/mass inputs are declared, preventing a separate
independent sum with the existing Z observables.

[Dubovyk et al.](https://arxiv.org/pdf/1804.10236), Table 5 and equation (13),
provide the independent SM calculation. The stored values use X0 at the printed
parameterization origin: MH=125.7 GeV, mt=173.2 GeV, MZ=91.1876 GeV,
alpha_s=0.1184 and total Delta-alpha=0.059. Equation (13)'s Higgs origin differs
from the 125.1 GeV point in Table 1; they are not conflated. Hadronic and invisible
predictions are explicit sums of the published partial-width coefficients.
Section 4 converts predictions to the experimental running-width convention.

These parameterization coefficients are fitted to calculated theory points,
not to the measured partial widths. Table 6 gives intrinsic truncation estimates,
not the full parameter-propagated covariance. References are therefore derived
conditional central values with unknown total uncertainty, so no calibrated
pull or chi-square is produced. The source's parameter-scan ranges and
interpolation tolerances are not statistical errors.
