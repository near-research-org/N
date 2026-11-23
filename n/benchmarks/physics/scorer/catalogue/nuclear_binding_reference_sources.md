# An independent helium-4 binding reference

The existing `nuclear.binding_per_nucleon.he4` observation can use a conditional
reference from [Pudliner et al., Phys. Rev. C 56, 1720–1750 (1997)](https://arxiv.org/pdf/nucl-th/9705009v1),
Table X: the AV18+Urbana IX Green's-function Monte Carlo ground energy is
**−28.30(2) MeV**. Its positive bare-nuclear binding is therefore
**7075.0 keV/nucleon**, with a **5.0 keV/nucleon Monte Carlo component**.
This replaces an open reference on the existing target; it adds no observation.

The target binding is not a fit input. Sections II and VII A identify the
calibrations: AV18 uses NN scattering and deuteron binding; UIX uses triton
binding and nuclear-matter equilibrium density. Its two coefficients are
`A_2pi = -0.0293 MeV` and `U_0 = 0.0048 MeV`.
[The original AV18 construction](https://arxiv.org/abs/nucl-th/9408016v1)
has 40 adjustable coefficients. The proposed metadata discloses that bundle,
the two UIX roles and external constants; it does not pretend the bundle is one
independent parameter or provide a complete fit-nuisance inventory.

The Table X averaged result is used. In particular, the optional imaginary-time
extrapolation that uses a measured helium excitation is not substituted for it.
The computational trial wave function and auxiliary propagator are variational
devices, not a fit of the measured ground binding. Section VI separately discusses
numerical approximations, including an estimated binding underestimate below
50 keV from the perturbative propagator correction. No complete propagated
calibration/model uncertainty is supplied. Thus `uncertainty` remains null and
`reported_uncertainty` preserves only the published ±5.0 keV/nucleon component;
the scorer must return **partial**, without a calibrated pull or chi-square.

The atomic-mass convention matters even though its correction is much smaller
than the numerical uncertainty. With positive electronic binding energies,

```text
M(H) = m_p + m_e - I(H)/c²
M(He) = M_nucleus + 2m_e - [I(He I) + I(He II)]/c²
B_AME/4 = B_nuclear/4 + [I(He I) + I(He II) - 2 I(H)]/4.
```

[NIST ASD v5.12](https://physics.nist.gov/cgi-bin/ASD/ie.pl?at_num_out=on&biblio=on&e_out=0&el_name_out=on&format=1&level_out=on&seq_out=on&shells_out=on&unc_out=on&units=1)
gives the following adopted conversion inputs:

| Ionization | Energy, eV | Tabulated uncertainty, eV | NIST reference |
| --- | ---: | ---: | --- |
| H I | 13.598434599702 | 0.000000000012 | HDEL |
| He I | 24.587389011 | 0.000000025 | L17714 |
| He II | 54.4177655282 | 0.0000000010 | L19200 |

H I and He II are parenthesized theoretical atomic values in ASD. They are
adopted external conversion calibrations, not additional independent observations
or a new calculation of atomic structure. He I is the already catalogued neutral
helium ionization datum. The correction is **+0.012952071334949 keV/nucleon**,
giving **7075.012952071335 keV/nucleon** in the AME convention. These extra digits
record the unit-convention transformation only. The original AME value remains
7073.9156 ± 0.0002 keV/nucleon; neither it nor its mass covariance is refitted.

The integration proposal is in `checker/work/binding-patch.json`; the root agent
will preserve it under catalogue sources and apply it through the AME generator.
The existing AME likelihood group and correlations must remain, with the added
atomic-conversion/shared-constant correlations.

Status: sourced independent binding calculation conditional on an empirical
nuclear Hamiltonian; total theory uncertainty and general nuclear recovery remain
incomplete. This is neither an N1 proof nor a fundamental-QCD calculation.
