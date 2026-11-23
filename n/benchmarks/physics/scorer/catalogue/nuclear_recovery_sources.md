# Conditional deuteron recovery

`nuclear_recovery.json` adds one observable: the D2 ground-vibrational, first
rotational-state tensor hyperfine coupling. It tests a nuclear shape prediction
through an independently calculated molecular response. It does not add the
inferred quadrupole moment as another observation.

The measurement is `d = 25.2414(14) kHz` from [Code and Ramsey, Phys. Rev. A 4,
1945 (1971)](https://journals.aps.org/pra/abstract/10.1103/PhysRevA.4.1945), whose
abstract states the value directly. The measurement is also reproduced in
Puchalski et al., Table II. No separate statistical/systematic breakdown is given.

[Filin et al., Phys. Rev. C 103, 024313 (2021)](https://arxiv.org/pdf/2009.08911v1)
provides the nuclear prediction `Q_d = 0.2854 (+0.0038/-0.0017) fm²` in Eq. (65)
and Table I. It uses chiral nuclear forces and electromagnetic currents. Its two
electromagnetic contact combinations are fitted to electron-deuteron form
factors at finite momentum; the molecular coupling is not fitted. The paper's
error budget includes a 68% Bayesian truncation interval, fitted-parameter
uncertainties and variation of the fitting range. Those components do not define
a complete Gaussian likelihood. Sec. II D identifies the scattering data used;
Sec. VII A specifies the fit, including ignored data-point correlations.

[Puchalski, Komasa and Pachucki, Phys. Rev. Lett. 125, 253001
(2020)](https://arxiv.org/pdf/2010.06888v2) supplies the independent nonadiabatic
molecular calculation: Table II gives `q = 0.3352307(7)` atomic units and
`d1 = 2.7376260374(12) kHz`. Inverting their Eq. (23), using `d = d1 - d2`, gives

```
a0 = alpha / (4 pi R_inf)
C  = (2 R_inf c / 1000) q / (10 a0_fm²)
d_prediction_kHz = d1_kHz + C Q_d_fm²
```

The numerical coefficient is `78.7674071634 kHz/fm²`. The calculation uses the
existing [CODATA 2022](https://physics.nist.gov/cuu/Constants/Table/allascii.txt)
alpha and Rydberg values and exact SI `c`; alpha and electron mass are the
canonical parameter roles, since R_inf is their dependent combination. The
molecular wave function is the published 2020 calculation, not a recalculation
with 2022 constants. The conversion-constant update is negligible at the quoted
nuclear precision.

The resulting prediction is `25.2178440 kHz`, with propagated budget
`+0.2993192/-0.1339113 kHz`. Each nuclear error is scaled by `C`. Numerical
molecular errors are propagated. Puchalski's
relative `alpha²` allowance for missing molecular relativistic/QED effects is
applied conservatively to both coupling terms, summed linearly before the final
diagnostic quadrature. The allowance is `0.0013429 kHz`; constant uncertainty is
below `7e-9 kHz`. This propagation is an explicitly approximate uncertainty
model, not a new published precision result. The JSON preserves that budget in
`reference.reported_uncertainty`, labelled as a mixed budget rather than a standard deviation, and sets
`reference.uncertainty` to null. The observation lies inside the reported budget,
but the checker computes no calibrated pull or chi-square from it. The resulting
verdict is partial.

The calibration inventory remains substantial. [Reinert, Krebs and Epelbaum,
Phys. Rev. Lett. 126, 092501 (2021)](https://arxiv.org/pdf/2006.15360) specifies
30 contact parameters and three pion-nucleon couplings fitted to nucleon
scattering, deuteron binding and coherent np scattering. Table S1 also lists
ten Roy–Steiner LECs and other supplied constants. The 25 isospin-invariant
contact names follow [the 2018 partial-wave basis, Appendix A and Eq.
(2.17)](https://arxiv.org/pdf/1711.08821). The JSON enumerates this source-force
inventory, plus the two electromagnetic current coefficients. It is deliberately
broader than the minimal deuteron-channel dependence. Empirical nucleon
form-factor coefficients and normalization nuisance parameters are explicitly
unresolved; `input_inventory_complete` is false. These calibration labels are
not extra fundamental Standard Model parameters or an independent parameter count.

Reproduce and verify without network or third-party packages:

```sh
python3 checker/scripts/import_nuclear_recovery.py --check
```

Validation also inverts the conversion using measured `d` as a separate sign/unit
check: it gives `Q_d = 0.285699057 fm²`, matching Puchalski's reported inference.
That measurement is never used to construct the nuclear prediction.

Status: numerical composition of published conditional reference calculations;
no N1 proof and no new ab initio nuclear run. One deuteron shape benchmark is
covered; independent AME binding-energy recovery and broader nuclear structure
remain incomplete.
