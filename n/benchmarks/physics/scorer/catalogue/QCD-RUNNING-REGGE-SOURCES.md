# QCD running and Regge diagnostics

`qcd_running_regge.json` contains three running-coupling comparisons and one
Regge-curvature target. Rebuild or check without network:

```sh
python3 checker/scripts/import_qcd_running_regge.py --check
```

## Running coupling

The observed couplings use the NNLO+NLLA block of Table 5 in
[Bethke et al. (JADE), EPJC 64 (2009)](https://arxiv.org/html/0810.1389v2):

| Q (GeV) | αs(Q) | Statistical | Experimental | Hadronization | Scale |
| --- | --- | --- | --- | --- | --- |
| 14.0 | 0.1605 | 0.0044 | 0.0065 | 0.0148 | 0.0073 |
| 35.0 | 0.1412 | 0.0009 | 0.0032 | 0.0049 | 0.0047 |
| 43.8 | 0.1297 | 0.0019 | 0.0028 | 0.0033 | 0.0034 |

Each point combines six event shapes. We select three energies rather than duplicate
all event-shape fits. The imported total is the quadrature of the four columns.
Hadronization and scale variations are model errors, not established Gaussian
random variables. The extraction assumes QCD and shares experimental/model
systematics across energies; it cannot substitute for the event-shape likelihood
when testing a theory with different radiation or hadronization.

The independent boundary is the **lattice-only** result αs(MZ)=0.1183(7) from
[FLAG Review 2024, v3, Eq. (399)](https://arxiv.org/pdf/2411.04268v3#page=236).
It excludes the JADE event-shape determination. This is an alternate determination
of the same canonical `strong.alpha_s_mz` input, not another fundamental parameter.
It is not the Part A PDG lattice-plus-nonlattice average. We flag the relation to
that overlapping average and do not sum these rows into independent χ².

The reference integrates the five-loop MSbar beta function of
[Baikov, Chetyrkin and Kühn, PRL 118 (2017), Eqs. (1)–(5)](https://arxiv.org/html/1606.08659v2).
The implementation uses a=αs/π and t=ln(μ²), with five active flavours throughout;
14–91.1876 GeV crosses no quark threshold. MZ=91.1876 GeV fixes the conventional
reference scale. No JADE point tunes the boundary. Prediction errors propagate the
FLAG range by evolving both endpoints and add the four-to-five-loop shift in
quadrature as a truncation proxy, following the paper's order-shift prescription.
That proxy is not a rigorous statistical bound; all resulting pulls are diagnostic.

| Q (GeV) | Calculated αs(Q) | Diagnostic pull |
| --- | --- | --- |
| 14.0 | 0.165837910456 | +0.291 |
| 35.0 | 0.138483989552 | −0.356 |
| 43.8 | 0.133144896898 | +0.585 |

The script checks its one-loop integration against the analytic solution, doubles
its integration steps, and checks reverse evolution. An independent verification
against [CRunDec's Python wrapper](https://github.com/DavidMStraub/rundec-python)
uses:

```sh
uv run --python 3.12 --with rundec==0.7 python \
  checker/scripts/import_qcd_running_regge.py --check --verify-rundec
```

Verified for three, four and five loops at all three energies: maximum absolute
αs difference **1.26×10⁻¹⁰**. Numerical roundoff is far below the imported errors.
Generated values retain twelve significant digits, and the order-shift proxy six,
so regeneration is stable across the checked Python 3.9/3.12 environments.

## Regge curvature

The target is D=M(ρ₃)²−2M(a₂)²+M(ρ⁰)² at J=3,2,1. It reuses exactly the pinned
[PDG API](https://pdg.lbl.gov/2026/api/index.html) masses `pdg.m015m`, `pdg.m012m0`,
and `pdg.m009m0`, converting MeV to GeV. The script calculates first-order marginal
error propagation; the a₂ term's negative coefficient reverses its asymmetric
error sides. Missing cross-mass covariance is explicit, and reuse of Part A data
excludes the target from aggregate χ².

A straight line in J versus M² would give D=0. This is a useful phenomenological
diagnostic, **not an exact QCD prediction**. The reference remains open until an
independent calculation supplies this combination and its uncertainty.
[Masjuan et al., PRD 85 (2012), §IV](https://arxiv.org/html/1203.4782) describes the
trajectory ansatz and resonance-definition issues. Its half-width weighting is a
modeling choice; we do not replace experimental errors with resonance widths.
Potential-model slopes calibrated to the same leading trajectory are likewise not
independent predictions. This target records the remaining Regge recovery gap.

Published conditional predictions do exist. [Brisudova, Burakovsky and Goldman,
PRD 61 (2000), §4 and Tables II/IV](https://arxiv.org/html/hep-ph/9906293)
extrapolate calibrated nonlinear trajectories using additional additivity and
parity-threshold assumptions. [Londergan et al., PLB 729 (2014), §II.2](https://arxiv.org/html/1311.7552)
obtain a nearly linear rho trajectory from its pole and residue alone, but explicitly
report only propagated pole-input errors, excluding approximation uncertainty.
These are useful conditional phenomenological benchmarks. Neither supplies the
independent, fully uncertainty-qualified SM prediction needed to close this
particular curvature gap, so they are not substituted for the open reference.

Status: three quantified, conditional running benchmarks; one sourced Regge target.
No first-principles quantitative Regge recovery is claimed.
