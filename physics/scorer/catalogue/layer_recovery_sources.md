# QCD+QED layer-recovery source notes

`layer_recovery.json` adds four total isospin mass differences. These are meaningful
derived combinations for testing a published calculation, but reuse mass data
already represented in Part A. They are **not four new independent measurements**.
The scorer therefore reports diagnostic marginal pulls and excludes their joint
contribution until experimental and theory cross-covariances are supplied.

The reference is [Borsanyi et al., Science 347, 1452–1455 (2015)](https://arxiv.org/html/1406.4088v2),
Table 1. Its four-flavour dynamical QCD+QED results are:

| Difference | Prediction, MeV | Statistical | Systematic |
| --- | ---: | ---: | ---: |
| neutron − proton | 1.51 | 0.16 | 0.23 |
| Sigma-minus − Sigma-plus | 8.09 | 0.16 | 0.11 |
| Xi-minus − Xi-zero | 6.66 | 0.11 | 0.09 |
| charged D − neutral D | 4.68 | 0.10 | 0.13 |

Figure 2 combines errors in quadrature; the importer follows it. Supplement §10
sets quark masses using pion/kaon/D masses and the lattice scale using Omega.
Alpha is supplied. The target splittings are not calibration inputs in that main
analysis. Its alternative Sigma-based calibration is only a cross-check. The
catalogue records the actual historical calibration values; `input_ids` maps their
six free-parameter roles to the existing four quark-mass, QCD-coupling and alpha
IDs. It does not assert use of today's numerical MSbar inputs. This preserves the
parameter count without counting each alternative calibration as another constant.

The complete QCD+QED splittings are used; the separated QCD and QED pieces depend
on a convention. The four calculations share ensembles and tuning data. Their
cross-covariance has not been imported. They are historical calculation benchmarks,
not newly run lattice simulations or a claim of the newest available precision.

Observations come from dedicated **PDG 2026** API summaries, not subtraction with
assumed independent mass uncertainties:

| PDG property | Value, MeV | Standard uncertainty, MeV | Source |
| --- | ---: | ---: | --- |
| S017D | 1.29333251 | 0.00000038 | [neutron − proton](https://pdglive.lbl.gov/DataBlock.action?node=S017D) |
| S020D | 8.079340248696099 | 0.07548221315408792 | [Sigma-minus − Sigma-plus](https://pdglive.lbl.gov/DataBlock.action?node=S020D) |
| S023D | 6.850061733336815 | 0.2129771439004506 | [Xi-minus − Xi-zero](https://pdglive.lbl.gov/DataBlock.action?node=S023D) |
| S032DM | 4.822301420026633 | 0.01468153232867241 | [charged D − neutral D](https://pdglive.lbl.gov/DataBlock.action?node=S032DM) |

The unrounded API values are retained. PDG's published scale factors are already
included; its neutron-proton value is the CODATA 2022 adjustment. Statistical and
systematic observational components are not separately exposed by these summaries.

Rebuild or verify the four rows with:

```sh
uv run --python 3.12 --with pdg==2026.0 python checker/scripts/import_layer_recovery.py
uv run --python 3.12 --with pdg==2026.0 python checker/scripts/import_layer_recovery.py --check
```

Selection is deliberately narrow: the unmeasured doubly-charmed splitting and
redundant Coleman–Glashow combination are omitted. A successful comparison here
does not supply Regge-line or alpha_s-running tests, a broad spectrum calculation,
or an N1 derivation. Those requirements remain explicit gaps.

Status: imported, sourced reference calculations and numerical comparisons;
correlated full likelihood and other QCD recovery tests remain pending.
