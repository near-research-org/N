# GW inspiral phase benchmarks

Verified on 2026-11-05 against [LVK, GWTC-3, v3](https://arxiv.org/html/2112.06861v3),
§V.1 and Table VI. The two rows use the restricted/common-deviation columns,
not the hierarchical population means or population-marginalized posteriors.

- **−1PN:** the printed coefficient is multiplied by 200. Dividing gives a
  median 0.0001 and 90% credible interval [−0.0003, 0.0007]. This is an absolute
  deformation normalized by the 0PN prefactor, since its GR coefficient vanishes.
- **0PN:** median 0.03, 90% credible interval [0, 0.06] at the table's precision.
  The separately reported GR posterior quantile is 7%; the rounded endpoint is
  insufficient for precise tail inference.

The tests vary one coefficient at a time, assume its value is common across
selected events, and use SEOBNRv4_ROM with nonspinning TaylorF2 reweighting.
Precession and higher multipoles are omitted. Each row preserves the credible
interval as metadata and leaves its Gaussian standard deviation unknown.
No phase periodicity applies to these deformation coefficients.

Both rows share data and nuisance fits with each other and the existing GWTC-3
dispersion row. Explicit correlations and a likelihood group prevent treating
them as independent Gaussian tests. The inspiral selection in Table V differs
from the dispersion selection; its event count is not copied from that test.
