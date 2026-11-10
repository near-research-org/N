# Three additional gravity benchmarks

Verified against primary papers on 2026-11-05. Numerical source selections,
conditioning assumptions, and uncertainty handling are stored in each JSON row.
No raw shadow-diameter duplicate or alternative reduction of these observations
is added.

- **Lunar ranging:** [Biskupek, Müller and Torre (2021)](https://www.mdpi.com/2218-1997/7/2/34), Table 1 and §4.2. The selected linear fit is dotG/G = (-5.0 ± 9.6) × 10^-15 yr^-1. [Author preprint](https://arxiv.org/html/2012.12032v1) is also accessible. The conditional fit is diagnostic only; its nuisance covariance is not bundled. It constrains a local time derivative, not an arbitrary cosmological history.
- **EHT Sgr A\*:** [Paper VI](https://arxiv.org/pdf/2311.09484), Table 2 and equation (1). Use one eht-imaging / VLT(I) / GRMHD posterior. Its 68% interval is retained without conversion to a standard deviation. Kerr's spin-dependent range is metadata, with scalar reference open. The S2 correlation prevents an unjustified independent sum.
- **GW dispersion:** [GWTC-3, corrected v3 (2025)](https://arxiv.org/html/2112.06861v3), §VI and Table VII. Use the corrected 2.42 × 10^-23 eV/c² bound at 90% credibility. The 2021/2022 draft's tighter number is superseded. No Gaussian error or chi-square is inferred from the upper bound.

The exact zero references for dotG/G and graviton mass are null hypotheses defined
by standard GR; they are not copied observations. The EHT scalar reference remains
open until a model predicts the calibrated quantity with its nuisance treatment.
