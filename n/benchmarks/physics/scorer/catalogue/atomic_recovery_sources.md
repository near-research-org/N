# Two-electron atomic references

`atomic_recovery.json` adds two distinct helium observables to Part C. Neither
duplicates the ground-state first-ionization targets in `layers.json`.

The tune-out row uses [Henson et al., Science 376 (2022)](https://doi.org/10.1126/science.abk2502),
with the [versioned full text and supplement](https://arxiv.org/html/2107.00149v4).
Tables S1/S3 publish the measurement and theory totals used by the harness.
Its marginal pull is approximately -1.72. This is a calculation of atomic
response, rather than a fit of its observed zero.

The ionization row uses [Clausen et al., PRA 111 (2025)](https://doi.org/10.1103/PhysRevA.111.012817)
and the [2021 calculation, Table VI](https://arxiv.org/html/2103.01037v2).
The catalogue preserves separate experimental error components and does not
turn the systematic budget into a Gaussian total. Consequently its numerical
reference is present but its harness verdict remains `partial`; the cited
experimental paper's nine-sigma discrepancy is recorded as provenance, not a
new harness result. [Drake and Bondy (2026)](https://arxiv.org/abs/2606.00814v1)
confirm the discrepancy through a Rydberg reanalysis; that reanalysis shares
observations and is not counted again.

Both references are pinned published calculations, not freshly recomputed
many-electron solvers. The source parameter snapshots are not silently updated
to current catalogue constants. Shared constants and absent cross-covariances
exclude these rows from the independent chi-square sum. Measurement extraction
assumptions and external nuclear inputs remain explicit in the JSON.
Both references count four shared input roles: fine-structure constant, electron
mass, alpha-particle mass and alpha-particle charge radius. The source Rydberg
calibration is expressed by the first two roles using
`R_inf = alpha^2 m_e c / (2 h)`; it is not counted again. Nuclear mass/radius
are supplied parameters, not recovered predictions. The tune-out source's
Table S3 explicitly includes finite nuclear mass and finite nuclear size.

This supplies one scored two-electron response benchmark and one quantitative
ionization comparison with incomplete likelihood information. It does not
recover the periodic table, multi-electron shell structure or molecular
chemistry, nor establish that either theory is correct.

Status: imported empirical benchmarks with published independent calculations;
joint likelihood and general atomic/chemical recovery still pending.
