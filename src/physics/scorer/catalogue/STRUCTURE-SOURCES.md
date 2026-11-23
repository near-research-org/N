# Structure and ground-based CMB benchmarks

`structure_completion.json` adds eight representative Part B observations. These
are conditional observational summaries, not a replacement for survey or image
likelihoods. No fitted cluster or galaxy mass distribution is relabeled as an
independent reference prediction.

## Cluster mass calibration

[von der Linden et al. (2014)](https://arxiv.org/html/1402.2670v2), §§3.1 and 4.1,
reports the mean Planck/WtG mass ratio for 22 clusters as 0.688 ± 0.072. The source
separately gives statistical −0.050/+0.056 and systematic 0.049 components. Keep
its rounded combined error. The assumed historical calibration 0.8 is not a
parameter-free prediction. A reference prediction of the instrumental and
hydrostatic bias remains open.

## Bullet Cluster

[Cha et al. (2025)](https://arxiv.org/html/2503.21870v4), §§III.1 and IV.3,
gives the subcluster's 250 kpc projected aperture mass as
(0.87 ± 0.13) × 10^14 solar masses, and its SL+WL mass-centroid/BCG separation
as 17.78 ± 0.66 kpc. Both use the same reconstruction. The offset error uses
100 realizations. Their quoted errors are retained in `reported_uncertainty`;
an explicit posterior-standard-deviation convention was not established, so
`uncertainty` stays null. Photometric-redshift and reconstruction dependence
must accompany these quantities. The aperture mass is not the total cluster
mass. Zero centroid offset is not imposed as a universal collisionless-DM
prediction. A numerical merger prediction and the full mass/gas map remain open.

## SPARC

[Lelli et al. (2016), machine-readable Table 2](https://astroweb.case.edu/SPARC/MassModels_Lelli2016c.mrt)
contains the selected NGC2403 rows at lines 760, 801 and 823:

| Radius (kpc) | Velocity (km/s) | Published error (km/s) |
| --- | --- | --- |
| 1.06 | 76.60 | 1.12 |
| 9.94 | 127.00 | 2.56 |
| 20.87 | 134.00 | 3.12 |

[The paper](https://astroweb.case.edu/ssm/papers/AJv152n157.pdf), §3.2.2 Eq.1,
defines the error using the quadrature of formal fitting uncertainty and one
quarter of the approaching/receding difference. Inclination systematics are
excluded. [Table 1](https://astroweb.case.edu/SPARC/SPARC_Lelli2016c.mrt) supplies
the shared adopted distance and inclination. The three points cannot be summed
independently without geometry and ring covariance. Reference halo and baryon
predictions remain open.

Downloaded Table 2 SHA256:
`9108994b12cc401b94a1768beca61c53ec354779385c9c9cc571049f3043244c`.
Table 1 SHA256:
`5aa0501f6b0d881fa579030e315e7b5b6ef561a5bd3a07472f9929c7e5728243`.
Snapshots used for checking are in ignored `checker/work/structure_sources/`;
the catalogue embeds the selected values and needs no download when scoring.

## ACT and SPT

[Camphuis et al. (2026), v2](https://arxiv.org/html/2506.20707v2#S7.SS2.SSS3),
§VII.2.3 Figure 22, T&E column, gives A_2pt = 1.020 ± 0.060 for its ACT DR6
reanalysis and 0.991 −0.100/+0.083 for SPT-3G D1. These are 68% marginalized
intervals, preserved as `reported_interval`, not Gaussian SDs. The consistency
amplitude equals one in the baseline LCDM model, conditional on using the same
cosmological parameters for unlensed and lensing spectra. The shared Planck PR4
optical-depth prior and sky/calibration dependencies prevent independent scalar
combination. These summaries exclude reconstructed phi-phi data.

The ACT reanalysis is deliberately distinguished from the original ACT
[Louis et al. (2025), v2 Eq.45](https://arxiv.org/html/2503.14452v2#S8.SS5)
Sroll2-conditioned result, 1.007 ± 0.057. It is not another independent ACT datum.
The current six-component Cobaya evaluation does not include ACT/SPT likelihoods;
these catalogue summaries do not establish that additional likelihood coverage.

Status: sourced representative observations; reference galaxy/cluster modeling,
ACT/SPT spectrum likelihoods and joint covariance remain open.
