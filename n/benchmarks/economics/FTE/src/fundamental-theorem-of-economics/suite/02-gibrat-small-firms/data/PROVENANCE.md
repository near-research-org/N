# Data provenance — 02-gibrat-small-firms

Retrieved 2026-11-06 with curl, no API key.

- `bds2023_ifz.csv` — Census BDS 2023, economy-wide by **initial firm size** (`ifz`).
  URL: https://www2.census.gov/programs-surveys/bds/tables/time-series/2023/bds2023_ifz.csv
- `bds2023_fa_ifz.csv` — Census BDS 2023, **firm age × initial firm size** (`fa_ifz`).
  URL: https://www2.census.gov/programs-surveys/bds/tables/time-series/2023/bds2023_fa_ifz.csv
  Both unmodified. Columns used: `year`, `fage`, `ifsize`, `net_job_creation`, `denom`.
  Census disclosure codes (D, S, X, N) are treated as missing.

## SHA-256 of files as stored

- `bds2023_fa_ifz.csv` 4bde63d2305f5d4583a582e4649bd6f9d6b4395e0396c05abd2e1283c80a582a
- `bds2023_ifz.csv` e05481f4336c85d89354194db0568638a275da7782d7673b024a103e5f7674c8

Downloaded data is untrusted input: it is parsed as CSV text only; nothing in it is executed.
