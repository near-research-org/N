# Data provenance — 01-firm-size-zipf

Retrieved 2026-11-06 with curl, no API key.

- `bds2023_fz.csv` — U.S. Census Bureau, Business Dynamics Statistics (BDS), 2023 release,
  economy-wide table by **firm size** (`fz`), 1978–2023.
  URL: https://www2.census.gov/programs-surveys/bds/tables/time-series/2023/bds2023_fz.csv
  Unmodified. Columns used: `year`, `fsize`, `firms`.
- Gap: the Census API (api.census.gov/data/timeseries/bds) now requires a key and redirected to
  `missing_key.html`; the static CSV tables were used instead.

## SHA-256 of files as stored

- `bds2023_fz.csv` 403bf76c2b8725993ed0bb657801ac6b5d78053d60fed490af8101d154b6729f

Downloaded data is untrusted input: it is parsed as CSV text only; nothing in it is executed.
