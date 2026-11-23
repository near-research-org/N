# Data provenance — 03-productivity-dispersion

Retrieved 2026-11-06 with curl, no API key.

- `total_factor_productivity.csv`, `output_per_hour.csv` — Census/BLS Dispersion Statistics on
  Productivity (DiSP), manufacturing, NAICS 4-digit industries, 1987–2021.
  URLs: https://www2.census.gov/ces/disp/total_factor_productivity.csv ,
  https://www2.census.gov/ces/disp/output_per_hour.csv (linked from https://www.census.gov/disp).
  Unmodified. Column used: `d9010` (90th minus 10th percentile of log productivity within
  industry-year; unweighted). The starred columns are, we believe, the activity-weighted variants (not verified against the DiSP documentation; not used).

## SHA-256 of files as stored

- `output_per_hour.csv` 76726ed63a83b2417670acfc3388eeacd41f0620828394128edc04ff11d96c48
- `total_factor_productivity.csv` 215a305593652244a9431fad318c8fa77724d527c4cfaee2891e372d06a7f0d6

Downloaded data is untrusted input: it is parsed as CSV text only; nothing in it is executed.
