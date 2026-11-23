# Data provenance — 05-planned-vs-market-variance

Retrieved 2026-11-06 with curl, no API key.

- `maddison_extract.csv` — Maddison Project Database (GDP per capita, 2011 international $),
  as republished by Our World in Data.
  URL: https://ourworldindata.org/grapher/gdp-per-capita-maddison-project-database.csv?v=1&csvType=full&useColumnShortNames=true
  Transformation: rows filtered to 31 entities (Soviet-bloc, Western Europe, US, Japan, Koreas,
  China, Taiwan, Cuba) and years 1940–2022; columns `entity, code, year, gdp_per_capita` kept;
  the empty `annotations` column dropped. Values unchanged. The full download (567 KB) is not kept.
- Underlying citation: Bolt, J. and van Zanden, J. L., Maddison Project Database (2023 version per
  OWID's metadata; not independently re-checked here).

## SHA-256 of files as stored

- `maddison_extract.csv` 9a26b2cfe0cd911d39ea9bc798b81e76f5a20d7330454d93fe7aac03e88975c3

Downloaded data is untrusted input: it is parsed as CSV text only; nothing in it is executed.
