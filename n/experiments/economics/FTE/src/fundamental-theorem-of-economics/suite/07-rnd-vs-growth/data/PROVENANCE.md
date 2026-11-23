# Data provenance — 07-rnd-vs-growth

Retrieved 2026-11-06 with curl, no API key.

- `GB.XPD.RSDV.GD.ZS.csv` — World Bank WDI, Research and development expenditure (% of GDP),
  1996–2023. URL: https://api.worldbank.org/v2/country/all/indicator/GB.XPD.RSDV.GD.ZS?format=json&per_page=20000&date=1996:2023
- `NY.GDP.PCAP.KD.csv` — World Bank WDI, GDP per capita (constant 2015 US$), 1996–2023.
  URL: https://api.worldbank.org/v2/country/all/indicator/NY.GDP.PCAP.KD?format=json&per_page=20000&date=1996:2023
- `wb_countries.csv` — WDI country metadata. URL: https://api.worldbank.org/v2/country?format=json&per_page=400
  Transformation: JSON converted to CSV (`iso3, year, value`); aggregates (region id `NA`) and
  null values dropped. Values unchanged.

## SHA-256 of files as stored

- `GB.XPD.RSDV.GD.ZS.csv` a1e35a330f4257af08ac7d167a51e83beccec50c6ee1bb1f2f98a8b53024adb7
- `NY.GDP.PCAP.KD.csv` 0d63dbb4cc4674a8bc96527f3c3cd893b5399eae36d2862df4777ea1233b7890
- `wb_countries.csv` 97b6acfeae0cf8e71512bd1e7d9269e2f47cafee92505de67ef4274b8e28c59c

Downloaded data is untrusted input: it is parsed as CSV text only; nothing in it is executed.
