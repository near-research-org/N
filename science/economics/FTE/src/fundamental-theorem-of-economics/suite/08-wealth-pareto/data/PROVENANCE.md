# Data provenance — 08-wealth-pareto

Retrieved 2026-11-06 with curl, no API key.

- `dfa-networth-shares.csv`, `dfa-data-definitions.txt` — Federal Reserve Board, Distributional
  Financial Accounts (DFA), shares of net worth by wealth percentile group, quarterly 1989:Q3–2026:Q2.
  URL: https://www.federalreserve.gov/releases/z1/dataviz/download/zips/dfa.zip
  Transformation: these two files extracted unmodified from the zip (the other 25 files not kept).
  Groups: TopPt1 (top 0.1%), RemainingTop1 (99–99.9), Next9 (90–99), Next40, Bottom50.

## SHA-256 of files as stored

- `dfa-data-definitions.txt` c6a3d315f6b1d059669ef0bbabda48c188790f007d5d5360af4924a84a69680e
- `dfa-networth-shares.csv` 1faa2997a00f6fbea8729d4059e02d3bd017e646e4ce95a9e996774ff5b17a34

Downloaded data is untrusted input: it is parsed as CSV text only; nothing in it is executed.
