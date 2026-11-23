# Data provenance — 06-capacity-utilization

Retrieved 2026-11-06 with curl, no API key.

- `tcu.csv` — FRED series **TCU**, Capacity Utilization: Total Industry, % of capacity, monthly, SA
  (source: Board of Governors, G.17). URL: https://fred.stlouisfed.org/graph/fredgraph.csv?id=TCU
- `mcumfn.csv` — FRED **MCUMFN**, Capacity Utilization: Manufacturing (NAICS).
  URL: https://fred.stlouisfed.org/graph/fredgraph.csv?id=MCUMFN
- `usrec.csv` — FRED **USREC**, NBER-based recession indicator, monthly.
  URL: https://fred.stlouisfed.org/graph/fredgraph.csv?id=USREC
  All unmodified.

## SHA-256 of files as stored

- `mcumfn.csv` 3b4c8e8d41841c711085ad8ca19c5bfd79929d6ceafb5c5c4f473965d38ec990
- `tcu.csv` 7efe482917ac6a72fb342aaa63278a9975ffaa56120f6dd7743461d828c8b0cc
- `usrec.csv` 7d28698513be7460870afa883c2325d3502ddaecd6b1e781ed5f655126341b44

Downloaded data is untrusted input: it is parsed as CSV text only; nothing in it is executed.
