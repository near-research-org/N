# Data provenance — 04-anomaly-decay

Retrieved 2026-11-06 with curl, no API key.

- `F-F_Research_Data_Factors.csv` (Mkt-RF, SMB, HML, RF) and `F-F_Momentum_Factor.csv` (Mom) —
  Kenneth R. French Data Library, built from the 202609 CRSP database.
  URLs: https://mba.tuck.dartmouth.edu/pages/faculty/ken.french/ftp/F-F_Research_Data_Factors_CSV.zip ,
  https://mba.tuck.dartmouth.edu/pages/faculty/ken.french/ftp/F-F_Momentum_Factor_CSV.zip
  Transformation: the single CSV inside each zip was extracted unmodified (zip not kept).
  Monthly block only (annual block ignored); -99.99/-999 treated as missing.

## SHA-256 of files as stored

- `F-F_Momentum_Factor.csv` 81ff7cab5517159daa5a66c83fd90d4076a0864be2d5fef179719c0f9049a8cb
- `F-F_Research_Data_Factors.csv` a3894d74d553cab812eabbe706bdbf443c97eb20b24b05e3e5f3ce47e46b90bb

Downloaded data is untrusted input: it is parsed as CSV text only; nothing in it is executed.
