# liu-import: the current record as a glyph theorem

Liu's Lean proof (arXiv 2610.12234), compiled against our openai-slice. The slice has the
same Lean 4.34.1 and Mathlib d13f23b7 as his pinned manifest. On top of it, our 041–048
chain gives the glyph form.

1. `git clone --depth 1 https://github.com/liubaiying101/Improved-zero-free-half-planes-for-the-quasi-Riemann-hypothesis.git repo`
2. `./build.sh`: compiles OAI01–OAI08, PartsI_III, PartIV (about one hour).
3. `./chain.sh`: compiles the 041–048 chain against Liu's merged OAI files. `ThetaReciprocal`
   is retargeted to `OAI01` (see `chain/`), then `chain/LiuGlyph.lean` is checked.

Results (standard axioms only):

- `CombineV22.zeta_nonzero`: ζ(s) ≠ 0 for Re s > 0.874957019… (Liu).
- `walk_liu`: walk exponent 2603/2975 ≈ 0.87495798.
- `glyph_liu`: leftover(N)^(2975k) ≤ D·N^(2603k+1) for every k ≥ 1.

This is Liu's result serialized into N, not a new record.

## Status

Historical compilation of Liu's existing zero-free bound and its walk/glyph
translation. This imports an existing result; it does not set a new record
or prove RH. No rebuild was performed in this documentation audit.
