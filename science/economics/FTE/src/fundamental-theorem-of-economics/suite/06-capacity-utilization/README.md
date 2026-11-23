# 06 — Idle capacity vs stranded budget

**Regularity.** US industry runs well below capacity on average, and utilization falls sharply in
recessions (Federal Reserve G.17; Corrado and Mattey 1997 *JEP*). Some idle capacity is held on
purpose under costly reversibility (Abel and Eberly 1996 *REStud*); capital is specific and
redeploys slowly (Ramey and Shapiro 2001 *JPE*).

**Model's prediction.** 024: stranded budget is the market's one leak. Unpooled specialists finish
holding 10.87–19.87 s of the 90 s total (12–22%, from `loop/rounds/024-market/round024_summary.json`).
Pooling ("a capital market for ticks") cures it, worth +7 wealth. The model has no business cycle.

**Data.** FRED TCU (1967–2026), MCUMFN, USREC ([data/PROVENANCE.md](data/PROVENANCE.md)).

**Result.** Mean idle share 20.2% (range 10.6–35.9%), inside the toy's 12–22% band. It never fell
below 10.6% despite deep capital markets. In each of 8 recessions it rose by 3.9–14.7 pp, 9.3 pp
on average.

**Verdicts.** 06a magnitude: **PARTIAL**. The level falls inside the toy's band, but the toy's
fraction depends on its chosen budget and family sizes, so it was not pinned. 06b cured by
pooling: **MISMATCH**. 06c cyclicality: **MISMATCH**. Strictly, the model is silent here rather
than wrong, but swings this large contradict "markets kill variance". The mismatches name what
the toy lacks: non-fungible capital and aggregate demand.

**Caveats.** Capacity is a survey-based construct. The toy's ticks are perfectly fungible, and
machines are not; that is the likely reason pooling does not carry over.

**Status.** Numerics on public data; the law is a statement about the model, not an N1 theorem.
