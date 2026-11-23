# 04 — Anomaly returns after publication (the efficient-mint test)

**Regularity.** McLean and Pontiff (2016, *Journal of Finance*), "Does Academic Research Destroy
Stock Return Predictability?": across 97 published predictors, long-short returns are about 26%
lower out of sample and about 58% lower after publication. EMH background: Fama (1970); the
joint-hypothesis problem (Fama 1991). Bridge: Maymin, "Markets are efficient if and only if
P = NP" (arXiv:1002.2284).

**Model's prediction.** FTE measured law 7 / 097 law 5, the efficient mint hypothesis (Near's
Hypothesis on the market clock): with public settlements and learned prices, excess returns over
the market price converge to zero; persistent alpha is exactly private ancestors. Publication
makes a private ancestor public, so returns fall after publication, and in the limit to zero.
The limit (zero) is pinned; the speed is not.

**Data.** Kenneth French Data Library monthly factors through 2026-09 ([data/PROVENANCE.md](data/PROVENANCE.md)).
Events: momentum (Jegadeesh and Titman 1993, sample 1965–89), value (Fama and French 1992, sample
1963-07 to 1990), size (Banz 1981, sample 1936–75).

**Result.**

| factor | in-sample %/mo (t) | post-publication %/mo (t) | decay | t of the drop |
|---|---|---|---|---|
| Mom | 0.82 (4.0) | 0.39 (1.6) | 53% | 1.4 |
| HML | 0.42 (3.0) | 0.17 (1.0) | 61% | 1.2 |
| SMB | 0.16 (1.2) | 0.02 (0.1) | 90% | 0.8 |

Control: the market premium (a risk premium with no discovery date) did not fall (0.67 before
1990, 0.75 after).

**Verdict: PARTIAL ×3.** Pre-registered MATCH rule: significant in sample, at least 50% decay,
post-publication mean indistinguishable from zero, **and** a significant drop. Every factor fell,
by about the McLean–Pontiff magnitude, but no drop is individually significant, and SMB was not
significant in sample in this construction.

**Caveats.** Three factors, not 97. In-sample windows are where the effect was found, so part of
the fall is data-mining selection, which the model does not separate from publication. A
surviving return can be a risk premium, which the model has no slot for.

**Status.** Numerics on public data. In the toy market the efficient-mint statement is meant to
be provable; it is not yet an N1 theorem. NSC is open.
