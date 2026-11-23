# 08 — Wealth: the Pareto tail and its dynamics

**Regularity.** Top wealth follows a Pareto law (Pareto 1896; Champernowne 1953; survey: Gabaix 2009,
*Annual Review of Economics*); US tail alpha is around 1.5 (Vermeulen 2018, *Review of Income and
Wealth*). US top shares have risen since the late 1970s (Saez and Zucman 2016 *QJE*). The top
earns higher returns (Fagereng, Guiso, Malacrino and Pistaferri 2020 *Econometrica*), and tails
fatten too fast for pure random growth (Gabaix, Lasry, Lions and Moll 2016 *Econometrica*).

**Model's prediction.**
- *Shape*: constant-rate compounding (021) plus value-is-citation (097 law 3) gives multiplicative
  growth with preferential returns, hence a Pareto tail. **Qualitative**: no exponent pinned.
- *Dynamics*: carrying cost (097 law 1) means a buy-only learner's wealth-rate falls as its ledger
  grows, and burning restores the baseline without exceeding it. So the top should grow no faster
  than the rest.

**Data.** Federal Reserve DFA net-worth shares, 1989:Q3–2026:Q2 ([data/PROVENANCE.md](data/PROVENANCE.md)).
alpha comes from nested top shares, S(p) ∝ p^(1−1/alpha).

**Result.**
- alpha = 1.51 (top 0.1% vs top 1%) and 1.48 (top 1% vs top 10%) in 2026:Q2. The two estimates
  agree, which is consistent with a true Pareto tail.
- alpha was 1.73 in 1989:Q3.
- The top-0.1% share rose from 8.6% to 15.0%, so the top 0.1% outgrew mean wealth by 1.51 pp/yr
  for 37 years.

**Verdicts.** 08a tail: **PARTIAL**. 08b "the rich get slower": **MISMATCH**. The tail is fattening.

**Caveats.** DFA top shares are SCF-based estimates distributed onto national accounts. The
two-share alpha assumes an exact Pareto above the top 10%. Household wealth is not firm wealth,
but law 1 was stated for any ledger.

**Status.** Numerics on public data; the law is a statement about the model, not an N1 theorem.
