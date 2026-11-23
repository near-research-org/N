# The postdiction suite: the EMH crown against real economics

*Built 2026-11-06 under Pedro's instruction: the economics suite is crowned by the Efficient Market
Hypothesis ([FTN/EMH](../../../../FTN/EMH/README.md)), and it should find as much economics data as it
can. This folder scores the model's measured laws
([context/2026-11-06-measured-laws-and-postdiction-plan.md](../context/2026-11-06-measured-laws-and-postdiction-plan.md);
data in N1's `foundations/097-market`, rounds 020–024) against standing empirical regularities, using
public data with no tuning.*

## What this is, and what it is not

The real-world mapping (firm = learner, law/lemma = productive knowledge, citation = use,
bounty = price, tick budget = capital) is **the assumption being tested here, not a receipt**.
The model's laws are statements about a toy market whose every number the N1 kernel settled.
Whether they say anything about economies is exactly the open question. A MATCH would be
evidence for the mapping. A MISMATCH is evidence against a law as stated, or against the mapping,
and **mismatches are the most valuable rows**: each one names something the toy lacks.

Scoring rule: almost every model prediction is qualitative (a sign, a shape, an ordering), and
a qualitative agreement scores **PARTIAL**. **MATCH** requires a magnitude the model pinned in
advance that the data confirms. Several rows quote a toy magnitude next to the data's (stranded
budget 12–22% vs idle capacity 20%; seed-SD ratio 4.2–8.4 vs 1.3–1.7). None of those toy numbers
was pinned as a prediction about economies, so none can earn MATCH.

## Scoreboard (python3 -I run.py, 2026-11-06)

| row | model law (097 / FTE) | verdict | signature |
|---|---|---|---|
| 01 firm-size Zipf tail | value is citation (097 law 3) | PARTIAL | alpha = 1.00 (R² 0.999), 0.92–1.00 over 1978–2023 |
| 02a small-firm growth premium, all ages | carrying cost (097 law 1) | PARTIAL | Spearman(size, growth) = −0.67 |
| 02b size slope among mature firms | carrying cost (097 law 1) | **MISMATCH** | growth *rises* with size from 5 employees (Spearman +0.87) |
| 03 within-industry TFP dispersion | pricing × banking (022), 023/024 orgs | PARTIAL | TFP 90/10 ×2.87, larger than the toy's best/worst spread |
| 04 post-publication decay: Mom | efficient mint (097 law 5, FTE 7) | PARTIAL | 0.82 → 0.39 %/mo, −53%, drop t = 1.4 |
| 04 post-publication decay: HML | efficient mint | PARTIAL | 0.42 → 0.17 %/mo, −61%, drop t = 1.2 |
| 04 post-publication decay: SMB | efficient mint | PARTIAL | 0.16 → 0.02 %/mo, −90%, in-sample t only 1.2 |
| 05a planned growth more volatile | variance not peaks (024, FTE 5) | PARTIAL | median SD 3.05 vs 2.28 pp (ratio 1.34) |
| 05b planned outcomes more dispersed | variance not peaks | PARTIAL | convergence-adjusted 1.74; raw 0.67 (sign flips) |
| 05c peaks comparable, market mean higher | variance not peaks | PARTIAL | peak 8.7 vs 7.5%; mean 2.35 vs 3.09% |
| 06a idle capital exists, magnitude | stranded budget (024) | PARTIAL | idle 20.2% vs toy 12–22% (not pinned) |
| 06b idle capital cured by pooling | stranded budget (024) | **MISMATCH** | never below 10.6% idle since 1967 |
| 06c idle capital is cyclical | (model silent) | **MISMATCH** | +9.3 pp idle per recession, 8 episodes |
| 07 R&D intensity → growth | research is capital (024) | **MISMATCH** | +0.14 pp/yr per R&D point, t = 0.6, n = 92 |
| 08a wealth Pareto tail | compounding (021) + citation | PARTIAL | alpha 1.51 / 1.48 from nested top shares |
| 08b the rich get slower | carrying cost (097 law 1) | **MISMATCH** | top 0.1% outgrew mean wealth +1.51 pp/yr for 37 yrs |

**Totals: MATCH 0 · PARTIAL 11 · MISMATCH 5 · NO-DATA 0.**

## Reading the board

- **The shapes come through.** Zipf firm sizes, a Pareto wealth tail, wide productivity
  dispersion at equal technology, and post-publication decay of anomaly returns (about the
  McLean–Pontiff magnitude) all point the way the laws do. None is a pinned magnitude, and none
  of these shapes is unique to this model; standard random-growth and arbitrage models also
  produce them.
- **The carrying-cost law fails twice, and consistently.** Mature large firms grow *faster* than
  mature mid-sized ones (02b), and the wealthiest fractile outgrows the rest (08b). "The rich get
  slower unless they burn" is contradicted in both firm and household data. Where real economies
  show the premium, it belongs to *youth* (Haltiwanger–Jarmin–Miranda), not to small ledgers. The
  likely gaps: the toy has no age separate from ledger size, and no scale-dependent returns.
- **The capital story fails where the toy idealises.** Perfectly fungible ticks make pooling a
  cure (06b), and having no aggregate demand means no cycle (06c). Real capital is specific, and
  utilization is cyclical.
- **"Research is capital" does not show at the country level** (07), though law 3's non-rivalry
  (cross-border spillovers) would predict exactly that. That rescue is post hoc and not credited.
- **Law 5 (variance, not peaks) holds in sign but not in size**, and the cross-country version
  turns on a convergence adjustment.

## Layout and running

```
suite/
  run.py            # runs every check, prints the scoreboard (-v for full reasoning)
  _common.py        # stdlib stats helpers + ROW/verdict printing
  NN-name/
    check.py        # loads data/, computes the signature, states the law, prints ROW lines + reasoning
    README.md       # regularity, literature, prediction, verdict, caveats
    data/           # frozen extracts + PROVENANCE.md (URL, retrieval date, series, transform, SHA-256)
```

Python 3.9+ standard library only; no network. The whole suite runs in under a second on a laptop:
`python3 -I src/fundamental-theorem-of-economics/suite/run.py`.
If a sweep ever needs enormous compute (for example, re-running the toy market at scale to pin
a magnitude in advance), it goes to the AWS reproducible verification pipeline; this suite
stays laptop-runnable.

## Data sources

**Worked** (all retrieved 2026-11-06):
- Census BDS static CSV tables
- Census/BLS DiSP
- Kenneth French Data Library
- Maddison Project via the OWID grapher CSV
- FRED (TCU, MCUMFN, USREC)
- World Bank WDI API
- Federal Reserve DFA

**Failed or not used:**
- The Census API (`api.census.gov`) now requires a key; the static tables were used instead.
- No source was paywalled.
- Not attempted for lack of time: the Chen–Zimmermann Open Source Asset Pricing panel (for a full
  97-predictor McLean–Pontiff replication), WID.world, Penn World Table, and SUSB.

Literature magnitudes quoted for comparison were not re-fetched in this session; they are cited
from the named papers:
- Axtell's alpha of 1.059
- Syverson's ×1.92
- McLean–Pontiff's 26% and 58%
- Vermeulen's alpha of about 1.5

## Next rows worth adding

- The full 97-predictor McLean–Pontiff decay from Chen–Zimmermann.
- Firm age × size exit rates, as the "burn" analog of law 1.
- Jones's (1995) time-series scale test of "research is capital".
- Above all, a toy-market run designed to **pin a magnitude in advance**, for example the
  citation-count exponent, so that some row can honestly score MATCH or MISMATCH on a number.

## Status

The suite is a set of numerical experiments on public data. Every model law it scores is a
statement about the toy market, supported by kernel-checked measurements (rounds 020–024).
None is yet an N1 or Lean theorem; those are named tasks. The real-world mapping remains an
assumption. This board is evidence about it, not a proof. NSC is open.
