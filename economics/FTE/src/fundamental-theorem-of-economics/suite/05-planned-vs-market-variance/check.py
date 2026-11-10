"""05 — Planned vs market economies: growth variance vs 024 ('markets kill variance, not raise peaks').

Data: Maddison Project Database GDP per capita (2011 int'l $), via Our World in Data's grapher CSV,
extracted to the countries used here (maddison_extract.csv).
Signature, 1951-1989 (the CMEA era, before transition): per-country SD of annual per-capita growth,
peak (max) annual growth, and the cross-country SD of cumulative 1950-1989 growth, bloc vs West.
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from _common import here, read_csv, num, mean, sd, median, ols, row, para  # noqa: E402

PLANNED = ["USSR", "Czechoslovakia", "Poland", "Hungary", "Bulgaria", "Romania", "Albania"]
MARKET = ["Austria", "Belgium", "Denmark", "Finland", "France", "Germany", "Greece", "Ireland",
          "Italy", "Netherlands", "Norway", "Portugal", "Spain", "Sweden", "Switzerland", "United Kingdom"]
Y0, Y1 = 1950, 1989

gdp = {}
for r in read_csv(os.path.join(here(__file__), "data", "maddison_extract.csv"))[1:]:
    v = num(r[3])
    if v:
        gdp.setdefault(r[0], {})[int(r[2])] = v


def stats(c):
    s = gdp[c]
    years = [y for y in range(Y0 + 1, Y1 + 1) if y in s and y - 1 in s]
    g = [100 * math.log(s[y] / s[y - 1]) for y in years]
    return {"n": len(g), "mean": mean(g), "sd": sd(g), "peak": max(g), "trough": min(g),
            "cum": 100 * math.log(s[Y1] / s[Y0])}


out = {}
for grp, cs in (("planned", PLANNED), ("market", MARKET)):
    out[grp] = {}
    for c in cs:
        if c in gdp and Y0 in gdp[c] and Y1 in gdp[c]:
            out[grp][c] = stats(c)
    for c, s in out[grp].items():
        print(f"{grp:7s} {c:15s} n={s['n']:2d} mean {s['mean']:5.2f}  sd {s['sd']:5.2f}  peak {s['peak']:6.2f}"
              f"  trough {s['trough']:6.2f}  cum {s['cum']:6.1f}")

P, M = out["planned"], out["market"]
sdP, sdM = median([s["sd"] for s in P.values()]), median([s["sd"] for s in M.values()])
pkP, pkM = median([s["peak"] for s in P.values()]), median([s["peak"] for s in M.values()])
mnP, mnM = median([s["mean"] for s in P.values()]), median([s["mean"] for s in M.values()])
xP, xM = sd([s["cum"] for s in P.values()]), sd([s["cum"] for s in M.values()])


def resid_sd(group):
    """SD of cumulative growth after removing convergence (OLS on log 1950 income, pooled sample)."""
    cs = list(P) + list(M)
    X = [[math.log(gdp[c][Y0]), 1.0 if c in P else 0.0] for c in cs]
    y = [(P.get(c) or M.get(c))["cum"] for c in cs]
    b, _, _ = ols(X, y)
    res = {c: yy - (b[0] + b[1] * x[0] + b[2] * x[1]) for c, x, yy in zip(cs, X, y)}
    return sd([res[c] for c in group]), b[1]


rP, conv = resid_sd(P)
rM, _ = resid_sd(M)
print(f"\nmedian within-country SD of growth: planned {sdP:.2f} vs market {sdM:.2f}  (ratio {sdP/sdM:.2f})")
print(f"median peak annual growth:          planned {pkP:.2f} vs market {pkM:.2f}")
print(f"median mean growth:                 planned {mnP:.2f} vs market {mnM:.2f}")
print(f"cross-country SD of cumulative log growth {Y0}-{Y1}: planned {xP:.1f} vs market {xM:.1f} (ratio {xP/xM:.2f})")
print(f"same, after removing convergence (slope {conv:.1f} per log point of 1950 income): planned {rP:.1f} vs market {rM:.1f} (ratio {rP/rM:.2f})")
print("model (023/024, wealth across seeds): planned birth order SD 9.64 range 18; market SD 2.3; pooled market SD 1.15 range 2")

row("05a within-country growth volatility planned > market", "PARTIAL" if sdP > sdM else "MISMATCH",
    f"median SD {sdP:.2f} vs {sdM:.2f} pp (ratio {sdP/sdM:.2f}; model seed-SD ratio 4.2-8.4)")
row("05b cross-country outcome dispersion planned > market", "PARTIAL" if rP > rM else "MISMATCH",
    f"convergence-adjusted SD of 1950-89 growth {rP:.1f} vs {rM:.1f} (ratio {rP/rM:.2f}); raw {xP/xM:.2f}")
row("05c peaks comparable, market mean higher", "PARTIAL" if abs(pkP - pkM) <= 0.25 * pkM and mnM > mnP else "MISMATCH",
    f"median peak {pkP:.1f}% vs {pkM:.1f}%; median mean {mnP:.2f}% vs {mnM:.2f}%")
para("reasoning", f"""FTE measured law 5 / 024: markets beat planners on variance, not peaks. The planned
birth order (023) gave wealth SD 9.64, range 18 across seeds; the lowest-bidder market SD 2.3;
the market with pooled leftover budget SD 1.15, range 2, while the best planned seed (75) was
level with the market's mean (73.3). The prediction for real economies: planned growth paths
more volatile and more dispersed across countries, with peak growth no lower than the market's.
Over {Y0}-{Y1} the median Soviet-bloc economy had within-country growth SD {sdP:.2f} pp vs {sdM:.2f} pp in
Western Europe (ratio {sdP/sdM:.2f}): the right sign, far below the toy's 4.2-8.4. The closer analog of the toy's seeds is
different economies run under one regime, and there the sign depends on a choice: raw, the bloc's
cumulative outcomes were LESS dispersed ({xP:.1f} vs {xM:.1f} log points), because Western Europe's spread is
mostly catch-up (Greece, Spain, Portugal from low 1950 incomes); after removing convergence on
1950 income (pooled slope {conv:.1f}), the bloc is MORE dispersed ({rP:.1f} vs {rM:.1f}, ratio {rP/rM:.2f}). The
adjusted figure is the fairer test, so the row reads PARTIAL, but it rests on a 23-point
regression and should not be leaned on. Peaks: {pkP:.1f}% vs {pkM:.1f}% (comparable, as the model says),
and the market mean was higher ({mnM:.2f}% vs {mnP:.2f}%), also as in 024. The model's ratio is across
seeds of one toy economy; the mapping of seeds to countries or years is not pinned, so no row can
be MATCH, and the observed ratios (1.3-1.7) are well below the toy's 4.2-8.4.
Caveats: Maddison's pre-1990 East European series are reconstructions (Alton-type adjusted
indices) of official statistics that were themselves smoothed, which biases planned volatility
DOWN; the West sample includes post-war catch-up; seven planned economies is a small sample;
and Easterly-Fischer (1995) find Soviet decline was a slowing trend, which this statistic omits.""")
