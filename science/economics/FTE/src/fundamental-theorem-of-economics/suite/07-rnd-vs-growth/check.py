"""07 — R&D intensity vs long-run growth vs 'research is capital' (024).

Data: World Bank WDI API: GB.XPD.RSDV.GD.ZS (R&D expenditure, % of GDP; UNESCO UIS source) and
NY.GDP.PCAP.KD (GDP per capita, constant 2015 US$), countries only (aggregates removed using the
WDI country metadata, region != 'Aggregates').
Signature: cross-country OLS of mean annual per-capita growth 2000-2019 on mean R&D intensity
2000-2019, controlling for log 2000 income (conditional convergence).
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from _common import here, read_csv, num, mean, ols, spearman, row, para  # noqa: E402

D = os.path.join(here(__file__), "data")
Y0, Y1 = 2000, 2019  # stop before COVID


def load(fn):
    out = {}
    for r in read_csv(os.path.join(D, fn))[1:]:
        v = num(r[2])
        if v is not None:
            out.setdefault(r[0], {})[int(r[1])] = v
    return out


rd, gdp = load("GB.XPD.RSDV.GD.ZS.csv"), load("NY.GDP.PCAP.KD.csv")
pts = []
for c in rd:
    yrs = [y for y in rd[c] if Y0 <= y <= Y1]
    g = gdp.get(c, {})
    if len(yrs) >= 10 and Y0 in g and Y1 in g:
        growth = 100 * math.log(g[Y1] / g[Y0]) / (Y1 - Y0)
        pts.append((c, mean(rd[c][y] for y in yrs), math.log(g[Y0]), growth))

n = len(pts)
b1, se1, r21 = ols([[p[1]] for p in pts], [p[3] for p in pts])
b2, se2, r22 = ols([[p[1], p[2]] for p in pts], [p[3] for p in pts])
rich = [p for p in pts if p[2] >= math.log(20000)]
b3, se3, _ = ols([[p[1]] for p in rich], [p[3] for p in rich])
rho = spearman([p[1] for p in pts], [p[3] for p in pts])

print(f"{n} countries with >=10 years of R&D data in {Y0}-{Y1} and GDP per capita at both ends")
print(f"unconditional: growth = {b1[0]:.2f} + {b1[1]:.3f} x R&D%   (se {se1[1]:.3f}, t {b1[1]/se1[1]:.2f}, R2 {r21:.3f}); Spearman {rho:+.2f}")
print(f"conditional:   growth = {b2[0]:.2f} + {b2[1]:.3f} x R&D% + {b2[2]:.3f} x ln(y{Y0})   (R&D t {b2[1]/se2[1]:.2f}, conv t {b2[2]/se2[2]:.2f}, R2 {r22:.3f})")
print(f"rich only (y{Y0} >= $20k, n={len(rich)}): slope {b3[1]:.3f} (t {b3[1]/se3[1]:.2f})")
top = sorted(pts, key=lambda p: -p[1])[:5]
print("highest R&D intensity: " + ", ".join(f"{c} {r:.1f}% -> {g:.2f}%/yr" for c, r, _, g in top))

t_cond = b2[1] / se2[1]
v = "PARTIAL" if b2[1] > 0 and t_cond >= 2 else "MISMATCH"
row("07 R&D intensity -> growth (conditional)", v,
    f"+1pp R&D/GDP: {b2[1]:+.2f} pp/yr growth (t={t_cond:.1f}) given ln income; unconditional t={b1[1]/se1[1]:.1f}; n={n}")
para("reasoning", f"""024: 'exploration has a price ... the planned ancestor org (83) beat the learned
monolith (78) because its order was bought in advance by 020-023's experiments. Research is
capital.' Read on economies: spending on research should raise later output growth, holding the
stage of development fixed. The model pins no elasticity, so a positive, significant conditional
slope would be PARTIAL. Across {n} countries, 2000-2019, the conditional slope is {b2[1]:+.2f} pp of annual
growth per point of R&D/GDP (t={t_cond:.1f}); unconditionally {b1[1]:+.2f} (t={b1[1]/se1[1]:.1f}), because high-R&D
countries are rich and rich countries converge slowly. The conditional slope is positive but
indistinguishable from zero, and among rich countries it is {b3[1]:+.2f} (t={b3[1]/se3[1]:.1f}): at the country
level the data do not show research behaving as capital, so the row is {v}. One reading the
model itself offers: 097 law 3 says receipts are non-rival and sold to every clock, so research
paid for in one country is cited by all (cross-border spillovers), and national R&D need not
show up as national growth. That rescue is post hoc and is recorded, not credited. Literature: Griliches (1979, 1998) and
the R&D-spillover literature (Coe-Helpman 1995 EER) find positive returns; Jones (1995 QJE)
showed the scale effect fails in time series (US research employment rose many-fold while
growth did not), which is a stronger test than this cross-section and one the model's 'research
is capital' would also need to face: the toy has no diminishing returns to the research stock.
Caveats: cross-country R&D is endogenous to income and institutions; this is correlation, and
twenty years is short for 'long-run'.""")
