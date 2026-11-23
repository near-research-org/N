"""03 — Productivity dispersion within narrow industries (Syverson) vs pricing x banking / 024.

Data: Census-BLS Dispersion Statistics on Productivity (DiSP), manufacturing, NAICS 4-digit,
TFP (total_factor_productivity.csv) and labor productivity (output_per_hour.csv).
Columns d9010 etc. are differences of log productivity between percentiles within an industry-year
(unstarred columns used; starred columns are believed to be activity-weighted, not verified).
Signature: mean across industries of the 90-10 log gap, its implied ratio, and its trend.
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from _common import here, read_csv, num, mean, median, row, para  # noqa: E402

D = os.path.join(here(__file__), "data")


def load(fn, col="d9010"):
    rows = read_csv(os.path.join(D, fn))
    h = rows[0]
    i = h.index(col)
    by_year = {}
    for r in rows[1:]:
        v = num(r[i])
        if v is not None:
            by_year.setdefault(int(r[1]), []).append(v)
    return by_year


tfp = load("total_factor_productivity.csv")
lp = load("output_per_hour.csv")
ys = sorted(tfp)
all_tfp = [v for y in ys for v in tfp[y]]
m_tfp, med_tfp = mean(all_tfp), median(all_tfp)
m_lp = mean([v for y in lp for v in lp[y]])
early = mean([mean(tfp[y]) for y in ys[:5]])
late = mean([mean(tfp[y]) for y in ys[-5:]])
n_ind = len(tfp[ys[-1]])

# Model-side spread at equal budget (from loop/rounds/023-024 as recorded in N1's foundations/097-market):
#   same roster, different planned birth order (023): wealth 57..75  -> log gap ln(75/57)
#   different organisations, same budget (024): ANCESTOR+learned 83 vs LEAF 35 -> ln(83/35)
lo, hi = math.log(75 / 57), math.log(83 / 35)

print(f"DiSP manufacturing NAICS4, {ys[0]}-{ys[-1]}, {n_ind} industries in {ys[-1]}")
print(f"TFP 90-10 log gap: mean {m_tfp:.3f} (ratio {math.exp(m_tfp):.2f}), median {med_tfp:.3f}")
print(f"labor productivity 90-10 log gap: mean {m_lp:.3f} (ratio {math.exp(m_lp):.2f})")
print(f"TFP 90-10 trend: first 5 years {early:.3f} -> last 5 years {late:.3f}")
print("Syverson (2004 REStat; 2011 JEL survey), US manufacturing SIC4, 1977: TFP 90-10 ratio ~1.92 (log gap ~0.65).")
print(f"model equal-budget spread (log of best/worst wealth): {lo:.2f} (birth order, 023) .. {hi:.2f} (org form, 024)")

inband = lo <= m_tfp <= hi
row("03 within-industry TFP dispersion", "PARTIAL",
    f"TFP 90/10 log gap {m_tfp:.2f} (x{math.exp(m_tfp):.2f}); model equal-budget spread {lo:.2f}-{hi:.2f}"
    + (" (inside)" if inband else " (outside)"))
para("reasoning", f"""The model's claim: at equal inputs (same kernel, same tick budget) output differs
by organisation, not endowment. 022: pricing x banking is multiplicative (41/41 targets vs 9/41
random at 3x the budget); 023: same roster, different birth order, wealth 57-75; 024: the
length-priced planner captured 6/19 qreel targets where learned prices captured 19/19, and org
form alone spans 35 to 83 wealth at equal budget. So the model predicts large, persistent
productivity dispersion among same-technology producers, driven by how purchases are ordered.
The data agree in kind: within 4-digit manufacturing industries the 90th-percentile plant has
log TFP {m_tfp:.2f} above the 10th (x{math.exp(m_tfp):.2f}); Syverson's x1.92 is for 1977 SIC4 with a
different TFP construction, so the two are the same phenomenon, not the same number. Labor
productivity spreads wider (x{math.exp(m_lp):.2f}). The model's equal-budget log spread, {lo:.2f}-{hi:.2f}, {'brackets the data' if inband else 'is SMALLER than the data: even best-vs-worst organisation in the toy spans less than the typical 90-10 plant gap'}.
That band was built here from best/worst runs, not pinned in advance as a prediction of a plant
distribution, so it cannot carry a MATCH or MISMATCH; the row stays PARTIAL{'' if inband else ', with the magnitude gap recorded as a warning'}. Unscored tension: in the model,
traders capture a planner's mispricing, which suggests competition should compress dispersion;
the data's trend ({early:.2f} -> {late:.2f}) {'rises' if late > early else 'does not rise'} (Decker, Haltiwanger, Jarmin and Miranda
2020 AER find rising dispersion with falling reallocation). The model does not say how fast.""")
