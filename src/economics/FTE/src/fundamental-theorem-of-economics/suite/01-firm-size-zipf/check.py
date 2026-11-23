"""01 — Firm size distribution (Zipf; Axtell 2001) vs the citation-value law.

Data: Census Business Dynamics Statistics 2023 release, firms by firm-size class (bds2023_fz.csv).
Signature: tail exponent alpha of P(S >= s) ~ s^-alpha, fitted on bin lower edges, latest year.
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from _common import here, read_csv, num, ols, row, para  # noqa: E402

LOWER = {"a": 1, "b": 5, "c": 10, "d": 20, "e": 100, "f": 500, "g": 1000, "h": 2500, "i": 5000, "j": 10000}

rows = read_csv(os.path.join(here(__file__), "data", "bds2023_fz.csv"))
hdr = rows[0]
iy, iz, ifm = hdr.index("year"), hdr.index("fsize"), hdr.index("firms")
by_year = {}
for r in rows[1:]:
    v = num(r[ifm])
    if v is None:
        continue
    by_year.setdefault(int(r[iy]), {})[r[iz][0]] = v


def fit(year, min_edge):
    d = by_year[year]
    total = sum(d.values())
    keys = sorted(d, key=lambda k: LOWER[k])
    pts = []
    for i, k in enumerate(keys):
        ccdf = sum(d[kk] for kk in keys[i:]) / total
        if LOWER[k] >= min_edge:
            pts.append((math.log10(LOWER[k]), math.log10(ccdf)))
    b, se, r2 = ols([[x] for x, _ in pts], [y for _, y in pts])
    return -b[1], se[1], r2, pts


year = max(by_year)
alpha_tail, se_tail, r2_tail, pts = fit(year, 20)
alpha_all, _, r2_all, _ = fit(year, 5)
alphas = {y: fit(y, 20)[0] for y in sorted(by_year)}
amin, amax = min(alphas.values()), max(alphas.values())
local = [-(pts[i + 1][1] - pts[i][1]) / (pts[i + 1][0] - pts[i][0]) for i in range(len(pts) - 1)]

print(f"BDS {year}: {int(sum(by_year[year].values())):,} employer firms")
print(f"tail fit (edges >= 20 employees): alpha = {alpha_tail:.3f} +/- {se_tail:.3f}, R^2 = {r2_tail:.4f}")
print(f"fit from 5 employees up:          alpha = {alpha_all:.3f}, R^2 = {r2_all:.4f}")
print(f"local slopes between successive edges (>=20): {', '.join(f'{s:.2f}' for s in local)}")
print(f"alpha range over {min(alphas)}-{max(alphas)}: {amin:.3f} .. {amax:.3f}")
print("Axtell (2001, Science 293:1818), Census 1997: alpha = 1.059 +/- 0.054 on receipts/employment.")

heavy = r2_tail > 0.98 and 0.7 <= alpha_tail <= 1.5
verdict = "PARTIAL" if heavy else "MISMATCH"
row("01 firm-size Zipf tail", verdict, f"alpha={alpha_tail:.2f} (R2={r2_tail:.3f}), {amin:.2f}-{amax:.2f} over 1978-{year}")
para("reasoning", f"""The model's claim (097 law 3, 'value is citation'; FTE measured law 3) is that a receipt's
value is citation count times bid, and banked lemmas that are cited get cited again as the
frontier is built on them (the tick lemmas are 'universally cited' in 020-021). That shape is
preferential attachment and predicts a heavy, power-law-like right tail of value across holders.
The model does NOT pin an exponent: no citation-count distribution has been measured in rounds
020-024, so only the shape is tested. The US firm-size distribution in the BDS is close to a
straight line on log-log axes above 20 employees (R^2={r2_tail:.3f}), with alpha={alpha_tail:.2f}, near
Axtell's Zipf value of 1, and stable across 45 years ({amin:.2f}-{amax:.2f}). The local slopes
steepen somewhat in the far tail, which binned data cannot separate from a lognormal-like
cutoff. Shape agreement with no pinned magnitude is PARTIAL by suite rule. The mapping
firm = learner, employment = wealth-from-citations is the assumption under test, not a receipt.""")
