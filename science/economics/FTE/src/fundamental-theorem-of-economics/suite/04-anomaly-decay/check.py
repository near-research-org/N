"""04 — Anomaly returns before and after publication (McLean-Pontiff 2016) vs the efficient mint.

Data: Kenneth R. French Data Library, monthly factors (F-F_Research_Data_Factors.csv: Mkt-RF, SMB,
HML, RF) and the momentum factor (F-F_Momentum_Factor.csv: Mom), CRSP-based, value-weighted.
Signature: mean monthly long-short return in the original paper's sample vs after publication,
decay fraction, and the post-publication t-statistic.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import math
from _common import here, read_csv, num, mean, sd, tstat_mean, row, para  # noqa: E402

D = os.path.join(here(__file__), "data")


def monthly(fn):
    """Return {column: {yyyymm: value}} from the monthly block (stops at the annual block)."""
    out, cols = {}, None
    for r in read_csv(os.path.join(D, fn)):
        if not r or not r[0].strip():
            if cols is None and r and len(r) > 1 and r[1].strip():
                cols = [c.strip() for c in r[1:]]
                out = {c: {} for c in cols}
            continue
        k = r[0].strip()
        if "Annual" in k:
            break
        if cols and k.isdigit() and len(k) == 6:
            for c, v in zip(cols, r[1:]):
                x = num(v)
                if x is not None:
                    out[c][int(k)] = x
    return out


ff = monthly("F-F_Research_Data_Factors.csv")
mom = monthly("F-F_Momentum_Factor.csv")
series = {"Mom": mom["Mom"], "HML": ff["HML"], "SMB": ff["SMB"], "Mkt-RF": ff["Mkt-RF"]}
last = max(series["Mom"])

# (paper, in-sample start, in-sample end, first post-publication month)
EVENTS = {
    "Mom": ("Jegadeesh & Titman 1993 JF", 196501, 198912, 199304),
    "HML": ("Fama & French 1992 JF", 196307, 199012, 199207),
    "SMB": ("Banz 1981 JFE", 193601, 197512, 198103),
}


def window(s, a, b):
    return [v for k, v in sorted(s.items()) if a <= k <= b]


results = {}
print(f"French library monthly factors through {last}. Mean % per month (t-stat).")
for name, (paper, a, b, p) in EVENTS.items():
    ins, post = window(series[name], a, b), window(series[name], p, last)
    mi, mp = mean(ins), mean(post)
    decay = 1 - mp / mi
    tdiff = (mi - mp) / math.sqrt(sd(ins) ** 2 / len(ins) + sd(post) ** 2 / len(post))
    results[name] = (mi, tstat_mean(ins), mp, tstat_mean(post), decay, tdiff)
    print(f"{name:4s} [{paper}] in-sample {a}-{b}: {mi:.3f} ({tstat_mean(ins):.2f});"
          f" post {p}-{last}: {mp:.3f} ({tstat_mean(post):.2f}); decay {100*decay:.0f}%; t(in-post)={tdiff:.2f}")
mk_a, mk_b = window(series["Mkt-RF"], 192607, 198912), window(series["Mkt-RF"], 199001, last)
print(f"control Mkt-RF (a risk premium, no 'discovery' event): {mean(mk_a):.3f} pre-1990 vs {mean(mk_b):.3f} after")
print("McLean & Pontiff (2016 JF, 97 predictors): returns ~26% lower out-of-sample, ~58% lower post-publication.")

for name, (mi, ti, mp, tp, decay, tdiff) in results.items():
    if mp >= mi:
        v = "MISMATCH"
    elif ti >= 2 and decay >= 0.5 and abs(tp) < 2 and tdiff >= 2:
        v = "MATCH"
    else:
        v = "PARTIAL"
    row(f"04 post-publication decay: {name}", v,
        f"{mi:.2f}%/mo (t={ti:.1f}) -> {mp:.2f}%/mo (t={tp:.1f}), decay {100*decay:.0f}%, t(drop)={tdiff:.1f}")

dec = [r[4] for r in results.values()]
para("reasoning", f"""FTE measured law 7 / 097 law 5 ('efficient mint hypothesis', NH on the market clock):
with public settlements and learned prices, every policy's excess return over the market price
converges to zero; persistent alpha is exactly private ancestors. Publication turns a private
ancestor into a public one, so the model predicts that a long-short anomaly's return falls after
it is published, and in the limit to zero. That limit is the one magnitude the model pins;
the speed is not pinned. Pre-registered rule: MATCH only if the in-sample effect was itself
significant (t>=2), the post-publication mean is at least 50% lower, indistinguishable from zero
(|t|<2), AND the drop itself is significant (two-sample t>=2); PARTIAL if it fell without
meeting all four; MISMATCH if it did not fall. In this value-weighted construction SMB was not
significant even in Banz's window, so it cannot score above PARTIAL: there was little to decay. All three classic factors fell after publication (decays
{', '.join(f'{100*d:.0f}%' for d in dec)}), the direction McLean-Pontiff report across 97 predictors.
Caveats that keep this honest: three factors, not 97; the in-sample windows are where the papers
found the effect, so part of the fall is selection (data mining), which McLean-Pontiff separate
from publication and which the model does not distinguish; 'not significant' after publication
is weak evidence with factor volatility this high; and Fama's joint-hypothesis problem means a
surviving return can be a risk premium, which the model has no slot for (the market premium
control does not decay the same way). Momentum's post-1993 record includes the 2009 crash.""")
