"""08 — The Pareto tail of wealth and its dynamics vs compounding + citation + carrying cost.

Data: Federal Reserve Board, Distributional Financial Accounts (DFA), net worth shares by wealth
percentile group (dfa-networth-shares.csv), quarterly from 1989:Q3.
Signature: Pareto exponent implied by nested top shares, S(p) ~ p^(1 - 1/alpha), and the change in
top shares since 1989.
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from _common import here, read_csv, num, row, para  # noqa: E402

rows = read_csv(os.path.join(here(__file__), "data", "dfa-networth-shares.csv"))
h = rows[0]
iD, iC, iN = h.index("Date"), h.index("Category"), h.index("Net worth")
q = {}
for r in rows[1:]:
    v = num(r[iN])
    if v is not None:
        q.setdefault(r[iD], {})[r[iC]] = v


def key(d):
    y, qq = d.split(":Q")
    return int(y) * 4 + int(qq)


dates = sorted(q, key=key)
d0, d1 = dates[0], dates[-1]


def alphas(d):
    s01 = q[d]["TopPt1"]
    s1 = s01 + q[d]["RemainingTop1"]
    s10 = s1 + q[d]["Next9"]
    a_01_1 = 1 / (1 - math.log(s01 / s1) / math.log(0.1))
    a_1_10 = 1 / (1 - math.log(s1 / s10) / math.log(0.1))
    return s01, s1, s10, a_01_1, a_1_10


for d in (d0, d1):
    s01, s1, s10, a1, a2 = alphas(d)
    print(f"{d}: top0.1% {s01:.1f}%  top1% {s1:.1f}%  top10% {s10:.1f}%  bottom50% {q[d]['Bottom50']:.1f}%"
          f"  | alpha(0.1 vs 1) {a1:.2f}  alpha(1 vs 10) {a2:.2f}")
s01a, s1a, _, a1a, _ = alphas(d0)
s01b, s1b, _, a1b, a2b = alphas(d1)
years = (key(d1) - key(d0)) / 4
# growth premium of the top 0.1% over average wealth implied by its share change
prem = 100 * math.log(s01b / s01a) / years
print(f"top-0.1% share change {d0}->{d1}: {s01a:.1f}% -> {s01b:.1f}%, i.e. the top 0.1% grew "
      f"{prem:+.2f} pp/yr faster than mean household wealth (log, {years:.1f} yrs)")
print("Literature: Vermeulen (2018 RIW) US tail alpha around 1.5 (SCF + Forbes); Saez-Zucman (2016 QJE) top-0.1% share rising since the late 1970s.")

heavy = 1.0 < a1b < 3.0
row("08a wealth has a Pareto tail", "PARTIAL" if heavy else "MISMATCH",
    f"alpha {a1b:.2f} (0.1%/1%), {a2b:.2f} (1%/10%) in {d1}; was {a1a:.2f} in {d0}")
row("08b the rich get slower (carrying cost)", "MISMATCH" if prem > 0.5 else "PARTIAL",
    f"top 0.1% outgrew mean wealth by {prem:+.2f} pp/yr over {years:.0f} yrs")
para("reasoning", f"""Two laws bear on wealth. Compounding (021: constant-rate, ~2 rungs per family per
generation) plus 097 law 3 (value is citation, receipts non-rival) give multiplicative growth with
preferential returns, the classic generator of a Pareto tail (Champernowne 1953; Gabaix 2009
ARE). That predicts the shape, not the exponent: the DFA tail exponent is {a1b:.2f} from the top
0.1% vs top 1%, a heavy Pareto tail, PARTIAL. 097 law 1 (carrying cost) adds a dynamic claim:
a buy-only learner's wealth-rate FALLS as its ledger grows; burning restores the baseline, it
does not exceed it. So the model predicts the very top should grow no faster than the rest,
and tail shares should be stable or falling. The data: the top 0.1% grew {prem:+.2f} pp/yr faster than
mean wealth over {years:.0f} years ({s01a:.1f}% -> {s01b:.1f}% of net worth), and alpha fell from {a1a:.2f} to {a1b:.2f}, a
fattening tail. That contradicts 'the rich get slower' as stated; it fits models where the top
earns higher returns (scale-dependent returns: Fagereng, Guiso, Malacrino and Pistaferri 2020
Econometrica; fast tail dynamics need type dependence: Gabaix, Lasry, Lions and Moll 2016
Econometrica). Caveats: DFA top shares are survey-plus-national-accounts estimates (SCF-based),
the Pareto alpha from two nested shares assumes an exact Pareto above the 1% line, and
household wealth is not firm wealth; but the carrying-cost law was stated for any ledger.""")
