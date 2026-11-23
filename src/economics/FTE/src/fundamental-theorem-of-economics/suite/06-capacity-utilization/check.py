"""06 — Idle capacity and its cycle vs 024's stranded budget.

Data: FRED (Federal Reserve Board G.17): TCU (capacity utilization, total industry, % of capacity,
monthly, SA, from 1967), MCUMFN (manufacturing, NAICS basis, from 1972 on FRED), USREC (NBER recession indicator).
Signature: mean idle share 1 - utilization, its range, and the rise in idle share per NBER recession.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from _common import here, read_csv, num, mean, row, para  # noqa: E402

D = os.path.join(here(__file__), "data")


def fred(fn):
    rows = read_csv(os.path.join(D, fn))
    return {r[0]: num(r[1]) for r in rows[1:] if num(r[1]) is not None}


tcu, mcu, rec = fred("tcu.csv"), fred("mcumfn.csv"), fred("usrec.csv")
idle = {d: 100 - v for d, v in tcu.items()}
idle_m = {d: 100 - v for d, v in mcu.items()}
m, lo, hi = mean(idle.values()), min(idle.values()), max(idle.values())
mm = mean(idle_m.values())
r_idle = [v for d, v in idle.items() if rec.get(d) == 1]
e_idle = [v for d, v in idle.items() if rec.get(d) == 0]
first, last = min(tcu), max(tcu)

# Recession episodes: rise in idle share from the month before an NBER recession starts to the
# maximum idle share within the recession or the 12 months after it ends.
dates = sorted(tcu)
episodes, i = [], 0
while i < len(dates):
    if rec.get(dates[i]) == 1 and i > 0 and rec.get(dates[i - 1]) == 0:
        j = i
        while j < len(dates) and rec.get(dates[j]) == 1:
            j += 1
        window = [idle[d] for d in dates[i:min(j + 12, len(dates))]]
        episodes.append((dates[i][:7], max(window) - idle[dates[i - 1]]))
        i = j
    else:
        i += 1
rise = mean([e[1] for e in episodes])

# Model (loop/rounds/024-market/round024_summary.json via 097): budget B = 90 s split across
# 8 specialists; unpooled markets stranded 10.87-19.87 s; pooling recovered it (+7 wealth).
M_LO, M_HI = 100 * 10.87 / 90, 100 * 19.87 / 90

print(f"TCU {first}..{last}: idle share mean {m:.1f}% (min {lo:.1f}%, max {hi:.1f}%)")
print(f"MCUMFN manufacturing {min(mcu)}..{max(mcu)}: idle share mean {mm:.1f}%")
print(f"idle share in NBER recession months {mean(r_idle):.1f}% vs expansion {mean(e_idle):.1f}% (level comparison is muddied by the downward trend in utilization)")
print("rise in idle share per recession (pp): " + ", ".join(f"{d} +{r:.1f}" for d, r in episodes) + f"; mean +{rise:.1f}")
print(f"model: stranded budget in unpooled 024 markets = {M_LO:.1f}%-{M_HI:.1f}% of B=90 s; pooled market: ~0%")

inband = M_LO <= m <= M_HI
row("06a idle capital exists, magnitude", "PARTIAL",
    f"mean idle {m:.1f}% (range {lo:.0f}-{hi:.0f}%) vs toy unpooled {M_LO:.0f}-{M_HI:.0f}%" + (" (inside)" if inband else ""))
row("06b idle capital cured by pooling", "MISMATCH" if lo > 5 else "PARTIAL",
    f"never below {lo:.1f}% idle in {first[:4]}-{last[:4]} despite deep capital markets")
row("06c idle capital is cyclical", "MISMATCH",
    f"idle share jumps +{rise:.1f} pp per recession ({len(episodes)} episodes); the toy is silent (no cycle)")
para("reasoning", f"""024 found the market's one leak: specialists finish their families holding budget
they cannot spend (10.87-19.87 s of the 90 s total, i.e. {M_LO:.0f}-{M_HI:.0f}%), and handing idle budget back to
the commune ('a capital market for ticks') cured it and was worth +7 wealth. The US economy's idle
capacity averages {m:.1f}% of capacity since 1967, {'inside' if inband else 'outside'} the toy's band. That is a numerical
coincidence worth recording, not a pinned prediction: the toy's fraction depends on its chosen
budget and family sizes, so 06a stays PARTIAL. The model's sharper claim is that pooling cures
the leak; the US has deep capital markets and utilization has never been
above {100-lo:.1f}%, so the cure does not carry over. The likely reason is the model's own premise:
ticks are perfectly fungible, machines are not (specific, displaced capital: Ramey and Shapiro 2001 JPE), and
some idle capacity is held on purpose as an option under costly reversibility (Abel and Eberly 1996 REStud; Corrado and Mattey 1997 JEP on
utilization measurement). And idle capacity is cyclical: it jumps by {rise:.1f} pp on average in each of the {len(episodes)}
recessions since 1967, which a model with no aggregate demand and no cycle cannot postdict; the
row is scored MISMATCH because 'markets kill variance' is contradicted by swings of this size,
though strictly the model is silent rather than wrong. Two mismatches,
both informative: they name what the toy lacks (non-fungible capital, a business cycle).""")
