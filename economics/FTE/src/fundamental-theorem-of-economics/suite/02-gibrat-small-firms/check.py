"""02 — Gibrat's law and its small-firm deviation vs the carrying-cost law.

Data: Census BDS 2023 release, net job creation by *initial* firm size (bds2023_ifz.csv) and by
firm age x initial firm size (bds2023_fa_ifz.csv). Initial size (the Haltiwanger-Jarmin-Miranda
convention) avoids the regression-to-the-mean bias of classifying by current size.
Signature: pooled 1979-2023 net job creation rate (sum net / sum denom) by size class, all ages
and mature firms only; Spearman rank correlation of rate with size.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from _common import here, read_csv, num, spearman, row, para  # noqa: E402

LOWER = {"a": 1, "b": 5, "c": 10, "d": 20, "e": 100, "f": 500, "g": 1000, "h": 2500, "i": 5000, "j": 10000}
MATURE = {"h", "i", "j", "k", "l"}  # age 11-15, 16-20, 21-25, 26+, left-censored (born before 1977)
YOUNG = {"b", "c", "d", "e", "f"}   # age 1-5 (age 0 is births: rate is 200 by construction)
D = os.path.join(here(__file__), "data")


def pooled(path, age_filter=None):
    rows = read_csv(path)
    h = rows[0]
    iz = h.index("ifsize")
    ia = h.index("fage") if "fage" in h else None
    inet, iden = h.index("net_job_creation"), h.index("denom")
    acc = {}
    for r in rows[1:]:
        if int(r[0]) < 1979:
            continue
        if age_filter is not None and r[ia][0] not in age_filter:
            continue
        n, d = num(r[inet]), num(r[iden])
        if n is None or d is None or d <= 0:
            continue
        a = acc.setdefault(r[iz][0], [0.0, 0.0])
        a[0] += n
        a[1] += d
    return {k: 100 * v[0] / v[1] for k, v in sorted(acc.items(), key=lambda kv: LOWER[kv[0]])}


allages = pooled(os.path.join(D, "bds2023_ifz.csv"))
mature = pooled(os.path.join(D, "bds2023_fa_ifz.csv"), MATURE)
young = pooled(os.path.join(D, "bds2023_fa_ifz.csv"), YOUNG)


def show(name, d):
    print(f"{name:28s} " + "  ".join(f"{LOWER[k]:>5}+:{v:6.2f}" for k, v in d.items()))


print("Pooled 1979-2023 net job creation rate (%/yr) by initial firm size class:")
show("all ages", allages)
show("young (age 1-5)", young)
show("mature (age 11+ & pre-1977)", mature)
rho_all = spearman([LOWER[k] for k in allages], list(allages.values()))
rho_mat = spearman([LOWER[k] for k in mature], list(mature.values()))
rho_yng = spearman([LOWER[k] for k in young], list(young.values()))
spread_mat = max(mature.values()) - min(mature.values())
m5 = {k: v for k, v in mature.items() if k != "a"}
rho_mat5 = spearman([LOWER[k] for k in m5], list(m5.values()))
print(f"Spearman(size, rate): all ages {rho_all:+.2f}; young {rho_yng:+.2f}; mature {rho_mat:+.2f}")
print(f"mature-firm spread across size classes: {spread_mat:.2f} pp; Spearman excluding the 1-4 bin: {rho_mat5:+.2f}")

# Pre-registered reading: law 1 (carrying cost) predicts growth falling with size, holding age fixed.
row("02a small-firm growth premium (all ages)", "PARTIAL" if rho_all < -0.5 else "MISMATCH",
    f"Spearman(size,net rate)={rho_all:+.2f}; 1-4 emp {allages['a']:.1f}% vs 10000+ {allages['j']:.1f}%")
row("02b size slope among mature firms", "PARTIAL" if rho_mat < -0.5 else "MISMATCH",
    f"Spearman={rho_mat:+.2f} (excl. 1-4 bin {rho_mat5:+.2f}): growth RISES with size from 5 emp up")
para("reasoning", f"""097 law 1 ('carrying cost of wealth'; FTE measured law 1): every banked lemma is asset
and liability, so a buy-only learner's wealth-rate falls as its ledger grows; burn by citation
restores the baseline. Read on firms, the prediction is a growth rate that declines with size at
fixed age, softened by exit (burn). The model pins no slope; the bureaucracy curve has a threshold
(flat to J~200 junk lemmas, bending at J>=1000), so at best it predicts a sign and a kink. Pooled
over all ages, small firms do grow faster by initial size (Spearman {rho_all:+.2f}), the classic
Gibrat deviation (Evans 1987; Hall 1987; Sutton 1997). But Haltiwanger, Jarmin and Miranda (2013,
REStat) showed the premium is an age effect: young firms 'up or out'. Among mature firms here the
size ranking is Spearman {rho_mat:+.2f}, and {rho_mat5:+.2f} once the 1-4 employee bin is set
aside: from 5 employees up, mature firms' net growth RISES with size (from {mature['b']:.1f}% to about
{mature['j']:.1f}%), the opposite sign to 'the rich get slower'. Only the tiniest bin ({mature['a']:+.1f}%) shows a
premium, and a class starting at 1-4 employees has little room to shrink, so its rate is bounded below. The model has no age variable
distinct from ledger size, so its law attributes to wealth what the data attributes to youth.
Read the two rows together: unconditional sign agreement is qualitative (PARTIAL); the mature-firm
row is the test of the carrying-cost mechanism proper.""")
