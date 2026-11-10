"""Nuclear binding per nucleon for the checker's 35 nuclei, from the force rules where they reach.

Binding is spin slowing on overlap (Pedro). Nucleons pack touching at r0 = 1.29 fm (nuclear.py), so:
- volume: every nucleon slows its touching neighbours the same: a_V A;
- surface: the outer ones have fewer neighbours: - a_S A^(2/3);
- charge: the protons' push in a ball of radius r0 A^(1/3): a_C = (3/5) e^2/(4 pi eps0 r0) = 0.670 MeV, DERIVED;
- like nucleons exclude (no repeated petals, Pauli): - a_A (A - 2Z)^2 / A, and pairs of like spins slow
  more: +- a_P / sqrt(A).
a_V, a_S, a_A, a_P are fitted on 9 nuclei (TRAIN); the others with A >= 12 are predictions. Below A = 12 a smooth
ball of touching nucleons does not apply (few-nucleon binding is the open deuteron rule), so those are left open.
"""
import json, math, os
import numpy as np
from scipy.optimize import least_squares
HERE = os.path.dirname(os.path.abspath(__file__))
cat = json.load(open(os.path.join(os.path.join(os.environ.get("N_REPO") or os.path.join(HERE, "..", "..", "..", "N"), "research", "physics", "scorer"), "catalogue", "nuclei.json")))["entries"]
Z = {"h": 1, "he": 2, "li": 3, "be": 4, "b": 5, "c": 6, "n": 7, "o": 8, "ne": 10, "na": 11, "mg": 12, "al": 13, "si": 14, "p": 15, "s": 16,
     "ar": 18, "ca": 20, "fe": 26, "ni": 28, "zr": 40, "mo": 42, "sn": 50, "xe": 54, "pb": 82, "th": 90, "u": 92}
import re
nuc = {}
for e in cat:
    m = re.match(r"([a-z]+)(\d+)", e["id"].split(".")[-1]); el, A = m.group(1), int(m.group(2))
    nuc[e["id"]] = (A, Z[el], e["value"])
aC = 0.6*1.43996/1.29
def B(p, A, Zp):
    aV, aS, aA, aP = p; N = A - Zp
    d = aP/math.sqrt(A)*(1 if (Zp % 2 == 0 and N % 2 == 0) else -1 if (Zp % 2 and N % 2) else 0)
    return aV*A - aS*A**(2/3) - aC*Zp*(Zp - 1)/A**(1/3) - aA*(A - 2*Zp)**2/A + d
TRAIN = [k for k in nuc if k.split(".")[-1] in ("o16", "n14", "al27", "ca40", "fe56", "zr90", "sn120", "pb208", "u238")]
f = least_squares(lambda p: [(B(p, *nuc[k][:2])/nuc[k][0]*1000 - nuc[k][2]) for k in TRAIN], [15.7, 17.2, 23.3, 12])
print(f"a_C = {aC:.3f} MeV derived from r0 = 1.29 fm (fitted SEMF tables: ~0.71); fitted a_V, a_S, a_A, a_P = " + ", ".join(f"{x:.2f}" for x in f.x))
out, errs = {}, []
for k, (A, Zp, M) in nuc.items():
    v = B(f.x, A, Zp)/A*1000
    if A < 12: print(f"  {k.split('.')[-1]:6s} open (few nucleons; drop picture gives {v:.0f} vs {M:.0f})"); continue
    out[k] = dict(value=v, train=k in TRAIN)
    if k not in TRAIN: errs.append(abs(v - M)/M)
    print(f"  {k.split('.')[-1]:6s} {v:8.0f} vs {M:8.0f} keV ({100*(v - M)/M:+6.1f}%){'  [fit]' if k in TRAIN else ''}")
print(f"predicted {len(errs)}: typical |error| {100*np.median(errs):.1f}%; light nuclei (A < 12) are where a smooth drop picture fails")
json.dump(out, open(os.path.join(HERE, "nuclei.json"), "w"), indent=1)
