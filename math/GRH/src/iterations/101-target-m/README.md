# 101 — Target M at the birth 2: tested, false

084 proposed **Target M** for the first birth: E'(f) = Q(f) − Son'(f) ≥ 0 for support ≤ log 3, with
A = B = H(0) = 0, where Son' is the semilocal Sonin trace with the birth 2 read once (084 Lemma 3):
its factor 1 − 2^(−½) ϑ(2) (zeros at the in-phase points) replaced by 1 + 2^(−½) ϑ(2) (anti-phase).
084 marked it untested. This is the test, with 063's box, grid and form and only that sign changed.

## Result (`targetm.py`, output `targetm.txt`; exploratory numerics, finite boxes, not a proof)

Minimum eigenvalue of Q − Son on {F(i/2) = F(0) = 0}, two boxes (X = 120, N = 600 | X = 160, N = 800):

| support | Weil Q | Q − Son_∞ | Q − Son_{∞,2}, in-phase (063) | Q − Son'_{∞,2}, Target M |
| --- | --- | --- | --- | --- |
| 0.60 | +1.237 | +0.0026 / −0.0047 | +0.0044 / −0.0032 | +0.0036 / −0.0044 |
| 0.75 | +0.974 | −0.196 / −0.197 | +0.0051 / +0.0032 | −0.456 / −0.458 |
| 0.90 | +0.870 | −0.463 / −0.463 | −0.0119 / −0.0124 | −0.910 / −0.911 |
| 1.00 | +0.862 | −0.468 / −0.469 | −0.0131 / −0.0136 | −0.920 / −0.921 |
| log 3 | +0.513 | −0.462 / −0.463 | −0.0137 / −0.0141 | −0.909 / −0.910 |

- **Consistency.** The in-phase column reproduces 063's table (−0.0131 / −0.0136 at support 1.0).
  At support 0.6 the boxes disagree at the 5·10⁻³ level, as in 063; signs below that are unresolved.
- **Target M fails.** Once the birth 2 is in reach (support > log 2 ≈ 0.69), the anti-phase reading
  gives about −0.91 in both boxes, agreeing to three digits: worse than the archimedean trace alone
  (−0.46), and about 180 times the box resolution.
- **The in-phase reading is the near miss.** It holds at 0.75 in both boxes and fails by 0.012–0.014
  from 0.9 to log 3.

## What it shows

Counting home once through the anti-phase points (084 §2.3–2.4) is not the correction that makes the
first birth positive; it makes the Sonin part far too large. The birth-2 rung of step 5 is the
in-phase semilocal inequality, which misses by about 0.013 in these boxes: the Sonin trace for
{∞, 2} absorbs almost all of the birth's term, and a small correction (about 1.5% of Weil's form at
support 1) is missing.

## The missing 0.013 (`deficit.py`, `artifact.py`; outputs `deficit.txt`, `artifact.txt`)

**Where it sits.** Splitting the failing curve's energy by rhythm: at supports 0.9 and 1.0 almost
all of the deficit lies at high rhythms, t in [30, 250) (−0.0119 of −0.0119; −0.0128 of −0.0131);
at log 3 it splits between [8, 10.5) (around the birth's first ring point 2π/log 2 ≈ 9.06) and
[30, 250). One extra vanishing condition, at the ring point, at t = 3.31, 5, 7, or at the curve's
own peak, moves the minimum by at most 0.005 and never to ≥ 0.

**Is it the box?** Two checks, both boxes:
- The box's archimedean density matches the exact 2θ' + ε̂ to ~10⁻³ up to t ≈ 125–190 and is off by
  0.1–0.24 near t = 250. Replacing the box's archimedean part by the exact density leaves the deficit
  in place: −0.0130 / −0.0128 at support 1.0, J = 12.
- Growing the basis (J = 8, 12, 16, 20) makes it slightly larger, not smaller: −0.0079, −0.0130,
  −0.0131, −0.0133 at support 1.0 with the exact archimedean part. A finite basis gives an upper
  bound on the true minimum, so the true minimum is at most about −0.013.

**So the deficit is genuine.** The semilocal comparison Q ≥ Son_{∞,2} fails at the birth 2 in both
readings: in-phase by about 0.013 (at high rhythms), anti-phase (Target M) by about 0.91.
Connes–Consani's archimedean mechanism (Weil's form at least a positive Sonin trace) does not carry
across the first birth in either form tried.

**The birth's amplitude** (`amplitude.py`, `amplitude.txt`, box X = 120). Weil's birth term has the
fixed amplitude 2 log 2/√2 = 0.980 at every rhythm. The cos(t log 2) part of κ_{∞,2} − κ_∞ has
amplitude 0.68 on [10, 30), 0.87 on [30, 60), 0.97 on [60, 100), 0.95 on [100, 140), 0.92 on
[140, 180), with a mean shift of −0.02 below t = 60 and about +0.007 above 100. So the Sonin trace
follows the birth's oscillation closely but not exactly: it is 1–8% short at high rhythms, 30% short
at low ones, and shifted. (It does not grow with the density, as a purely multiplicative reading
would.) The deficit is that mismatch.

**What the rung itself is.** Weil positivity at the birth 2 (support ≤ log 3, Q ≥ 0) is a different
statement from Q ≥ Son. It is not resolved by these 12–20-function boxes: Connes–Consani report a
smallest even eigenvalue below 6·10⁻⁸ at L² = 3 (084), far below what this basis sees. It is claimed
by certified computation (Zhu 2026, unrefereed; 084). A structural proof needs a mechanism other
than the semilocal Sonin trace.

## Status

Target M (084), as stated: false by numerical test, in two boxes with large margin. The in-phase
version misses by ~0.013, and that deficit is not a box artifact (exact archimedean part, growing
basis). The semilocal Sonin mechanism does not carry the birth 2 in either reading. Exploratory numerics; no certificate. RH is not proved here.
