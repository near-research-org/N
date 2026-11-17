"""Exponent ledger of the OAI `SevenEighths` detector (read-only reconstruction).

Source of every formula below: the prebuilt `OAI` library, files
  OAI/NumberTheory/DirichletL/Endpoint.lean                     (denominator, primeWeight,
      balanceDenominator, balancedCutoff, balancedRowCount, balancedExponent,
      endpoint_identity, balanced_endpoint_margin)
  OAI/NumberTheory/DirichletL/Hecke/DetectorRowCountCrossing.lean (shortExponent, longExponent,
      inverseExponent, plainExponent, crossing)
  OAI/NumberTheory/DirichletL/Detector/CentralExponent.lean      (sourceExponent,
      relativeExponent, original_exponent_identity, *_source_margin)

Notation of the library:
  U          conductor scale of the "rows" (cubic ray-class twists), family size ~ U
  delta      = 2a - 1, a = abscissa at which the row detector is large, 0 <= delta <= 5/6
  x in [0,1/2]  strength of the slot-prime polynomial (q = delta * x), y = 1/2 - x
  R(delta,x) exponent of the number of rows with a large detector ("balancedRowCount")
  source exponent - 3/16 = relativeExponent = -1/48 + (2/3) delta + q/6 - (13/16)(1 - R)
                           (at the top conductor d = 13/16)
The proof of beta <= 7/8 needs relativeExponent < 0 on the whole (delta, x) box; the
normalized probe is O(Z^{3/16+loss}) unconditionally and the signal is Z^{beta-11/16}.

This script
  (1) checks `endpoint_identity` numerically (T6),
  (2) locates the binding point of the ledger and its slack,
  (3) lists the slack of the other regimes,
  (4) computes how much row-count saving 1 - R would be needed to lower the threshold
      from 7/8 to 7/8 - eta with the same normalization (floor: eta < 1/48),
      and compares with the kernel-checked count and with a density-hypothesis-strength
      count 1 - R = delta.
Nothing here is a proof.  It is bookkeeping on exponents that the library already proves.
"""
from fractions import Fraction as Fr

import numpy as np


def D(x):            # DetectorRowCount.denominator
    return 3 - 17 * x / 9


def Pw(x):           # DetectorRowCount.primeWeight
    return (2 - 8 * x / 9) * (1 - x)


def J(delta, x):     # Endpoint.balanceDenominator(delta, 1/2 - x)
    return (5 / 6 - delta) * D(x) + delta * Pw(x)


def cutoff(delta, x):
    return 1 + delta * Pw(x) / (2 * J(delta, x))


def short_exp(delta, x, t):
    return 1 - delta + delta * Pw(x) / D(x) * (1.5 - t)


def long_exp(delta, t):
    return 1 - delta + (5 / 6 - delta) * (t - 1)


def R(delta, x):     # Endpoint.balancedRowCount(delta, 1/2 - x)
    return 1 - 5 / 6 + (5 / 6 - delta) * cutoff(delta, x)


def F(delta, x, saving=None):
    """relativeExponent at d = 13/16 with row-count saving 1 - R (default: library)."""
    s = (1 - R(delta, x)) if saving is None else saving
    return -1 / 48 + (2 / 3) * delta + delta * x / 6 - (13 / 16) * s


def endpoint_identity_gap(delta, y):
    x = 0.5 - y
    cw = 51 + 41 * y
    lhs = 10368 * cw * J(delta, x) * (-F(delta, x))
    rhs = (3 + 5 * y) * ((4 * cw * delta - 79) ** 2 + 49) + 4 * y * (
        4 * cw * delta * ((1 + 3 * y) * (15 + 32 * y) * delta + 9 - 13 * y) + 265 + 3485 * y)
    return lhs - rhs, rhs


def main():
    rng = np.random.default_rng(1)
    worst = 0.0
    for _ in range(20000):
        d = rng.uniform(0, 5 / 6)
        y = rng.uniform(0, 0.5)
        gap, rhs = endpoint_identity_gap(d, y)
        worst = max(worst, abs(gap) / abs(rhs))
    print(f"(1) endpoint_identity: max relative gap on 20000 random points = {worst:.2e}")

    # balanced short = long at the cutoff (balanced_count_identity)
    worst = 0.0
    for _ in range(20000):
        d = rng.uniform(1e-6, 5 / 6)
        x = rng.uniform(0, 0.5)
        t = cutoff(d, x)
        worst = max(worst, abs(short_exp(d, x, t) - long_exp(d, t)), abs(long_exp(d, t) - R(d, x)))
    print(f"    balanced_count_identity: max |short-long|, |long-R| = {worst:.2e}")

    # (2) binding point
    dg = np.linspace(0, 5 / 6, 20001)
    xg = np.linspace(0, 0.5, 501)
    DD, XX = np.meshgrid(dg, xg, indexing="ij")
    FF = F(DD, XX)
    i, j = np.unravel_index(np.argmax(FF), FF.shape)
    print(f"(2) sup of relativeExponent on [0,5/6]x[0,1/2] = {FF[i, j]:.6e} at "
          f"delta={dg[i]:.5f}, x={xg[j]:.3f} (y={0.5 - xg[j]:.3f})")
    d0 = Fr(79, 204)
    Jx = (Fr(5, 6) - d0) * Fr(37, 18) + d0 * Fr(7, 9)
    exact = Fr(147) / (10368 * 51 * Jx)
    print(f"    exact: delta=79/204={float(d0):.5f}, a=(1+delta)/2={float((1 + d0) / 2):.5f}, "
          f"slack = 147/(10368*51*J) = {exact} = {float(exact):.6e}")
    print(f"    library lower bound for the slack: 49/440640 = {49 / 440640:.6e}")
    for x in (0.0, 0.25, 0.5):
        col = F(dg, x)
        k = int(np.argmax(col))
        print(f"    x={x:.2f}: sup_delta = {col[k]:.6e} at delta={dg[k]:.4f}; "
              f"1-R there = {1 - R(dg[k], x):.4f} (DH would be {dg[k]:.4f})")
    for d in (0.05, 0.2, 79 / 204, 0.6, 5 / 6):
        print(f"    delta={d:.4f}: (1-R)/delta at x=0: {(1 - R(d, 0.0)) / d:.4f}, "
              f"at x=1/2: {(1 - R(d, 0.5)) / d:.4f}")

    # (3) other regimes (lemmas *_source_margin)
    print("(3) other regimes: floor 7/1200 = %.4e, intermediate 49/14400 = %.4e, "
          "high (delta>=5/6) >= 1/48+5/96 = %.4e, principal_budget 17/48000 = %.4e"
          % (7 / 1200, 49 / 14400, 1 / 48 + 5 / 96, 17 / 48000))
    print("    floor value of the source exponent (delta=0, R=1): 3/16 - 1/48 = 1/6 "
          "= slot sum; low-bound exponent 3/16; gap 1/48 = %.5f" % (1 / 48))

    # (4) what a threshold 7/8 - eta needs from the row count (same normalization)
    print("(4) threshold 7/8 - eta needs relativeExponent < -eta everywhere, i.e.")
    print("    1 - R(delta,x) > (16/13) * (eta - 1/48 + delta*(2/3 + x/6)).")
    print("    eta        new abscissa  max deficit of library count   at (delta,x)   "
          "fraction of gap to DH   DH-strength ok?")
    for eta in (1e-4, 2e-4, 1e-3, 1 / 192, 1 / 96, 1 / 64, 1 / 48 - 1e-5):
        need = (16 / 13) * (eta - 1 / 48 + DD * (2 / 3 + XX / 6))
        have = 1 - R(DD, XX)
        deficit = need - have
        i, j = np.unravel_index(np.argmax(deficit), deficit.shape)
        dh_gap = DD[i, j] - have[i, j]
        frac = deficit[i, j] / dh_gap if dh_gap > 0 else float("nan")
        dh_ok = bool(np.all((DD[1:] - need[1:]) > 0))
        print(f"    {eta:.6f}   {7 / 8 - eta:.6f}     {deficit[i, j]:+.6f}"
              f"                 ({DD[i, j]:.4f},{XX[i, j]:.2f})    {frac:8.3f}"
              f"               {dh_ok}")
    print("    floor: eta < 1/48, i.e. abscissa > 41/48 = %.6f (sigma_3 = 5/6 = %.6f)"
          % (41 / 48, 5 / 6))

    # uniform multiplicative gain lambda on the library saving needed for each eta
    print("    uniform gain: smallest lambda with lambda*(1-R) meeting the need on the box")
    for eta in (1e-3, 1 / 192, 1 / 96, 1 / 64, 1 / 48 - 1e-5):
        need = (16 / 13) * (eta - 1 / 48 + DD[1:] * (2 / 3 + XX[1:] / 6))
        have = 1 - R(DD[1:], XX[1:])
        lam = float(np.max(need / have))
        print(f"      eta={eta:.6f}: lambda = {lam:.4f}")


if __name__ == "__main__":
    main()
