"""Shared helpers for the FTE/EMH postdiction suite (stdlib only, Python 3.9+).

Every check prints one or more rows of the form

    ROW <label> | <VERDICT> | <signature statistic, one line>

followed by a reasoning paragraph. VERDICT is one of MATCH, PARTIAL, MISMATCH, NO-DATA.
run.py collects the ROW lines into the scoreboard.

Scoring rule (suite-wide): a qualitative agreement (sign, shape, ordering) is PARTIAL.
MATCH is reserved for a magnitude the model pins in advance that the data confirms.
"""
import csv
import math
import os
import textwrap

VERDICTS = ("MATCH", "PARTIAL", "MISMATCH", "NO-DATA")


def here(file):
    return os.path.dirname(os.path.abspath(file))


def read_csv(path, skip_until=None):
    with open(path, newline="", encoding="utf-8", errors="replace") as f:
        return list(csv.reader(f))


def num(s):
    """Parse a numeric cell; return None for suppressed/missing codes (D, S, X, N, '', -99.99)."""
    try:
        v = float(str(s).strip())
    except ValueError:
        return None
    if v in (-99.99, -999.0):
        return None
    return v


def mean(xs):
    xs = list(xs)
    return sum(xs) / len(xs)


def sd(xs):
    xs = list(xs)
    m = mean(xs)
    return math.sqrt(sum((x - m) ** 2 for x in xs) / (len(xs) - 1))


def median(xs):
    xs = sorted(xs)
    n = len(xs)
    return xs[n // 2] if n % 2 else 0.5 * (xs[n // 2 - 1] + xs[n // 2])


def tstat_mean(xs):
    return mean(xs) / (sd(xs) / math.sqrt(len(xs)))


def ols(X, y):
    """OLS with intercept. X: list of rows (lists of regressors). Returns (beta, se, r2).
    beta[0] is the intercept. Solves normal equations by Gauss-Jordan (small k only)."""
    rows = [[1.0] + list(r) for r in X]
    k = len(rows[0])
    n = len(rows)
    XtX = [[sum(r[i] * r[j] for r in rows) for j in range(k)] for i in range(k)]
    Xty = [sum(r[i] * yy for r, yy in zip(rows, y)) for i in range(k)]
    inv = _inverse(XtX)
    beta = [sum(inv[i][j] * Xty[j] for j in range(k)) for i in range(k)]
    resid = [yy - sum(b * x for b, x in zip(beta, r)) for r, yy in zip(rows, y)]
    s2 = sum(e * e for e in resid) / (n - k)
    se = [math.sqrt(s2 * inv[i][i]) for i in range(k)]
    ym = mean(y)
    sst = sum((yy - ym) ** 2 for yy in y)
    r2 = 1 - sum(e * e for e in resid) / sst
    return beta, se, r2


def _inverse(A):
    n = len(A)
    M = [list(map(float, A[i])) + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c]))
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [v / pv for v in M[c]]
        for r in range(n):
            if r != c:
                f = M[r][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return [row[n:] for row in M]


def spearman(x, y):
    def ranks(v):
        order = sorted(range(len(v)), key=lambda i: v[i])
        r = [0.0] * len(v)
        for rank, i in enumerate(order):
            r[i] = float(rank)
        return r
    rx, ry = ranks(x), ranks(y)
    mx, my = mean(rx), mean(ry)
    num_ = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    den = math.sqrt(sum((a - mx) ** 2 for a in rx) * sum((b - my) ** 2 for b in ry))
    return num_ / den


def row(label, verdict, signature):
    assert verdict in VERDICTS, verdict
    print(f"ROW {label} | {verdict} | {signature}")


def para(title, text):
    print(f"\n[{title}]")
    print(textwrap.fill(" ".join(text.split()), width=96))
