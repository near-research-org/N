"""Serialize the Lean generating-notch theory of Mertens' M(N) into N1 records.

Lean source: rh/iterations/019-generating-notches/formal/Notches.lean, NotchesRH.lean.

  ring n k          the n-ring spun k notches at a time        ->  →kW   (W = word of n)
  Generates n k     ring n k ≅ ring n 1                         ->  →kW ≅ →W
  notchSet N        all ⟨n, k⟩, n ≤ N, k < n, Generates n k     ->  notches/*.n
  pull n = μ n      (pull_eq_moebius)
  M N = Σ pull      (mertens_eq_sum_notchSet)

The word of n is its prime rings in ascending order with carry composition,
so τ2τ2τ3 is the 12-ring. Notch k = 0 of the 1-ring is written k = n.

  python3 serialize.py write N   write notches/ and controls/ for rings up to N
  python3 serialize.py check     read every .n file back and recompute M(N)
  python3 serialize.py mediant   derive every notch record from τ1 by the mediant rule
  python3 serialize.py neighbors write the neighbor rings W_bW_d of the circle order
"""

import cmath
import math
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def primes_of(n):
    out, p = [], 2
    while p * p <= n:
        while n % p == 0:
            out.append(p)
            n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def word(n):
    return "".join(f"τ{p}" for p in primes_of(n)) or "τ1"


def spin(k, w):
    return f"→{w}" if k == 1 else f"→{k}{w}"


def record(n, k):
    return f"{spin(k, word(n))} ≅ {spin(1, word(n))}"


def generates(n, k):
    return math.gcd(k, n) == 1


def write(N):
    for sub in ("notches", "controls"):
        (HERE / sub).mkdir(exist_ok=True)
    for n in range(1, N + 1):
        for k in range(1, n + 1):
            folder = "notches" if generates(n, k) else "controls"
            (HERE / folder / f"n{n}-k{k}.n").write_text(record(n, k) + "\n", encoding="utf-8")


def parse_side(text):
    """Read `→kτp…` back to (k, n). Only the shapes written above are accepted."""
    assert text.startswith("→"), text
    body = text[1:]
    digits = ""
    while body and body[0].isdigit():
        digits, body = digits + body[0], body[1:]
    labels = [int(x) for x in body.split("τ")[1:]]
    n = math.prod(labels)
    return (int(digits) if digits else 1), n


def read(path):
    left, right = path.read_text(encoding="utf-8").strip().split(" ≅ ")
    (k, n), (one, m) = parse_side(left), parse_side(right)
    assert one == 1 and n == m, path
    return n, k


def moebius(n):
    ps = primes_of(n)
    return 0 if len(ps) != len(set(ps)) else (-1) ** len(ps)


def check():
    notches = sorted(read(p) for p in (HERE / "notches").glob("*.n"))
    controls = sorted(read(p) for p in (HERE / "controls").glob("*.n"))
    N = max(n for n, _ in notches)
    assert all(generates(n, k) for n, k in notches)
    assert not any(generates(n, k) for n, k in controls)
    assert len(notches) + len(controls) == N * (N + 1) // 2
    total = 0
    print(" n  word        generating notches   pull    μ(n)   M(n)")
    for n in range(1, N + 1):
        ks = [k for m, k in notches if m == n]
        pull = sum(cmath.exp(2j * math.pi * k / n) for k in ks)
        assert abs(pull.imag) < 1e-9 and abs(pull.real - moebius(n)) < 1e-9, n
        total += moebius(n)
        print(f"{n:2}  {word(n):10}  {str(ks):19}  {pull.real:+.0f}      {moebius(n):+d}     {total:+d}")
    print(f"{len(notches)} notch records, {len(controls)} controls: pull = μ and Σ pull = M(N) for N = {N}")


def derive(N):
    """The mediant rule: neighbors a/b < c/d with bc - ad = 1 derive (a+c)/(b+d).

    Axiomata: the two ends of τ1's notch, 0/1 and 1/1. Each derivation step
    stores its two premises and its conclusion as N1 records."""
    steps, depth = [], {(0, 1): 0, (1, 1): 0}
    row = [(0, 1), (1, 1)]
    while True:
        new = [row[0]]
        for (a, b), (c, d) in zip(row, row[1:]):
            if b + d <= N:
                child = (a + c, b + d)
                depth[child] = max(depth[(a, b)], depth[(c, d)]) + 1
                steps.append({"premises": [record(b, a or b), record(d, c)],
                              "conclusion": record(b + d, a + c),
                              "ring": b + d, "notch": a + c, "depth": depth[child]})
                new.append(child)
            new.append((c, d))
        if new == row:
            return steps
        row = new


def mediant(N):
    import json
    steps = derive(N)
    (HERE / "mediant.json").write_text(json.dumps(
        {"axiomata": [record(1, 1)], "rule": "→aW_b ≅ →W_b, →cW_d ≅ →W_d, bc − ad = 1  give  →(a+c)W_(b+d) ≅ →W_(b+d)",
         "steps": steps}, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    on_disk = {p.read_text(encoding="utf-8").strip() for p in (HERE / "notches").glob("*.n")}
    derived = [s["conclusion"] for s in steps]
    assert len(derived) == len(set(derived)), "a notch derived twice"
    assert set(derived) | {record(1, 1)} == on_disk, "derivations and notch records differ"
    for s in steps:
        assert s["conclusion"] in on_disk and generates(s["ring"], s["notch"])
    print(f"{len(steps)} mediant steps from {record(1, 1)}: every notch record derived exactly once")
    return steps


def neighbors(N):
    """Adjacent notches a/b < c/d have bc - ad = 1, so b and d share no prime and
    the gap between them is one full turn over b·d. In N1 the gap is the ring
    W_b W_d, cyclic by carry composition: `W_bW_d ≅ W_dW_b`."""
    from fractions import Fraction
    pts = sorted({Fraction(k % n, n) for n, k in (read(p) for p in (HERE / "notches").glob("*.n"))} | {Fraction(1)})
    (HERE / "neighbors").mkdir(exist_ok=True)
    total = Fraction(0)
    for j, (x, y) in enumerate(zip(pts, pts[1:])):
        b, d = x.denominator, y.denominator
        assert y.numerator * b - x.numerator * d == 1 and math.gcd(b, d) == 1
        assert y - x == Fraction(1, b * d)
        total += Fraction(1, b * d)
        (HERE / "neighbors" / f"g{j:03}-{b}-{d}.n").write_text(
            f"{word(b)}{word(d)} ≅ {word(d)}{word(b)}\n", encoding="utf-8")
    assert total == 1
    print(f"{len(pts) - 1} neighbor rings W_bW_d; their gaps 1/(b·d) add to exactly one turn")


if __name__ == "__main__":
    if sys.argv[1:2] == ["neighbors"]:
        neighbors(max(read(p)[0] for p in (HERE / "notches").glob("*.n")))
    elif sys.argv[1:2] == ["write"]:
        write(int(sys.argv[2]))
    elif sys.argv[1:2] == ["check"]:
        check()
    elif sys.argv[1:2] == ["mediant"]:
        mediant(max(read(p)[0] for p in (HERE / "notches").glob("*.n")))
    else:
        sys.exit(__doc__)
