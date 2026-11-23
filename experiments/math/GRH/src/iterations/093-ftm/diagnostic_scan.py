#!/usr/bin/env python3
"""Finite observations for C1/C2, not proofs of asymptotic conjectures.

Uses the Local/Spin product rule, checks it against a literal birth history at
small ticks, and emits concrete force readings for N's current Bend reader.
No fitted exponent or finite constant is reported as an asymptotic result.
"""

import argparse
import json
from math import isqrt
from pathlib import Path


def spins_by_local_products(limit):
    spins = [1] * (limit + 1)
    composite = bytearray(limit + 1)
    for p in range(2, limit + 1):
        if composite[p]:
            continue
        for n in range(p, limit + 1, p):
            spins[n] *= -1
            if n > p:
                composite[n] = 1
        for n in range(p * p, limit + 1, p * p):
            spins[n] = 0
    spins[0] = 0
    return spins


def literal_birth_run(limit):
    births, spins = [], [0]
    for n in range(1, limit + 1):
        if n >= 2 and all(n % b for b in births):
            births.append(n)
        s = 1
        for b in births:
            # This is Local.pick(home, deep), including its home guard.
            if n % b == 0:
                s *= 0 if (n // b) % b == 0 else -1
        spins.append(s)
    return spins


def block_reading(force, n):
    width = max(1, isqrt(n))
    energy = alignment = 0
    for start in range(0, n, width):
        b = force[min(n, start + width)] - force[start]
        energy += b * b
        alignment += force[start] * b
    assert force[n] ** 2 == energy + 2 * alignment
    return {"n": n, "width": width, "force": force[n], "energy": energy,
            "alignment": alignment, "energy_over_n": energy / n,
            "alignment_over_n": alignment / n}


def controls():
    records = []
    for r in (4, 8, 16, 32):
        n = r ** 4
        for name, blocks in (
            ("small_energy_large_alignment", [r] * (r * r)),
            ("large_energy_negative_alignment", [r * r, -r * r] * (r * r // 2)),
        ):
            e = sum(b * b for b in blocks)
            f = x = 0
            for b in blocks:
                x += f * b
                f += b
            assert f * f == e + 2 * x
            if name == "small_energy_large_alignment":
                assert e == n and x == (r ** 6 - r ** 4) // 2
            else:
                assert f == 0 and e == r ** 6 and x == -(r ** 6) // 2
            records.append({"control": name, "n": n, "energy_over_n": e / n,
                            "alignment_over_n": x / n})
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=1_000_000)
    parser.add_argument("--claims", type=Path, help="Concrete statements for Bend main.bend")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.limit < 128:
        parser.error("--limit must be at least 128")

    spins = spins_by_local_products(args.limit)
    assert spins[:129] == literal_birth_run(128)
    force = [0]
    diagonal = feedback = 0
    for n in range(1, args.limit + 1):
        feedback += force[-1] * spins[n]
        diagonal += spins[n] ** 2
        force.append(force[-1] + spins[n])
        assert force[n] ** 2 == diagonal + 2 * feedback

    # Exhaustive small prefixes; sampled larger prefixes and every partition change.
    points = set(range(1, min(args.limit, 10_000) + 1))
    points.update(range(10_000, args.limit + 1, 1000))
    points.add(args.limit)
    for h in range(1, isqrt(args.limit) + 1):
        points.update(n for n in (h * h - 1, h * h, h * h + 1) if 1 <= n <= args.limit)
    rows = [block_reading(force, n) for n in sorted(points)]
    positive = next((r for r in rows if r["alignment"] > 0), None)
    report = {
        "status": "finite observations only; neither conjecture is proved or refuted",
        "literal_birth_rule_agreement_through": 128,
        "tick_ledger_checked_through": args.limit,
        "block_prefixes_checked": len(points),
        "exhaustive_block_prefixes_through": min(args.limit, 10_000),
        "largest_observed_energy_over_n": max(rows, key=lambda r: r["energy_over_n"]),
        "largest_observed_alignment_over_n": max(rows, key=lambda r: r["alignment_over_n"]),
        "first_observed_positive_alignment": positive,
        "last_prefix": rows[-1],
        "controls_are_not_birth_runs": controls(),
    }
    if args.claims:
        # Every line is executable syntax in N/src/kernel's current reader.
        args.claims.write_text("".join(f"→{n} ≅ {force[n]}\n" for n in range(1, 129)))
        report["bend_claims"] = str(args.claims)
    rendered = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(rendered)
    print(rendered, end="")


if __name__ == "__main__":
    main()
