import argparse
import bisect
import hashlib
import json
import math
from fractions import Fraction


THRESHOLDS = {
    2: (8, 5), 3: (30, 6), 5: (80, 9), 7: (135, 11),
    11: (257, 14), 13: (323, 13), 17: (460, 16),
    19: (532, 15), 23: (680, 16), 29: (912, 17), 31: (992, 16),
}

SMOOTH_CERTIFICATES = {
    (3, 3): 2, (5, 3): 2, (7, 3): 2, (11, 3): 2, (13, 3): 2,
    (3, 5): 4, (5, 5): 3, (7, 5): 3, (11, 5): 3, (13, 5): 3,
    (17, 5): 3, (19, 5): 2, (23, 5): 2, (29, 5): 2, (31, 5): 2,
    (37, 5): 2, (41, 5): 2, (43, 5): 2,
    (7, 7): 4, (11, 7): 4, (13, 7): 4, (17, 7): 4, (19, 7): 3,
    (23, 7): 3, (29, 7): 3, (31, 7): 3, (37, 7): 3, (41, 7): 3,
    (43, 7): 3, (47, 7): 3, (53, 7): 3, (59, 7): 3, (61, 7): 3,
    (67, 7): 3, (71, 7): 3, (73, 7): 3, (79, 7): 3,
    (23, 11): 5, (29, 11): 5, (37, 11): 5, (41, 11): 5,
    (43, 11): 4, (47, 11): 4, (53, 11): 4, (59, 11): 4,
    (61, 11): 4, (67, 11): 4, (71, 11): 4, (73, 11): 4,
    (79, 11): 4, (83, 11): 4, (89, 11): 4, (97, 11): 4,
    (101, 11): 4, (103, 11): 4, (107, 11): 4, (109, 11): 4,
    (113, 11): 4, (127, 11): 4, (131, 11): 4, (137, 11): 4,
    (139, 11): 4,
    (59, 13): 5, (61, 13): 5, (67, 13): 5, (79, 13): 5,
    (83, 13): 5, (89, 13): 4, (97, 13): 4, (101, 13): 4,
    (103, 13): 4, (107, 13): 4, (109, 13): 4, (113, 13): 4,
    (127, 13): 4, (131, 13): 4, (137, 13): 4, (139, 13): 4,
    (149, 13): 4, (151, 13): 4, (157, 13): 4, (163, 13): 4,
    (167, 13): 4, (173, 13): 4, (179, 13): 4, (181, 13): 4,
}


def taylor(x, degree):
    term = Fraction(1)
    total = term
    for j in range(1, degree + 1):
        term = term * x / j
        total += term
    return total


def verify_thresholds():
    assert taylor(Fraction(37, 4), 9) > 4 * 37 ** 2
    for q, (bound, degree) in THRESHOLDS.items():
        k = q * q - 2
        limit = q * (bound + q - 1) - 1
        assert taylor(Fraction(limit, 4 * k), degree) > 4 * k


def prime_table(limit):
    smallest = list(range(limit + 1))
    for p in range(2, math.isqrt(limit) + 1):
        if smallest[p] == p:
            for multiple in range(p * p, limit + 1, p):
                if smallest[multiple] == multiple:
                    smallest[multiple] = p
    return [p for p in range(2, limit + 1) if smallest[p] == p], smallest


def factors(value, smallest):
    result = set()
    while value > 1:
        prime = smallest[value]
        result.add(prime)
        value //= prime
    return result


def construct(p, q, primes, smallest):
    limit = q * (p + q - 1) - 1
    sizes = {"A0": q * (q - 1), "A1": q - 1,
             "B0": p - 1, "B1": (p - 1) * (q - 1)}
    left = bisect.bisect_right(primes, limit // 2)
    right = bisect.bisect_right(primes, limit)
    large = primes[left:right]
    k = min(q * q - 2, p + q - 3)
    blocks = {}
    if len(large) >= k:
        cover = [1] + large[:k]
        if q * q - 1 <= p + q - 2:
            kind = "cover_A"
            blocks["A0"] = cover[:sizes["A0"]]
            blocks["A1"] = cover[sizes["A0"]:]
        else:
            kind = "cover_A1_B0"
            blocks["A1"] = cover[:sizes["A1"]]
            blocks["B0"] = cover[sizes["A1"]:]
    else:
        kind = "smooth"
        alphabet = set(primes[:SMOOTH_CERTIFICATES[p, q]])
        blocks["A1"] = [1] + large[:q - 2]
        assert len(blocks["A1"]) == sizes["A1"]
        forbidden = set(blocks["A1"])
        smooth = [value for value in range(2, limit + 1)
                  if value not in forbidden and factors(value, smallest) <= alphabet]
        rough = [value for value in range(2, limit + 1)
                 if value not in forbidden and factors(value, smallest).isdisjoint(alphabet)]
        assert len(smooth) >= sizes["A0"]
        assert len(rough) >= sizes["B0"]
        blocks["A0"] = smooth[:sizes["A0"]]
        blocks["B0"] = rough[:sizes["B0"]]
    used = set(value for block in blocks.values() for value in block)
    remaining = iter(value for value in range(1, limit + 1) if value not in used)
    for name, size in sizes.items():
        if name not in blocks:
            blocks[name] = [next(remaining) for _ in range(size)]
    return {"p": p, "q": q, "limit": limit, "kind": kind,
            "blocks": blocks}


def verify(certificate, smallest):
    p, q, limit = (certificate[name] for name in ("p", "q", "limit"))
    blocks = certificate["blocks"]
    assert [len(blocks[name]) for name in ("A0", "A1", "B0", "B1")] == [
        q * (q - 1), q - 1, p - 1, (p - 1) * (q - 1)]
    labels = sum((blocks[name] for name in ("A0", "A1", "B0", "B1")), [])
    assert sorted(labels) == list(range(1, limit + 1))
    support = {name: set().union(*(factors(value, smallest) for value in values))
               for name, values in blocks.items()}
    assert support["A0"].isdisjoint(support["B0"])
    assert support["A1"].isdisjoint(support["B0"] | support["B1"])
    clique = blocks["A1"]
    assert all(math.gcd(a, b) == 1 for i, a in enumerate(clique) for b in clique[i + 1:])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--pair", nargs=2, type=int, metavar=("P", "Q"))
    parser.add_argument("--all-json", action="store_true")
    args = parser.parse_args()
    verify_thresholds()
    maximum = max(q * (bound + q - 2) - 1
                  for q, (bound, _) in THRESHOLDS.items())
    primes, smallest = prime_table(maximum)
    assert [q for q in primes if q < 37] == list(THRESHOLDS)
    if args.pair:
        p, q = args.pair
        assert p in primes and q in THRESHOLDS and p < THRESHOLDS[q][0]
        certificate = construct(p, q, primes, smallest)
        verify(certificate, smallest)
        print(json.dumps(certificate, sort_keys=True))
        return
    digest = hashlib.sha256()
    counts = {"cover_A": 0, "cover_A1_B0": 0, "smooth": 0}
    seen_exceptions = set()
    total_labels = 0
    for q, (bound, _) in THRESHOLDS.items():
        for p in primes:
            if p >= bound:
                break
            certificate = construct(p, q, primes, smallest)
            verify(certificate, smallest)
            encoded = json.dumps(certificate, sort_keys=True, separators=(",", ":"))
            digest.update((encoded + "\n").encode())
            counts[certificate["kind"]] += 1
            total_labels += certificate["limit"]
            if certificate["kind"] == "smooth":
                seen_exceptions.add((p, q))
            if args.all_json:
                print(encoded)
    assert seen_exceptions == set(SMOOTH_CERTIFICATES)
    print(json.dumps({"finite_pairs_verified": sum(counts.values()),
                      "construction_counts": counts,
                      "labels_verified": total_labels,
                      "certificate_sha256": digest.hexdigest(),
                      "rational_threshold_checks": "passed",
                      "lean_verified": False}, sort_keys=True))


if __name__ == "__main__":
    main()
