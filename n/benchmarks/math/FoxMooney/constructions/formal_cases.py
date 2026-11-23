import argparse
import bisect
import hashlib
import json
import math
from pathlib import Path

from general import SMOOTH_CERTIFICATES


def sieve(limit):
    prime = bytearray(b"\1") * (limit + 1)
    prime[:2] = b"\0\0"
    for p in range(2, math.isqrt(limit) + 1):
        if prime[p]:
            prime[p * p::p] = b"\0" * len(range(p * p, limit + 1, p))
    return [p for p in range(2, limit + 1) if prime[p]], prime


def size(p, q):
    return q * (p + q - 1) - 1


def required(p, q):
    return min(q * q - 2, p + q - 3)


def bounds():
    qs, _ = sieve(127)
    result = []
    for q in qs:
        t = 14
        while 6 * t * (q * q - 2) > 1 << t:
            t += 1
        bound = ((1 << t) + q) // q - q + 1
        assert size(bound, q) >= 1 << t
        assert size(bound - 1, q) < 1 << t
        result.append({"q": q, "t": t, "bound": bound})
    return result


def build():
    tails = bounds()
    maximum = max(size(tail["bound"] - 1, tail["q"]) for tail in tails)
    primes, is_prime = sieve(maximum)
    points = []
    exceptional = set()
    pair_count = 0
    for tail in tails:
        q, bound = tail["q"], tail["bound"]
        for p in primes[:bisect.bisect_left(primes, bound)]:
            pair_count += 1
            m, k = size(p, q), required(p, q)
            available = bisect.bisect_right(primes, m) - bisect.bisect_right(primes, m // 2)
            if available < k:
                exceptional.add((p, q))
            else:
                points.append((m, k, p, q))
    assert exceptional == set(SMOOTH_CERTIFICATES)
    points.sort()
    values = [point[0] for point in points]
    stop = len(points)
    pages = []
    used_prime_indices = set()
    while stop:
        upper = points[stop - 1][0]
        first = bisect.bisect_right(primes, upper // 2)
        low, high = 0, stop - 1
        while low < high:
            middle = (low + high) // 2
            lower = values[middle]
            count = max(point[1] for point in points[middle:stop])
            available = bisect.bisect_right(primes, lower) - first
            if available >= count:
                high = middle
            else:
                low = middle + 1
        start = low
        lower = values[start]
        count = max(point[1] for point in points[start:stop])
        assert bisect.bisect_right(primes, lower) - first >= count
        assert start == 0 or values[start - 1] < lower
        pages.append({"lowerM": lower, "upperM": upper,
                      "fullPrimeFirst": first, "count": count})
        used_prime_indices.update(range(first, first + count))
        stop = start
    pages.sort(key=lambda page: page["lowerM"])
    pool = [primes[i] for i in sorted(used_prime_indices)]
    for page in pages:
        start, count = page.pop("fullPrimeFirst"), page["count"]
        first = bisect.bisect_left(pool, primes[start])
        assert pool[first:first + count] == primes[start:start + count]
        page["first"] = first
    rows = []
    partitions = {}
    gaps = []
    for tail in tails:
        q, bound = tail["q"], tail["bound"]
        cursor = 2
        segments = []
        for page in pages:
            lower = max(2, (page["lowerM"] + q) // q - q + 1)
            upper = min(bound - 1, (page["upperM"] + 1) // q - q + 1)
            count = page["count"]
            if count < q * q - 2:
                upper = min(upper, count - q + 3)
            if lower > upper:
                continue
            assert cursor <= lower
            if cursor < lower:
                segments.append([cursor, lower - 1, None])
                gaps.append([q, cursor, lower - 1])
            row = {"q": q, "lower": lower, "upper": upper,
                   "first": page["first"], "count": count}
            index = len(rows)
            rows.append(row)
            segments.append([lower, upper, index])
            cursor = upper + 1
        if cursor < bound:
            segments.append([cursor, bound - 1, None])
            gaps.append([q, cursor, bound - 1])
        partitions[str(q)] = segments
    for row in rows:
        q, lower, upper, first, count = (row[field] for field in
                                        ("q", "lower", "upper", "first", "count"))
        assert 2 <= q and 2 <= lower <= upper and count > 0
        assert first + count <= len(pool)
        assert required(upper, q) <= count
        assert size(upper, q) < 2 * pool[first]
        assert pool[first + count - 1] <= size(lower, q)
    for tail in tails:
        q, bound = tail["q"], tail["bound"]
        cursor = 2
        for lower, upper, index in partitions[str(q)]:
            assert lower == cursor and lower <= upper
            if index is None:
                for p in range(lower, upper + 1):
                    assert not is_prime[p] or (p, q) in exceptional
            else:
                row = rows[index]
                assert row["q"] == q and row["lower"] <= lower and upper <= row["upper"]
            cursor = upper + 1
        assert cursor == bound
    assert all(is_prime[p] for p in pool)
    assert all(a < b for a, b in zip(pool, pool[1:]))
    return {"bounds": tails, "primePool": pool, "pages": pages,
            "coverRows": rows, "coverSegments": partitions,
            "exceptions": [list(pair) for pair in sorted(exceptional, key=lambda pair: (pair[1], pair[0]))],
            "summary": {"finitePrimePairs": pair_count, "maximumM": maximum,
                        "primeCount": len(pool), "maximumPrime": pool[-1],
                        "pageCount": len(pages), "rowCount": len(rows),
                        "segmentCount": sum(map(len, partitions.values())),
                        "gapCount": len(gaps),
                        "gapNaturals": sum(upper - lower + 1 for _, lower, upper in gaps),
                        "exceptionCount": len(exceptional), "leanVerified": False}}


def lean_data(data):
    lines = ["import CoverCertificate", "", "set_option maxHeartbeats 0",
             "set_option maxRecDepth 100000", "", "namespace PrimeSquare.General", ""]
    pool = data["primePool"]
    chunks = []
    for start in range(0, len(pool), 1000):
        chunk = pool[start:start + 1000]
        name = f"primePoolChunk{start // 1000}"
        chunks.append(name)
        lines.append(f"def {name} : List Nat := [")
        for i in range(0, len(chunk), 16):
            lines.append("    " + ", ".join(map(str, chunk[i:i + 16])) +
                         ("," if i + 16 < len(chunk) else ""))
        lines.extend(["]", ""])
    lines.extend([f"def primePoolSize : Nat := {len(pool)}", "",
                  "def primeChunk : Nat → List Nat"])
    for index, name in enumerate(chunks):
        lines.append(f"  | {index} => {name}")
    lines.extend(["  | _ => []", "", "def primePool (i : Nat) : Nat :=",
                  "  (primeChunk (i / 1000))[i % 1000]!", ""])
    row_chunks = []
    for start in range(0, len(data["coverRows"]), 10):
        rows = data["coverRows"][start:start + 10]
        name = f"coverRowsChunk{start // 10}"
        row_chunks.append(name)
        lines.append(f"def {name} : List CoverInterval := [")
        for i, row in enumerate(rows):
            values = [row[field] for field in ("q", "lower", "upper", "first", "count")]
            lines.append("  ⟨" + ", ".join(map(str, values)) + "⟩" +
                         ("," if i + 1 < len(rows) else ""))
        lines.extend(["]", ""])
    lines.extend([f"def coverRowCount : Nat := {len(data['coverRows'])}", "",
                  "def coverRowChunk : Nat → List CoverInterval"])
    for index, name in enumerate(row_chunks):
        lines.append(f"  | {index} => {name}")
    lines.extend(["  | _ => []", "", "def coverRow (i : Nat) : CoverInterval :=",
                  "  (coverRowChunk (i / 10)).getD (i % 10) ⟨0, 0, 0, 0, 0⟩", "",
                  "def finiteQs : List Nat := [" +
                  ", ".join(str(tail["q"]) for tail in data["bounds"]) + "]", ""])
    for name, field in (("finiteExponent", "t"), ("finiteBound", "bound")):
        lines.append(f"def {name} : Nat → Nat")
        for tail in data["bounds"]:
            lines.append(f"  | {tail['q']} => {tail[field]}")
        lines.extend(["  | _ => 0", ""])
    for tail in data["bounds"]:
        q = tail["q"]
        segments = data["coverSegments"][str(q)]
        names = []
        for start in range(0, len(segments), 10):
            name = f"segments_{q}_{start // 10}"
            names.append(name)
            lines.append(f"def {name} : List (Nat × Nat × Option Nat) := [")
            chunk = segments[start:start + 10]
            for i, (lower, upper, index) in enumerate(chunk):
                option = "none" if index is None else f"some {index}"
                lines.append(f"    ({lower}, {upper}, {option})" +
                             ("," if i + 1 < len(chunk) else ""))
            lines.extend(["  ]", ""])
        lines.extend([f"def segments_{q} : List (Nat × Nat × Option Nat) :=",
                      "  " + " ++ ".join(names), ""])
    lines.append("def coverSegments : Nat → List (Nat × Nat × Option Nat)")
    for tail in data["bounds"]:
        lines.append(f"  | {tail['q']} => segments_{tail['q']}")
    lines.extend(["  | _ => []", "", "end PrimeSquare.General", ""])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = build()
    encoded = json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n"
    if args.write:
        directory = Path(__file__).parent
        (directory / "formal_cases.json").write_text(encoded)
        (directory / "CoverData.lean").write_text(lean_data(data))
    summary = dict(data["summary"])
    summary["manifestSha256"] = hashlib.sha256(encoded.encode()).hexdigest()
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
