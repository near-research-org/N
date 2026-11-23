"""Verify the finite remainder of Fox–Mooney 4.3. Run with python3 triple_fields.py."""
from argparse import ArgumentParser
from bisect import bisect_right
from collections import Counter
from math import gcd, isqrt

from flow import Flow


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for divisor in range(2, isqrt(limit) + 1):
        if sieve[divisor]:
            start = divisor * divisor
            sieve[start::divisor] = bytes(1 + (limit - start) // divisor)
    return [n for n in range(2, limit + 1) if sieve[n]]


def sizes(p, q):
    a, b = p - 1, q - 1
    return {1: a, 2: a, 4: b, 3: a*a, 5: a*b, 6: a*b}


def label_exception(p, q, primes):
    counts = sizes(p, q)
    total = sum(counts.values())
    singles = (1, 2, 4)
    pairs = (6, 5, 3)
    needed = sum(counts[s] for s in singles) - 1
    upper = bisect_right(primes, total)
    if upper < needed:
        raise ValueError(f"Too few primes for singleton supports in {(p, q)}")
    reserved = [1, *reversed(primes[upper-needed:upper])]
    blocks = {}
    offset = 0
    for s in singles:
        blocks[s] = reserved[offset:offset + counts[s]]
        offset += counts[s]

    # A pair-support vertex only has neighbors in its complementary singleton block.
    # Pool remaining labels by the set of pair blocks they can enter.
    available = set(range(1, total + 1)).difference(reserved)
    pools = {}
    for label in sorted(available):
        allowed = sum(1 << i for i, s in enumerate(singles)
                      if all(gcd(label, other) == 1 for other in blocks[s]))
        pools.setdefault(allowed, []).append(label)
    network = Flow(13)
    source, sink = 11, 12
    for mask, labels in pools.items():
        network.add(source, mask, len(labels))
        for i in range(3):
            if mask & (1 << i):
                network.add(mask, 8 + i, len(labels))
    for i, support in enumerate(pairs):
        blocks[support] = []
        network.add(8 + i, sink, counts[support])
    if network.maximum(source, sink) != len(available):
        raise ValueError(f"No matching for {(p, q)}")
    for mask, labels in pools.items():
        offset = 0
        for dest, residual, _, capacity in network.edges[mask]:
            if 8 <= dest <= 10 and capacity:
                used = capacity - residual
                blocks[pairs[dest - 8]].extend(labels[offset:offset + used])
                offset += used
    return blocks


def verify(p, q, blocks):
    counts = sizes(p, q)
    if {s: len(labels) for s, labels in blocks.items()} != counts:
        raise ValueError(f"Wrong block sizes for {(p, q)}")
    all_labels = sorted(label for labels in blocks.values() for label in labels)
    if all_labels != list(range(1, sum(counts.values()) + 1)):
        raise ValueError(f"Wrong label set for {(p, q)}")
    for s in counts:
        for t in counts:
            if s < t and s & t == 0:
                if any(gcd(x, y) != 1 for x in blocks[s] for y in blocks[t]):
                    raise ValueError(f"Noncoprime adjacent labels for {(p, q)}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--kernel-cutoff", action="store_true",
                        help="use the cutoff from the previously kernel-checked prime-interval bounds")
    kernel_cutoff = parser.parse_args().kernel_cutoff
    p_max = 255 if kernel_cutoff else 128

    def q_max(p):
        return max(8192, 256 * p) - 1 if kernel_cutoff else 64 * p

    primes = primes_through(sum(sizes(p_max, q_max(p_max)).values()))
    tested = 0
    exceptions = Counter()
    for p in primes[:bisect_right(primes, p_max)]:
        for q in primes[:bisect_right(primes, q_max(p))]:
            total = sum(sizes(p, q).values())
            a, b = p - 1, q - 1
            required = min(2*a + b, a*a + 2*a) - 1
            large = bisect_right(primes, total) - bisect_right(primes, total // 2)
            tested += 1
            if large < required:
                verify(p, q, label_exception(p, q, primes))
                exceptions[p] += 1
    print(f"{tested} prime pairs, {tested-sum(exceptions.values())} interval covers, "
          f"{sum(exceptions.values())} directly verified labelings")
    print("Exceptions by p:", dict(exceptions))


if __name__ == "__main__":
    main()
