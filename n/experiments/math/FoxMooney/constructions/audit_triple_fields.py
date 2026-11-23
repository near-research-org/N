"""Recompute the exceptional prime pairs and check each through Hall's theorem."""
from array import array
from math import gcd, isqrt, prod


def prime_counts(limit):
    """Count primes up to each integer using trial division."""
    counts = array("I", [0, 0])
    primes = []
    for value in range(2, limit + 1):
        root = isqrt(value)
        prime = True
        for divisor in primes:
            if divisor > root:
                break
            if value % divisor == 0:
                prime = False
                break
        if prime:
            primes.append(value)
        counts.append(len(primes))
    return primes, counts


def vertex_count(p, q):
    return p*p*q - (p-1)**2*(q-1) - 1


def check_hall(p, q, primes, prime_count):
    total = vertex_count(p, q)
    singleton_sizes = [p-1, p-1, q-1]
    needed = sum(singleton_sizes) - 1
    if prime_count < needed:
        raise ValueError(f"Too few singleton labels for {(p, q)}")
    labels = [1] + list(reversed(primes[prime_count-needed:prime_count]))
    remaining = set(range(1, total + 1)).difference(labels)
    allowed = []
    offset = 0
    for width in singleton_sizes:
        forbidden_factors = prod(labels[offset:offset+width])
        allowed.append({v for v in remaining if gcd(v, forbidden_factors) == 1})
        offset += width
    # Each copy of a slot in a given block has the same set of possible labels.
    capacities = [(p-1)*(q-1), (p-1)*(q-1), (p-1)**2]
    for mask in range(1, 8):
        blocks = [i for i in range(3) if mask & (1 << i)]
        eligible = set().union(*(allowed[i] for i in blocks))
        if len(eligible) < sum(capacities[i] for i in blocks):
            raise ValueError(f"Hall deficit for {(p, q)} in block subset {mask}")


def main():
    primes, counts = prime_counts(vertex_count(96, 48*96))
    checked = 0
    exceptions = {}
    for p in primes[:counts[95]]:
        for q in primes[:counts[48*p-1]]:
            total = vertex_count(p, q)
            # 1 plus the primes strictly above half the graph order.
            universal = 1 + counts[total] - counts[total // 2]
            if universal < min(2*p+q-3, p*p-1):
                check_hall(p, q, primes, counts[total])
                exceptions.setdefault(p, []).append(q)
            checked += 1
    print(f"{checked} prime pairs in the audit region")
    for p, values in exceptions.items():
        print(f"{p}: " + ", ".join(map(str, values)))
    print(f"{sum(map(len, exceptions.values()))} exceptional pairs verified by Hall's theorem")


if __name__ == "__main__":
    main()
