"""Recover the Monster representations at the first four positive q powers.

Columns are 1A, 2A, 2B, 3A from CTblLib 1.3.11, data/ctomonst.tbl.
Table source: https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/
The next irreducible degree is 293553734298, above every dimension used.
The identity series is E4 cubed divided by Delta, minus its constant term.
For p = 2 or 3, put H = (eta(tau)/eta(p*tau)) ** (24/(p-1)).
The pA series is H + p**(12/(p-1))/H up to a constant, and 2B is H
up to a constant. Only positive powers of q enter this experiment.
"""
from math import comb

CHARACTERS = (
    (1, 1, 1, 1),
    (196883, 4371, 275, 782),
    (21296876, 91884, -2324, 7889),
    (842609326, 1139374, 12974, 55912),
    (18538750076, 8507516, 123004, 249458),
    (19360062527, 9362495, -58305, 297482),
)

# Keep through q^5 before removing the leading q^-1.
DEPTH = 5
UNIT = [1] + [0] * DEPTH


def multiply(a, b):
    return [sum(a[i] * b[n-i] for i in range(n+1)) for n in range(DEPTH+1)]


def reciprocal(a):
    assert a[0] == 1
    b = [1]
    for n in range(1, DEPTH+1):
        b.append(-sum(a[i] * b[n-i] for i in range(1, n+1)))
    return b


def euler_product(power, step=1):
    series = UNIT
    for n in range(step, DEPTH+1, step):
        factor = [0] * (DEPTH+1)
        for i in range(min(power, DEPTH//n)+1):
            factor[n*i] = (-1)**i * comb(power, i)
        series = multiply(series, factor)
    return series


def modular_columns():
    e4 = [1] + [240 * sum(d**3 for d in range(1, n+1) if n % d == 0)
                for n in range(1, DEPTH+1)]
    identity = multiply(multiply(multiply(e4, e4), e4), reciprocal(euler_product(24)))
    columns = {"1A": identity[2:]}
    for level, exponent in ((2, 24), (3, 12)):
        eta = multiply(euler_product(exponent), reciprocal(euler_product(exponent, level)))
        inverse = reciprocal(eta)
        columns[f"{level}A"] = [eta[n] + level**(exponent//2) * inverse[n-2]
                                for n in range(2, DEPTH+1)]
        if level == 2:
            columns["2B"] = eta[2:]
    return columns


def candidates(dimension, parity_trace):
    # Subtract 2B from 1A to eliminate the trivial character.
    def search(index, remaining, difference):
        if index == 1:
            degree, _, trace, _ = CHARACTERS[1]
            count, residue = divmod(difference, degree - trace)
            trivial = remaining - count * degree
            if residue == 0 and trivial >= 0:
                yield (trivial, count)
            return
        degree, _, trace, _ = CHARACTERS[index]
        for count in range(1 + min(remaining//degree, difference//(degree-trace))):
            for smaller in search(index-1, remaining-count*degree, difference-count*(degree-trace)):
                yield (*smaller, count)

    yield from search(len(CHARACTERS)-1, dimension, dimension-parity_trace)


def trace(counts, column):
    return sum(n * row[column] for n, row in zip(counts, CHARACTERS))


if __name__ == "__main__":
    columns = modular_columns()
    for i, dim in enumerate(columns["1A"]):
        pair = list(candidates(dim, columns["2B"][i]))
        triple = [v for v in pair if trace(v, 1) == columns["2A"][i]]
        if len(triple) != 1:
            raise ValueError(f"Expected one decomposition from 1A, 2B and 2A at q^{i+1}")
        predicted = trace(triple[0], 3)
        if predicted != columns["3A"][i]:
            raise ValueError(f"Predicted 3A trace {predicted}, computed {columns['3A'][i]}")
        print(f"q^{i+1}: dimension {dim}, 2B {columns['2B'][i]}, "
              f"2A {columns['2A'][i]}, 3A {columns['3A'][i]}")
        print(f"  candidates with 1A/2B: {len(pair)}, then 2A: {len(triple)}")
        print(f"  multiplicities: {triple[0]}, predicted 3A: {predicted}")
