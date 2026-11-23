"""Serializations of placements (notation; untrusted, the kernel never relies on them).

- labels:   the labelled notation f(a, b), the default printer (kernel.show)
- brackets: pure 𝒩 placement text, marks unfolded
- numeral:  the tick a placement is drawn at (its flower reading: each petal is the birth counted by its own
            flower), when the placement has no marks or variables
Births are computed by the birth rule itself (S1, S2): tick by tick, a center is born where nothing comes home.
"""
from kernel import P, show

_births = [None]          # _births[k] is the k-th birth (1-based)


def births_upto(count):
    """Run the birth rule until `count` centers are born; returns the list of their ticks."""
    if len(_births) - 1 >= count:
        return _births
    t = _births[-1] if len(_births) > 1 else 1
    while len(_births) - 1 < count:
        t += 1
        if not any(t % b == 0 for b in _births[1:]):     # nothing comes home at t: a birth
            _births.append(t)
    return _births


def numeral(n):
    """The flower drawn at tick n: the merge of the centers that come home at n, with depth."""
    if n < 1:
        raise ValueError("ticks start at 1")
    petals, m, k = [], n, 1
    while m > 1:
        births_upto(k)
        b = _births[k]
        while m % b == 0:
            petals.append(numeral(k))
            m //= b
        k += 1
        if b * b > m and m > 1:
            # m is itself a birth: find its rank
            r = k
            while True:
                births_upto(r)
                if _births[r] == m:
                    petals.append(numeral(r))
                    m = 1
                    break
                r += 1
    return P(petals)


def tick_of(node):
    """The tick a mark-free placement is drawn at, or None."""
    if node[0] != 'P':
        return None
    v = 1
    for c in node[1]:
        k = tick_of(c)
        if k is None:
            return None
        births_upto(k)
        v *= _births[k]
    return v


def brackets(node, marks=None):
    """Pure bracket text. A mark with index i unfolds to the center with i + 2 lone centers around it."""
    marks = marks if marks is not None else {}
    k = node[0]
    if k == 'A':
        i = marks.setdefault(node[1], len(marks))
        return '(' + '()' * (i + 2) + ')'
    if k == 'P':
        return '(' + ''.join(brackets(c, marks) for c in node[1]) + ')'
    return show(node)
