"""Strengths from spins composing with themselves (the combinatorial hierarchy, Parker-Rhodes and Bastin 1961).

Spins compose by multiplying signs: +1·−1 = −1. In additive form that is Z2: composing two spins is adding
their vectors mod 2. A "closed" set is a set of spins closed under composing (the nonzero part of a
subspace). n independent spins make 2^n − 1 closed sets, one for every nonempty choice of them.
Self-composition: each closed set is marked by an operator (a matrix M with M v = v exactly on the set),
and those operators, written as vectors, are the next level's spins. The room: operators on d spins
live in d² dimensions, so a level only feeds the next if its 2^n − 1 operators are independent in d².

Part 1 builds the levels explicitly over Z2. Part 2 asks which first count of spins gives a long
hierarchy. Part 3 is a look-elsewhere test: how often do similar constructions hit both 1/α and
gravity's weakness?
"""
import itertools, math, random
random.seed(1)

# ---- part 1: build the hierarchy over Z2 (vectors as int bitmasks) ----
def rank(vs):
    basis = []
    for v in vs:
        for b in basis: v = min(v, v ^ b)
        if v: basis.append(v)
    return len(basis)
def span(gens):
    out = {0}
    for g in gens: out |= {x ^ g for x in out}
    return out - {0}
def matvec(M, v, d):  # M: list of d row bitmasks
    return sum(((bin(M[i] & v).count("1") & 1) << i) for i in range(d))
def operator(S, d, tries=200):
    """A d×d matrix M over Z2 with M v = v exactly for v in S (S a closed set): M = I + N, ker N = span(S).
    Rows of N are drawn orthogonal to S, so S is in the kernel; the kernel is exactly S when rank N = d − dim S."""
    basis = []
    for v in S:
        w = v
        for b in basis: w = min(w, w ^ b)
        if w: basis.append(w)
    for _ in range(tries):
        rows = []
        for _r in range(d):
            while True:
                r = random.getrandbits(d)
                if all(bin(r & b).count("1") % 2 == 0 for b in basis): break
            rows.append(r)
        if rank(rows) == d - len(basis):
            return [rows[i] ^ (1 << i) for i in range(d)]
    return None
def flatten(M, d): return sum(M[i] << (i*d) for i in range(d))

levels, d, spins = [], 2, [0b01, 0b10]
for k in range(3):
    closed = []
    for r in range(1, len(spins) + 1):
        for sub in itertools.combinations(spins, r):
            S = span(sub)
            if S not in closed: closed.append(S)
    n_closed = len(closed)
    room = d*d
    ops = []
    for S in closed:
        for _ in range(30):
            M = operator(S, d)
            if M is None: continue
            v = flatten(M, d)
            if rank([flatten(m, d) for m in ops] + [v]) == len(ops) + 1: ops.append(M); break
    levels.append((len(spins), d, n_closed, room, len(ops)))
    print(f"level {k+1}: {len(spins)} spins in {d} dims -> {n_closed} closed sets; room {room}; independent operators found {len(ops)}")
    if len(ops) < n_closed: break
    spins, d = [flatten(m, d) for m in ops], room
print(f"level 4: {len(spins)} spins in {d} dims -> 2^{len(spins)} - 1 = {2**len(spins) - 1:.3e} closed sets; room {d*d}: does not fit, the hierarchy stops")
counts = [3, 7, 127, 2**127 - 1]
print(f"cumulative: {counts[0]}, {sum(counts[:2])}, {sum(counts[:3])}, {sum(counts):.4e}")
hc, G, mp = 1.054571817e-34*299792458, 6.6743e-11, 1.67262192369e-27
grav = hc/(G*mp*mp)
print(f"  137 vs 1/alpha = 137.035999 (off {100*(137.035999-137)/137.036:.3f}%); {sum(counts):.4e} vs hbar c/(G m_p^2) = {grav:.4e} (off {100*(sum(counts)/grav - 1):.2f}%)")

# ---- part 2: which first count of spins? (counting only; the room rule as above) ----
print("\nfirst count of spins s: levels before the room runs out")
for s in range(1, 7):
    n, d, out = s, s, []
    for _ in range(6):
        c = 2**n - 1
        out.append(c)
        if c > d*d or c == n: break
        n, d = c, d*d
    grows = len(out) > 1 and out[-1] != out[0]
    print(f"  s = {s}: levels {[x if x < 1e6 else f'{x:.2e}' for x in out]}" + ("  (no growth: 1 → 1 forever)" if s == 1 else ""))

# ---- part 3: look elsewhere ----
# family: start s in 1..6, map n -> b^n - c with b in {2,3,4}, c in {0,1,2}; partial sums and terms.
# Count constructions with some number within 0.1% of 137.036 AND some number within 1% of 1.693e38.
hits, total = [], 0
for s in range(1, 7):
    for b in (2, 3, 4):
        for c in (0, 1, 2):
            total += 1
            seq, n = [], s
            for _ in range(5):
                if n * math.log10(b) > 60: break
                n = b**n - c
                if n <= 0: break
                seq.append(n)
            vals = set(seq) | {sum(seq[:i]) for i in range(1, len(seq) + 1)}
            a = any(abs(v/137.036 - 1) < 1e-3 for v in vals); g = any(abs(v/grav - 1) < 1e-2 for v in vals)
            if a or g: hits.append((s, b, c, a, g))
both = [h for h in hits if h[3] and h[4]]
print(f"\nlook elsewhere: {total} similar constructions; hit 1/alpha (0.1%): {sum(h[3] for h in hits)}; hit gravity (1%): {sum(h[4] for h in hits)}; both: {len(both)} {[(h[0], h[1], h[2]) for h in both]}")
