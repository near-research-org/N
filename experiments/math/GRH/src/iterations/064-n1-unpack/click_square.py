"""Check the N1 derivation in README: a click-averaged square is the kernel ⌊x/lcm(d,e)⌋.

Σ_{N≤x} (Σ_{d | N, d ≤ Y} a_d)² = Σ_{d,e} a_d a_e ⌊x/lcm(d,e)⌋, and the sawtooth part
Σ a_d a_e {x/lcm(d,e)} vanishes when x clicks bring every ring home (x = lcm(1..Y))."""
from math import gcd

def mu(n):
    r, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            r = -r
        p += 1
    return -r if n > 1 else r

lcm = lambda a, b: a * b // gcd(a, b)
Y = 12
a = {d: mu(d) for d in range(1, Y + 1)}
for x in [100, 1000, 27720]:
    square = sum(sum(a[d] for d in a if n % d == 0) ** 2 for n in range(1, x + 1))
    kernel = sum(a[d] * a[e] * (x // lcm(d, e)) for d in a for e in a)
    saw = sum(a[d] * a[e] * ((x / lcm(d, e)) % 1) for d in a for e in a)
    print(f"x = {x}: square {square}, kernel {kernel}, sawtooth part {saw:.6f}")
