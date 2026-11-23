"""004: where the whole-universe pull meets zeta (experiment).

(1) Uniform 3D universe: the n-th nearest particle sits at distance ~ n^(1/3).
    Potential sum  sum 1/r_n ~ sum n^(-1/3)  -> zeta(1/3)
    Pull sum       sum 1/r_n^2 ~ sum n^(-2/3) -> zeta(2/3)
    In d dimensions the exponents are (d-2)/d and (d-1)/d; they mirror each other across 1/2
    (zeta's functional equation pairs s with 1-s) only when d = 3.
(2) What the zeta way of summing keeps: the partial sums are N^(1-s)/(1-s) + zeta(s) + ...
    The growing part (the size of the universe) is thrown away; zeta(s) is what is left.
(3) A universe whose distances are the primes: pull sum P(s) = sum_p p^(-s), the prime zeta function.
    P(s) = log zeta(s) - sum_{k>=2} P(ks)/k, and the rest is smooth for Re s > 1/2, so
    RH  <=>  P(s) is finite and smooth for every Re s > 1/2 except s = 1.
    Near a zero of zeta, P blows up (logarithmically).
(4) Going past s = 1 into the strip, log zeta(s) for real s < 1 picks up +i pi or -i pi depending on
    which way around the pole the sum is continued: a choice of hand.
"""
import mpmath as mp
mp.mp.dps = 30

print("(1) exponents of potential and pull, by dimension d:  (d-2)/d + (d-1)/d")
for d in (2, 3, 4, 5):
    a, b = mp.mpf(d-2)/d, mp.mpf(d-1)/d
    print(f"    d = {d}:  {float(a):.3f} + {float(b):.3f} = {float(a+b):.3f}" + ("   <- mirror pair across 1/2" if d == 3 else ""))
z13, z23 = mp.zeta(mp.mpf(1)/3), mp.zeta(mp.mpf(2)/3)
s = mp.mpf(1)/3
fe = 2**s*mp.pi**(s-1)*mp.sin(mp.pi*s/2)*mp.gamma(1-s)*z23
print(f"    zeta(1/3) = {mp.nstr(z13, 10)}, zeta(2/3) = {mp.nstr(z23, 10)}; functional equation from zeta(2/3): {mp.nstr(fe, 10)}\n")

print("(2) partial sums of n^(-1/3) minus the growing part 3/2 N^(2/3):")
for N in (10**2, 10**4, 10**6):
    part = mp.nsum(lambda n: n**(-s), [1, N]) if N <= 10**4 else mp.zeta(s) - mp.zeta(s, N+1) + 0
    left = part - mp.mpf(3)/2*N**(mp.mpf(2)/3)
    print(f"    N = {N:>7}: {mp.nstr(left, 10)}")
print(f"    -> zeta(1/3) = {mp.nstr(z13, 10)}: what zeta keeps is the near part; the universe-size part is gone")
G, mp_, n = 6.674e-11, 1.6726e-27, 0.25           # SI; cosmic baryons ~0.25 per m^3
c2_zeta = G*mp_*(4*mp.pi*n/3)**(mp.mpf(1)/3)*abs(z13)
print(f"    so c^2 from the zeta-summed pull of cosmic matter would be ~{mp.nstr(c2_zeta, 3)} m^2/s^2 (c^2 = 9e16)")
rho_c, L = 8.5e-27, 1.65e26
print(f"    the thrown-away part with a cutoff L = 1.65e26 m and the critical density: 2 pi G rho L^2 = {2*3.14159*G*rho_c*L*L:.2e}"
      " (an identity of the standard model of cosmology, not a prediction)\n")

print("(3) prime universe: |P(s)| along the line through the first zeta zero, Im s = 14.134725")
t0 = mp.mpf("14.134725141734693790457251983562")
for sig in ("0.75", "0.6", "0.55", "0.51", "0.501", "0.5001"):
    v = mp.primezeta(mp.mpf(sig) + 1j*t0); w = mp.primezeta(mp.mpf(sig) + 1j*(t0 + 2))
    print(f"    sigma = {sig:6s}: at the zero's height {mp.nstr(abs(v), 6):>8}   two units higher {mp.nstr(abs(w), 6):>8}")
print("    -> the pull of a prime universe blows up only where zeta vanishes; RH puts every such place on sigma = 1/2\n")

print("(4) log zeta(2/3), continued around the pole at s = 1 from above and from below:")
eps = mp.mpf("1e-25")
up = mp.log(mp.zeta(mp.mpf(2)/3 + 1j*eps)); down = mp.log(mp.zeta(mp.mpf(2)/3 - 1j*eps))
print(f"    from above {mp.nstr(up, 8)}    from below {mp.nstr(down, 8)}   (zeta(2/3) < 0: the two hands differ by 2 pi i)")
