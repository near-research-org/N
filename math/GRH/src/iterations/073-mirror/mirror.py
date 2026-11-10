"""073 records: the mirror with and without placement.

(1) Davenport-Heilbronn: a mix of the two L-functions mod 5, chosen so it has the mirror
    s <-> 1-s, but its coefficients are not a turning of placement (not multiplicative).
    It has zeros right of 1/2.
(2) Placement fails for it: a(6) != a(2) a(3).
(3) Mirror pairs: a zero at beta + i gamma has its mirror at 1 - beta + i gamma. Their drifts in the
    home walk (072) are x^(beta - sigma) and x^(1 - beta - sigma): their product is x^(1 - 2 sigma),
    exactly the energy of almost every turning. The mirror fixes the product; RH says the split is even.
"""
import mpmath as mp
mp.mp.dps = 30
r5 = mp.sqrt(5)
kappa = (mp.sqrt(10 - 2*r5) - 2)/(r5 - 1)
chi = [0, 1, 1j, -1j, -1]; chib = [0, 1, -1j, 1j, -1]
a = [0] + [((1 - 1j*kappa)/2*chi[n % 5] + (1 + 1j*kappa)/2*chib[n % 5]) for n in range(1, 5)]
def f(s): return mp.dirichlet(s, [0] + [a[n] for n in range(1, 5)])

def lam(s):   # completed form: (pi/5)^(-(s+1)/2) Gamma((s+1)/2) f(s)  (odd character mod 5)
    return (mp.pi/5)**(-(s + 1)/2)*mp.gamma((s + 1)/2)*f(s)
for s in (mp.mpc(0.3, 7), mp.mpc(0.8, 20)):
    print(f"(1) mirror check at s = {mp.nstr(s, 4)}: |Lambda(s)| = {mp.nstr(abs(lam(s)), 10)}, |Lambda(1-s)| = {mp.nstr(abs(lam(1 - s)), 10)}")
z = mp.findroot(f, mp.mpc(0.8085, 85.6993))
print(f"    zero found at {mp.nstr(z, 12)}  (|f| = {mp.nstr(abs(f(z)), 3)}): right of 1/2 by {mp.nstr(z.real - 0.5, 6)}")
zm = mp.findroot(f, mp.mpc(1 - 0.8085, 85.6993))
print(f"    its mirror zero at {mp.nstr(zm, 12)}  (sum of real parts {mp.nstr(z.real + zm.real, 12)})")
print(f"(2) placement: a(2) a(3) = {mp.nstr(a[2]*a[3], 6)}, a(6) = a(1) = {mp.nstr(a[1], 6)}  -> not multiplicative")
x, sig, beta = mp.mpf(10)**8, mp.mpf("0.75"), z.real
print(f"(3) at x = 1e8, sigma = 0.75: drifts x^(beta-sigma) = {mp.nstr(x**(beta - sig), 5)}, x^(1-beta-sigma) = {mp.nstr(x**(1 - beta - sig), 5)};"
      f" product {mp.nstr(x**(1 - 2*sig), 5)} = x^(1-2 sigma) = {mp.nstr(x**(1 - 2*sig), 5)}; even split each {mp.nstr(x**(0.5 - sig), 5)}")

# (4) where the mirror comes from: the chain (counting by +1), not merging. Poisson summation on the
#     agreeing line gives theta(1/x) = sqrt(x) theta(x) for theta(x) = sum over all whole n of e^(-pi n^2 x).
theta = lambda x: mp.nsum(lambda n: mp.e**(-mp.pi*n*n*x), [-mp.inf, mp.inf])
for xv in (mp.mpf("0.3"), mp.mpf(2)):
    print(f"(4) theta(1/x) = {mp.nstr(theta(1/xv), 15)},  sqrt(x) theta(x) = {mp.nstr(mp.sqrt(xv)*theta(xv), 15)}   (x = {xv})")
# the Gaussian e^(-pi x^2) is its own Fourier image: the self-mirror at the infinite place
g_hat = lambda k: mp.quad(lambda x: mp.e**(-mp.pi*x*x)*mp.cos(2*mp.pi*k*x), [-mp.inf, mp.inf])
print(f"    Gaussian's own image at k = 0.7: {mp.nstr(g_hat(0.7), 12)} vs e^(-pi 0.49) = {mp.nstr(mp.e**(-mp.pi*0.49), 12)}")
