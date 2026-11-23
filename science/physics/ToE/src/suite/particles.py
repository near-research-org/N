"""The particle table through the lock: spin, neutrino oscillation, annihilation, hadrons.

All loops move at c and are held by a pull V ~ r^n (THEORY.md 3.5, STANDARD-MODEL.md).
Units hbar = c = 1 where not stated.
"""
import math
from g_factor import run as g_of

# (1) spin. A loop turning at omega with energy E = hbar omega (Planck / de Broglie) carries
#     L = p R with p c = (n/(n+1)) E and R = c/omega, so  s = L/hbar = n/(n+1),  and g = 1/s.
print("(1) spin and g of a loop at c held by V ~ r^n  (E = hbar * turn rate)")
for n, who in ((0.0, "no motion, all pull"), (1.0, "constant pull"), (float("inf"), "all motion, no pull")):
    s = 1.0 if n == float("inf") else n/(n + 1)
    g = "-" if n == 0 else ("1" if n == float("inf") else f"{g_of(n):.5f}")
    print(f"    n = {n:>4}  ({who:20s}):  spin {s:.2f} hbar   g {g}")
print("    measured: Higgs spin 0; electron, muon spin 1/2 with g = 2.0023; photon, gluon spin 1 (massless)")
print("    but: W and Z have spin 1 AND mass, and the W's g is about 2 (kappa_gamma = 0.98 +- 0.04).")
print("    A single loop cannot be both (spin 1 needs all motion, so no rest mass); so W, Z are not single loops.\n")

# (2) neutrino oscillation: two wobble modes, two internal clocks (rate m c^2/hbar at rest).
#     Read at the same detection event: phase difference dm^2 c^4 L / (2 hbar c E).
#     Read along each mode's own path: twice that.
k = 1.267  # dm^2[eV^2] L[km] / E[GeV]  ->  phase/2
dm31 = 2.5e-3
same = math.pi/(2*k*dm31); own = same/2
print("(2) neutrino oscillation, first maximum of the 2.5e-3 eV^2 splitting, in km/GeV")
print(f"    clocks compared at the same event: {same:.0f};  along each own path: {own:.0f}")
print(f"    T2K (built at the maximum): 295 km / 0.6 GeV = {295/0.6:.0f}\n")

# (3) annihilation: two back-to-back locked spins (helicity +-1 each) carry J_z = l1 - l2 along the line
jz = sorted({l1 - l2 for l1 in (1, -1) for l2 in (1, -1)})
print(f"(3) two back-to-back photons carry J_z in {jz} along their line")
print("    para-positronium (J = 0) -> 2 photons: allowed.  ortho (J = 1) needs J_z = 0 only; measured: it never")
print("    makes 2 photons (3 instead, 142 ns). Forbidding it needs exchange symmetry (Landau-Yang), not in the lock yet.\n")

# (4) hadrons: two quarks at c joined by a constant pull sigma, rotating. Circular balance p c = sigma R.
#     Point pair (pull energy at rest):  E = 4 sigma R, J = 2 p R  ->  J = E^2/(8 sigma)
#     Pull that moves with the pair (relativistic string): J = E^2/(2 pi sigma)
rho = [(0.775, 1), (1.689, 3), (2.330, 5)]; a = [(1.318, 2), (1.967, 4), (2.450, 6)]
def slope(pts):
    xs = [m*m for m, _ in pts]; ys = [j for _, j in pts]; mx = sum(xs)/len(xs); my = sum(ys)/len(ys)
    return sum((x-mx)*(y-my) for x, y in zip(xs, ys))/sum((x-mx)**2 for x in xs)
s_rho, s_a = slope(rho), slope(a); sl = (s_rho + s_a)/2
sigma_lat = 0.18                                     # GeV^2, string tension from the quark potential
print("(4) mesons: spin J against mass^2 (Regge lines), slope in GeV^-2")
print(f"    measured: rho line {s_rho:.2f}, a line {s_a:.2f}, both straight; average {sl:.2f}")
print(f"    lock, quark pair at c with a constant pull, sigma = {sigma_lat}: straight, slope 1/(8 sigma) = {1/(8*sigma_lat):.2f}")
print(f"    same, but the pull moves with the pair (string):           straight, slope 1/(2 pi sigma) = {1/(2*math.pi*sigma_lat):.2f}")
print(f"    a single loop around a centre: slope 1/(4 sigma) = {1/(4*sigma_lat):.2f}")
