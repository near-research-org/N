"""Layer tests: does the theory recover atoms, stars, heat radiation and weak decays?

Wave mechanics is taken from the lock's clock (E = hbar omega, p = hbar k, de Broglie): inference, marked.
Exchange symmetry (Pauli, Bose counting) is not in the theory yet: where needed it is put in, marked.
"""
import math
Ry = 13.605693; me = 0.51099895; mmu = 105.6583755; mp = 938.27208816
print("atoms")
print(f"  helium ground state, wave mechanics with screening Z_eff = 27/16: {-2*Ry*(27/16)**2:.2f} eV (measured -79.01)")
print(f"  positronium ground state (reduced mass m/2, whole turns per orbit): {-Ry/2:.3f} eV (measured -6.80)")
mu_red = mmu*mp/(mmu + mp)
print(f"  muonic hydrogen 2p - 1s (reduced mass {mu_red:.1f} MeV): {0.75*Ry*mu_red/me*1e-3:.3f} keV (measured 1.899 keV)")
print("stars")
hbarc, G, mH, Msun = 197.3269804e-15*1.602176634e-13, 6.6743e-11, 1.6735575e-27, 1.98847e30   # J m, SI
c = 2.99792458e8; hbar = 1.054571817e-34
MCh = 2.01824*math.sqrt(3*math.pi)/2*(hbar*c/G)**1.5/(2*mH)**2
print(f"  white dwarf limit (Pauli put in, mu_e = 2): {MCh/Msun:.3f} solar masses (heaviest white dwarfs ~1.35; type Ia ~1.4)")
print("heat radiation")
kB = 1.380649e-23
sigma_SB = math.pi**2*kB**4/(60*hbar**3*c**2)
print(f"  Stefan-Boltzmann constant from locked spins E = hbar omega with Bose counting put in: {sigma_SB:.4e} W m^-2 K^-4 (5.6704e-8)")
print("weak decays")
Vud, lam = 0.97367, 1.2754
tau = 4908.6/(Vud**2*(1 + 3*lam**2))
print(f"  neutron lifetime from a short-range interaction of strength G_F (G_F, V_ud, g_A put in): {tau:.1f} s (878.4 +- 0.5 bottle, 887.7 beam)")
print("hydrogen lines")
Rinf = 10973731.568160; RH = Rinf/(1 + me/mp)
lam_a = 1/(RH*(1/4 - 1/9))*1e9
print(f"  Balmer alpha from whole turns per orbit (reduced mass): {lam_a:.2f} nm in vacuum (measured 656.47 nm vacuum, 656.28 nm air)")
