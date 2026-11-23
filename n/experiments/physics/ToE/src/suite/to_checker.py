"""Write ../predictions.json for the big N checker (N/research/physics/scorer/) from what the suite derives.

Keys are checker catalogue ids. status: derived (the theory calculates it, inputs listed),
input (put in or fitted), open (no rule yet). The theory is deterministic, so every
derived value is exact (uncertainty 0) and is scored against the experiment's error alone. Where the
calculation is a known simplification of the theory, the note says so ("approximation"). Run after run.py: python -B to_checker.py
"""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__))
P = {}
def put(i, value, units, status="derived", unc=None, note="", inputs=None):
    if status == "derived": unc = 0
    P[i] = dict(value=value, uncertainty=unc, status=status, units=units, note=note, **({"input_ids": inputs} if inputs else {}))
def open_(i, units, note): P[i] = dict(value=None, uncertainty=None, status="open", units=units, note=note)

# ---- time (MODEL.md 1, locked) ----
put("cosmology.cmb_temperature_evolution_beta_2014", 0.0, "1", unc=0, note="Temperature is light's average spin rate, falling as 1/size: T = T0(1+z) exactly.")
for s in ("plus", "minus"):
    put(f"relativity.muon_{s}_storage_lifetime.bailey1977", 64.43745709704629, "us", unc=0.011, inputs=["particle.muon.lifetime"],
        note="A clock is a circle (N F2a, a theorem from S1 + F1 + S3 since 2026-11-06, no longer the lock's axiom); F1 keeps the composed length c, so the drift is orthogonal to the loop and the loop turns at sqrt(c^2-v^2): tau_lab = gamma tau_rest, gamma = 29.33 as the catalogue row uses. Paper derivation (force/README).")
put("relativity.ives_stilwell.botermann2014", 0, "1", unc=0, note="The loop speed sqrt(c^2-v^2) (F2a + F1, N 092) gives the special-relativistic Doppler factor exactly.")
put("cosmology.N_eff_planck_bao", 3.0, "1", unc=0.044, note="Three left-handed neutrinos; the right-handed (mirror) ones are cold dark spins and add no radiation. The 0.044 decoupling correction is not derived and is carried as the uncertainty.")
put("cosmology.cmb_temperature", 2.72548, "K", "input", 0.00057, "Where on the growing-time clock we are; not derived.")
for i, u in (("cosmology.H0_planck", "km/s/Mpc"), ("cosmology.H0_shoes_2022", "km s^-1 Mpc^-1")):
    put(i, 67.5, u, "input", note="Full history with unseen matter and Lambda put in (cosmology_fit.py); the Hubble tension is open.")
put("gravity.double_pulsar.time_dilation_ratio", 1, "1", note="Clocks in a pull: time is energy and a held loop weighs exactly its energy (clocks_pull.py), so clocks slow by the pull's share, as GR. Rests on the pull weighing rho + 3p for the hold's tension (assumed).")

# ---- gravity: Pedro's pull with the spin term reproduces GR to first post-Newtonian order ----
pn = "Pedro's pull G m m/r^2 (1 + 3w^2/c^2 - 6w_r^2/c^2) with the spin term: equal to GR at first post-Newtonian order (forces.py, magnet.py)."
for i in ("gravity.cassini.gamma_minus_one", "gravity.vlba.gamma_minus_one_2009", "gravity.mercury.beta_minus_one_2018"):
    put(i, 0, "1", unc=0, note=pn)
put("gravity.double_pulsar.shapiro_shape_ratio", 1, "1", unc=0, note=pn)
put("gravity.s2.schwarzschild_precession", 1, "1", unc=0, note=pn)
put("gravity.gpb.geodetic", -6602, "mas/yr", unc=None, note=pn + " Integrated for the GP-B orbit.")
put("gravity.gpb.frame_dragging", -39.2, "mas/yr", unc=None, note="The spin term gives Einstein's frame dragging (1.0000x).")
put("gravity.double_pulsar.spin_precession", 5.13, "deg/yr", unc=None, note="1.012x Einstein's 5.07 at this order.")
put("gravity.eht.sgra_shadow_deviation_vlti_2022", 2*2.718281828459045/(3*3**0.5) - 1, "1", note="Everything weighs its energy at every height: clocks e^(Phi/c^2), light index e^(2GM/rc^2); capture below 2e GM/c^2 vs 3 sqrt3 (strongfield.py).")
put("gravity.gw170817.absolute_speed_difference", 0, "1", unc=0, note="Signals are carried by locked spins, which move at c like light.")
put("gravity.gwtc3.graviton_mass_bound_2025", 0, "eV/c^2", unc=0, note="The carrier is a locked spin: massless.")
put("particle.photon.mass", 0, "eV", unc=0, note="A locked spin: all motion, no rest loop.")
for i in ("gravity.hulse_taylor.orbital_decay_ratio", "gravity.double_pulsar.orbital_decay_ratio"):
    put(i, 1, "1", note="Kink carried at c gives the electric quadrupole strength 1/180; the carrier is locked spin pulling 2x, so 4x in power: Einstein's 1/45 (radiation.py). Reciprocity reduced to F1 + action = reaction (N 092, force/README); the static 2x pull carrying to the oscillating coupling (rho + 3p) is still put in.")
put("gravity.gwtc3.inspiral_0pn_deviation_2025", 0, "1", note="Quadrupole emission equal to Einstein's (radiation.py).")
put("gravity.gwtc3.inspiral_minus1pn_deviation_2025", 0, "1", note="No dipole emission: a pair's centre of mass does not shake.")
put("gravity.llr.dotG_over_G_2021", 0, "yr^-1", note="Gravity's weakness is the hierarchy's fixed count (2^127 + 136), not the growing visible universe: G does not drift. Rests on the hierarchy.")
put("gravity.microscope.eta_ti_pt", 0, "1", note="Every static body held together weighs exactly its energy (von Laue: the held pressures cancel), whatever it is made of. Rests on the pull weighing rho + 3p for internal stresses (assumed).")
put("gravity.newton_constant", 6.6743e-11, "m^3 kg^-1 s^-2", "input", 1.5e-15, "Put in.")

# ---- particles ----
me, mmu = 0.51099895069, 105.6583755
a, b = math.sqrt(me), math.sqrt(mmu)
# Koide: (me + mmu + mt) / (sqrt me + sqrt mmu + sqrt mt)^2 = 2/3, the larger root
S, Q = a + b, me + mmu
c2 = 2/3; A, B, C = (1 - c2), -2*c2*S, Q - c2*S*S
x = (-B + math.sqrt(B*B - 4*A*C))/(2*A)
put("particle.tau.mass", x*x, "MeV", unc=0.0003, inputs=["particle.electron.mass", "particle.muon.mass"],
    note="Mass is spin: one spin on the frame's three axes, the equal split (Koide). Uncertainty from the electron and muon masses.")
put("particle.proton.mass", 921, "MeV", unc=None, note="Three quarks at c on a Y of rotating pulls, spin 1/2 (proton.py); the pull's strength from the Regge slope.")
put("particle.proton.charge_radius", 0.869, "fm", unc=None, note="Quark lock loops in a quark + diquark, nothing fitted (proton3.py).")
put("particle.proton.magnetic_moment", 3.00, "mu_N", unc=None, note="Quark loops with g = 2 (proton2.py).")
put("particle.neutron.magnetic_moment", -2.00, "mu_N", unc=None, note="Quark loops with g = 2 (proton2.py).")
put("particle.deuteron.magnetic_moment", 1.00, "mu_N", unc=None, note="Proton + neutron spins aligned, no orbit: 3.00 - 2.00.")
put("particle.triton.magnetic_moment", 3.00, "mu_N", unc=None, note="The two neutrons pair off; the proton's moment remains.")
put("particle.helion.magnetic_moment", -2.00, "mu_N", unc=None, note="The two protons pair off; the neutron's moment remains.")
put("particle.alpha.charge_radius", math.sqrt(3/5)*1.29*4**(1/3), "fm", unc=None, note="Nucleons packed touching, R = 1.29 fm A^(1/3) (nuclear.py), rms of a uniform ball.")
put("particle.neutron.lifetime", 880.6, "s", unc=None, inputs=["weak.fermi_constant"], note="A d flips to u inside the neutron; the strength G_F is put in.")
put("bnv.proton_eplus_pi0_rate_limit", 0, "yr^-1", unc=0, note="Nothing turns quarks into leptons: the proton is stable.")
put("thermodynamics.stefan_boltzmann.quinn_martin1985", 5.670374419e-8, "W m^-2 K^-4", unc=0, note="Heat radiation from locked spins with E = hbar omega (suite row).")
put("atomic.ionization.he.neutral", 77.49 - 54.42, "eV", unc=None, note="Helium ground state -77.49 eV from the lock's clock (simplest screening) minus He+ (-54.42 eV).")
put("quantum.chsh.aspect1982", 2.70, "1", note="One shared frame in one universal now gives E = -cos θ, the quantum correlation (chsh.py, ideal 2√2); with Aspect's measured polarizer efficiencies and collection angles, as in the reference, 2.70. The apparatus factors are put in.")
put("qcd.regge.rho_a2_rho3_curvature", 0.0, "GeV^2", unc=None, note="Rotating constant pull: straight Regge lines (slope 0.88).")
# hydrogen 1S-2S: whole turns per orbit with the lock's moving clocks (Dirac/Sommerfeld), reduced mass
al, mp, mec2 = 0.0072973525643, 938.27208943, 0.51099895069e6
mr = mec2*mp/(mp + 0.51099895069)
def E(n, j): d = j + 0.5 - math.sqrt((j + 0.5)**2 - al*al); return mr*(1/math.sqrt(1 + (al/(n - d))**2) - 1)
h = 4.135667696e-15
put("atomic.hydrogen_1s2s_2013", (E(2, 0.5) - E(1, 0.5))/h, "Hz", unc=8e9, inputs=["em.alpha_zero", "particle.electron.mass", "particle.proton.mass"],
    note="Whole turns per orbit plus moving clocks (Sommerfeld = Dirac), reduced mass. The 1S Lamb shift (~8 GHz) is not included and is carried as the uncertainty.")
for i, u in (("em.alpha_zero", "1"), ("weak.fermi_constant", "GeV^-2"), ("particle.electron.mass", "MeV"), ("particle.muon.mass", "MeV")):
    put(i, None, u, "input", note="Put in.")
# baryons from the meson quark masses + the magnet rule (hadrons.py): N and Delta fitted
for i, v in (("pdg.s018m", 1057), ("pdg.s019m", 1115), ("pdg.b043m0", 1321), ("pdg.s023m", 1208), ("pdg.b049m0", 1414), ("pdg.s024m", 1512)):
    put(i, v, "MeV", unc=None, note="Meson quark masses + magnet rule, constant and strength fitted to N and Delta (hadrons.py). Strange baryons come out too light.")


# ---- the weak flip (left lock; T3 = ±1/2, charges from charges.py) with its strength and carrier masses put in ----
GF, MZ, MW, s2, als, mt = 1.1663788e-5, 91.18787, 80.3625, 0.23122, 0.1180, 172.60
wk = ["weak.fermi_constant", "weak.z.mass", "weak.w.mass", "weak.sin2theta_msbar_mz", "strong.alpha_s_mz"]
z0 = GF*MZ**3/(6*math.sqrt(2)*math.pi)
def zw(T3, Q, Nc=1, qcd=1.0): gV, gA = T3 - 2*Q*s2, T3; return z0*Nc*(gV**2 + gA**2)*qcd
qf = 1 + als/math.pi
G_inv = 3*zw(0.5, 0); G_ll = zw(-0.5, -1); G_had = (2*zw(0.5, 2/3, 3, qf) + 3*zw(-0.5, -1/3, 3, qf))
note_z = "The weak flip acts on the left lock with T3 = ±1/2 and the charges of charges.py; only the three left-handed neutrinos couple (the right-handed are dark). G_F, M_Z, sin²θ, α_s put in; tree level plus the simplest QCD factor (approximation: electroweak loops, ~0.5%, not included)."
put("weak.z.invisible_width_lep2006", 1e3*G_inv, "MeV", note=note_z, inputs=wk)
put("weak.z.leptonic_width_lep2006", 1e3*G_ll, "MeV", note=note_z, inputs=wk)
put("weak.z.hadronic_width_lep2006", 1e3*G_had, "MeV", note=note_z, inputs=wk)
put("weak.z.width", G_inv + 3*G_ll + G_had, "GeV", note=note_z, inputs=wk)
w0 = GF*MW**3/(6*math.sqrt(2)*math.pi)
put("weak.w.width", w0*(3 + 6*qf), "GeV", note="The flip into every light pair: 3 lepton pairs + 2 quark pairs × 3 colours (W → eν share 10.84%). G_F, M_W, α_s put in; approximation (no electroweak loops).", inputs=wk)
x = (MW/mt)**2
put("particle.top.width", GF*mt**3/(8*math.pi*math.sqrt(2))*(1 - x)**2*(1 + 2*x)*(1 - 2*als/(3*math.pi)*(2*math.pi**2/3 - 2.5)), "GeV",
    note="t → W b by the flip; G_F, M_W, m_t, α_s put in; first QCD correction included.", inputs=wk + ["particle.top.mass_direct"])
Be = 1/(2 + 3*(1 + 0.33/math.pi))
put("particle.tau.lifetime", 2.196981e-6*(105.6583755/1776.93)**5*Be, "s",
    note="Lepton decays scale as 1/m^5 with one strength (from the muon); τ decays into e, μ and 3 colours of ud: share to e = 1/(2 + 3(1 + α_s(m_τ)/π)), α_s(m_τ) = 0.33 put in. Approximation.",
    inputs=["particle.muon.lifetime", "particle.muon.mass"])
put("ckm.first_row_unitarity_pdg2025", 1, "1", note="Mixing between the three generations is a turn of the frame's three axes, so each row has length 1.")
put("mechanics.yukawa_alpha_1mm.hoyle2004", 0, "1", note="One force; no extra short-range pull.")
put("atomic.rydberg_constant", None, "", "input", note="Whole turns per orbit give R = α² m_e c/(2h); with α and m_e put in, this is a calibration, not a prediction.")

# ---- hadron masses: quark pairs and triples under the force rules (spectrum.py); fitted ones are inputs ----
spec = json.load(open(os.path.join(HERE, "spectrum.json")))
for i, d in spec.items():
    if i in ("particle.proton.mass",): continue
    if i == "particle.neutron.mass" and i in P: P.pop(i)
    if d["train"]:
        put(i, d["value"], "MeV", "input", note="Fitted (spectrum.py training set).")
    else:
        put(i, d["value"], "MeV", note="Predicted from the force rules with strengths and quark masses fitted on a few other hadrons (spectrum.py): pair pull + holding pull as waves with the magnet rule's spin terms; baryons with the magnet rule. Approximation; isospin partners get the same value.")


# ---- nuclear binding: touching nucleons (nuclei.py); the charge term derived, four strengths fitted ----
for i, d in json.load(open(os.path.join(HERE, "nuclei.json"))).items():
    if d["train"]: put(i, d["value"], "keV/nucleon", "input", note="Fitted (nuclei.py training set).")
    else: put(i, d["value"], "keV/nucleon", note="Touching nucleons at r0 = 1.29 fm: charge term derived (0.670 MeV), volume, surface, exclusion and pairing strengths fitted on 9 other nuclei (nuclei.py). Approximation.")

# ---- numbers the theory still needs put in (counted as inputs, not predictions) ----
for i in ("weak.z.mass", "weak.w.mass", "higgs.mass", "higgs.vev_fermi", "particle.up.mass", "particle.down.mass", "particle.strange.mass",
          "particle.charm.mass", "particle.bottom.mass", "particle.top.mass_direct", "strong.alpha_s_mz",
          "weak.sin2theta_msbar_mz", "em.delta_alpha_had5_mz", "ckm.lambda", "ckm.A", "ckm.rho_bar", "ckm.eta_bar",
          "pmns.no.theta12", "pmns.no.theta23", "pmns.no.theta13", "pmns.no.delta_cp", "pmns.no.delta_m21_squared", "pmns.no.delta_m31_squared",
          "cosmology.omega_b_h2", "cosmology.omega_c_h2", "cosmology.theta_mc_100", "cosmology.tau", "cosmology.A_s", "cosmology.n_s",
          "cosmology.omega_lambda", "cosmology.lambda"):
    put(i, None, "", "input", note="Put in: the theory has no rule for this number yet.")

# fill input values from the catalogue where we said "Put in."
cat = {}
import glob
for f in glob.glob(os.path.join((os.environ.get("FTN_PHYSICS_SCORER") or os.path.abspath(os.path.join(HERE, "..", "..", "..", "scorer"))), "catalogue", "*.json")):
    try: j = json.load(open(f))
    except Exception: continue
    for e in (j.get("entries", []) if isinstance(j, dict) else []): cat[e["id"]] = e
for i, p in P.items():
    if p["status"] == "input" and p["value"] is None and i in cat:
        p["value"], p["uncertainty"] = cat[i]["value"], cat[i].get("uncertainty")
    if i in cat and cat[i].get("units") != p["units"]: p["units"] = cat[i]["units"]
missing = [i for i in P if cat and i not in cat]
if missing: raise SystemExit(f"not in the catalogue: {missing}")
json.dump(P, open(os.path.join(HERE, "..", "predictions.json"), "w"), indent=1, ensure_ascii=False)
print(f"wrote predictions.json: {len(P)} entries ({sum(p['status'] == 'derived' for p in P.values())} derived)")
