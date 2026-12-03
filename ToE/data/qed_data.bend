import Base
import ../../kernel/rationals.bend as B
import ./measurement.bend as M

# ============================================================================
# ToE Layer 2 — Rung 16: Replicated QED & Atomic Dataset (`ToE/data/qed_data.bend`)
#
# Independently replicated experimental observables testing local U(1) QED
# interactions, 1/2/3-loop radiative corrections, charge screening, Compton
# scattering, hydrogen spectroscopy + Lamb shift, and positronium bound states.
# ZERO kernel edits, ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`.
#
# Citations & Provenance:
#   1. Kusch & Foley (Phys. Rev. 74, 250, 1948): First discovery of electron g-2:
#        a_e = 0.00119 +/- 0.00005 (ModelFree Zeeman hyperfine ratio, Replicated).
#   2. Fan, Myers, Sukra & Gabrielse (Phys. Rev. Lett. 130, 071801, 2023):
#      13-digit single-electron Penning trap measurement:
#        a_e = 0.00115965218059 +/- 0.00000000000013 (ModelFree cyclotron/anomaly ratio, Replicated).
#   3. OPAL Collaboration (Eur. Phys. J. C 45, 1, 2006): Direct differential QED
#      running in small-angle Bhabha scattering between t = -1.81 and -6.07 GeV^2:
#        Delta alpha = (440 +/- 58_stat +/- 43_syst +/- 30_th) x 10^-5 = 0.00440 +/- 0.00078
#      (Excludes static alpha by 5.6 sigma AND leptons-only without quarks by 3.2 sigma!).
#   4. Compton (Phys. Rev. 21, 483, 1923) & replicated X-ray scattering:
#      Wavelength shift ratio Delta lambda(180 deg) / Delta lambda(90 deg) = 2.00 +/- 0.03 (ModelFree).
#   5. NIST Atomic Spectra Database (Replicated optical spectroscopy):
#      Hydrogen Balmer-alpha / Lyman-alpha wavelength ratio 656.28 nm / 121.567 nm:
#        lambda(H_alpha) / lambda(Ly_alpha) = 5.3985 +/- 0.0020 (ModelFree, tests exact 27/5 = 5.4!).
#   6. Lamb & Retherford (Phys. Rev. 72, 241, 1947): Nobel discovery of 2S-2P Lamb shift:
#        Delta nu(2S - 2P) = 1000 +/- 100 MHz (ModelFree microwave resonance, Replicated).
#   7. Lundeen & Pipkin (Phys. Rev. Lett. 46, 232, 1981): Precision n=2 Lamb shift:
#        Delta nu(2S - 2P) = 1057.845 +/- 0.009 MHz (ModelFree separated oscillatory fields, Replicated).
#   8. Kataoka, Asai & Kobayashi (PLB 671, 219, 2009) & Vallery, Zitzewitz, Gidley (PRL 2003):
#      World-average ortho-positronium (o-Ps -> 3*gamma) decay rate:
#        Gamma(o-Ps) = 7.0401 +/- 0.0007 us^-1 (100 ppm precision, Replicated across Michigan & Tokyo!).
#   9. Al-Ramadhan & Gidley (Phys. Rev. Lett. 72, 1632, 1994):
#      Para-positronium (p-Ps -> 2*gamma) decay rate:
#        Gamma(p-Ps) = 7990.9 +/- 1.7 us^-1 (ModelFree lifetime, Replicated).
# ============================================================================

def pos_13() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.three())
def pos_17() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.seven())
def pos_20() -> B.Pos: M.pos_d0(B.Pos.two())
def pos_30() -> B.Pos: M.pos_d0(B.Pos.three())
def pos_43() -> B.Pos: M.pos_d(B.Pos.four(), B.Pos.three())
def pos_58() -> B.Pos: M.pos_d(B.Pos.five(), B.Pos.eight())
def pos_78() -> B.Pos: M.pos_d(B.Pos.seven(), B.Pos.eight())
def pos_119() -> B.Pos: M.pos_d(M.pos_d(B.Pos.one(), B.Pos.one()), B.Pos.nine())
def pos_440() -> B.Pos: M.pos_d0(M.pos_d(B.Pos.four(), B.Pos.four()))
def pos_53985() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(M.pos_d(B.Pos.five(), B.Pos.three()), B.Pos.nine()), B.Pos.eight()), B.Pos.five())
def pos_70401_fix() -> B.Pos: M.pos_d(M.pos_d0(M.pos_d(M.pos_d0(B.Pos.seven()), B.Pos.four())), B.Pos.one())
def pos_79909() -> B.Pos: M.pos_d(M.pos_d0(M.pos_d(M.pos_d(B.Pos.seven(), B.Pos.nine()), B.Pos.nine())), B.Pos.nine())
def pos_1057845() -> B.Pos:
  M.pos_d(M.pos_d(M.pos_d(M.pos_d(M.pos_d(M.pos_d0(B.Pos.one()), B.Pos.five()), B.Pos.seven()), B.Pos.eight()), B.Pos.four()), B.Pos.five())

def pos_1e14() -> B.Pos: B.Pos.mul(M.pos_100000(), M.pos_1e9())

# 1. Kusch & Foley (1948): electron anomalous moment a_e = 0.00119 +/- 0.00005
def obs_kusch1948_ae() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_119(), M.pos_100000()),
    M.q_frac(B.Pos.five(), M.pos_100000()),
    B.Q.zero(),
    B.PosQ{B.Pos.five(), M.pos_100000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 2. Fan et al. (PRL 2023): 13-digit Penning trap a_e = 0.00115965218059 +/- 1.3e-13
def pos_115965218059() -> B.Pos:
  +p6 = M.pos_d(M.pos_d(M.pos_d(M.pos_d(M.pos_d(B.Pos.one(), B.Pos.one()), B.Pos.five()), B.Pos.nine()), B.Pos.six()), B.Pos.five())
  +p9 = M.pos_d(M.pos_d(M.pos_d(p6, B.Pos.two()), B.Pos.one()), B.Pos.eight())
  M.pos_d(M.pos_d(M.pos_d0(p9), B.Pos.five()), B.Pos.nine())

def obs_fan2023_ae() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_115965218059(), pos_1e14()),
    M.q_frac(pos_13(), pos_1e14()),
    B.Q.zero(),
    B.PosQ{pos_13(), pos_1e14()},
    M.ModelFree{},
    M.Replicated{}
  }

# 3. OPAL (EPJC 2006): direct Bhabha QED running Delta alpha(-6.07 vs -1.81 GeV^2) = 0.00440 +/- 0.00078
def obs_opal2006_delta_alpha() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_440(), M.pos_100000()),
    M.q_frac(pos_58(), M.pos_100000()),
    M.q_frac(pos_43(), M.pos_100000()),
    B.PosQ{pos_78(), M.pos_100000()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 4. Compton (1923): wavelength shift ratio Delta lambda(180) / Delta lambda(90) = 2.00 +/- 0.03
def obs_compton1923_ratio() -> M.Measurement:
  M.Measurement{
    B.Q.two(),
    M.q_frac(B.Pos.three(), M.pos_100()),
    B.Q.zero(),
    B.PosQ{B.Pos.three(), M.pos_100()},
    M.ModelFree{},
    M.Replicated{}
  }

# 5. NIST Spectroscopy: Hydrogen Balmer-alpha / Lyman-alpha ratio = 5.3985 +/- 0.0020
def obs_nist_balmer_lyman_ratio() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_53985(), M.pos_10000()),
    M.q_frac(pos_20(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{pos_20(), M.pos_10000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 6. Lamb & Retherford (1947): Hydrogen 2S - 2P Lamb shift = 1000 +/- 100 MHz
def obs_lamb1947_shift_mhz() -> M.Measurement:
  M.Measurement{
    B.Q.of_pos(M.pos_1000()),
    B.Q.of_pos(M.pos_100()),
    B.Q.zero(),
    B.PosQ{M.pos_100(), B.Pos.one()},
    M.ModelFree{},
    M.Replicated{}
  }

# 7. Lundeen & Pipkin (PRL 1981): Precision Hydrogen 2S - 2P Lamb shift = 1057.845 +/- 0.009 MHz
def obs_lundeen1981_lamb_mhz() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_1057845(), M.pos_1000()),
    M.q_frac(B.Pos.nine(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{B.Pos.nine(), M.pos_1000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 8. Kataoka / Vallery (2003-2009): World-average o-Ps -> 3*gamma rate = 7.0401 +/- 0.0007 us^-1
def obs_ops_decay_rate() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_70401_fix(), M.pos_10000()),
    M.q_frac(B.Pos.seven(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{B.Pos.seven(), M.pos_10000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 9. Al-Ramadhan & Gidley (PRL 1994): p-Ps -> 2*gamma rate = 7990.9 +/- 1.7 us^-1
def obs_pps_decay_rate() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_79909(), B.Pos.ten()),
    M.q_frac(pos_17(), B.Pos.ten()),
    B.Q.zero(),
    B.PosQ{pos_17(), B.Pos.ten()},
    M.ModelFree{},
    M.Replicated{}
  }
