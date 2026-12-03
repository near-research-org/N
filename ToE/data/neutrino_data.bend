import Base
import ../../kernel/rationals.bend as B
import ./measurement.bend as M

# ============================================================================
# ToE Replicated Neutrino & Antineutrino Dataset (`ToE/data/neutrino_data.bend`)
#
# Independently replicated neutrino and antineutrino observables stored as
# exact Bend 2 `Data` records (ZERO kernel edits, ZERO axioms).
#
# Citations & Provenance:
#   1. Janot & Jadach (2020), Phys. Lett. B 803, 135319 (LEP Z-width):
#      Number of active light neutrino flavors: N_nu = 2.9963 +/- 0.0074.
#   2. Goldhaber, Grodzins & Sunyar (1958), Phys. Rev. 109, 1015 (PRL 1, 57):
#      Direct tabletop neutrino helicity (152Eu K-capture): H_nu = -1.0 +/- 0.3
#      (ModelFree, Replicated; antineutrino opposite helicity H_nubar = +1).
#   3. Ahmad et al. (SNO Collaboration, 2002), Phys. Rev. Lett. 89, 011301:
#      Raw heavy-water solar neutrino flux ratio Phi_CC / Phi_NC:
#      (1.76 +/- 0.10) / (5.09 +/- 0.63) = 0.346 +/- 0.048 (ModelFree, Replicated).
#   4. Daya Bay Collaboration (2023 final) & NuFIT 6.0 / PDG 2024:
#      sin^2(2*theta_13) = 0.0851 +/- 0.0024 -> sin^2(theta_13) = 0.0220 +/- 0.0007
#      (ModelDependent on 3-flavor oscillation fit, Replicated by RENO & Double Chooz).
#   5. NuFIT 6.0 / PDG 2024 Global 3-Flavor Oscillation Fit:
#      sin^2(theta_12) = 0.307 +/- 0.013 (solar + KamLAND, Replicated).
#      sin^2(theta_23) = 0.546 +/- 0.021 (NO best-fit; octant open 0.45..0.57).
#   6. KATRIN Collaboration (2025), Science:
#      Direct kinematic tritium beta-decay endpoint: m_nu < 0.45 eV (90% CL, ModelFree).
# ============================================================================

def pos_29963() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(M.pos_d(B.Pos.two(), B.Pos.nine()), B.Pos.nine()), B.Pos.six()), B.Pos.three())
def pos_74() -> B.Pos: M.pos_d(B.Pos.seven(), B.Pos.four())
def pos_346() -> B.Pos: M.pos_d(M.pos_d(B.Pos.three(), B.Pos.four()), B.Pos.six())
def pos_48() -> B.Pos: M.pos_d(B.Pos.four(), B.Pos.eight())
def pos_220() -> B.Pos: M.pos_d0(M.pos_d(B.Pos.two(), B.Pos.two()))
def pos_307() -> B.Pos: M.pos_d(M.pos_d0(B.Pos.three()), B.Pos.seven())
def pos_13() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.three())
def pos_546() -> B.Pos: M.pos_d(M.pos_d(B.Pos.five(), B.Pos.four()), B.Pos.six())
def pos_21() -> B.Pos: M.pos_d(B.Pos.two(), B.Pos.one())
def pos_851() -> B.Pos: M.pos_d(M.pos_d(B.Pos.eight(), B.Pos.five()), B.Pos.one())
def pos_24() -> B.Pos: M.pos_d(B.Pos.two(), B.Pos.four())

# 1. LEP Z-width active flavor count (Janot & Jadach 2020): N_nu = 2.9963 +/- 0.0074
def obs_lep_n_nu() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_29963(), M.pos_10000()),
    M.q_frac(pos_74(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{pos_74(), M.pos_10000()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 2. Goldhaber, Grodzins & Sunyar (1958): direct neutrino helicity H_nu = -1.0 +/- 0.3
def obs_goldhaber_helicity() -> M.Measurement:
  M.Measurement{
    B.Q.neg_one(),
    M.q_frac(B.Pos.three(), B.Pos.ten()),
    B.Q.zero(),
    B.PosQ{B.Pos.three(), B.Pos.ten()},
    M.ModelFree{},
    M.Replicated{}
  }

# 3. SNO (Ahmad et al. 2002): raw solar flux ratio Phi_CC / Phi_NC = 0.346 +/- 0.048
def obs_sno_cc_nc_ratio() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_346(), M.pos_1000()),
    M.q_frac(pos_48(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{pos_48(), M.pos_1000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 4. Daya Bay + PDG 2024: sin^2(theta_13) = 0.0220 +/- 0.0007
def obs_dayabay_sin2_t13() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_220(), M.pos_10000()),
    M.q_frac(B.Pos.seven(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{B.Pos.seven(), M.pos_10000()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 5. PDG 2024 / NuFIT 6.0: sin^2(theta_12) = 0.307 +/- 0.013
def obs_nufit_sin2_t12() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_307(), M.pos_1000()),
    M.q_frac(pos_13(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{pos_13(), M.pos_1000()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 6. PDG 2024 / NuFIT 6.0 (NO best-fit): sin^2(theta_23) = 0.546 +/- 0.021
def obs_nufit_sin2_t23() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_546(), M.pos_1000()),
    M.q_frac(pos_21(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{pos_21(), M.pos_1000()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 7. Daya Bay disappearance amplitude sin^2(2*theta_13) = 0.0851 +/- 0.0024
#    (Raw oscillation depth at ~1.6 km reactor baseline)
def obs_dayabay_sin2_2t13() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_851(), M.pos_10000()),
    M.q_frac(pos_24(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{pos_24(), M.pos_10000()},
    M.ModelFree{},
    M.Replicated{}
  }
