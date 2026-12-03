import Base
import ../../kernel/rationals.bend as B
import ./measurement.bend as M

# ============================================================================
# ToE Replicated Charm Quark (`c` & `c_bar`) Dataset (`ToE/data/charm_quark_data.bend`)
#
# Citations & Provenance:
#   1. PDG 2024 Lambda_c^+(2286) = u d c electric charge:
#        Q(Lambda_c^+) = +1.000 +/- 0.001 (ModelFree track curvature, Replicated).
#   2. CLEO III (Phys. Rev. D 76, 072008, 2007, Table VII) at sqrt(s) = 6.964 GeV:
#        R(6.964 GeV) = 3.597 +/- 0.033(stat) +/- 0.060(syst) -> total 0.069 (ModelFree, Replicated).
#      Combined with BES II R(2.60 GeV) = 2.218 +/- 0.091:
#        Delta R_c = R(6.964) - R(2.60) = 1.379 +/- 0.114 (tests 3*Q_c^2 = 4/3 = 1.333!).
#   3. LEP + SLD Electroweak Working Groups (Phys. Rep. 427, 257, 2006):
#        R_c = Gamma(Z -> c c_bar) / Gamma(Z -> had) = 0.1721 +/- 0.0030 (Replicated ALEPH/DELPHI/L3/OPAL/SLD)
#        A_c = (g_L^c^2 - g_R^c^2)/(g_L^c^2 + g_R^c^2) = 0.670 +/- 0.027 (Replicated LEP/SLD).
#   4. PDG 2024 GIM-suppressed rare kaon decay bound:
#        BR(K_L -> mu^+ mu^-) < 10^-8 (observed 6.84e-9, ModelFree, Replicated).
#   5. Christenson, Cronin, Fitch & Turlay (1964) / PDG 2024 Kaon CP Violation:
#        |epsilon_K| = (2.228 +/- 0.011) x 10^-3 (ModelFree K_L -> pi pi rate, Replicated).
#      Falsifies 2-generation CP conservation (J_2gen = 0) by >200 sigma, forcing 3rd gen (b, t)!
# ============================================================================

def pos_11() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.one())
def pos_27() -> B.Pos: M.pos_d(B.Pos.two(), B.Pos.seven())
def pos_30() -> B.Pos: M.pos_d0(B.Pos.three())
def pos_33() -> B.Pos: M.pos_d(B.Pos.three(), B.Pos.three())
def pos_60() -> B.Pos: M.pos_d0(B.Pos.six())
def pos_69() -> B.Pos: M.pos_d(B.Pos.six(), B.Pos.nine())
def pos_114() -> B.Pos: M.pos_d(M.pos_d(B.Pos.one(), B.Pos.one()), B.Pos.four())
def pos_670() -> B.Pos: M.pos_d0(M.pos_d(B.Pos.six(), B.Pos.seven()))
def pos_1379() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(B.Pos.one(), B.Pos.three()), B.Pos.seven()), B.Pos.nine())
def pos_1721() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(B.Pos.one(), B.Pos.seven()), B.Pos.two()), B.Pos.one())
def pos_2228() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(B.Pos.two(), B.Pos.two()), B.Pos.two()), B.Pos.eight())
def pos_3597() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(B.Pos.three(), B.Pos.five()), B.Pos.nine()), B.Pos.seven())
def pos_1e8() -> B.Pos: B.Pos.mul(M.pos_100(), M.pos_1000000())

# 1. PDG 2024 Lambda_c^+(2286) = u d c charge: Q = +1.000 +/- 0.001
def obs_lambda_c_charge() -> M.Measurement:
  M.Measurement{
    B.Q.one(),
    M.q_frac(B.Pos.one(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{B.Pos.one(), M.pos_1000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 2a. Charm R-ratio step: CLEO(6.964 GeV) - BES(2.60 GeV) = 1.379 +/- 0.114
def obs_charm_delta_r() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_1379(), M.pos_1000()),
    M.q_frac(pos_114(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{pos_114(), M.pos_1000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 2b. CLEO III (PRD 2007): R(6.964 GeV) = 3.597 +/- 0.069
def obs_cleo2007_r_696gev() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_3597(), M.pos_1000()),
    M.q_frac(pos_33(), M.pos_1000()),
    M.q_frac(pos_60(), M.pos_1000()),
    B.PosQ{pos_69(), M.pos_1000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 3a. LEP + SLD (Phys. Rep. 2006): R_c = 0.1721 +/- 0.0030
def obs_lep_rc() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_1721(), M.pos_10000()),
    M.q_frac(pos_30(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{pos_30(), M.pos_10000()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 3b. LEP + SLD (Phys. Rep. 2006): A_c = 0.670 +/- 0.027
def obs_lep_ac() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_670(), M.pos_1000()),
    M.q_frac(pos_27(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{pos_27(), M.pos_1000()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 4. GIM rare kaon FCNC bound: BR(K_L -> mu^+ mu^-) < 10^-8
def obs_kl_mumu_gim_bound() -> M.UpperBound:
  M.UpperBound{
    B.PosQ{B.Pos.one(), pos_1e8()},
    M.ModelFree{},
    M.Replicated{}
  }

# 5. PDG 2024 Kaon CP Violation: |epsilon_K| = (2.228 +/- 0.011) x 10^-3 = 2228 +/- 11 / 10^6
def obs_pdg2024_epsilon_k() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_2228(), M.pos_1000000()),
    M.q_frac(pos_11(), M.pos_1000000()),
    B.Q.zero(),
    B.PosQ{pos_11(), M.pos_1000000()},
    M.ModelFree{},
    M.Replicated{}
  }
