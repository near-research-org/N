import Base
import ../../kernel/rationals.bend as B
import ./measurement.bend as M

# ============================================================================
# ToE Replicated Top Quark (`t` & `t_bar`) Dataset (`ToE/data/top_quark_data.bend`)
#
# Citations & Provenance:
#   1. ATLAS Collaboration (JHEP 11 (2013) 031, arXiv:1307.4568) & CMS / Tevatron:
#      Direct measurement of the top-quark electric charge:
#        Q_t = 0.64 +/- 0.02(stat) +/- 0.08(syst) -> total 0.082 (kills exotic -4/3 by >8 sigma!).
#   2. ATLAS & CMS Combined Measurement (JHEP 08 (2020) 051):
#      W boson helicity fractions in t -> W^+ + b decays:
#        F_0 = 0.693 +/- 0.014 (longitudinal Goldstone mode!)
#        F_L = 0.315 +/- 0.011 (left-handed transverse!)
#        F_R = -0.008 +/- 0.007 (right-handed — tests pure V-A chirality F_R = 0!).
#   3. PDG 2024 Top-Quark Full Decay Width (Phys. Rev. D 110, 030001, 2024):
#        Gamma_t = 1.42 +0.19/-0.15 GeV -> conservative symmetric 0.19 GeV (>> Lambda_QCD ~ 0.2 GeV!).
#   4. ATLAS & CMS Run 2 Higgs Couplings (Nature 607, 52 & 60, 2022):
#        kappa_t = 0.99 +/- 0.12 (ModelDependent, Replicated ATLAS + CMS).
#   5. LEP + SLD (Phys. Rep. 427, 257, 2006) R_b = 0.21629 +/- 0.00066:
#      Re-tested WITH exact 1-loop top-quark Z b b vertex correction (closes Rung 14's 5.2-sigma fail!).
# ============================================================================

def pos_11() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.one())
def pos_12() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.two())
def pos_14() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.four())
def pos_19() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.nine())
def pos_20() -> B.Pos: M.pos_d0(B.Pos.two())
def pos_64() -> B.Pos: M.pos_d(B.Pos.six(), B.Pos.four())
def pos_66() -> B.Pos: M.pos_d(B.Pos.six(), B.Pos.six())
def pos_80() -> B.Pos: M.pos_d0(B.Pos.eight())
def pos_82() -> B.Pos: M.pos_d(B.Pos.eight(), B.Pos.two())
def pos_99() -> B.Pos: M.pos_d(B.Pos.nine(), B.Pos.nine())
def pos_142() -> B.Pos: M.pos_d(M.pos_d(B.Pos.one(), B.Pos.four()), B.Pos.two())
def pos_315() -> B.Pos: M.pos_d(M.pos_d(B.Pos.three(), B.Pos.one()), B.Pos.five())
def pos_693() -> B.Pos: M.pos_d(M.pos_d(B.Pos.six(), B.Pos.nine()), B.Pos.three())
def pos_21629() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(M.pos_d(B.Pos.two(), B.Pos.one()), B.Pos.six()), B.Pos.two()), B.Pos.nine())

# 1. ATLAS (JHEP 2013): top electric charge Q_t = 0.64 +/- 0.082
def obs_atlas2013_top_charge() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_64(), M.pos_100()),
    M.q_frac(pos_20(), M.pos_1000()),
    M.q_frac(pos_80(), M.pos_1000()),
    B.PosQ{pos_82(), M.pos_1000()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 2a. ATLAS+CMS (JHEP 2020): W longitudinal helicity F_0 = 0.693 +/- 0.014
def obs_lhc2020_w_f0() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_693(), M.pos_1000()),
    M.q_frac(pos_14(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{pos_14(), M.pos_1000()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 2b. ATLAS+CMS (JHEP 2020): W left-handed helicity F_L = 0.315 +/- 0.011
def obs_lhc2020_w_fl() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_315(), M.pos_1000()),
    M.q_frac(pos_11(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{pos_11(), M.pos_1000()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 2c. ATLAS+CMS (JHEP 2020): W right-handed helicity F_R = -0.008 +/- 0.007
def obs_lhc2020_w_fr() -> M.Measurement:
  M.Measurement{
    B.Q.neg(M.q_frac(B.Pos.eight(), M.pos_1000())),
    M.q_frac(B.Pos.seven(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{B.Pos.seven(), M.pos_1000()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 3. PDG 2024: Top full decay width Gamma_t = 1.42 +/- 0.19 GeV
def obs_pdg2024_gamma_t() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_142(), M.pos_100()),
    M.q_frac(pos_19(), M.pos_100()),
    B.Q.zero(),
    B.PosQ{pos_19(), M.pos_100()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 4. ATLAS+CMS Run 2 (Nature 2022): top-Higgs Yukawa modifier kappa_t = 0.99 +/- 0.12
def obs_lhc_kappa_t() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_99(), M.pos_100()),
    M.q_frac(pos_12(), M.pos_100()),
    B.Q.zero(),
    B.PosQ{pos_12(), M.pos_100()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 5. LEP+SLD (Phys. Rep. 2006): R_b = 0.21629 +/- 0.00066 (re-tested with 1-loop top vertex!)
def obs_lep_rb_retest() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_21629(), M.pos_100000()),
    M.q_frac(pos_66(), M.pos_100000()),
    B.Q.zero(),
    B.PosQ{pos_66(), M.pos_100000()},
    M.ModelDependent{},
    M.Replicated{}
  }
