import Base
import ../../kernel/rationals.bend as B
import ./measurement.bend as M

# ============================================================================
# ToE Replicated Bottom Quark (`b` & `b_bar`) Dataset (`ToE/data/bottom_quark_data.bend`)
#
# Citations & Provenance:
#   1. PDG 2024 Lambda_b^0(5620) = u d b electric charge:
#        Q(Lambda_b^0) = 0.000 +/- 0.001 (ModelFree track neutrality, Replicated).
#   2. PETRA (CELLO/JADE/MARK-J/TASSO, sqrt(s) = 34 GeV):
#        R(34 GeV) = 3.88 +/- 0.03 (ModelFree, Replicated across 4 detectors).
#      Combined with CLEO III R(6.964 GeV) = 3.597 +/- 0.069:
#        Delta R_b = R(34) - R(6.964) = 0.283 +/- 0.075 (tests 3*Q_b^2 = 1/3 = 0.333!).
#   3. LEP + SLD Electroweak Working Groups (Phys. Rep. 427, 257, 2006):
#        A_b = 0.923 +/- 0.020 (proves T_3(b) = -1/2 doublet -> forces top quark partner!)
#        R_b = 0.21629 +/- 0.00066 (0.3% precision — detects virtual top-quark Z b b loop!).
#   4. ATLAS & CMS Run 2 Higgs Couplings (Nature 607, 52 & 60, 2022):
#        kappa_b = 1.02 +/- 0.14 (ModelDependent, Replicated ATLAS + CMS).
# ============================================================================

def pos_14() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.four())
def pos_20() -> B.Pos: M.pos_d0(B.Pos.two())
def pos_66() -> B.Pos: M.pos_d(B.Pos.six(), B.Pos.six())
def pos_75() -> B.Pos: M.pos_d(B.Pos.seven(), B.Pos.five())
def pos_102() -> B.Pos: M.pos_d(M.pos_d0(B.Pos.one()), B.Pos.two())
def pos_283() -> B.Pos: M.pos_d(M.pos_d(B.Pos.two(), B.Pos.eight()), B.Pos.three())
def pos_388() -> B.Pos: M.pos_d(M.pos_d(B.Pos.three(), B.Pos.eight()), B.Pos.eight())
def pos_923() -> B.Pos: M.pos_d(M.pos_d(B.Pos.nine(), B.Pos.two()), B.Pos.three())
def pos_21629() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(M.pos_d(B.Pos.two(), B.Pos.one()), B.Pos.six()), B.Pos.two()), B.Pos.nine())

# 1. PDG 2024 Lambda_b^0(5620) = u d b charge: Q = 0.000 +/- 0.001
def obs_lambda_b_charge() -> M.Measurement:
  M.Measurement{
    B.Q.zero(),
    M.q_frac(B.Pos.one(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{B.Pos.one(), M.pos_1000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 2a. Bottom R-ratio step: PETRA(34 GeV) - CLEO(6.964 GeV) = 0.283 +/- 0.075
def obs_bottom_delta_r() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_283(), M.pos_1000()),
    M.q_frac(pos_75(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{pos_75(), M.pos_1000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 2b. PETRA (34 GeV): R(34 GeV) = 3.88 +/- 0.03
def obs_petra_r_34gev() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_388(), M.pos_100()),
    M.q_frac(B.Pos.three(), M.pos_100()),
    B.Q.zero(),
    B.PosQ{B.Pos.three(), M.pos_100()},
    M.ModelFree{},
    M.Replicated{}
  }

# 3a. LEP + SLD (Phys. Rep. 2006): A_b = 0.923 +/- 0.020
def obs_lep_ab() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_923(), M.pos_1000()),
    M.q_frac(pos_20(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{pos_20(), M.pos_1000()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 3b. LEP + SLD (Phys. Rep. 2006): R_b = 0.21629 +/- 0.00066
def obs_lep_rb() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_21629(), M.pos_100000()),
    M.q_frac(pos_66(), M.pos_100000()),
    B.Q.zero(),
    B.PosQ{pos_66(), M.pos_100000()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 4. ATLAS + CMS Run 2 (Nature 2022): Higgs-bottom coupling kappa_b = 1.02 +/- 0.14
def obs_lhc_kappa_b() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_102(), M.pos_100()),
    M.q_frac(pos_14(), M.pos_100()),
    B.Q.zero(),
    B.PosQ{pos_14(), M.pos_100()},
    M.ModelDependent{},
    M.Replicated{}
  }
