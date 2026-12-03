import Base
import ../../kernel/rationals.bend as B
import ./measurement.bend as M

# ============================================================================
# ToE Replicated Strange Quark (`s` & `s_bar`) Dataset (`ToE/data/strange_quark_data.bend`)
#
# Citations & Provenance:
#   1. PDG 2024 Omega^-(1672) = s_r s_g s_b electric charge (1964 discovery that forced color!):
#        Q(Omega^-) = -1.000 +/- 0.001 (ModelFree track curvature, Replicated).
#   2. BES Collaboration (Phys. Lett. B 677, 239, 2009 / PRL 88, 101802, 2002):
#      Hadronic R-ratio below charm threshold at sqrt(s) = 2.60 GeV (3 light flavors u, d, s):
#        R(2.60 GeV) = 2.218 +/- 0.019(stat) +/- 0.089(syst) -> total 0.091 (ModelFree, Replicated BES/KEDR).
#   3. PDG 2024 First-Row CKM Unitarity Sum |V_ud|^2 + |V_us|^2 (+ |V_ub|^2 < 2e-5):
#        |V_ud|^2 + |V_us|^2 = 0.9985 +/- 0.0007 (ModelDependent, Replicated across nuclear + kaon decays).
#   4. PDG 2024 Rare Kaon FCNC Decay K_L -> mu^+ mu^-:
#        BR(K_L -> mu^+ mu^-) = (6.84 +/- 0.11) x 10^-9 (ModelFree counting, Replicated BNL E871 / KEK).
#      Tests uncanceled 3-quark (no-GIM) FCNC failure that forces the charm quark `c`!
# ============================================================================

def pos_11() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.one())
def pos_19() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.nine())
def pos_89() -> B.Pos: M.pos_d(B.Pos.eight(), B.Pos.nine())
def pos_91() -> B.Pos: M.pos_d(B.Pos.nine(), B.Pos.one())
def pos_684() -> B.Pos: M.pos_d(M.pos_d(B.Pos.six(), B.Pos.eight()), B.Pos.four())
def pos_2218() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(B.Pos.two(), B.Pos.two()), B.Pos.one()), B.Pos.eight())
def pos_9985() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(B.Pos.nine(), B.Pos.nine()), B.Pos.eight()), B.Pos.five())
def pos_1e11() -> B.Pos: B.Pos.mul(M.pos_100(), M.pos_1e9())

# 1. PDG 2024 Omega^-(1672) = s_r s_g s_b charge: Q = -1.000 +/- 0.001
def obs_omega_minus_charge() -> M.Measurement:
  M.Measurement{
    B.Q.neg_one(),
    M.q_frac(B.Pos.one(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{B.Pos.one(), M.pos_1000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 2. BES II (PLB 2009): R(2.60 GeV) = 2.218 +/- 0.091 (0.019 stat, 0.089 syst)
def obs_bes2009_r_260gev() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_2218(), M.pos_1000()),
    M.q_frac(pos_19(), M.pos_1000()),
    M.q_frac(pos_89(), M.pos_1000()),
    B.PosQ{pos_91(), M.pos_1000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 3. PDG 2024 Cabibbo / first-row unitarity: |V_ud|^2 + |V_us|^2 = 0.9985 +/- 0.0007
def obs_pdg2024_cabibbo_sum() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_9985(), M.pos_10000()),
    M.q_frac(B.Pos.seven(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{B.Pos.seven(), M.pos_10000()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 4. PDG 2024 Rare FCNC BR(K_L -> mu^+ mu^-) = (6.84 +/- 0.11) x 10^-9
def obs_pdg2024_kl_mumu() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_684(), pos_1e11()),
    M.q_frac(pos_11(), pos_1e11()),
    B.Q.zero(),
    B.PosQ{pos_11(), pos_1e11()},
    M.ModelFree{},
    M.Replicated{}
  }
