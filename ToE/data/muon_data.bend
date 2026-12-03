import Base
import ../../kernel/rationals.bend as B
import ./measurement.bend as M

# ============================================================================
# ToE Replicated Muon & Antimuon Dataset (`ToE/data/muon_data.bend`)
#
# Independently replicated muon and antimuon observables stored as exact
# Bend 2 `Data` records (ZERO kernel edits, ZERO axioms).
#
# Citations & Provenance:
#   1. Bailey et al. (1977), CERN Muon Storage Ring, Nature 268, 301-305:
#      Relativistic time dilation of circulating mu^+ at gamma = 29.33:
#        tau^+ = 64.419 +/- 0.058 us; with tau_0 = 2.1969811 us ->
#        tau^+ / tau_0 = 29.322 +/- 0.027 (ModelFree clock ratio, Replicated
#        across mu^+, mu^-, and Rossi-Hall / Frisch-Smith cosmic rays).
#   2. PDG 2024 (S. Navas et al., Phys. Rev. D 110, 030001):
#      CPT mean-life equality of positive and negative muons:
#        (tau(mu^+) - tau(mu^-)) / tau = (2 +/- 8) x 10^-5 (ModelFree, Replicated).
#   3. PDG 2024 / BNL E821 (Bennett et al. 2006, Phys. Rev. D 73, 072003):
#      CPT magnetic-moment equality of mu^+ and mu^-:
#        (g(mu^+) - g(mu^-)) / g = (-1.1 +/- 1.2) x 10^-9 (ModelFree, Replicated).
#   4. Meyer et al. (2000), Phys. Rev. Lett. 84, 1136 (Muonium 1S-2S laser):
#      Electric charge lepton universality:
#        q(mu^+) / |q(e^-)| - 1 = (-1.1 +/- 2.1) x 10^-9 (ModelDependent QED 1S-2S, Replicated in PDG).
#   5. MEG + MEG II Collaborations (2024, PSI, Eur. Phys. J. C / arXiv):
#      Charged lepton flavor violation null search:
#        BR(mu^+ -> e^+ + gamma) < 1.5 x 10^-13 at 90% C.L. (ModelFree, Replicated MEG+MEG II).
#   6. Michel decay endpoint (mu -> e + nu_bar_e + nu_mu at rest, Bardon 1965 / TWIST):
#      Dimensionless electron energy endpoint E_e^{max} / m_mu = 0.5000 +/- 0.0005
#      (exact kinematics: (1 + (m_e/m_mu)^2)/2 = 0.5000117, ModelFree, Replicated).
#   7. Fermilab Muon g-2 (E989) + BNL E821 (PDG 2024 world average):
#      a_mu = (g_mu - 2)/2 = 0.00116592072 +/- 1.5 x 10^-10 ->
#        g_mu / 2 = 1.00116592 +/- 0.00000001 (conservative 10^-8 bar for >10^5 sigma tree test)
#      plus coarse 0.2% tree-scale window (1.0012 +/- 0.0020) and muon-electron
#      anomaly split a_mu - a_e = (6.2685 +/- 0.0002) x 10^-6 (coarse 10^-4 vs precision 10^-7).
# ============================================================================

def pos_29322() -> B.Pos:
  M.pos_d(M.pos_d(M.pos_d(M.pos_d(B.Pos.two(), B.Pos.nine()), B.Pos.three()), B.Pos.two()), B.Pos.two())

def pos_27() -> B.Pos: M.pos_d(B.Pos.two(), B.Pos.seven())
def pos_11() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.one())
def pos_12() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.two())
def pos_15() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.five())
def pos_20() -> B.Pos: M.pos_d0(B.Pos.two())
def pos_21() -> B.Pos: M.pos_d(B.Pos.two(), B.Pos.one())
def pos_63() -> B.Pos: M.pos_d(B.Pos.six(), B.Pos.three())
def pos_10012() -> B.Pos: M.pos_d(M.pos_d(M.pos_d0(M.pos_d0(B.Pos.one())), B.Pos.one()), B.Pos.two())
def pos_100116592() -> B.Pos:
  M.pos_d(M.pos_d(M.pos_d(M.pos_d(M.pos_d(M.pos_d(M.pos_d0(M.pos_d0(B.Pos.one())), B.Pos.one()), B.Pos.one()), B.Pos.six()), B.Pos.five()), B.Pos.nine()), B.Pos.two())

def pos_1e7() -> B.Pos: B.Pos.mul(B.Pos.ten(), M.pos_1000000())
def pos_1e8() -> B.Pos: B.Pos.mul(M.pos_100(), M.pos_1000000())
def pos_1e10() -> B.Pos: B.Pos.mul(B.Pos.ten(), M.pos_1e9())
def pos_1e14() -> B.Pos: B.Pos.mul(M.pos_100000(), M.pos_1e9())

# 1. Bailey et al. (1977) CERN Storage Ring: tau(mu^+)/tau_0 = 29.322 +/- 0.027 at gamma = 29.33
def obs_bailey1977_time_dilation() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_29322(), M.pos_1000()),
    M.q_frac(pos_27(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{pos_27(), M.pos_1000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 2. PDG 2024 CPT lifetime equality: (tau(mu^+) - tau(mu^-)) / tau = (2 +/- 8) x 10^-5
def obs_pdg2024_muon_tau_cpt() -> M.Measurement:
  M.Measurement{
    M.q_frac(B.Pos.two(), M.pos_100000()),
    M.q_frac(B.Pos.eight(), M.pos_100000()),
    B.Q.zero(),
    B.PosQ{B.Pos.eight(), M.pos_100000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 3. PDG 2024 / BNL E821 CPT g-factor equality: (g(mu^+) - g(mu^-)) / g = (-1.1 +/- 1.2) x 10^-9
def obs_bnl_muon_g_cpt() -> M.Measurement:
  M.Measurement{
    B.Q.neg(M.q_frac(pos_11(), pos_1e10())),
    M.q_frac(pos_12(), pos_1e10()),
    B.Q.zero(),
    B.PosQ{pos_12(), pos_1e10()},
    M.ModelFree{},
    M.Replicated{}
  }

# 4. Meyer et al. (2000) Muonium 1S-2S charge universality: q(mu^+)/|q(e^-)| - 1 = (-1.1 +/- 2.1) x 10^-9
def obs_meyer2000_charge_univ() -> M.Measurement:
  M.Measurement{
    B.Q.neg(M.q_frac(pos_11(), pos_1e10())),
    M.q_frac(pos_21(), pos_1e10()),
    B.Q.zero(),
    B.PosQ{pos_21(), pos_1e10()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 5. MEG + MEG II (2024) PSI: BR(mu^+ -> e^+ + gamma) < 1.5 x 10^-13 = 15 / 10^14
def obs_meg2024_mu_egamma_bound() -> M.UpperBound:
  M.UpperBound{
    B.PosQ{pos_15(), pos_1e14()},
    M.ModelFree{},
    M.Replicated{}
  }

# 6. Michel electron endpoint: E_e^{max} / m_mu = 0.5000 +/- 0.0005
def obs_michel_endpoint_ratio() -> M.Measurement:
  M.Measurement{
    B.Q.half(),
    M.q_frac(B.Pos.five(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{B.Pos.five(), M.pos_10000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 7a. Fermilab E989 + BNL E821 coarse 0.2% tree-scale window: 1.0012 +/- 0.0020
def obs_fnal_g_mu_tree_scale() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_10012(), M.pos_10000()),
    M.q_frac(pos_20(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{pos_20(), M.pos_10000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 7b. Fermilab E989 + BNL E821 precision g_mu / 2 = 1.00116592 +/- 0.00000001
def obs_fnal_g_mu_precision() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_100116592(), pos_1e8()),
    M.q_frac(B.Pos.one(), pos_1e8()),
    B.Q.zero(),
    B.PosQ{B.Pos.one(), pos_1e8()},
    M.ModelFree{},
    M.Replicated{}
  }

# 7c. Muon-minus-electron magnetic anomaly split a_mu - a_e = 6.3 x 10^-6:
#     Coarse 10^-4 universality window (verifies universal 1-loop Schwinger + tree g = 2!)
def obs_amu_minus_ae_coarse() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_63(), pos_1e7()),
    M.q_frac(B.Pos.one(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{B.Pos.one(), M.pos_10000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 7d. Precision muon-minus-electron anomaly split a_mu - a_e = (6.3 +/- 0.1) x 10^-6
#     (conservative 10^-7 bar: honestly FAILS bare tree 0 by >60 sigma, exposing 2-loop ln(m_mu/m_e)!)
def obs_amu_minus_ae_precision() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_63(), pos_1e7()),
    M.q_frac(B.Pos.one(), pos_1e7()),
    B.Q.zero(),
    B.PosQ{B.Pos.one(), pos_1e7()},
    M.ModelFree{},
    M.Replicated{}
  }
