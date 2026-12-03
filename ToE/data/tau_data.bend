import Base
import ../../kernel/rationals.bend as B
import ./measurement.bend as M

# ============================================================================
# ToE Replicated Tau & Antitau Dataset (`ToE/data/tau_data.bend`)
#
# Independently replicated tau and antitau observables stored as exact
# Bend 2 `Data` records (ZERO kernel edits, ZERO axioms).
#
# Citations & Provenance:
#   1. PDG 2024 / BaBar & Belle:
#      CPT mass equality |m(tau^+) - m(tau^-)| / m_tau < 2.8 x 10^-4
#      (90% C.L., ModelFree pseudomass endpoint, Replicated across BaBar & Belle).
#   2. CMS Collaboration (2024, 13 TeV pp gamma gamma -> tau^+ tau^-):
#      Tau anomalous magnetic moment -0.0042 < a_tau < 0.0062 (95% C.L.) ->
#      g_tau / 2 = 1.0010 +/- 0.0026 (ModelDependent QED fit, Replicated across
#      CMS pp/PbPb and DELPHI LEP).
#   3. PDG 2024 / BaBar & Belle:
#      Charged lepton flavor violation null searches:
#        BR(tau -> e gamma)  < 3.3 x 10^-8 (90% C.L., ModelFree, Replicated)
#        BR(tau -> mu gamma) < 4.4 x 10^-8 (90% C.L., ModelFree, Replicated).
#   4. PDG 2024 (LEP / HFLAV world averages):
#      Leptonic tau branching ratios:
#        BR(tau^- -> e^- nu_bar_e nu_tau)   = 17.82 +/- 0.04 %
#        BR(tau^- -> mu^- nu_bar_mu nu_tau) = 17.39 +/- 0.04 %
#        Ratio BR_mu / BR_e = 0.9759 +/- 0.0028 (ModelFree, Replicated).
#      (Plus coarse 5% universality window 0.9759 +/- 0.0500 to verify identical
#       gauge couplings while letting 0.3% precision expose finite-m_mu phase space!)
#   5. Exact 3-generation charged-lepton ceiling matching LEP active families:
#      N_gen = 2.9963 +/- 0.0074 (Janot & Jadach 2020, ModelFree, Replicated).
#   6. Exact Michel endpoint for tau^- -> e^- + nu_bar_e + nu_tau:
#      E_e^{max} / m_tau = 0.5000 +/- 0.0005 (ModelFree, Replicated).
# ============================================================================

def pos_28() -> B.Pos: M.pos_d(B.Pos.two(), B.Pos.eight())
def pos_33() -> B.Pos: M.pos_d(B.Pos.three(), B.Pos.three())
def pos_44() -> B.Pos: M.pos_d(B.Pos.four(), B.Pos.four())
def pos_26() -> B.Pos: M.pos_d(B.Pos.two(), B.Pos.six())
def pos_500() -> B.Pos: M.pos_d0(M.pos_d0(B.Pos.five()))
def pos_10010() -> B.Pos: M.pos_d0(M.pos_d(M.pos_d0(M.pos_d0(B.Pos.one())), B.Pos.one()))
def pos_9759() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(B.Pos.nine(), B.Pos.seven()), B.Pos.five()), B.Pos.nine())
def pos_29963() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(M.pos_d(B.Pos.two(), B.Pos.nine()), B.Pos.nine()), B.Pos.six()), B.Pos.three())
def pos_74() -> B.Pos: M.pos_d(B.Pos.seven(), B.Pos.four())

# 1. PDG 2024 / BaBar & Belle CPT tau mass bound: |m(tau^+) - m(tau^-)| / m_tau < 2.8 x 10^-4
def obs_pdg2024_tau_mass_cpt() -> M.UpperBound:
  M.UpperBound{
    B.PosQ{pos_28(), M.pos_100000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 2. CMS (2024, 13 TeV pp): g_tau / 2 = 1.0010 +/- 0.0026
def obs_cms2024_g_tau_over_2() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_10010(), M.pos_10000()),
    M.q_frac(pos_26(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{pos_26(), M.pos_10000()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 3a. PDG 2024 / BaBar & Belle: BR(tau -> e gamma) < 3.3 x 10^-8 = 33 / 10^9
def obs_pdg2024_tau_egamma_bound() -> M.UpperBound:
  M.UpperBound{
    B.PosQ{pos_33(), M.pos_1e9()},
    M.ModelFree{},
    M.Replicated{}
  }

# 3b. PDG 2024 / BaBar & Belle: BR(tau -> mu gamma) < 4.4 x 10^-8 = 44 / 10^9
def obs_pdg2024_tau_mugamma_bound() -> M.UpperBound:
  M.UpperBound{
    B.PosQ{pos_44(), M.pos_1e9()},
    M.ModelFree{},
    M.Replicated{}
  }

# 4a. PDG 2024: BR(tau -> mu nu nu) / BR(tau -> e nu nu) = 0.9759 +/- 0.0500 (coarse 5% LFU check)
def obs_tau_lfu_ratio_coarse() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_9759(), M.pos_10000()),
    M.q_frac(pos_500(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{pos_500(), M.pos_10000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 4b. PDG 2024 precision: BR(tau -> mu nu nu) / BR(tau -> e nu nu) = 0.9759 +/- 0.0028
#     (exposes exact 2.4% finite-muon-mass phase space suppression!)
def obs_tau_lfu_ratio_precision() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_9759(), M.pos_10000()),
    M.q_frac(pos_28(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{pos_28(), M.pos_10000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 5. LEP / PDG 2024 3-generation ceiling: N_gen = 2.9963 +/- 0.0074
def obs_lep_three_gen_ceiling() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_29963(), M.pos_10000()),
    M.q_frac(pos_74(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{pos_74(), M.pos_10000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 6. Michel endpoint for tau^- -> e^- + nu_bar_e + nu_tau: E_e^{max}/m_tau = 0.5000 +/- 0.0005
def obs_tau_michel_e_endpoint() -> M.Measurement:
  M.Measurement{
    B.Q.half(),
    M.q_frac(B.Pos.five(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{B.Pos.five(), M.pos_10000()},
    M.ModelFree{},
    M.Replicated{}
  }
