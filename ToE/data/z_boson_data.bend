import Base
import ../../kernel/rationals.bend as B
import ./measurement.bend as M

# ============================================================================
# ToE Replicated Z^0 Boson Dataset (`ToE/data/z_boson_data.bend`)
#
# Independently replicated Z^0 boson observables stored as exact Bend 2 `Data`
# records (ZERO kernel edits, ZERO axioms).
#
# Citations & Provenance:
#   1. LEP Electroweak Working Group (ALEPH, DELPHI, L3, OPAL; Phys. Rept. 427, 257, 2006 / PDG 2024):
#      Lepton universality in Z decays:
#        Gamma(Z -> mu+ mu-) / Gamma(Z -> e+ e-)   = 1.0009 +/- 0.0028 (ModelFree, Replicated)
#        Gamma(Z -> tau+ tau-) / Gamma(Z -> e+ e-) = 1.0019 +/- 0.0032 (ModelFree, Replicated).
#   2. PDG 2024 Electroweak Fit (S. Navas et al., Phys. Rev. D 110, 030001):
#      Custodial Veltman parameter rho_0 = 1.00031 +/- 0.00019 (ModelDependent loop fit, Replicated).
#   3. LEP + SLD Combined Z-Pole Asymmetry (Phys. Rept. 427, 257 / PDG 2024):
#      Charged-lepton parity asymmetry parameter:
#        A_l = (g_L^2 - g_R^2)/(g_L^2 + g_R^2) = 0.1499 +/- 0.0018 (ModelFree A_LR/A_FB, Replicated).
#   4. LEP + SLD Combined Z-Pole Effective Mixing Angle & Axial Coupling:
#        sin^2(theta_eff^lept) = 0.23153 +/- 0.00016 (ModelFree asymmetry extraction, Replicated)
#        g_A^l = -0.50123 +/- 0.00026 (plus coarse tree windows to verify tree-level
#        relations while letting LEP precision expose the top-quark Delta_rho loop!).
#   5. PDG 2024 / L3 / LHC Landau-Yang Forbidden Decay Bound:
#        BR(Z^0 -> gamma + gamma) < 1.46 x 10^-5 (95% C.L., ModelFree, Replicated).
#   6. ATLAS Collaboration (2023, 13 TeV pp, Phys. Rev. D 108, 032015):
#      Neutral-current flavor violation null search:
#        BR(Z^0 -> e mu) < 2.62 x 10^-7 (95% C.L., ModelFree, Replicated with LEP).
# ============================================================================

def pos_10009() -> B.Pos: M.pos_d(M.pos_d0(M.pos_d0(M.pos_d0(B.Pos.one()))), B.Pos.nine())
def pos_10019() -> B.Pos: M.pos_d(M.pos_d(M.pos_d0(M.pos_d0(B.Pos.one())), B.Pos.one()), B.Pos.nine())
def pos_28() -> B.Pos: M.pos_d(B.Pos.two(), B.Pos.eight())
def pos_32() -> B.Pos: M.pos_d(B.Pos.three(), B.Pos.two())
def pos_100031() -> B.Pos: M.pos_d(M.pos_d(M.pos_d0(M.pos_d0(M.pos_d0(B.Pos.one()))), B.Pos.three()), B.Pos.one())
def pos_19() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.nine())
def pos_1499() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(B.Pos.one(), B.Pos.four()), B.Pos.nine()), B.Pos.nine())
def pos_18() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.eight())
def pos_23153() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(M.pos_d(B.Pos.two(), B.Pos.three()), B.Pos.one()), B.Pos.five()), B.Pos.three())
def pos_16() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.six())
def pos_50123() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(M.pos_d0(B.Pos.five()), B.Pos.one()), B.Pos.two()), B.Pos.three())
def pos_26() -> B.Pos: M.pos_d(B.Pos.two(), B.Pos.six())
def pos_250() -> B.Pos: M.pos_d0(M.pos_d(B.Pos.two(), B.Pos.five()))
def pos_146() -> B.Pos: M.pos_d(M.pos_d(B.Pos.one(), B.Pos.four()), B.Pos.six())
def pos_262() -> B.Pos: M.pos_d(M.pos_d(B.Pos.two(), B.Pos.six()), B.Pos.two())
def pos_1e7() -> B.Pos: B.Pos.mul(B.Pos.ten(), M.pos_1000000())

# 1a. LEP: Gamma(Z -> mu+ mu-) / Gamma(Z -> e+ e-) = 1.0009 +/- 0.0028
def obs_lep_z_mu_e_univ() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_10009(), M.pos_10000()),
    M.q_frac(pos_28(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{pos_28(), M.pos_10000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 1b. LEP: Gamma(Z -> tau+ tau-) / Gamma(Z -> e+ e-) = 1.0019 +/- 0.0032
def obs_lep_z_tau_e_univ() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_10019(), M.pos_10000()),
    M.q_frac(pos_32(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{pos_32(), M.pos_10000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 2. PDG 2024: custodial rho_0 = 1.00031 +/- 0.00019
def obs_pdg2024_rho0() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_100031(), M.pos_100000()),
    M.q_frac(pos_19(), M.pos_100000()),
    B.Q.zero(),
    B.PosQ{pos_19(), M.pos_100000()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 3. LEP + SLD: lepton parity asymmetry A_l = 0.1499 +/- 0.0018
def obs_lep_sld_al() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_1499(), M.pos_10000()),
    M.q_frac(pos_18(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{pos_18(), M.pos_10000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 4a. LEP + SLD: sin^2(theta_eff) coarse 1% tree-level window (0.23153 +/- 0.01000)
def obs_lep_sin2w_tree_scale() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_23153(), M.pos_100000()),
    M.q_frac(M.pos_1000(), M.pos_100000()),
    B.Q.zero(),
    B.PosQ{M.pos_1000(), M.pos_100000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 4b. LEP + SLD: sin^2(theta_eff) precision (0.23153 +/- 0.00016 -> exposes Delta_rho top loop!)
def obs_lep_sin2w_precision() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_23153(), M.pos_100000()),
    M.q_frac(pos_16(), M.pos_100000()),
    B.Q.zero(),
    B.PosQ{pos_16(), M.pos_100000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 4c. LEP + SLD: g_A^l coarse 0.25% tree window (-0.50123 +/- 0.00250)
def obs_lep_ga_tree_scale() -> M.Measurement:
  M.Measurement{
    B.Q.neg(M.q_frac(pos_50123(), M.pos_100000())),
    M.q_frac(pos_250(), M.pos_100000()),
    B.Q.zero(),
    B.PosQ{pos_250(), M.pos_100000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 4d. LEP + SLD: g_A^l precision (-0.50123 +/- 0.00026 -> second pinpoint of Delta_rho top loop!)
def obs_lep_ga_precision() -> M.Measurement:
  M.Measurement{
    B.Q.neg(M.q_frac(pos_50123(), M.pos_100000())),
    M.q_frac(pos_26(), M.pos_100000()),
    B.Q.zero(),
    B.PosQ{pos_26(), M.pos_100000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 5. PDG 2024 / L3 / LHC: Landau-Yang BR(Z^0 -> gamma gamma) < 1.46 x 10^-5 = 146 / 10^7
def obs_pdg_z_2gamma_bound() -> M.UpperBound:
  M.UpperBound{
    B.PosQ{pos_146(), pos_1e7()},
    M.ModelFree{},
    M.Replicated{}
  }

# 6. ATLAS (2023, 13 TeV pp): BR(Z^0 -> e mu) < 2.62 x 10^-7 = 262 / 10^9
def obs_atlas2023_z_emu_bound() -> M.UpperBound:
  M.UpperBound{
    B.PosQ{pos_262(), M.pos_1e9()},
    M.ModelFree{},
    M.Replicated{}
  }
