import Base
import ../../kernel/rationals.bend as B
import ./measurement.bend as M

# ============================================================================
# ToE Replicated W+/- Boson Dataset (`ToE/data/w_boson_data.bend`)
#
# Independently replicated W+ and W- boson observables stored as exact
# Bend 2 `Data` records (ZERO kernel edits, ZERO axioms).
#
# Citations & Provenance:
#   1. LEP2 Combined (ALEPH, DELPHI, L3, OPAL; Phys. Rept. 532, 119, 2013):
#      Non-Abelian WWgamma magnetic-moment triple gauge coupling:
#        kappa_gamma = g_W - 1 = 0.982 +/- 0.042 (ModelDependent TGC fit, Replicated across 4 detectors).
#   2. ATLAS Collaboration (2018, Eur. Phys. J. C 78, 110; PDG 2024):
#      CPT mass equality of W+ and W-:
#        m(W+) - m(W-) = -29 +/- 28 MeV = -0.029 +/- 0.028 GeV (ModelFree mass diff, Replicated in PDG).
#   3. ATLAS + CMS Combination (JHEP 08 (2020) 051, TOP-19-004, arXiv:2005.03799):
#      W boson helicity fractions:
#        Right-handed fraction F_R = -0.008 +/- 0.007 (tests pure left-handed SU(2)_L: F_R = 0!)
#        Longitudinal fraction F_0 =  0.693 +/- 0.014 (proves 3rd massive spin-1 state: F_0 != 0!)
#        (ModelFree angular distribution cos(theta*), Replicated across ATLAS & CMS).
#   4. ATLAS Collaboration (2021, Nature Physics 17, 813) & CMS / PDG 2024:
#      W leptonic universality:
#        BR(W -> tau nu) / BR(W -> mu nu) = 0.992 +/- 0.013 (ModelFree ratio, Replicated at LHC).
# ============================================================================

def pos_982() -> B.Pos: M.pos_d(M.pos_d(B.Pos.nine(), B.Pos.eight()), B.Pos.two())
def pos_42() -> B.Pos: M.pos_d(B.Pos.four(), B.Pos.two())
def pos_29() -> B.Pos: M.pos_d(B.Pos.two(), B.Pos.nine())
def pos_28() -> B.Pos: M.pos_d(B.Pos.two(), B.Pos.eight())
def pos_693() -> B.Pos: M.pos_d(M.pos_d(B.Pos.six(), B.Pos.nine()), B.Pos.three())
def pos_14() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.four())
def pos_992() -> B.Pos: M.pos_d(M.pos_d(B.Pos.nine(), B.Pos.nine()), B.Pos.two())
def pos_13() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.three())

# 1. LEP2 Combined (2013): kappa_gamma = g_W - 1 = 0.982 +/- 0.042
def obs_lep2_kappa_gamma() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_982(), M.pos_1000()),
    M.q_frac(pos_42(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{pos_42(), M.pos_1000()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 2. ATLAS / PDG 2024 CPT mass equality: m(W+) - m(W-) = -0.029 +/- 0.028 GeV
def obs_atlas_w_mass_cpt() -> M.Measurement:
  M.Measurement{
    B.Q.neg(M.q_frac(pos_29(), M.pos_1000())),
    M.q_frac(pos_28(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{pos_28(), M.pos_1000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 3a. ATLAS + CMS (2020): Right-handed W helicity fraction F_R = -0.008 +/- 0.007
def obs_lhc_w_helicity_fr() -> M.Measurement:
  M.Measurement{
    B.Q.neg(M.q_frac(B.Pos.eight(), M.pos_1000())),
    M.q_frac(B.Pos.seven(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{B.Pos.seven(), M.pos_1000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 3b. ATLAS + CMS (2020): Longitudinal W helicity fraction F_0 = 0.693 +/- 0.014
#     (Strictly nonzero -> kills 2-polarization massless-photon hypothesis F_0 = 0 by >49 sigma!)
def obs_lhc_w_helicity_f0() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_693(), M.pos_1000()),
    M.q_frac(pos_14(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{pos_14(), M.pos_1000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 4. ATLAS (2021 Nature Physics): BR(W -> tau nu) / BR(W -> mu nu) = 0.992 +/- 0.013
def obs_atlas2021_w_tau_mu_univ() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_992(), M.pos_1000()),
    M.q_frac(pos_13(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{pos_13(), M.pos_1000()},
    M.ModelFree{},
    M.Replicated{}
  }
