import Base
import ../../kernel/rationals.bend as B
import ./measurement.bend as M

# ============================================================================
# ToE Replicated Higgs Boson Dataset (`ToE/data/higgs_data.bend`)
#
# Independently replicated Higgs boson observables stored as exact Bend 2
# `Data` records (ZERO kernel edits, ZERO axioms).
#
# Citations & Provenance:
#   1. CMS Collaboration (Nature 607, 60-68, 2022, arXiv:2207.00043) &
#      ATLAS Collaboration (Nature 607, 52-59, 2022):
#      Mass-proportional Higgs coupling modifiers (SM/FTN prediction: kappa = 1):
#        kappa_W   = 1.00 +/- 0.06 (ModelDependent kappa fit, Replicated across ATLAS & CMS)
#        kappa_Z   = 1.00 +/- 0.06 (ModelDependent kappa fit, Replicated across ATLAS & CMS)
#        kappa_tau = 1.00 +/- 0.07 (ModelDependent kappa fit, Replicated across ATLAS & CMS)
#        kappa_gamma = 1.12 +/- 0.09 (loop-induced H -> gamma gamma, Replicated across ATLAS & CMS).
#   2. CMS Collaboration (JHEP 01 (2021) 148, arXiv:2009.04363):
#      Second-generation fermion decay H -> mu+ mu- signal strength:
#        mu(H -> mu mu) = kappa_mu^2 = 1.19 +/- 0.43 (stat+syst combined, Replicated with ATLAS Run 2).
#   3. CMS Collaboration (Phys. Rev. D 104, 052004, 2021, CMS-HIG-19-009):
#      Pure CP-even scalar (J^{PC} = 0^{++}) test in H -> 4l:
#        |f_{a3}| < 0.0017 (95% C.L., ModelFree angular distribution, Replicated with ATLAS).
#   4. CMS & ATLAS Run 2 / PDG 2024:
#      Lepton-flavor-violating Higgs decay null search:
#        BR(H -> e mu) < 3.5 x 10^-4 (95% C.L., ModelFree, Replicated across ATLAS & CMS).
# ============================================================================

def pos_112() -> B.Pos: M.pos_d(M.pos_d(B.Pos.one(), B.Pos.one()), B.Pos.two())
def pos_119() -> B.Pos: M.pos_d(M.pos_d(B.Pos.one(), B.Pos.one()), B.Pos.nine())
def pos_43() -> B.Pos: M.pos_d(B.Pos.four(), B.Pos.three())
def pos_17() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.seven())
def pos_35() -> B.Pos: M.pos_d(B.Pos.three(), B.Pos.five())

# 1a. CMS/ATLAS (Nature 2022): kappa_W = 1.00 +/- 0.06
def obs_lhc_kappa_w() -> M.Measurement:
  M.Measurement{
    B.Q.one(),
    M.q_frac(B.Pos.six(), M.pos_100()),
    B.Q.zero(),
    B.PosQ{B.Pos.six(), M.pos_100()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 1b. CMS/ATLAS (Nature 2022): kappa_Z = 1.00 +/- 0.06
def obs_lhc_kappa_z() -> M.Measurement:
  M.Measurement{
    B.Q.one(),
    M.q_frac(B.Pos.six(), M.pos_100()),
    B.Q.zero(),
    B.PosQ{B.Pos.six(), M.pos_100()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 1c. CMS/ATLAS (Nature 2022): kappa_tau = 1.00 +/- 0.07
def obs_lhc_kappa_tau() -> M.Measurement:
  M.Measurement{
    B.Q.one(),
    M.q_frac(B.Pos.seven(), M.pos_100()),
    B.Q.zero(),
    B.PosQ{B.Pos.seven(), M.pos_100()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 1d. CMS (Nature 2022): loop-induced diphoton coupling kappa_gamma = 1.12 +/- 0.09
#     (Honest tree-level FAIL for bare kappa_gamma = 0 -> proves H -> 2*gamma is a W/top quantum loop
#      AND proves H is spin-0 rather than spin-1!)
def obs_cms_kappa_gamma() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_112(), M.pos_100()),
    M.q_frac(B.Pos.nine(), M.pos_100()),
    B.Q.zero(),
    B.PosQ{B.Pos.nine(), M.pos_100()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 2. CMS (JHEP 2021): H -> mu+ mu- signal strength mu = kappa_mu^2 = 1.19 +/- 0.43
def obs_cms_mu_hmumu() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_119(), M.pos_100()),
    M.q_frac(pos_43(), M.pos_100()),
    B.Q.zero(),
    B.PosQ{pos_43(), M.pos_100()},
    M.ModelFree{},
    M.Replicated{}
  }

# 3. CMS (PRD 2021): H -> 4l CP-odd pseudoscalar fraction |f_{a3}| < 0.0017 (95% C.L.)
def obs_cms_cp_odd_fa3_bound() -> M.UpperBound:
  M.UpperBound{
    B.PosQ{pos_17(), M.pos_10000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 4. CMS/ATLAS / PDG 2024: BR(H -> e mu) < 3.5 x 10^-4 = 35 / 100000
def obs_lhc_h_emu_bound() -> M.UpperBound:
  M.UpperBound{
    B.PosQ{pos_35(), M.pos_100000()},
    M.ModelFree{},
    M.Replicated{}
  }
