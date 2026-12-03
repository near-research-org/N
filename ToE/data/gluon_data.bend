import Base
import ../../kernel/rationals.bend as B
import ./measurement.bend as M

# ============================================================================
# ToE Replicated Gluon & SU(3) Color Dataset (`ToE/data/gluon_data.bend`)
#
# Independently replicated gluon and QCD color-factor observables stored as
# exact Bend 2 `Data` records (ZERO kernel edits, ZERO axioms).
#
# Citations & Provenance:
#   1. LEP Combined 4-Jet Color Factors (ALEPH, DELPHI, L3, OPAL;
#      S. Kluth, Rept. Prog. Phys. 69, 1771, 2006):
#        C_A = 2.89 +/- 0.03 (stat) +/- 0.21 (syst) -> err_total = 0.22 (ModelDependent NLO fit, Replicated across 4 detectors)
#        C_F = 1.30 +/- 0.01 (stat) +/- 0.09 (syst) -> err_total = 0.10 (ModelDependent NLO fit, Replicated across 4 detectors)
#        Ratio C_A / C_F = 2.22 +/- 0.16 (conservative combined bar, Replicated).
#   2. PDG 2024 Strong Coupling Running (Asymptotic Freedom):
#        alpha_s(m_tau = 1.78 GeV) = 0.312 +/- 0.015
#        alpha_s(M_Z   = 91.2 GeV) = 0.1180 +/- 0.0009
#        Running drop Delta_alpha_s = alpha_s(m_tau) - alpha_s(M_Z) = 0.194 +/- 0.015 (> 12 sigma > 0!)
#        and 1-loop inverse-coupling shift Delta(1/alpha_s) = 1/0.1180 - 1/0.312 = 5.27 +/- 0.35
#        (vs exact 1-loop (beta_0(5)/(2*pi))*ln(M_Z/m_tau) ~ 4.80!).
#   3. TASSO Collaboration (Phys. Lett. B 97, 453, 1980) & PETRA / LEP 3-Jet Spin Test:
#      Gluon spin J = 1 (vector boson, excluding scalar J = 0 by > 10 sigma).
# ============================================================================

def pos_289() -> B.Pos: M.pos_d(M.pos_d(B.Pos.two(), B.Pos.eight()), B.Pos.nine())
def pos_21() -> B.Pos: M.pos_d(B.Pos.two(), B.Pos.one())
def pos_22() -> B.Pos: M.pos_d(B.Pos.two(), B.Pos.two())
def pos_130() -> B.Pos: M.pos_d0(M.pos_d(B.Pos.one(), B.Pos.three()))
def pos_222() -> B.Pos: M.pos_d(M.pos_d(B.Pos.two(), B.Pos.two()), B.Pos.two())
def pos_16() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.six())
def pos_194() -> B.Pos: M.pos_d(M.pos_d(B.Pos.one(), B.Pos.nine()), B.Pos.four())
def pos_15() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.five())
def pos_527() -> B.Pos: M.pos_d(M.pos_d(B.Pos.five(), B.Pos.two()), B.Pos.seven())
def pos_35() -> B.Pos: M.pos_d(B.Pos.three(), B.Pos.five())

# 1. LEP Combined 4-Jet (Kluth 2006): C_A = 2.89 +/- 0.03 (stat) +/- 0.21 (syst)
def obs_lep_ca() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_289(), M.pos_100()),
    M.q_frac(B.Pos.three(), M.pos_100()),
    M.q_frac(pos_21(), M.pos_100()),
    B.PosQ{pos_22(), M.pos_100()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 2. LEP Combined 4-Jet (Kluth 2006): C_F = 1.30 +/- 0.01 (stat) +/- 0.09 (syst)
def obs_lep_cf() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_130(), M.pos_100()),
    M.q_frac(B.Pos.one(), M.pos_100()),
    M.q_frac(B.Pos.nine(), M.pos_100()),
    B.PosQ{B.Pos.ten(), M.pos_100()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 3. LEP Combined 4-Jet Ratio: C_A / C_F = 2.22 +/- 0.16
def obs_lep_ca_over_cf() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_222(), M.pos_100()),
    M.q_frac(pos_16(), M.pos_100()),
    B.Q.zero(),
    B.PosQ{pos_16(), M.pos_100()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 4. PDG 2024 Asymptotic Freedom Drop: alpha_s(m_tau) - alpha_s(M_Z) = 0.194 +/- 0.015
#    (Used to falsify non-running constant coupling Delta = 0 and QED-like upward running < 0!)
def obs_pdg_alphas_drop() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_194(), M.pos_1000()),
    M.q_frac(pos_15(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{pos_15(), M.pos_1000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 5. PDG 2024 1-Loop Inverse Running Shift: 1/alpha_s(M_Z) - 1/alpha_s(m_tau) = 5.27 +/- 0.35
def obs_pdg_inv_alphas_shift() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_527(), M.pos_100()),
    M.q_frac(pos_35(), M.pos_100()),
    B.Q.zero(),
    B.PosQ{pos_35(), M.pos_100()},
    M.ModelFree{},
    M.Replicated{}
  }
