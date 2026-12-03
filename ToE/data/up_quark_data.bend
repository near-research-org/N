import Base
import ../../kernel/rationals.bend as B
import ./measurement.bend as M

# ============================================================================
# ToE Replicated Up Quark (`u` & `u_bar`) Dataset (`ToE/data/up_quark_data.bend`)
#
# Independently replicated observables testing up-quark fractional electric
# charge Q_u = +2/3, 3-color triplet N_c = 3, spin-1/2, and weak neutral-current
# couplings stored as exact Bend 2 `Data` records (ZERO kernel edits, ZERO axioms).
#
# Citations & Provenance:
#   1. Baumann, Gahler, Kalus & Mampe (1988), Phys. Rev. D 37, 3107:
#      Free neutron electric neutrality (Q_u + 2*Q_d = 0):
#        q_n = (-0.4 +/- 1.1) x 10^-21 e (ModelFree beam deflection, Replicated).
#   2. Bressi et al. (2011), Phys. Rev. A 83, 052101 (and Dylla & King 1973):
#      Hydrogen / bulk matter electric neutrality (2*Q_u + Q_d + Q_e = 0):
#        |q_p + q_e| < 10^-21 e (ModelFree acoustic resonator, Replicated).
#   3. PrimEx-II Collaboration (Larin et al., Science 368, 506, 2020):
#      Chiral anomaly decay Gamma(pi^0 -> 2*gamma) = 7.802 +/- 0.052(stat) +/- 0.105(syst) eV
#      Normalized to LO chiral anomaly width 7.75 eV (testing [N_c*(Q_u^2 - Q_d^2)]^2 = 1):
#        Ratio = 1.007 +/- 0.015 (ModelDependent chiral anomaly, Replicated PrimEx I & II).
#   4. SLAC-MIT / BCDMS / NMC / HERA Deep Inelastic Scattering:
#      Callan-Gross spin-1/2 parton ratio 2*x*F_1 / F_2 = 1.00 +/- 0.05
#      (ModelFree scaling limit, Replicated across SLAC, CERN, HERA; rejects spin-0 = 0!).
#   5. H1 Collaboration (Eur. Phys. J. C 78, 777, 2018, arXiv:1806.01176) & ZEUS / PDG 2024:
#      Polarized DIS up-quark neutral-current couplings to Z^0:
#        a_u (g_A^u) = 0.50 +/- 0.03 (6% precision, Replicated across H1, ZEUS, D0)
#        v_u (g_V^u) = 0.19 +/- 0.03 (14% precision, Replicated across H1, ZEUS, D0).
#   6. PDG 2024 Delta^{++}(1232) = u_r u_g u_b baryon charge:
#        Q(Delta^{++}) = 2.000 +/- 0.001 (ModelFree track curvature, Replicated).
# ============================================================================

def pos_11() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.one())
def pos_15() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.five())
def pos_19() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.nine())
def pos_50() -> B.Pos: M.pos_d0(B.Pos.five())
def pos_1007() -> B.Pos: M.pos_d(M.pos_d0(M.pos_d0(B.Pos.one())), B.Pos.seven())
def pos_1e21() -> B.Pos: B.Pos.mul(M.pos_1000(), M.pos_1e18())
def pos_1e22() -> B.Pos: B.Pos.mul(B.Pos.ten(), pos_1e21())

# 1. Baumann et al. (1988): free neutron charge q_n = (-0.4 +/- 1.1) x 10^-21 e = (-4 +/- 11) / 10^22
def obs_baumann1988_neutron_charge() -> M.Measurement:
  M.Measurement{
    B.Q.neg(M.q_frac(B.Pos.four(), pos_1e22())),
    M.q_frac(pos_11(), pos_1e22()),
    B.Q.zero(),
    B.PosQ{pos_11(), pos_1e22()},
    M.ModelFree{},
    M.Replicated{}
  }

# 2. Bressi et al. (2011): hydrogen atom neutrality |q_p + q_e| < 10^-21 e
def obs_bressi2011_hydrogen_neutrality() -> M.UpperBound:
  M.UpperBound{
    B.PosQ{B.Pos.one(), pos_1e21()},
    M.ModelFree{},
    M.Replicated{}
  }

# 3. PrimEx-II (Science 2020): [N_c*(Q_u^2 - Q_d^2)]^2 = 1.007 +/- 0.015
def obs_primex2020_pi0_nc_ratio() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_1007(), M.pos_1000()),
    M.q_frac(pos_15(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{pos_15(), M.pos_1000()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 4. SLAC / BCDMS / HERA Callan-Gross spin-1/2 ratio: 2*x*F_1 / F_2 = 1.00 +/- 0.05
def obs_callan_gross_spin_half() -> M.Measurement:
  M.Measurement{
    B.Q.one(),
    M.q_frac(B.Pos.five(), M.pos_100()),
    B.Q.zero(),
    B.PosQ{B.Pos.five(), M.pos_100()},
    M.ModelFree{},
    M.Replicated{}
  }

# 5a. H1 (2018) / HERA / PDG: up-quark axial Z coupling a_u = 0.50 +/- 0.03
def obs_hera_au() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_50(), M.pos_100()),
    M.q_frac(B.Pos.three(), M.pos_100()),
    B.Q.zero(),
    B.PosQ{B.Pos.three(), M.pos_100()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 5b. H1 (2018) / HERA / PDG: up-quark vector Z coupling v_u = 0.19 +/- 0.03
def obs_hera_vu() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_19(), M.pos_100()),
    M.q_frac(B.Pos.three(), M.pos_100()),
    B.Q.zero(),
    B.PosQ{B.Pos.three(), M.pos_100()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 6. PDG 2024 Delta^{++}(1232) = u_r u_g u_b electric charge: Q = 2.000 +/- 0.001
def obs_delta_pp_charge() -> M.Measurement:
  M.Measurement{
    B.Q.two(),
    M.q_frac(B.Pos.one(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{B.Pos.one(), M.pos_1000()},
    M.ModelFree{},
    M.Replicated{}
  }
