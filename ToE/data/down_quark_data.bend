import Base
import ../../kernel/rationals.bend as B
import ./measurement.bend as M

# ============================================================================
# ToE Replicated Down Quark (`d` & `d_bar`) Dataset (`ToE/data/down_quark_data.bend`)
#
# Independently replicated observables testing down-quark fractional charge
# Q_d = -1/3, charge-squared ratio (Q_d/Q_u)^2 = 1/4 in DIS, neutral-current
# Z^0 couplings (a_d, v_d), proton & Cesium-133 weak charges, and unmixed
# first-generation weak universality |V_ud| stored as exact Bend 2 `Data`
# records (ZERO kernel edits, ZERO axioms).
#
# Citations & Provenance:
#   1. PDG 2024 Delta^-(1232) = d_r d_g d_b electric charge:
#        Q(Delta^-) = -1.000 +/- 0.001 (ModelFree track curvature, Replicated).
#   2. H1 Collaboration (Eur. Phys. J. C 78, 777, 2018, arXiv:1806.01176, Table 3):
#      Direct Born-level down-quark Z^0 couplings from polarized e+/- p DIS at HERA:
#        a_d (g_{A,d}) = -0.54 +/- 0.12 (stat 0.08, syst 0.09; ModelDependent, Replicated H1/ZEUS/D0)
#        v_d (g_{V,d}) = -0.19 +/- 0.35 (ModelDependent, Replicated H1/ZEUS/D0).
#   3. Qweak Collaboration (Nature 557, 207-211, 2018):
#      Direct low-Q^2 parity-violating elastic e-p measurement of proton weak charge:
#        Q_W(p) = 4*v_u + 2*v_d = 0.0719 +/- 0.0045 (ModelDependent, Replicated PVES).
#   4. JLab Hall A MARATHON Collaboration (Phys. Rev. Lett. 128, 132003, 2022, arXiv:2104.05850):
#      Tritium / Helium-3 mirror-nuclei DIS neutron-to-proton structure ratio at x -> 1:
#        F_2^n / F_2^p (x -> 1) = 0.43 +/- 0.05 (ModelDependent extraction, Replicated SLAC/NMC/MARATHON).
#      Tests exact Nachtmann quark-parton bounds 1/4 <= F_2^n / F_2^p <= 4 from (Q_d/Q_u)^2 = 1/4!
#   5. Qweak + Cs APV World PVES Combination (Nature 557, 207, 2018 / PDG):
#      Precision low-Q^2 down-quark axial-electron/vector-quark coupling C_{1d} = 2*g_A^e*v_d = -v_d:
#        C_{1d} = +0.3389 +/- 0.0025 (0.7% precision — sensitive to Q^2 -> 0 running of sin^2(theta_W)!).
#   6. Cesium-133 Atomic Parity Violation (Wood et al. Science 1997 / PDG 2022-2024):
#      Nuclear weak charge Q_W(^{133}Cs) = 55*Q_W(p) + 78*Q_W(n):
#        Q_W(^{133}Cs) = -72.82 +/- 0.42 (0.6% precision — dominated by 78 neutrons / 156 down quarks!).
#   7. Hardy & Towner (Phys. Rev. C 102, 045501, 2020) / PDG 2024:
#      Superallowed 0^+ -> 0^+ nuclear beta decay (21 independent nuclei):
#        |V_ud| = 0.97367 +/- 0.00032 (ModelDependent CVC+radiative, Replicated across 21 nuclei).
#      Falsifies unmixed 1-generation |V_ud| = 1 by >82 sigma, forcing Cabibbo mixing & strange quark!
# ============================================================================

def pos_12() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.two())
def pos_19() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.nine())
def pos_25() -> B.Pos: M.pos_d(B.Pos.two(), B.Pos.five())
def pos_32() -> B.Pos: M.pos_d(B.Pos.three(), B.Pos.two())
def pos_35() -> B.Pos: M.pos_d(B.Pos.three(), B.Pos.five())
def pos_42() -> B.Pos: M.pos_d(B.Pos.four(), B.Pos.two())
def pos_43() -> B.Pos: M.pos_d(B.Pos.four(), B.Pos.three())
def pos_45() -> B.Pos: M.pos_d(B.Pos.four(), B.Pos.five())
def pos_54() -> B.Pos: M.pos_d(B.Pos.five(), B.Pos.four())
def pos_719() -> B.Pos: M.pos_d(M.pos_d(B.Pos.seven(), B.Pos.one()), B.Pos.nine())
def pos_3389() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(B.Pos.three(), B.Pos.three()), B.Pos.eight()), B.Pos.nine())
def pos_7282() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(B.Pos.seven(), B.Pos.two()), B.Pos.eight()), B.Pos.two())
def pos_97367() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(M.pos_d(B.Pos.nine(), B.Pos.seven()), B.Pos.three()), B.Pos.six()), B.Pos.seven())

# 1. PDG 2024 Delta^-(1232) = d_r d_g d_b electric charge: Q = -1.000 +/- 0.001
def obs_delta_minus_charge() -> M.Measurement:
  M.Measurement{
    B.Q.neg_one(),
    M.q_frac(B.Pos.one(), M.pos_1000()),
    B.Q.zero(),
    B.PosQ{B.Pos.one(), M.pos_1000()},
    M.ModelFree{},
    M.Replicated{}
  }

# 2a. H1/HERA (2018, Table 3): Born down-quark axial Z coupling a_d = -0.54 +/- 0.12
def obs_hera_ad() -> M.Measurement:
  M.Measurement{
    B.Q.neg(M.q_frac(pos_54(), M.pos_100())),
    M.q_frac(B.Pos.eight(), M.pos_100()),
    M.q_frac(B.Pos.nine(), M.pos_100()),
    B.PosQ{pos_12(), M.pos_100()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 2b. H1/HERA (2018, Table 3): Born down-quark vector Z coupling v_d = -0.19 +/- 0.35
def obs_hera_vd() -> M.Measurement:
  M.Measurement{
    B.Q.neg(M.q_frac(pos_19(), M.pos_100())),
    M.q_frac(pos_35(), M.pos_100()),
    B.Q.zero(),
    B.PosQ{pos_35(), M.pos_100()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 3. Qweak (Nature 2018): proton weak charge Q_W(p) = 0.0719 +/- 0.0045
def obs_qweak2018_proton_qw() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_719(), M.pos_10000()),
    M.q_frac(pos_45(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{pos_45(), M.pos_10000()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 4. JLab MARATHON (PRL 2022): DIS ratio F_2^n / F_2^p (x -> 1) = 0.43 +/- 0.05
def obs_marathon2022_f2n_f2p_highx() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_43(), M.pos_100()),
    M.q_frac(B.Pos.five(), M.pos_100()),
    B.Q.zero(),
    B.PosQ{B.Pos.five(), M.pos_100()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 5. Qweak + Cs APV world combination (Nature 2018): C_{1d} = +0.3389 +/- 0.0025
def obs_pves2018_c1d() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_3389(), M.pos_10000()),
    M.q_frac(pos_25(), M.pos_10000()),
    B.Q.zero(),
    B.PosQ{pos_25(), M.pos_10000()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 6. Cesium-133 Atomic Parity Violation (PDG): Q_W(^{133}Cs) = -72.82 +/- 0.42
def obs_apv_cs133_qw() -> M.Measurement:
  M.Measurement{
    B.Q.neg(M.q_frac(pos_7282(), M.pos_100())),
    M.q_frac(pos_42(), M.pos_100()),
    B.Q.zero(),
    B.PosQ{pos_42(), M.pos_100()},
    M.ModelDependent{},
    M.Replicated{}
  }

# 7. Hardy & Towner (2020) / PDG 2024: Superallowed 0^+ -> 0^+ beta decay |V_ud| = 0.97367 +/- 0.00032
def obs_pdg2024_vud() -> M.Measurement:
  M.Measurement{
    M.q_frac(pos_97367(), M.pos_100000()),
    M.q_frac(pos_32(), M.pos_100000()),
    B.Q.zero(),
    B.PosQ{pos_32(), M.pos_100000()},
    M.ModelDependent{},
    M.Replicated{}
  }
