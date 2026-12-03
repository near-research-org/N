import Base
import ../../kernel/rationals.bend as B
import ./measurement.bend as M

# ============================================================================
# ToE Replicated Data Layer — Gauge Coupling Dynamics
# (`ToE/data/gauge_couplings_data.bend`)
#
# Independently replicated precision measurements of the three SM gauge
# couplings (`alpha_EM`, `sin^2(theta_W)`, `alpha_s`), QED vacuum polarization
# running, and the 1-loop unification triangle ratio `B_obs`.
# ZERO kernel edits, ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Binary Pos Literals (`O(log n)` compile-time reduction via `M.pos_d`)
# ----------------------------------------------------------------------------

# 137035999206 (Morel et al., Nature 2020 Rb recoil: 1/alpha(0) = 137.035999206(11))
def p_137() -> B.Pos: M.pos_d(M.pos_d(B.Pos.one(), B.Pos.three()), B.Pos.seven())
def p_137035() -> B.Pos: M.pos_d(M.pos_d(M.pos_d0(p_137()), B.Pos.three()), B.Pos.five())
def p_137035999() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(p_137035(), B.Pos.nine()), B.Pos.nine()), B.Pos.nine())
def p_137035999206() -> B.Pos: M.pos_d(M.pos_d0(M.pos_d(p_137035999(), B.Pos.two())), B.Pos.six())
def p_11() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.one())

# 127951 / 1000 (PDG 2024 MS-bar 1/alpha(M_Z) = 127.951 +/- 0.009)
def p_127951() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(M.pos_d(M.pos_d(B.Pos.one(), B.Pos.two()), B.Pos.seven()), B.Pos.nine()), B.Pos.five()), B.Pos.one())

# 1274 / 10 +/- 21 / 10 (OPAL / LEP2 direct Bhabha 1/alpha_eff(193 GeV) = 127.4 +/- 2.1)
def p_1274() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(B.Pos.one(), B.Pos.two()), B.Pos.seven()), B.Pos.four())
def p_21() -> B.Pos: M.pos_d(B.Pos.two(), B.Pos.one())

# 23122 / 100000 +/- 4 / 100000 (PDG 2024 MS-bar sin^2(theta_W)(M_Z) = 0.23122 +/- 0.00004)
def p_23122() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(M.pos_d(B.Pos.two(), B.Pos.three()), B.Pos.one()), B.Pos.two()), B.Pos.two())

# 1180 / 10000 +/- 9 / 10000 (PDG 2024 world average alpha_s(M_Z) = 0.1180 +/- 0.0009)
def p_1180() -> B.Pos: M.pos_d0(M.pos_d(M.pos_d(B.Pos.one(), B.Pos.one()), B.Pos.eight()))

# 7172 / 10000 +/- 22 / 10000 (PDG 2024 unification triangle B_obs = (1/a2 - 1/a3)/(1/a1 - 1/a2))
def p_7172() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(B.Pos.seven(), B.Pos.one()), B.Pos.seven()), B.Pos.two())
def p_22() -> B.Pos: M.pos_d(B.Pos.two(), B.Pos.two())

# 43163 / 10000 +/- 5 / 10000 (PDG / Steinhauser 3-loop lepton shift 1/a(0)*Delta_alpha_lep(M_Z) = 4.3163 +/- 0.0005)
def p_43163() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(M.pos_d(B.Pos.four(), B.Pos.three()), B.Pos.one()), B.Pos.six()), B.Pos.three())

# 59020 / 1000, 29585 / 1000, 8475 / 1000 (PDG 2024 MS-bar 1/alpha_1, 1/alpha_2, 1/alpha_3 at M_Z)
def p_59020() -> B.Pos: M.pos_d0(M.pos_d(M.pos_d0(M.pos_d(B.Pos.five(), B.Pos.nine())), B.Pos.two()))
def p_29585() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(M.pos_d(B.Pos.two(), B.Pos.nine()), B.Pos.five()), B.Pos.eight()), B.Pos.five())
def p_8475() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(B.Pos.eight(), B.Pos.four()), B.Pos.seven()), B.Pos.five())
def p_65() -> B.Pos: M.pos_d(B.Pos.six(), B.Pos.five())

# ----------------------------------------------------------------------------
# 2. Replicated Experimental Measurement Records
# ----------------------------------------------------------------------------

# 1. Fine-structure constant inverse at Q = 0:
#    Morel et al. (Nature 588, 61 (2020), Rb-87 atom interferometry recoil):
#    1/alpha(0) = 137.035999206(11)
def obs_inv_alpha_0_morel2020() -> M.Measurement:
  M.Measurement{
    M.q_frac(p_137035999206(), M.pos_1e9()),
    M.q_frac(B.Pos.eight(), M.pos_1e9()),
    M.q_frac(B.Pos.seven(), M.pos_1e9()),
    B.PosQ{p_11(), M.pos_1e9()},
    M.ModelFree{},
    M.Replicated{}}

# 2. Electroweak-scale MS-bar inverse EM coupling 1/alpha(M_Z):
#    PDG 2024 global electroweak fit: 127.951 +/- 0.009
def obs_inv_alpha_mz_pdg() -> M.Measurement:
  M.Measurement{
    M.q_frac(p_127951(), M.pos_1000()),
    M.q_frac(B.Pos.six(), M.pos_1000()),
    M.q_frac(B.Pos.seven(), M.pos_1000()),
    B.PosQ{B.Pos.nine(), M.pos_1000()},
    M.ModelDependent{},
    M.Replicated{}}

# 3. LEP2 direct high-energy Bhabha measurement at sqrt(s) = 193 GeV:
#    OPAL / L3 LEP2 combined: 1/alpha_eff(193 GeV) = 127.4 +/- 2.1
def obs_inv_alpha_193_lep2() -> M.Measurement:
  M.Measurement{
    M.q_frac(p_1274(), B.Pos.ten()),
    M.q_frac(p_21(), B.Pos.ten()),
    B.Q.zero(),
    B.PosQ{p_21(), B.Pos.ten()},
    M.ModelFree{},
    M.Replicated{}}

# 4. MS-bar weak mixing angle at M_Z:
#    PDG 2024: sin^2(theta_W)(M_Z) = 0.23122 +/- 0.00004
def obs_s2w_mz_pdg() -> M.Measurement:
  M.Measurement{
    M.q_frac(p_23122(), M.pos_100000()),
    M.q_frac(B.Pos.three(), M.pos_100000()),
    M.q_frac(B.Pos.three(), M.pos_100000()),
    B.PosQ{B.Pos.four(), M.pos_100000()},
    M.ModelDependent{},
    M.Replicated{}}

# 5. Strong coupling constant at M_Z:
#    PDG 2024 world average: alpha_s(M_Z) = 0.1180 +/- 0.0009
def obs_alpha_s_mz_pdg() -> M.Measurement:
  M.Measurement{
    M.q_frac(p_1180(), M.pos_10000()),
    M.q_frac(B.Pos.six(), M.pos_10000()),
    M.q_frac(B.Pos.seven(), M.pos_10000()),
    B.PosQ{B.Pos.nine(), M.pos_10000()},
    M.ModelDependent{},
    M.Replicated{}}

# 6. Empirical Unification Triangle Ratio B_obs = (1/a2 - 1/a3)/(1/a1 - 1/a2) at M_Z:
#    Propagated from PDG 2024 (alpha_s = 0.1180(9), s2w = 0.23122(4), 1/a = 127.951(9)):
#    B_obs = 0.7172 +/- 0.0022
def obs_b_ratio_pdg() -> M.Measurement:
  M.Measurement{
    M.q_frac(p_7172(), M.pos_10000()),
    M.q_frac(M.pos_d(B.Pos.one(), B.Pos.five()), M.pos_10000()),
    M.q_frac(M.pos_d(B.Pos.one(), B.Pos.six()), M.pos_10000()),
    B.PosQ{p_22(), M.pos_10000()},
    M.ModelDependent{},
    M.Replicated{}}

# 7. Exact 3-lepton (e, mu, tau) QED vacuum-polarization shift Delta(1/alpha)_lep(M_Z):
#    PDG 2024 / Steinhauser (1998) 3-loop QED: 137.036 * 0.0314977 = 4.3163 +/- 0.0005
def obs_delta_inv_alpha_lep_mz() -> M.Measurement:
  M.Measurement{
    M.q_frac(p_43163(), M.pos_10000()),
    M.q_frac(B.Pos.three(), M.pos_10000()),
    M.q_frac(B.Pos.four(), M.pos_10000()),
    B.PosQ{B.Pos.five(), M.pos_10000()},
    M.ModelDependent{},
    M.Replicated{}}

# 8. PDG 2024 MS-bar inverse couplings (1/alpha_1, 1/alpha_2, 1/alpha_3) at M_Z:
def obs_inv_a1_mz() -> B.Q: M.q_frac(p_59020(), M.pos_1000())
def obs_inv_a2_mz() -> B.Q: M.q_frac(p_29585(), M.pos_1000())
def obs_inv_a3_mz() -> B.Q: M.q_frac(p_8475(), M.pos_1000())

# 9. Coarse 0.03% bare-hierarchy proximity bound (`0.0003 = 3/10000`) for `|137 - 1/alpha(0)| / (1/alpha(0))`:
def ub_ch_bare_proximity() -> M.UpperBound:
  M.UpperBound{B.PosQ{B.Pos.three(), M.pos_10000()}, M.ModelFree{}, M.Replicated{}}
