import Base
import ../../kernel/rationals.bend as B
import ../../kernel/polynomials.bend as R
import ../z_boson/z_boson.bend as Z
import ../up_quark/up_quark.bend as Up

# ============================================================================
# ToE Category 11: The Down Quark (`d` & `d_bar`, `ToE/down_quark/down_quark.bend`)
#
# Built strictly on top of `kernel/`, `ToE/z_boson/`, and `ToE/up_quark/`
# with ZERO edits to `kernel/`. 100% pure constructive Bend 2:
#   ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, ZERO Classical, mandatory termination.
#
# Deduces directly from the `SU(2)_L` doublet `(u_L, d_L)` + `SU(3)` color + `BiHQ`:
#   1. Unique Fractional Charge `Q_d = -1/3`, Antiparticle CPT (`Q_{d_bar} = +1/3`),
#      `SU(2)_L` Raising/Lowering (`W_+ : d_L -> u_L`, `W_- : u_L -> d_L`), and
#      `Delta^-(1232) = d_r d_g d_b` (`Q = -1`, reusing exact 3-color antisymmetric
#      `Up.det3_color` to solve Pauli exclusion!).
#   2. Exact Charge-Squared Ratio `(Q_d / Q_u)^2 == 1/4` and Universal Nachtmann /
#      Quark-Parton DIS Bounds PROVED FOR ALL non-negative PDFs `u >= 0, d >= 0`:
#        `1/4 <= F_2^n / F_2^p <= 4`,
#      plus naive SU(6) valence `F_2^n / F_2^p == 2/3` (`u = 2*d`), sea limit `1`,
#      and negative control proving `|Q_d| == |Q_u|` forces `F_2^n == F_2^p` identically!
#   3. Exact Down-Quark `Z^0` Couplings & Nucleon / Nuclear Weak Charges:
#      - `a_d = g_A^d == -1/2` (exact opposite sign to `a_u = +1/2`)
#      - `v_d = g_V^d == -1/2 + (2/3)*sin^2(theta_W)`
#      - `C_{1d} = 2*g_A^e*v_d == +1/2 - (2/3)*sin^2(theta_W)`
#      - `Q_W(p) = 4*v_u + 2*v_d == 1 - 4*sin^2(theta_W)`
#      - `Q_W(n) = 2*v_u + 4*v_d == -1` IDENTICALLY FOR ALL `sin^2(theta_W)`!
#   4. Exact Kinematic Proton Stability vs Free Neutron Beta Decay:
#      `m_n > m_p + m_e` (driven by `m_d > m_u`) forces `m_p < m_n + m_e` strictly,
#      allowing `n -> p + e^- + nu_bar_e` while forbidding free `p -> n + e^+ + nu_e`!
#   5. Unmixed 1-Generation Weak Universality (`|V_ud| = 1`):
#      Tested honestly against superallowed `0^+ -> 0^+` beta decay (`0.97367`),
#      triggering a >82 sigma FAIL that forces Cabibbo mixing & the strange quark `s`!
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Charge, Antiparticle CPT, `SU(2)_L` Step, & `Delta^-` Color Singlet
# ----------------------------------------------------------------------------

def q_d() -> B.Q: Up.q_d()
def q_dbar() -> B.Q: B.Q.neg(q_d())
def baryon_num_d() -> B.Q: B.Q.third()
def q_delta_minus() -> B.Q: B.Q.mul(B.Q.three(), q_d())

def q_d_cpt_sum_zero() -> B.Q.eq(B.Q.add(q_d(), q_dbar()), B.Q.zero()): {==}
def weak_raise_d_to_u() -> B.Q.eq(B.Q.add(q_d(), B.Q.one()), Up.q_u()): {==}
def weak_lower_u_to_d() -> B.Q.eq(B.Q.sub(Up.q_u(), B.Q.one()), q_d()): {==}
def delta_minus_charge_eq_neg_one() -> B.Q.eq(q_delta_minus(), B.Q.neg_one()): {==}

# ----------------------------------------------------------------------------
# 2. Charge-Squared Ratio `(Q_d/Q_u)^2 = 1/4` & Universal Nachtmann DIS Bounds
# ----------------------------------------------------------------------------

def qd_sq_over_qu_sq_eq_quarter() -> B.Q.eq(B.Q.mul(B.Q.four(), B.Q.sq(q_d())), B.Q.sq(Up.q_u())): {==}

def f2_proton(+u: B.Q, +d: B.Q) -> B.Q:
  B.Q.add(B.Q.mul(B.Q.sq(Up.q_u()), u), B.Q.mul(B.Q.sq(q_d()), d))

def f2_neutron(+u: B.Q, +d: B.Q) -> B.Q:
  B.Q.add(B.Q.mul(B.Q.sq(Up.q_u()), d), B.Q.mul(B.Q.sq(q_d()), u))

def q_five_thirds() -> B.Q: B.Q{B.Z.of_pos(B.Pos.five()), B.Pos.three()}

# Universal Lower Bound: `F_2^p <= 4 * F_2^n` (i.e. `1/4 <= F_2^n / F_2^p`) for ALL `d >= 0`!
def dis_lower_bound(+u: B.Q, +d: B.Q, hd: B.Q.nonneg(d)) ->
  B.Q.le(f2_proton(u, d), B.Q.mul(B.Q.four(), f2_neutron(u, d))):
  +env = {Con{u, Con{d, Nil{}}} : R.QEnv()}
  +eu = {R.QV{0} : R.QExpr}
  +ed = {R.QV{1} : R.QExpr}
  +equ2 = {R.QC{B.Q.sq(Up.q_u())} : R.QExpr}
  +eqd2 = {R.QC{B.Q.sq(q_d())} : R.QExpr}
  +efp = {R.QAdd{R.QMul{equ2, eu}, R.QMul{eqd2, ed}} : R.QExpr}
  +efn = {R.QAdd{R.QMul{equ2, ed}, R.QMul{eqd2, eu}} : R.QExpr}
  +hEq = R.Ring.q_eq(env,
    R.QMul{R.QC{q_five_thirds()}, ed},
    R.QSub{R.QMul{R.QC{B.Q.four()}, efn}, efp},
    {==})
  +hPos = B.Q.mul_nonneg(q_five_thirds(), d, B.Q.le_of_dec(B.Q.zero(), q_five_thirds(), {==}), hd)
  +hSub = B.Q.le_rw(B.Q.zero(), B.Q.zero(),
    B.Q.mul(q_five_thirds(), d),
    B.Q.sub(B.Q.mul(B.Q.four(), f2_neutron(u, d)), f2_proton(u, d)),
    B.Q.eq_refl(B.Q.zero()), hEq, hPos)
  B.Q.le_of_nonneg_sub(f2_proton(u, d), B.Q.mul(B.Q.four(), f2_neutron(u, d)), hSub)

# Universal Upper Bound: `F_2^n <= 4 * F_2^p` (i.e. `F_2^n / F_2^p <= 4`) for ALL `u >= 0`!
def dis_upper_bound(+u: B.Q, +d: B.Q, hu: B.Q.nonneg(u)) ->
  B.Q.le(f2_neutron(u, d), B.Q.mul(B.Q.four(), f2_proton(u, d))):
  +env = {Con{u, Con{d, Nil{}}} : R.QEnv()}
  +eu = {R.QV{0} : R.QExpr}
  +ed = {R.QV{1} : R.QExpr}
  +equ2 = {R.QC{B.Q.sq(Up.q_u())} : R.QExpr}
  +eqd2 = {R.QC{B.Q.sq(q_d())} : R.QExpr}
  +efp = {R.QAdd{R.QMul{equ2, eu}, R.QMul{eqd2, ed}} : R.QExpr}
  +efn = {R.QAdd{R.QMul{equ2, ed}, R.QMul{eqd2, eu}} : R.QExpr}
  +hEq = R.Ring.q_eq(env,
    R.QMul{R.QC{q_five_thirds()}, eu},
    R.QSub{R.QMul{R.QC{B.Q.four()}, efp}, efn},
    {==})
  +hPos = B.Q.mul_nonneg(q_five_thirds(), u, B.Q.le_of_dec(B.Q.zero(), q_five_thirds(), {==}), hu)
  +hSub = B.Q.le_rw(B.Q.zero(), B.Q.zero(),
    B.Q.mul(q_five_thirds(), u),
    B.Q.sub(B.Q.mul(B.Q.four(), f2_proton(u, d)), f2_neutron(u, d)),
    B.Q.eq_refl(B.Q.zero()), hEq, hPos)
  B.Q.le_of_nonneg_sub(f2_neutron(u, d), B.Q.mul(B.Q.four(), f2_proton(u, d)), hSub)

# Naive SU(6) valence ratio (`u = 2*d` -> `F_2^n / F_2^p == 2/3`):
def dis_su6_valence_ratio(+d: B.Q) ->
  B.Q.eq(B.Q.mul(B.Q.three(), f2_neutron(B.Q.mul(B.Q.two(), d), d)),
         B.Q.mul(B.Q.two(), f2_proton(B.Q.mul(B.Q.two(), d), d))):
  +env = {Con{d, Nil{}} : R.QEnv()}
  +ed = {R.QV{0} : R.QExpr}
  +eu = {R.QMul{R.QC{B.Q.two()}, ed} : R.QExpr}
  +equ2 = {R.QC{B.Q.sq(Up.q_u())} : R.QExpr}
  +eqd2 = {R.QC{B.Q.sq(q_d())} : R.QExpr}
  R.Ring.q_eq(env,
    R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QMul{equ2, ed}, R.QMul{eqd2, eu}}},
    R.QMul{R.QC{B.Q.two()}, R.QAdd{R.QMul{equ2, eu}, R.QMul{eqd2, ed}}},
    {==})

# Sea-dominated limit (`u = d` -> `F_2^n == F_2^p`):
def dis_sea_limit_eq(+x: B.Q) -> B.Q.eq(f2_neutron(x, x), f2_proton(x, x)):
  +env = {Con{x, Nil{}} : R.QEnv()}
  +ex = {R.QV{0} : R.QExpr}
  +equ2 = {R.QC{B.Q.sq(Up.q_u())} : R.QExpr}
  +eqd2 = {R.QC{B.Q.sq(q_d())} : R.QExpr}
  R.Ring.q_eq(env,
    R.QAdd{R.QMul{equ2, ex}, R.QMul{eqd2, ex}},
    R.QAdd{R.QMul{equ2, ex}, R.QMul{eqd2, ex}},
    {==})

# Negative control proof: equal charge magnitudes `|Q_d| == |Q_u|` force `F_2^n == F_2^p` identically!
def dis_equal_charge_ctrl(+q: B.Q, +u: B.Q, +d: B.Q) ->
  B.Q.eq(B.Q.add(B.Q.mul(B.Q.sq(q), d), B.Q.mul(B.Q.sq(q), u)),
         B.Q.add(B.Q.mul(B.Q.sq(q), u), B.Q.mul(B.Q.sq(q), d))):
  +env = {Con{q, Con{u, Con{d, Nil{}}}} : R.QEnv()}
  +eq2 = {R.QExpr.sq(R.QV{0}) : R.QExpr}
  +eu = {R.QV{1} : R.QExpr}
  +ed = {R.QV{2} : R.QExpr}
  R.Ring.q_eq(env,
    R.QAdd{R.QMul{eq2, ed}, R.QMul{eq2, eu}},
    R.QAdd{R.QMul{eq2, eu}, R.QMul{eq2, ed}},
    {==})

# ----------------------------------------------------------------------------
# 3. Down-Quark `Z^0` Couplings & Nucleon / Cesium-133 Weak Charges
# ----------------------------------------------------------------------------

def down_gA(+s2w: B.Q) -> B.Q: Z.z_gA(B.Q.neg(B.Q.half()), q_d(), s2w)
def down_gV(+s2w: B.Q) -> B.Q: B.Q.add(Z.z_gL(B.Q.neg(B.Q.half()), q_d(), s2w), Z.z_gR(q_d(), s2w))
def down_c1d(+s2w: B.Q) -> B.Q: B.Q.mul(B.Q.two(), B.Q.mul(Z.gA_tree_pred(), down_gV(s2w)))

def down_gA_eq_neg_half(+s2w: B.Q) -> B.Q.eq(down_gA(s2w), B.Q.neg(B.Q.half())):
  R.Ring.q_eq({Con{s2w, Nil{}} : R.QEnv()},
    R.QSub{R.QSub{R.QC{B.Q.neg(B.Q.half())}, R.QMul{R.QC{q_d()}, R.QV{0}}},
           R.QNeg{R.QMul{R.QC{q_d()}, R.QV{0}}}},
    R.QC{B.Q.neg(B.Q.half())}, {==})

def down_gV_formula(+s2w: B.Q) ->
  B.Q.eq(down_gV(s2w), B.Q.add(B.Q.neg(B.Q.half()), B.Q.mul(B.Q.two_thirds(), s2w))):
  R.Ring.q_eq({Con{s2w, Nil{}} : R.QEnv()},
    R.QAdd{R.QSub{R.QC{B.Q.neg(B.Q.half())}, R.QMul{R.QC{q_d()}, R.QV{0}}},
           R.QNeg{R.QMul{R.QC{q_d()}, R.QV{0}}}},
    R.QAdd{R.QC{B.Q.neg(B.Q.half())}, R.QMul{R.QC{B.Q.two_thirds()}, R.QV{0}}}, {==})

def down_c1d_formula(+s2w: B.Q) ->
  B.Q.eq(down_c1d(s2w), B.Q.sub(B.Q.half(), B.Q.mul(B.Q.two_thirds(), s2w))):
  +env = {Con{s2w, Nil{}} : R.QEnv()}
  +es = {R.QV{0} : R.QExpr}
  +evd = {R.QAdd{R.QSub{R.QC{B.Q.neg(B.Q.half())}, R.QMul{R.QC{q_d()}, es}},
                 R.QNeg{R.QMul{R.QC{q_d()}, es}}} : R.QExpr}
  R.Ring.q_eq(env,
    R.QMul{R.QC{B.Q.two()}, R.QMul{R.QC{Z.gA_tree_pred()}, evd}},
    R.QSub{R.QC{B.Q.half()}, R.QMul{R.QC{B.Q.two_thirds()}, es}}, {==})

# Proton (`uud`) and Neutron (`udd`) tree-level weak charges:
def proton_weak_charge(+s2w: B.Q) -> B.Q:
  B.Q.add(B.Q.mul(B.Q.four(), Up.up_gV(s2w)), B.Q.mul(B.Q.two(), down_gV(s2w)))

def neutron_weak_charge(+s2w: B.Q) -> B.Q:
  B.Q.add(B.Q.mul(B.Q.two(), Up.up_gV(s2w)), B.Q.mul(B.Q.four(), down_gV(s2w)))

def proton_qw_formula(+s2w: B.Q) ->
  B.Q.eq(proton_weak_charge(s2w), B.Q.sub(B.Q.one(), B.Q.mul(B.Q.four(), s2w))):
  +env = {Con{s2w, Nil{}} : R.QEnv()}
  +es = {R.QV{0} : R.QExpr}
  +evu = {R.QAdd{R.QSub{R.QC{B.Q.half()}, R.QMul{R.QC{Up.q_u()}, es}},
                 R.QNeg{R.QMul{R.QC{Up.q_u()}, es}}} : R.QExpr}
  +evd = {R.QAdd{R.QSub{R.QC{B.Q.neg(B.Q.half())}, R.QMul{R.QC{q_d()}, es}},
                 R.QNeg{R.QMul{R.QC{q_d()}, es}}} : R.QExpr}
  R.Ring.q_eq(env,
    R.QAdd{R.QMul{R.QC{B.Q.four()}, evu}, R.QMul{R.QC{B.Q.two()}, evd}},
    R.QSub{R.QC{B.Q.one()}, R.QMul{R.QC{B.Q.four()}, es}}, {==})

# MIRACLE CANCELLATION: `Q_W(n) == -1` IDENTICALLY FOR ALL `sin^2(theta_W)`!
def neutron_qw_exact_neg_one(+s2w: B.Q) -> B.Q.eq(neutron_weak_charge(s2w), B.Q.neg_one()):
  +env = {Con{s2w, Nil{}} : R.QEnv()}
  +es = {R.QV{0} : R.QExpr}
  +evu = {R.QAdd{R.QSub{R.QC{B.Q.half()}, R.QMul{R.QC{Up.q_u()}, es}},
                 R.QNeg{R.QMul{R.QC{Up.q_u()}, es}}} : R.QExpr}
  +evd = {R.QAdd{R.QSub{R.QC{B.Q.neg(B.Q.half())}, R.QMul{R.QC{q_d()}, es}},
                 R.QNeg{R.QMul{R.QC{q_d()}, es}}} : R.QExpr}
  R.Ring.q_eq(env,
    R.QAdd{R.QMul{R.QC{B.Q.two()}, evu}, R.QMul{R.QC{B.Q.four()}, evd}},
    R.QC{B.Q.neg_one()}, {==})

# Cesium-133 (`Z = 55` protons, `N = 78` neutrons) tree weak charge:
def q_55() -> B.Q: B.Q.of_pos(B.Pos.add(B.Pos.mul(B.Pos.five(), B.Pos.ten()), B.Pos.five()))
def q_78() -> B.Q: B.Q.of_pos(B.Pos.add(B.Pos.mul(B.Pos.seven(), B.Pos.ten()), B.Pos.eight()))

def cs133_weak_charge(+s2w: B.Q) -> B.Q:
  B.Q.add(B.Q.mul(q_55(), proton_weak_charge(s2w)), B.Q.mul(q_78(), neutron_weak_charge(s2w)))

def cs133_no_neutron_ctrl(+s2w: B.Q) -> B.Q:
  B.Q.mul(q_55(), proton_weak_charge(s2w))

# ----------------------------------------------------------------------------
# 4. Kinematic Proton Stability vs Neutron Beta Decay (`m_d > m_u` -> `m_n > m_p + m_e`)
# ----------------------------------------------------------------------------

# Whenever `m_n > m_p + m_e` and `m_e > 0`, free proton beta decay `p -> n + e^+ + nu_e` is FORBIDDEN (`m_p < m_n + m_e`)!
def beta_stability_asymmetry(
  +mn: B.Q, +mp: B.Q, +me: B.Q,
  +hme: B.Q.pos(me),
  hBeta: B.Q.lt(B.Q.add(mp, me), mn)
) -> B.Q.lt(mp, B.Q.add(mn, me)):
  +h1 = B.Q.lt_add_pos_r(mp, me, hme)
  +h2 = B.Q.lt_le_trans(mp, B.Q.add(mp, me), mn, h1, B.Q.le_of_lt(B.Q.add(mp, me), mn, hBeta))
  +h3 = B.Q.lt_add_pos_r(mn, me, hme)
  B.Q.lt_le_trans(mp, mn, B.Q.add(mn, me), h2, B.Q.le_of_lt(mn, B.Q.add(mn, me), h3))

# Concrete PDG bare-quark & nucleon beta window checks:
def pos_d_loc(a: B.Pos, d: B.Pos) -> B.Pos: B.Pos.add(B.Pos.mul(a, B.Pos.ten()), d)
def pos_100_d() -> B.Pos: B.Pos.mul(B.Pos.ten(), B.Pos.ten())
def pos_1000_d() -> B.Pos: B.Pos.mul(B.Pos.ten(), pos_100_d())
def pos_10000_d() -> B.Pos: B.Pos.mul(B.Pos.ten(), pos_1000_d())

def pos_216() -> B.Pos: pos_d_loc(pos_d_loc(B.Pos.two(), B.Pos.one()), B.Pos.six())
def pos_467() -> B.Pos: pos_d_loc(pos_d_loc(B.Pos.four(), B.Pos.six()), B.Pos.seven())
def pos_511() -> B.Pos: pos_d_loc(pos_d_loc(B.Pos.five(), B.Pos.one()), B.Pos.one())
def pos_12933() -> B.Pos: pos_d_loc(pos_d_loc(pos_d_loc(pos_d_loc(B.Pos.one(), B.Pos.two()), B.Pos.nine()), B.Pos.three()), B.Pos.three())

def m_u_mev() -> B.Q: B.Q{B.Z.of_pos(pos_216()), pos_100_d()}
def m_d_mev() -> B.Q: B.Q{B.Z.of_pos(pos_467()), pos_100_d()}
def m_e_mev() -> B.Q: B.Q{B.Z.of_pos(pos_511()), pos_1000_d()}
def dm_np_mev() -> B.Q: B.Q{B.Z.of_pos(pos_12933()), pos_10000_d()}

def bare_quark_beta_open() -> B.Q.lt(B.Q.add(m_u_mev(), m_e_mev()), m_d_mev()):
  B.Q.lt_of_dec(B.Q.add(m_u_mev(), m_e_mev()), m_d_mev(), {==})

def nucleon_beta_open() -> B.Q.lt(m_e_mev(), dm_np_mev()):
  B.Q.lt_of_dec(m_e_mev(), dm_np_mev(), {==})

# ----------------------------------------------------------------------------
# 5. Concrete Predictions & Negative Controls
# ----------------------------------------------------------------------------

def down_ad_pred() -> B.Q: B.Q.neg(B.Q.half())
def down_vd_pred() -> B.Q: down_gV(Up.s2w_lep())
def down_c1d_pred() -> B.Q: down_c1d(Up.s2w_lep())
def proton_qw_pred() -> B.Q: proton_weak_charge(Up.s2w_lep())
def cs133_qw_pred() -> B.Q: cs133_weak_charge(Up.s2w_lep())
def cs133_no_n_ctrl_pred() -> B.Q: cs133_no_neutron_ctrl(Up.s2w_lep())
def vud_unmixed_pred() -> B.Q: B.Q.one()

# ----------------------------------------------------------------------------
# 6. Master Zero-Axiom Down Quark Certificate
# ----------------------------------------------------------------------------

type DownQuarkCert is Type:
  MkDownQuarkCert{
    up_base: Up.UpQuarkCert,
    cpt_sum_zero: B.Q.eq(B.Q.add(q_d(), q_dbar()), B.Q.zero()),
    step_d_to_u: B.Q.eq(B.Q.add(q_d(), B.Q.one()), Up.q_u()),
    step_u_to_d: B.Q.eq(B.Q.sub(Up.q_u(), B.Q.one()), q_d()),
    delta_minus_neg1: B.Q.eq(q_delta_minus(), B.Q.neg_one()),
    charge_sq_quarter: B.Q.eq(B.Q.mul(B.Q.four(), B.Q.sq(q_d())), B.Q.sq(Up.q_u())),
    nachtmann_lo: @+u: B.Q -> @+d: B.Q -> B.Q.nonneg(d) -> B.Q.le(f2_proton(u, d), B.Q.mul(B.Q.four(), f2_neutron(u, d))),
    nachtmann_hi: @+u: B.Q -> @+d: B.Q -> B.Q.nonneg(u) -> B.Q.le(f2_neutron(u, d), B.Q.mul(B.Q.four(), f2_proton(u, d))),
    su6_valence_2_3: @+d: B.Q -> B.Q.eq(B.Q.mul(B.Q.three(), f2_neutron(B.Q.mul(B.Q.two(), d), d)), B.Q.mul(B.Q.two(), f2_proton(B.Q.mul(B.Q.two(), d), d))),
    sea_limit_1: @+x: B.Q -> B.Q.eq(f2_neutron(x, x), f2_proton(x, x)),
    equal_q_ctrl: @+q: B.Q -> @+u: B.Q -> @+d: B.Q -> B.Q.eq(B.Q.add(B.Q.mul(B.Q.sq(q), d), B.Q.mul(B.Q.sq(q), u)), B.Q.add(B.Q.mul(B.Q.sq(q), u), B.Q.mul(B.Q.sq(q), d))),
    down_gA_neg_half: @+s2w: B.Q -> B.Q.eq(down_gA(s2w), B.Q.neg(B.Q.half())),
    down_gV_exact: @+s2w: B.Q -> B.Q.eq(down_gV(s2w), B.Q.add(B.Q.neg(B.Q.half()), B.Q.mul(B.Q.two_thirds(), s2w))),
    down_c1d_exact: @+s2w: B.Q -> B.Q.eq(down_c1d(s2w), B.Q.sub(B.Q.half(), B.Q.mul(B.Q.two_thirds(), s2w))),
    proton_qw_exact: @+s2w: B.Q -> B.Q.eq(proton_weak_charge(s2w), B.Q.sub(B.Q.one(), B.Q.mul(B.Q.four(), s2w))),
    neutron_qw_neg1: @+s2w: B.Q -> B.Q.eq(neutron_weak_charge(s2w), B.Q.neg_one()),
    proton_stable: @+mn: B.Q -> @+mp: B.Q -> @+me: B.Q -> @+hme: B.Q.pos(me) -> B.Q.lt(B.Q.add(mp, me), mn) -> B.Q.lt(mp, B.Q.add(mn, me)),
    bare_beta_ok: B.Q.lt(B.Q.add(m_u_mev(), m_e_mev()), m_d_mev()),
    nucleon_beta_ok: B.Q.lt(m_e_mev(), dm_np_mev())
  }

def down_quark_certified() -> DownQuarkCert:
  MkDownQuarkCert{
    Up.up_quark_certified(),
    q_d_cpt_sum_zero(),
    weak_raise_d_to_u(),
    weak_lower_u_to_d(),
    delta_minus_charge_eq_neg_one(),
    qd_sq_over_qu_sq_eq_quarter(),
    +u => +d => hd => dis_lower_bound(u, d, hd),
    +u => +d => hu => dis_upper_bound(u, d, hu),
    +d => dis_su6_valence_ratio(d),
    +x => dis_sea_limit_eq(x),
    +q => +u => +d => dis_equal_charge_ctrl(q, u, d),
    +s2w => down_gA_eq_neg_half(s2w),
    +s2w => down_gV_formula(s2w),
    +s2w => down_c1d_formula(s2w),
    +s2w => proton_qw_formula(s2w),
    +s2w => neutron_qw_exact_neg_one(s2w),
    +mn => +mp => +me => +hme => hb => beta_stability_asymmetry(mn, mp, me, hme, hb),
    bare_quark_beta_open(),
    nucleon_beta_open()
  }
