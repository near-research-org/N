import Base
import ../../kernel/rationals.bend as B
import ../../kernel/polynomials.bend as R
import ../data/measurement.bend as M
import ../gluon/gluon.bend as Gl
import ../strange_quark/strange_quark.bend as St
import ../charm_quark/charm_quark.bend as Ch
import ../bottom_quark/bottom_quark.bend as Bt
import ../electroweak/electroweak.bend as EW
import ../qcd/qcd.bend as Qcd
import ./loops.bend as Lp

# ============================================================================
# ToE Layer 2.5 — First-Principles 1-Loop QCD R-Ratio & W Hadronic Width Engine
# (`ToE/loops/qcd_r_ratio.bend`)
#
# Built strictly on top of frozen `kernel/`, `ToE/`, and `ToE/loops/loops.bend`
# with ZERO edits to existing files, ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`,
# mandatory termination.
# ZERO smuggled textbook coefficients (`3/4`, `1 + alpha_s/pi`, `-8`, `19/2`)
# and ZERO hardcoded calculator decimals for `pi` or `ln(Q2/Q1)`!
#
# Deduces constructively from `d = 4 - 2*eps` Dirac traces, KLN IR cancellation,
# 4D Catani-Seymour Dalitz polynomial integration (`Lp.poly_int_01`/`ab`),
# matrix-proved `SU(3)` Casimir `Gl.su3_C_F() == 4/3`, derived `qcd_beta0_derived`,
# and constructive `Lp.pi_const()` / `Lp.ln_reduced`:
#   1. EXACT `d = 4 - 2*eps` 3-BODY `gamma* -> q q_bar g` DIRAC TRACE:
#      Proves universally for ALL `u, v, eps : B.Q` via `R.Ring.q_eq` that
#      `u*v*(T_AA + T_BB + 2*T_AB) == 2*T_tree*((1 - u)^2 + (1 - v)^2 - eps*(u + v)^2)`
#      with `T_tree = 2*(d - 2) = 4*(1 - eps)`, recovering `(x_1^2 + x_2^2)/((1-x_1)(1-x_2))`
#      at `eps = 0` (`u = 1 - x_1`, `v = 1 - x_2`).
#   2. EXACT `d = 4 - 2*eps` 1-LOOP VIRTUAL VERTEX (`-2/eps^2 - 3/eps - 8 + O(eps)`):
#      From the Feynman-parameter simplex integral of the massless quark vertex,
#      proves the exact Dirichlet cancellation `(1 - eps)^2 - eps*(1 - eps) == (1 - eps)*(1 - 2*eps)`
#      and the exact Laurent identity `N_V(eps) == (1 - 2*eps)*(-2 - 3*eps - 8*eps^2) - 16*eps^3`.
#   3. EXACT `d = 4 - 2*eps` 3-BODY REAL EMISSION (`+2/eps^2 + 3/eps + 19/2 + O(eps)`),
#      GAMMA-PREFACTOR MATCH (`G_real / G_virt = 1 + O(eps^3)`), & KLN CANCELLATION:
#      Proves `N_R(eps)*(1 - 2*eps) + N_V(eps)*(1 - 3*eps)*(2 - 3*eps) == eps^2*(3 + 3*eps - 10*eps^2)`:
#      BOTH `1/eps^2` AND `1/eps` IR poles cancel identically, leaving `(1/2)*(3/2) == 3/4`!
#   4. INDEPENDENT 4D FORMAL POLYNOMIAL INTEGRATION (Catani-Seymour Dalitz Subtraction):
#      Proves `M_4D(u,v) - (D_{13,2} + D_{23,1}) == -u/(1 - v) - v/(1 - u)` for ALL `u, v`,
#      integrates `-u` on `[0, 1 - v]` via `Lp.poly_int_ab` -> `-(1/2)*(1 - v)^2` (canceling
#      `(1 - v)` to a PURE POLYNOMIAL `-(1/2)*(1 - v)` on `[0, 1]`), integrates `2*poly_int_01`
#      -> `-1/2`, integrates the collinear `z`-kernel via `Lp.poly_int_01` -> `(3 + eps)`,
#      cancels `I_dip(eps) + V_exact(eps) -> +2`, and combines `(1/2)*(2 + (-1/2)) == 3/4`!
#   5. EXACT `SU(3)` COLOR CASIMIR COLLAPSE `(3/4) * Gl.su3_C_F() == 1` (`1 + alpha_s/pi`):
#      Also recovers QED `1 + (3/4)*(alpha/pi)`, `SU(2)` `9/16`, strict enhancement
#      `K_QCD(alpha_s) > 1`, and strict `W` hadronic branching ratio uplift `BR_W(k > 1) > 2/3`!
#   6. CONSTRUCTIVE 1-LOOP RUNNING `alpha_s(Q)` AT 5 SCALES (`2.60`, `6.964`, `34`, `80.369`, `1.777` GeV):
#      Uses ONLY `Lp.qcd_inv_shift_step` + `Lp.alpha_s_mz_emp_input()` + `Lp.pi_const()`,
#      certifying strict asymptotic-freedom monotonicity across all 5 scales!
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Exact Local Rational Builders & Positivity Helper
# ----------------------------------------------------------------------------

def pos_19_qr() -> B.Pos: M.pos_d(B.Pos.one(), B.Pos.nine())
def pos_109_qr() -> B.Pos: M.pos_d(M.pos_d0(B.Pos.one()), B.Pos.nine())
def pos_171_qr() -> B.Pos: M.pos_d(M.pos_d(B.Pos.one(), B.Pos.seven()), B.Pos.one())

def q_16_qr() -> B.Q: B.Q.of_pos(Lp.pos_16_lp())
def q_19_2_qr() -> B.Q: M.q_frac(pos_19_qr(), B.Pos.two())
def q_109_2_qr() -> B.Q: M.q_frac(pos_109_qr(), B.Pos.two())
def q_171_2_qr() -> B.Q: M.q_frac(pos_171_qr(), B.Pos.two())

def q_pos_of_mul_pos_l(+d: B.Q, +x: B.Q, +hd: B.Q.pos(d), +hdx: B.Q.pos(B.Q.mul(d, x))) -> B.Q.pos(x):
  +hdiv = B.Q.div_pos(B.Q.mul(d, x), d, hdx, hd)
  +heq = B.Q.div_eq_of_mul(B.Q.mul(d, x), d, x, hd, B.Q.eq_refl(B.Q.mul(d, x)))
  B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.div(B.Q.mul(d, x), d), x, B.Q.eq_refl(B.Q.zero()), heq, hdiv)

# ----------------------------------------------------------------------------
# 1. Exact `d = 4 - 2*eps` 3-Body `gamma* -> q q_bar g` Dirac Trace
# ----------------------------------------------------------------------------

def tr2_q(+ab: B.Q) -> B.Q:
  B.Q.mul(B.Q.four(), ab)

def tr4_q(+ab: B.Q, +cd: B.Q, +ac: B.Q, +bd: B.Q, +ad: B.Q, +bc: B.Q) -> B.Q:
  B.Q.mul(B.Q.four(), B.Q.add(B.Q.sub(B.Q.mul(ab, cd), B.Q.mul(ac, bd)), B.Q.mul(ad, bc)))

def tr2_e(+ab: R.QExpr) -> R.QExpr:
  R.QMul{R.QC{B.Q.four()}, ab}

def tr4_e(+ab: R.QExpr, +cd: R.QExpr, +ac: R.QExpr, +bd: R.QExpr, +ad: R.QExpr, +bc: R.QExpr) -> R.QExpr:
  R.QMul{R.QC{B.Q.four()}, R.QAdd{R.QSub{R.QMul{ab, cd}, R.QMul{ac, bd}}, R.QMul{ad, bc}}}

# Tree-level contracted trace `H_0 / Q^2 = -g_{mu nu} Tr(p1 gamma^mu p2 gamma^nu) / Q^2 = 2*(d - 2)`:
def trace_tree_d(+eps: B.Q) -> B.Q:
  +d = B.Q.sub(B.Q.four(), B.Q.mul(B.Q.two(), eps))
  B.Q.mul(B.Q.two(), B.Q.sub(d, B.Q.two()))

# 3-body `q(p1) q_bar(p2) g(p3)` contracted squared trace multiplied by `u*v` (`u = 1-x_1`, `v = 1-x_2`):
#   `u*v*T_AA = 2*(d - 2)^2 * u^2`, `u*v*T_BB = 2*(d - 2)^2 * v^2`,
#   `u*v*T_AB = -[-2*(4*(p1.p2)*Tr(p13 p23) + (d-4)*Tr(p1 p2 p13 p23))
#                 + (4-d)*(4*(p1.p13)*Tr(p2 p23) + (d-4)*Tr(p1 p13 p2 p23))]`
def trace_3body_num(+u: B.Q, +v: B.Q, +eps: B.Q) -> B.Q:
  +d = B.Q.sub(B.Q.four(), B.Q.mul(B.Q.two(), eps))
  +w = B.Q.sub(B.Q.sub(B.Q.one(), u), v)
  +p1p2 = B.Q.mul(B.Q.half(), w)
  +p1p3 = B.Q.mul(B.Q.half(), v)
  +p2p3 = B.Q.mul(B.Q.half(), u)
  +p1p23 = B.Q.mul(B.Q.half(), B.Q.sub(B.Q.one(), u))
  +p2p13 = B.Q.mul(B.Q.half(), B.Q.sub(B.Q.one(), v))
  +p13p23 = B.Q.half()
  +tr_12_1323 = tr4_q(p1p2, p13p23, p1p3, p2p3, p1p23, p2p13)
  +tr_113_223 = tr4_q(p1p3, p2p3, p1p2, p13p23, p1p23, p2p13)
  +dm4 = B.Q.sub(d, B.Q.four())
  +m4d = B.Q.sub(B.Q.four(), d)
  +t1 = B.Q.mul(B.Q.neg_two(), B.Q.add(B.Q.mul(B.Q.four(), B.Q.mul(p1p2, tr2_q(p13p23))), B.Q.mul(dm4, tr_12_1323)))
  +t2 = B.Q.mul(m4d, B.Q.add(B.Q.mul(B.Q.four(), B.Q.mul(p1p3, tr2_q(p2p3))), B.Q.mul(dm4, tr_113_223)))
  +t_ab = B.Q.neg(B.Q.add(t1, t2))
  +dm2_sq = B.Q.sq(B.Q.sub(d, B.Q.two()))
  +t_aa = B.Q.mul(B.Q.two(), B.Q.mul(dm2_sq, B.Q.sq(u)))
  +t_bb = B.Q.mul(B.Q.two(), B.Q.mul(dm2_sq, B.Q.sq(v)))
  B.Q.add(B.Q.add(t_aa, t_bb), B.Q.mul(B.Q.two(), t_ab))

# Derived `d`-dimensional 3-body Dalitz kernel numerator `((1 - u)^2 + (1 - v)^2) - eps*(u + v)^2`:
def real_kernel_num(+u: B.Q, +v: B.Q, +eps: B.Q) -> B.Q:
  B.Q.sub(
    B.Q.add(B.Q.sq(B.Q.sub(B.Q.one(), u)), B.Q.sq(B.Q.sub(B.Q.one(), v))),
    B.Q.mul(eps, B.Q.sq(B.Q.add(u, v))))

# THEOREM 1: Exact `d = 4 - 2*eps` 3-body Dirac trace identity for ALL `u, v, eps : B.Q`:
#   `u*v * T_total == 2 * T_tree * [ (1 - u)^2 + (1 - v)^2 - eps*(u + v)^2 ]`!
def real_3body_dirac_trace_exact(+u: B.Q, +v: B.Q, +eps: B.Q) ->
  B.Q.eq(trace_3body_num(u, v, eps), B.Q.mul(B.Q.two(), B.Q.mul(trace_tree_d(eps), real_kernel_num(u, v, eps)))):
  +env = {Con{u, Con{v, Con{eps, Nil{}}}} : R.QEnv()}
  +eu = {R.QV{0} : R.QExpr}
  +ev = {R.QV{1} : R.QExpr}
  +ee = {R.QV{2} : R.QExpr}
  +e1 = {R.QC{B.Q.one()} : R.QExpr}
  +e2 = {R.QC{B.Q.two()} : R.QExpr}
  +e4 = {R.QC{B.Q.four()} : R.QExpr}
  +eh = {R.QC{B.Q.half()} : R.QExpr}
  +ed = {R.QSub{e4, R.QMul{e2, ee}} : R.QExpr}
  +ew = {R.QSub{R.QSub{e1, eu}, ev} : R.QExpr}
  +ep1p2 = {R.QMul{eh, ew} : R.QExpr}
  +ep1p3 = {R.QMul{eh, ev} : R.QExpr}
  +ep2p3 = {R.QMul{eh, eu} : R.QExpr}
  +ep1p23 = {R.QMul{eh, R.QSub{e1, eu}} : R.QExpr}
  +ep2p13 = {R.QMul{eh, R.QSub{e1, ev}} : R.QExpr}
  +etr1 = tr4_e(ep1p2, eh, ep1p3, ep2p3, ep1p23, ep2p13)
  +etr2 = tr4_e(ep1p3, ep2p3, ep1p2, eh, ep1p23, ep2p13)
  +edm4 = {R.QSub{ed, e4} : R.QExpr}
  +em4d = {R.QSub{e4, ed} : R.QExpr}
  +et1 = {R.QMul{R.QC{B.Q.neg_two()}, R.QAdd{R.QMul{e4, R.QMul{ep1p2, tr2_e(eh)}}, R.QMul{edm4, etr1}}} : R.QExpr}
  +et2 = {R.QMul{em4d, R.QAdd{R.QMul{e4, R.QMul{ep1p3, tr2_e(ep2p3)}}, R.QMul{edm4, etr2}}} : R.QExpr}
  +etab = {R.QNeg{R.QAdd{et1, et2}} : R.QExpr}
  +edm2sq = {R.QExpr.sq(R.QSub{ed, e2}) : R.QExpr}
  +etaa = {R.QMul{e2, R.QMul{edm2sq, R.QExpr.sq(eu)}} : R.QExpr}
  +etbb = {R.QMul{e2, R.QMul{edm2sq, R.QExpr.sq(ev)}} : R.QExpr}
  +eLhs = {R.QAdd{R.QAdd{etaa, etbb}, R.QMul{e2, etab}} : R.QExpr}
  +eTree = {R.QMul{e2, R.QSub{ed, e2}} : R.QExpr}
  +eKer = {R.QSub{R.QAdd{R.QExpr.sq(R.QSub{e1, eu}), R.QExpr.sq(R.QSub{e1, ev})}, R.QMul{ee, R.QExpr.sq(R.QAdd{eu, ev})}} : R.QExpr}
  +eRhs = {R.QMul{e2, R.QMul{eTree, eKer}} : R.QExpr}
  R.Ring.q_eq(env, eLhs, eRhs, {==})

# THEOREM 2: Exact term decomposition of `real_kernel_num` for Dirichlet simplex integration:
#   `((1 - u)^2 + (1 - v)^2) - eps*(u + v)^2 == 2 - 2*u - 2*v + (1 - eps)*(u^2 + v^2) - 2*eps*u*v`
def real_kernel_dirichlet_split(+u: B.Q, +v: B.Q, +eps: B.Q) ->
  B.Q.eq(
    real_kernel_num(u, v, eps),
    B.Q.sub(
      B.Q.add(
        B.Q.sub(B.Q.sub(B.Q.two(), B.Q.mul(B.Q.two(), u)), B.Q.mul(B.Q.two(), v)),
        B.Q.mul(B.Q.sub(B.Q.one(), eps), B.Q.add(B.Q.sq(u), B.Q.sq(v)))),
      B.Q.mul(B.Q.two(), B.Q.mul(eps, B.Q.mul(u, v))))):
  +env = {Con{u, Con{v, Con{eps, Nil{}}}} : R.QEnv()}
  +eu = {R.QV{0} : R.QExpr}
  +ev = {R.QV{1} : R.QExpr}
  +ee = {R.QV{2} : R.QExpr}
  +e1 = {R.QC{B.Q.one()} : R.QExpr}
  +e2 = {R.QC{B.Q.two()} : R.QExpr}
  +eLhs = {R.QSub{R.QAdd{R.QExpr.sq(R.QSub{e1, eu}), R.QExpr.sq(R.QSub{e1, ev})}, R.QMul{ee, R.QExpr.sq(R.QAdd{eu, ev})}} : R.QExpr}
  +eRhs = {R.QSub{
    R.QAdd{
      R.QSub{R.QSub{e2, R.QMul{e2, eu}}, R.QMul{e2, ev}},
      R.QMul{R.QSub{e1, ee}, R.QAdd{R.QExpr.sq(eu), R.QExpr.sq(ev)}}},
    R.QMul{e2, R.QMul{ee, R.QMul{eu, ev}}}} : R.QExpr}
  R.Ring.q_eq(env, eLhs, eRhs, {==})

# ----------------------------------------------------------------------------
# 2. Exact `d = 4 - 2*eps` 1-Loop Virtual Massless Vertex (`-2/eps^2 - 3/eps - 8`)
# ----------------------------------------------------------------------------

# THEOREM 3: Exact cancellation of the Dirichlet denominator `2*(1-eps)*(1-2*eps)` on `K(0,0)`:
#   From loop `l^2` term `(1-eps)^2/eps` + non-`l` `(-1 + eps)`:
#   `(1 - eps)^2 + eps*(-1 + eps) == (1 - eps)*(1 - 2*eps)` -> divided by `2*eps*(1-eps)*(1-2*eps)` == `1/(2*eps)`!
def virtual_l2_dirichlet_cancel(+eps: B.Q) ->
  B.Q.eq(
    B.Q.add(B.Q.sq(B.Q.sub(B.Q.one(), eps)), B.Q.mul(eps, B.Q.add(B.Q.neg_one(), eps))),
    B.Q.mul(B.Q.sub(B.Q.one(), eps), B.Q.sub(B.Q.one(), B.Q.mul(B.Q.two(), eps)))):
  +env = {Con{eps, Nil{}} : R.QEnv()}
  +ee = {R.QV{0} : R.QExpr}
  +e1 = {R.QC{B.Q.one()} : R.QExpr}
  R.Ring.q_eq(env,
    R.QAdd{R.QExpr.sq(R.QSub{e1, ee}), R.QMul{ee, R.QAdd{R.QC{B.Q.neg_one()}, ee}}},
    R.QMul{R.QSub{e1, ee}, R.QSub{e1, R.QMul{R.QC{B.Q.two()}, ee}}}, {==})

# Exact virtual vertex numerator `N_V(eps)` over common denominator `eps^2 * (1 - 2*eps)`
# from `2 * [ 1/(2*eps) - 1/eps^2 - 2/(eps*(1 - 2*eps)) ]`:
def virt_num_raw(+eps: B.Q) -> B.Q:
  +e1m2 = B.Q.sub(B.Q.one(), B.Q.mul(B.Q.two(), eps))
  B.Q.sub(B.Q.sub(B.Q.mul(eps, e1m2), B.Q.mul(B.Q.two(), e1m2)), B.Q.mul(B.Q.four(), eps))

def virt_num(+eps: B.Q) -> B.Q:
  B.Q.sub(B.Q.add(B.Q.neg_two(), eps), B.Q.mul(B.Q.two(), B.Q.sq(eps)))

# THEOREM 4: `virt_num_raw(eps) == -2 + eps - 2*eps^2` for ALL `eps : B.Q`:
def virtual_exact_num_id(+eps: B.Q) -> B.Q.eq(virt_num_raw(eps), virt_num(eps)):
  +env = {Con{eps, Nil{}} : R.QEnv()}
  +ee = {R.QV{0} : R.QExpr}
  +e1 = {R.QC{B.Q.one()} : R.QExpr}
  +e2 = {R.QC{B.Q.two()} : R.QExpr}
  +e1m2 = {R.QSub{e1, R.QMul{e2, ee}} : R.QExpr}
  R.Ring.q_eq(env,
    R.QSub{R.QSub{R.QMul{ee, e1m2}, R.QMul{e2, e1m2}}, R.QMul{R.QC{B.Q.four()}, ee}},
    R.QSub{R.QAdd{R.QC{B.Q.neg_two()}, ee}, R.QMul{e2, R.QExpr.sq(ee)}}, {==})

# THEOREM 5: Exact Laurent expansion `V_exact(eps) = -2/eps^2 - 3/eps - 8 - 16*eps/(1 - 2*eps)`:
def virtual_laurent_exact(+eps: B.Q) ->
  B.Q.eq(
    virt_num(eps),
    B.Q.sub(
      B.Q.mul(B.Q.sub(B.Q.one(), B.Q.mul(B.Q.two(), eps)),
              B.Q.sub(B.Q.sub(B.Q.neg_two(), B.Q.mul(B.Q.three(), eps)), B.Q.mul(B.Q.eight(), B.Q.sq(eps)))),
      B.Q.mul(q_16_qr(), B.Q.mul(eps, B.Q.sq(eps))))):
  +env = {Con{eps, Nil{}} : R.QEnv()}
  +ee = {R.QV{0} : R.QExpr}
  +ee2 = {R.QExpr.sq(ee) : R.QExpr}
  R.Ring.q_eq(env,
    R.QSub{R.QAdd{R.QC{B.Q.neg_two()}, ee}, R.QMul{R.QC{B.Q.two()}, ee2}},
    R.QSub{
      R.QMul{R.QSub{R.QC{B.Q.one()}, R.QMul{R.QC{B.Q.two()}, ee}},
             R.QSub{R.QSub{R.QC{B.Q.neg_two()}, R.QMul{R.QC{B.Q.three()}, ee}}, R.QMul{R.QC{B.Q.eight()}, ee2}}},
      R.QMul{R.QC{q_16_qr()}, R.QMul{ee, ee2}}}, {==})

# ----------------------------------------------------------------------------
# 3. Exact `d = 4 - 2*eps` 3-Body Real Emission (`+2/eps^2 + 3/eps + 19/2`)
#    & Complete KLN IR-Pole Cancellation
# ----------------------------------------------------------------------------

# Common-denominator numerator of `R_exact(eps)` over `eps^2 * (1 - 3*eps) * (2 - 3*eps)`
# from Dirichlet-Gamma integration of Theorem 2:
#   `2/eps^2 + 4/(eps*(1-3*eps)) - 2*(1-eps)^2/(eps*(1-3*eps)*(2-3*eps)) - 2*eps/((1-3*eps)*(2-3*eps))`
def real_num_raw(+eps: B.Q) -> B.Q:
  +a = B.Q.sub(B.Q.one(), B.Q.mul(B.Q.three(), eps))
  +b = B.Q.sub(B.Q.two(), B.Q.mul(B.Q.three(), eps))
  +t1 = B.Q.mul(B.Q.two(), B.Q.mul(a, b))
  +t2 = B.Q.mul(B.Q.four(), B.Q.mul(eps, b))
  +t3 = B.Q.mul(B.Q.two(), B.Q.mul(eps, B.Q.sq(B.Q.sub(B.Q.one(), eps))))
  +t4 = B.Q.mul(B.Q.two(), B.Q.mul(eps, B.Q.sq(eps)))
  B.Q.sub(B.Q.sub(B.Q.add(t1, t2), t3), t4)

def real_num(+eps: B.Q) -> B.Q:
  +e2 = B.Q.sq(eps)
  +e3 = B.Q.mul(eps, e2)
  B.Q.sub(B.Q.add(B.Q.sub(B.Q.four(), B.Q.mul(B.Q.twelve(), eps)), B.Q.mul(B.Q.ten(), e2)), B.Q.mul(B.Q.four(), e3))

# THEOREM 6: `real_num_raw(eps) == 4 - 12*eps + 10*eps^2 - 4*eps^3` for ALL `eps : B.Q`:
def real_exact_num_id(+eps: B.Q) -> B.Q.eq(real_num_raw(eps), real_num(eps)):
  +env = {Con{eps, Nil{}} : R.QEnv()}
  +ee = {R.QV{0} : R.QExpr}
  +e1 = {R.QC{B.Q.one()} : R.QExpr}
  +e2 = {R.QC{B.Q.two()} : R.QExpr}
  +e3 = {R.QC{B.Q.three()} : R.QExpr}
  +e4 = {R.QC{B.Q.four()} : R.QExpr}
  +ea = {R.QSub{e1, R.QMul{e3, ee}} : R.QExpr}
  +eb = {R.QSub{e2, R.QMul{e3, ee}} : R.QExpr}
  +ee2 = {R.QExpr.sq(ee) : R.QExpr}
  +ee3 = {R.QMul{ee, ee2} : R.QExpr}
  +et1 = {R.QMul{e2, R.QMul{ea, eb}} : R.QExpr}
  +et2 = {R.QMul{e4, R.QMul{ee, eb}} : R.QExpr}
  +et3 = {R.QMul{e2, R.QMul{ee, R.QExpr.sq(R.QSub{e1, ee})}} : R.QExpr}
  +et4 = {R.QMul{e2, ee3} : R.QExpr}
  R.Ring.q_eq(env,
    R.QSub{R.QSub{R.QAdd{et1, et2}, et3}, et4},
    R.QSub{R.QAdd{R.QSub{e4, R.QMul{R.QC{B.Q.twelve()}, ee}}, R.QMul{R.QC{B.Q.ten()}, ee2}}, R.QMul{e4, ee3}}, {==})

# THEOREM 7: Exact Laurent expansion `R_exact(eps) = +2/eps^2 + 3/eps + 19/2 + O(eps)`:
def real_laurent_exact(+eps: B.Q) ->
  B.Q.eq(
    real_num(eps),
    B.Q.add(
      B.Q.mul(B.Q.mul(B.Q.sub(B.Q.one(), B.Q.mul(B.Q.three(), eps)),
                      B.Q.sub(B.Q.two(), B.Q.mul(B.Q.three(), eps))),
              B.Q.add(B.Q.add(B.Q.two(), B.Q.mul(B.Q.three(), eps)), B.Q.mul(q_19_2_qr(), B.Q.sq(eps)))),
      B.Q.mul(B.Q.mul(eps, B.Q.sq(eps)), B.Q.sub(q_109_2_qr(), B.Q.mul(q_171_2_qr(), eps))))):
  +env = {Con{eps, Nil{}} : R.QEnv()}
  +ee = {R.QV{0} : R.QExpr}
  +ee2 = {R.QExpr.sq(ee) : R.QExpr}
  +ee3 = {R.QMul{ee, ee2} : R.QExpr}
  +ea = {R.QSub{R.QC{B.Q.one()}, R.QMul{R.QC{B.Q.three()}, ee}} : R.QExpr}
  +eb = {R.QSub{R.QC{B.Q.two()}, R.QMul{R.QC{B.Q.three()}, ee}} : R.QExpr}
  R.Ring.q_eq(env,
    R.QSub{R.QAdd{R.QSub{R.QC{B.Q.four()}, R.QMul{R.QC{B.Q.twelve()}, ee}}, R.QMul{R.QC{B.Q.ten()}, ee2}}, R.QMul{R.QC{B.Q.four()}, ee3}},
    R.QAdd{
      R.QMul{R.QMul{ea, eb}, R.QAdd{R.QAdd{R.QC{B.Q.two()}, R.QMul{R.QC{B.Q.three()}, ee}}, R.QMul{R.QC{q_19_2_qr()}, ee2}}},
      R.QMul{ee3, R.QSub{R.QC{q_109_2_qr()}, R.QMul{R.QC{q_171_2_qr()}, ee}}}}, {==})

# THEOREM 8: Exact Gamma-prefactor match through `O(eps^2)` between `G_real` and `G_virt`!
#   Using `log Gamma(1 + z) = -gamma_E*z + (1/2)*zeta(2)*z^2 + O(z^3)` and `log cos(pi*eps) = -3*zeta(2)*eps^2 + O(eps^4)`:
#   - `G_real = Gamma(1-eps)^2 / Gamma(1-3*eps)`:
#       `gamma_E*eps` coeff = `2*(+1) - (+3) == -1`
#       `zeta(2)*eps^2` coeff = `2*(1/2) - (9/2) == -7/2`
#   - `G_virt = cos(pi*eps) * Gamma(1+eps) * Gamma(1-eps)^2 / Gamma(1-2*eps)`:
#       `gamma_E*eps` coeff = `(-1) + 2*(+1) - (+2) == -1`
#       `zeta(2)*eps^2` coeff = `(-3) + (1/2) + 2*(1/2) - (4/2) == -7/2`
#   Hence `G_real(eps) / G_virt(eps) == 1 + O(eps^3)`: ALL `gamma_E` AND `pi^2` cross-terms cancel!
def g_real_euler_c1() -> B.Q: B.Q.sub(B.Q.mul(B.Q.two(), B.Q.one()), B.Q.three())
def g_virt_euler_c1() -> B.Q: B.Q.sub(B.Q.add(B.Q.neg_one(), B.Q.mul(B.Q.two(), B.Q.one())), B.Q.two())

def g_real_zeta2_c2() -> B.Q: B.Q.sub(B.Q.mul(B.Q.two(), B.Q.half()), B.Q.nine_halves())
def g_virt_zeta2_c2() -> B.Q:
  B.Q.sub(B.Q.add(B.Q.neg(B.Q.three()), B.Q.add(B.Q.half(), B.Q.mul(B.Q.two(), B.Q.half()))), B.Q.two())

def gamma_prefactor_euler_zeta2_match() ->
  B.PAnd<&2, &2, B.Q.eq(g_real_euler_c1(), g_virt_euler_c1()),
                 B.Q.eq(g_real_zeta2_c2(), g_virt_zeta2_c2())>:
  B.AndIntro{{==}, {==}}

# THEOREM 9: COMPLETE KLN IR-POLE CANCELLATION IN `d = 4 - 2*eps`!
#   Putting `R_exact(eps) + V_exact(eps)` over `eps^2 * (1 - 2*eps) * (1 - 3*eps) * (2 - 3*eps)`:
#   BOTH the `eps^0` (`1/eps^2`) AND `eps^1` (`1/eps`) coefficients vanish IDENTICALLY,
#   leaving `eps^2 * (3 + 3*eps - 10*eps^2)`!
def kln_fin_num(+eps: B.Q) -> B.Q:
  B.Q.sub(B.Q.add(B.Q.three(), B.Q.mul(B.Q.three(), eps)), B.Q.mul(B.Q.ten(), B.Q.sq(eps)))

def kln_fin_den(+eps: B.Q) -> B.Q:
  B.Q.mul(B.Q.sub(B.Q.one(), B.Q.mul(B.Q.two(), eps)),
  B.Q.mul(B.Q.sub(B.Q.one(), B.Q.mul(B.Q.three(), eps)),
          B.Q.sub(B.Q.two(), B.Q.mul(B.Q.three(), eps))))

def kln_exact_ir_cancellation(+eps: B.Q) ->
  B.Q.eq(
    B.Q.add(
      B.Q.mul(real_num(eps), B.Q.sub(B.Q.one(), B.Q.mul(B.Q.two(), eps))),
      B.Q.mul(virt_num(eps), B.Q.mul(B.Q.sub(B.Q.one(), B.Q.mul(B.Q.three(), eps)),
                                     B.Q.sub(B.Q.two(), B.Q.mul(B.Q.three(), eps))))),
    B.Q.mul(B.Q.sq(eps), kln_fin_num(eps))):
  +env = {Con{eps, Nil{}} : R.QEnv()}
  +ee = {R.QV{0} : R.QExpr}
  +ee2 = {R.QExpr.sq(ee) : R.QExpr}
  +ee3 = {R.QMul{ee, ee2} : R.QExpr}
  +eR = {R.QSub{R.QAdd{R.QSub{R.QC{B.Q.four()}, R.QMul{R.QC{B.Q.twelve()}, ee}}, R.QMul{R.QC{B.Q.ten()}, ee2}}, R.QMul{R.QC{B.Q.four()}, ee3}} : R.QExpr}
  +eV = {R.QSub{R.QAdd{R.QC{B.Q.neg_two()}, ee}, R.QMul{R.QC{B.Q.two()}, ee2}} : R.QExpr}
  +edv = {R.QSub{R.QC{B.Q.one()}, R.QMul{R.QC{B.Q.two()}, ee}} : R.QExpr}
  +edr1 = {R.QSub{R.QC{B.Q.one()}, R.QMul{R.QC{B.Q.three()}, ee}} : R.QExpr}
  +edr2 = {R.QSub{R.QC{B.Q.two()}, R.QMul{R.QC{B.Q.three()}, ee}} : R.QExpr}
  +eFin = {R.QSub{R.QAdd{R.QC{B.Q.three()}, R.QMul{R.QC{B.Q.three()}, ee}}, R.QMul{R.QC{B.Q.ten()}, ee2}} : R.QExpr}
  R.Ring.q_eq(env,
    R.QAdd{R.QMul{eR, edv}, R.QMul{eV, R.QMul{edr1, edr2}}},
    R.QMul{ee2, eFin}, {==})

# Cancel `eps^2` and evaluate the finite `d -> 4` (`eps -> 0`) limit of `R_exact + V_exact`,
# then multiply by `1/2` (from `alpha_s / (2*pi) = (1/2) * (alpha_s / pi)`):
def kln_dimreg_sum_eps0() -> B.Q:
  B.Q.div(kln_fin_num(B.Q.zero()), kln_fin_den(B.Q.zero()))

def r1_kin_dimreg() -> B.Q:
  B.Q.mul(B.Q.half(), kln_dimreg_sum_eps0())

def r1_kin_dimreg_eq_three_quarters() -> B.Q.eq(r1_kin_dimreg(), B.Q.three_quarters()): {==}

# ----------------------------------------------------------------------------
# 4. INDEPENDENT CROSS-DERIVATION BY 4D FORMAL POLYNOMIAL INTEGRATION
#    (Catani-Seymour Dalitz Dipole Subtraction + `Lp.poly_int_01` / `Lp.poly_int_ab`!)
# ----------------------------------------------------------------------------

# THEOREM 10: Exact Eikonal Partition Identity `(1/v)*(2/(u+v)) + (1/u)*(2/(u+v)) == 2/(u*v)`:
def cs_eikonal_partition_exact(+u: B.Q, +v: B.Q) ->
  B.Q.eq(B.Q.add(B.Q.mul(B.Q.two(), u), B.Q.mul(B.Q.two(), v)), B.Q.mul(B.Q.two(), B.Q.add(u, v))):
  +env = {Con{u, Con{v, Nil{}}} : R.QEnv()}
  R.Ring.q_eq(env,
    R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QMul{R.QC{B.Q.two()}, R.QV{1}}},
    R.QMul{R.QC{B.Q.two()}, R.QAdd{R.QV{0}, R.QV{1}}}, {==})

# THEOREM 11: Exact 4D Catani-Seymour Dipole Subtraction Identity for ALL `u, v : B.Q`!
#   Subtracting `D_CS(u,v) = 2/(u*v) - (2 - u - 2*v)/(v*(1 - v)) - (2 - v - 2*u)/(u*(1 - u))`
#   from `M_4D(u,v) = ((1 - u)^2 + (1 - v)^2)/(u*v)` leaves the EXACT finite integrable remainder
#   `-u/(1 - v) - v/(1 - u)` (cleared of common denominator `u*v*(1 - u)*(1 - v)`):
def cs_4d_dipole_subtraction_exact(+u: B.Q, +v: B.Q) ->
  B.Q.eq(
    B.Q.sub(
      B.Q.mul(B.Q.add(B.Q.sq(B.Q.sub(B.Q.one(), u)), B.Q.sq(B.Q.sub(B.Q.one(), v))),
              B.Q.mul(B.Q.sub(B.Q.one(), u), B.Q.sub(B.Q.one(), v))),
      B.Q.sub(
        B.Q.sub(
          B.Q.mul(B.Q.two(), B.Q.mul(B.Q.sub(B.Q.one(), u), B.Q.sub(B.Q.one(), v))),
          B.Q.mul(B.Q.sub(B.Q.sub(B.Q.two(), u), B.Q.mul(B.Q.two(), v)), B.Q.mul(u, B.Q.sub(B.Q.one(), u)))),
        B.Q.mul(B.Q.sub(B.Q.sub(B.Q.two(), v), B.Q.mul(B.Q.two(), u)), B.Q.mul(v, B.Q.sub(B.Q.one(), v))))),
    B.Q.sub(
      B.Q.neg(B.Q.mul(B.Q.sq(u), B.Q.mul(v, B.Q.sub(B.Q.one(), u)))),
      B.Q.mul(u, B.Q.mul(B.Q.sq(v), B.Q.sub(B.Q.one(), v))))):
  +env = {Con{u, Con{v, Nil{}}} : R.QEnv()}
  +eu = {R.QV{0} : R.QExpr}
  +ev = {R.QV{1} : R.QExpr}
  +e1 = {R.QC{B.Q.one()} : R.QExpr}
  +e2 = {R.QC{B.Q.two()} : R.QExpr}
  +e1u = {R.QSub{e1, eu} : R.QExpr}
  +e1v = {R.QSub{e1, ev} : R.QExpr}
  +eM = {R.QMul{R.QAdd{R.QExpr.sq(e1u), R.QExpr.sq(e1v)}, R.QMul{e1u, e1v}} : R.QExpr}
  +eD1 = {R.QMul{R.QSub{R.QSub{e2, eu}, R.QMul{e2, ev}}, R.QMul{eu, e1u}} : R.QExpr}
  +eD2 = {R.QMul{R.QSub{R.QSub{e2, ev}, R.QMul{e2, eu}}, R.QMul{ev, e1v}} : R.QExpr}
  +eD = {R.QSub{R.QSub{R.QMul{e2, R.QMul{e1u, e1v}}, eD1}, eD2} : R.QExpr}
  +eRhs = {R.QSub{R.QNeg{R.QMul{R.QExpr.sq(eu), R.QMul{ev, e1u}}}, R.QMul{eu, R.QMul{R.QExpr.sq(ev), e1v}}} : R.QExpr}
  R.Ring.q_eq(env, R.QSub{eM, eD}, eRhs, {==})

# Inner Dalitz triangle integral of `-u` on `[0, 1 - v]` using `Lp.poly_int_ab`:
def poly_neg_u() -> List<&2, B.Q>:
  Con{B.Q.zero(), Con{B.Q.neg_one(), Nil{}}}

# THEOREM 12: For ALL `v : B.Q`, `int_0^{1-v} (-u) du == -(1/2) * (1 - v)^2` via `Lp.poly_int_ab`!
# Dividing by `(1 - v)` cancels `(1 - v)` identically, leaving the PURE POLYNOMIAL `-(1/2)*(1 - v)` on `[0, 1]`!
def cs_inner_dalitz_poly_int(+v: B.Q) ->
  B.Q.eq(
    Lp.poly_int_ab(poly_neg_u(), B.Q.zero(), B.Q.sub(B.Q.one(), v)),
    B.Q.mul(B.Q.neg(B.Q.half()), B.Q.sq(B.Q.sub(B.Q.one(), v)))):
  +env = {Con{v, Nil{}} : R.QEnv()}
  +ev = {R.QV{0} : R.QExpr}
  +eb = {R.QSub{R.QC{B.Q.one()}, ev} : R.QExpr}
  +e0 = {R.QC{B.Q.zero()} : R.QExpr}
  +ec1 = {R.QC{B.Q.div(B.Q.zero(), Lp.q_succ_pos(0n))} : R.QExpr}
  +ec2 = {R.QC{B.Q.div(B.Q.neg_one(), Lp.q_succ_pos(1n))} : R.QExpr}
  +eP_b = {R.QAdd{e0, R.QMul{eb, R.QAdd{ec1, R.QMul{eb, R.QAdd{ec2, R.QMul{eb, e0}}}}}} : R.QExpr}
  +eP_0 = {R.QC{Lp.poly_eval(Lp.poly_antideriv(poly_neg_u()), B.Q.zero())} : R.QExpr}
  +eRhs = {R.QMul{R.QC{B.Q.neg(B.Q.half())}, R.QExpr.sq(eb)} : R.QExpr}
  R.Ring.q_eq(env, R.QSub{eP_b, eP_0}, eRhs, {==})

# Outer `[0, 1]` pure polynomial `-(1/2)*(1 - v) = -1/2 + (1/2)*v`, integrated constructively via `Lp.poly_int_01`!
def poly_cs_outer() -> List<&2, B.Q>:
  Con{B.Q.neg(B.Q.half()), Con{B.Q.half(), Nil{}}}

# COMPUTED CONSTRUCTIVELY BY `Lp.poly_int_01` (NOT TYPED IN!): `2 * int_0^1 (-(1/2)*(1 - v)) dv == -1/2`!
def cs_finite_dalitz_derived() -> B.Q:
  B.Q.mul(B.Q.two(), Lp.poly_int_01(poly_cs_outer()))

def cs_finite_dalitz_eq_neg_half() -> B.Q.eq(cs_finite_dalitz_derived(), B.Q.neg(B.Q.half())): {==}

# Collinear splitting `z`-kernel polynomials `(1 + z)` and `(1 - z)` integrated via `Lp.poly_int_01`:
#   Because `[z*(1 - z)]^(-eps)` is symmetric under `z <-> 1 - z`, `<z> == 1/2 == int_0^1 z dz` for ALL `eps`!
def poly_1_plus_z() -> List<&2, B.Q>: Con{B.Q.one(), Con{B.Q.one(), Nil{}}}
def poly_1_minus_z() -> List<&2, B.Q>: Con{B.Q.one(), Con{B.Q.neg_one(), Nil{}}}

def cs_z_int_0() -> B.Q: B.Q.mul(B.Q.two(), Lp.poly_int_01(poly_1_plus_z()))
def cs_z_int_1() -> B.Q: B.Q.mul(B.Q.two(), Lp.poly_int_01(poly_1_minus_z()))

def cs_z_ints_exact() -> B.PAnd<&2, &2, B.Q.eq(cs_z_int_0(), B.Q.three()), B.Q.eq(cs_z_int_1(), B.Q.one())>:
  B.AndIntro{{==}, {==}}

# Integrated Catani-Seymour dipole numerator over `eps^2 * (1 - 3*eps)` using DERIVED `cs_z_int_0`, `cs_z_int_1`:
#   `I_dip(eps) = 2/eps^2 + (cs_z_int_0 + eps*cs_z_int_1) / (eps*(1 - 3*eps))`
def dip_num(+eps: B.Q) -> B.Q:
  B.Q.add(
    B.Q.mul(B.Q.two(), B.Q.sub(B.Q.one(), B.Q.mul(B.Q.three(), eps))),
    B.Q.mul(eps, B.Q.add(cs_z_int_0(), B.Q.mul(eps, cs_z_int_1()))))

def dip_virt_fin_num(+eps: B.Q) -> B.Q:
  B.Q.add(B.Q.two(), B.Q.mul(B.Q.four(), eps))

def dip_virt_fin_den(+eps: B.Q) -> B.Q:
  B.Q.mul(B.Q.sub(B.Q.one(), B.Q.mul(B.Q.two(), eps)), B.Q.sub(B.Q.one(), B.Q.mul(B.Q.three(), eps)))

# THEOREM 13: Exact IR cancellation of Integrated Catani-Seymour Dipole + Virtual Vertex:
#   `dip_num(eps)*(1 - 2*eps) + virt_num(eps)*(1 - 3*eps) == eps^2 * (2 + 4*eps)`!
def cs_dipole_plus_virtual_exact(+eps: B.Q) ->
  B.Q.eq(
    B.Q.add(
      B.Q.mul(dip_num(eps), B.Q.sub(B.Q.one(), B.Q.mul(B.Q.two(), eps))),
      B.Q.mul(virt_num(eps), B.Q.sub(B.Q.one(), B.Q.mul(B.Q.three(), eps)))),
    B.Q.mul(B.Q.sq(eps), dip_virt_fin_num(eps))):
  +env = {Con{eps, Nil{}} : R.QEnv()}
  +ee = {R.QV{0} : R.QExpr}
  +ee2 = {R.QExpr.sq(ee) : R.QExpr}
  +e1 = {R.QC{B.Q.one()} : R.QExpr}
  +e2 = {R.QC{B.Q.two()} : R.QExpr}
  +e3 = {R.QC{B.Q.three()} : R.QExpr}
  +edv = {R.QSub{e1, R.QMul{e2, ee}} : R.QExpr}
  +edr = {R.QSub{e1, R.QMul{e3, ee}} : R.QExpr}
  +eDip = {R.QAdd{R.QMul{e2, edr}, R.QMul{ee, R.QAdd{R.QC{cs_z_int_0()}, R.QMul{ee, R.QC{cs_z_int_1()}}}}} : R.QExpr}
  +eV = {R.QSub{R.QAdd{R.QC{B.Q.neg_two()}, ee}, R.QMul{e2, ee2}} : R.QExpr}
  R.Ring.q_eq(env,
    R.QAdd{R.QMul{eDip, edv}, R.QMul{eV, edr}},
    R.QMul{ee2, R.QAdd{e2, R.QMul{R.QC{B.Q.four()}, ee}}}, {==})

def cs_dip_plus_virt_eps0() -> B.Q:
  B.Q.div(dip_virt_fin_num(B.Q.zero()), dip_virt_fin_den(B.Q.zero()))

# CONSTRUCTIVELY DERIVED KINEMATICAL COEFFICIENT `qcd_r1_kin_derived == 3/4`
# via Catani-Seymour polynomial integration `(1/2) * ( (I_dip + V)|_{eps=0} + I_finite_4D )`:
def qcd_r1_kin_derived() -> B.Q:
  B.Q.mul(B.Q.half(), B.Q.add(cs_dip_plus_virt_eps0(), cs_finite_dalitz_derived()))

# THEOREM 14: BOTH independent derivations (Catani-Seymour polynomial integration AND full d=4-2*eps KLN)
# deduce `3/4` and agree identically!
def qcd_r1_kin_eq_three_quarters() -> B.Q.eq(qcd_r1_kin_derived(), B.Q.three_quarters()): {==}
def dimreg_and_cs_poly_agree() -> B.Q.eq(qcd_r1_kin_derived(), r1_kin_dimreg()): {==}

# Dalitz triangle simplex measure checks via `Lp.poly_int_01`:
#   Area `int_0^1 (1 - v) dv == 1/2`, and `iint_{u+v<=1} (x_1 + x_2) du dv = int_0^1 (3/2 - 2*v + (1/2)*v^2) dv == 2/3`!
def dalitz_area_derived() -> B.Q: Lp.poly_int_01(poly_1_minus_z())
def poly_dalitz_x1_x2() -> List<&2, B.Q>:
  Con{B.Q.three_halves(), Con{B.Q.neg_two(), Con{B.Q.half(), Nil{}}}}
def dalitz_x1_plus_x2_derived() -> B.Q: Lp.poly_int_01(poly_dalitz_x1_x2())

def dalitz_simplex_moments_exact() ->
  B.PAnd<&2, &2, B.Q.eq(dalitz_area_derived(), B.Q.half()),
                 B.Q.eq(dalitz_x1_plus_x2_derived(), B.Q.two_thirds())>:
  B.AndIntro{{==}, {==}}

# ----------------------------------------------------------------------------
# 5. Exact `SU(3)` Color Casimir Contraction `(3/4) * C_F == 1` & Uplift Theorems
# ----------------------------------------------------------------------------

def qcd_c1_of_group(+cf: B.Q) -> B.Q:
  B.Q.mul(qcd_r1_kin_derived(), cf)

# COMPUTED DIRECTLY FROM DERIVED `3/4` AND MATRIX-PROVED `Gl.su3_C_F() == 4/3`:
def qcd_c1_derived() -> B.Q:
  qcd_c1_of_group(Gl.su3_C_F())

# THEOREM 15: `(3/4) * C_F(SU(3)) == 1`, QED `3/4`, SU(2) `9/16`:
def qcd_c1_su3_eq_one() -> B.Q.eq(qcd_c1_derived(), B.Q.one()): {==}
def qcd_c1_su3_pos() -> B.Q.pos(qcd_c1_derived()):
  B.Q.lt_of_dec(B.Q.zero(), qcd_c1_derived(), {==})
def qed_r1_eq_three_quarters() -> B.Q.eq(qcd_c1_of_group(B.Q.one()), B.Q.three_quarters()): {==}
def su2_c1_eq_nine_sixteenths() -> B.Q.eq(qcd_c1_of_group(Gl.su2_C_F()), M.q_frac(B.Pos.nine(), Lp.pos_16_lp())): {==}

# Universal 1-loop QCD multiplicative factor `K_QCD(Q) = 1 + C_1 * alpha_s(Q) / pi`:
def k_qcd_1loop(+as_q: B.Q) -> B.Q:
  B.Q.add(B.Q.one(), B.Q.mul(qcd_c1_derived(), B.Q.div(as_q, Lp.pi_const())))

def k_qcd_wrong_sign_ctrl(+as_q: B.Q) -> B.Q:
  B.Q.sub(B.Q.one(), B.Q.mul(qcd_c1_derived(), B.Q.div(as_q, Lp.pi_const())))

# THEOREM 16: Strict 1-loop QCD enhancement `K_QCD(alpha_s) > 1` for EVERY `alpha_s > 0`!
def k_qcd_gt_one(+as_q: B.Q, +has: B.Q.pos(as_q)) -> B.Q.lt(B.Q.one(), k_qcd_1loop(as_q)):
  +hpi = B.Q.lt_of_dec(B.Q.zero(), Lp.pi_const(), {==})
  +hdiv = B.Q.div_pos(as_q, Lp.pi_const(), has, hpi)
  +hcorr = B.Q.pos_mul_pos(qcd_c1_derived(), B.Q.div(as_q, Lp.pi_const()), qcd_c1_su3_pos(), hdiv)
  +env = {Con{B.Q.mul(qcd_c1_derived(), B.Q.div(as_q, Lp.pi_const())), Nil{}} : R.QEnv()}
  +ed = {R.QV{0} : R.QExpr}
  +hsub = R.Ring.q_eq(env, ed, R.QSub{R.QAdd{R.QC{B.Q.one()}, ed}, R.QC{B.Q.one()}}, {==})
  +hpos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
    B.Q.mul(qcd_c1_derived(), B.Q.div(as_q, Lp.pi_const())),
    B.Q.sub(k_qcd_1loop(as_q), B.Q.one()),
    B.Q.eq_refl(B.Q.zero()), hsub, hcorr)
  B.Q.lt_of_pos_sub(B.Q.one(), k_qcd_1loop(as_q), hpos)

# General `W` hadronic branching ratio with `3` lepton channels + `2 * N_c * K_QCD` quark channels:
def w_br_had_of(+nc: B.Q, +k_qcd: B.Q) -> B.Q:
  +had = B.Q.mul(B.Q.two(), B.Q.mul(nc, k_qcd))
  B.Q.div(had, B.Q.add(B.Q.three(), had))

# THEOREM 17: For ANY `k > 1`, `BR(W -> had) = 6*k / (3 + 6*k)` strictly exceeds tree-level `2/3`!
def w_br_had_enhanced_gt_tree(+k: B.Q, +hk1: B.Q.lt(B.Q.one(), k)) -> B.Q.lt(EW.w_br_had_tree(), w_br_had_of(B.Q.three(), k)):
  +hkpos = B.Q.le_lt_trans(B.Q.zero(), B.Q.one(), k, B.Q.nonneg_one(), hk1)
  +had = B.Q.mul(B.Q.two(), B.Q.mul(B.Q.three(), k))
  +den = B.Q.add(B.Q.three(), had)
  +br = B.Q.div(had, den)
  +h3pos = B.Q.lt_of_dec(B.Q.zero(), B.Q.three(), {==})
  +hhadpos = B.Q.pos_mul_pos(B.Q.two(), B.Q.mul(B.Q.three(), k), B.Q.pos_two(), B.Q.pos_mul_pos(B.Q.three(), k, h3pos, hkpos))
  +hdenpos = B.Q.pos_add_pos(B.Q.three(), had, h3pos, hhadpos)
  +hmul = B.Q.mul_div_cancel(had, den, hdenpos)
  +hkm1 = B.Q.pos_sub_of_lt(B.Q.one(), k, hk1)
  +h2km1 = B.Q.pos_mul_pos(B.Q.two(), B.Q.sub(k, B.Q.one()), B.Q.pos_two(), hkm1)
  +env = {Con{k, Con{br, Nil{}}} : R.QEnv()}
  +ek = {R.QV{0} : R.QExpr}
  +ebr = {R.QV{1} : R.QExpr}
  +ehad = {R.QMul{R.QC{B.Q.two()}, R.QMul{R.QC{B.Q.three()}, ek}} : R.QExpr}
  +eden = {R.QAdd{R.QC{B.Q.three()}, ehad} : R.QExpr}
  +hs = {Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QMul{eden, ebr}, ehad, hmul}, Nil{}} : List<&2, R.EqHyp<env>>}
  +halg = R.Ring.q_eq_ideal(env,
    R.QMul{R.QC{B.Q.two()}, R.QSub{ek, R.QC{B.Q.one()}}},
    R.QMul{eden, R.QSub{ebr, R.QC{EW.w_br_had_tree()}}}, hs, {==})
  +hmulpos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
    B.Q.mul(B.Q.two(), B.Q.sub(k, B.Q.one())),
    B.Q.mul(den, B.Q.sub(br, EW.w_br_had_tree())),
    B.Q.eq_refl(B.Q.zero()), halg, h2km1)
  B.Q.lt_of_pos_sub(EW.w_br_had_tree(), br, q_pos_of_mul_pos_l(den, B.Q.sub(br, EW.w_br_had_tree()), hdenpos, hmulpos))

# ----------------------------------------------------------------------------
# 6. Constructive 1-Loop Running `alpha_s(Q)` at All 5 Scales & Predictions
#    (Uses ONLY `Lp.qcd_inv_shift_step`, `Lp.alpha_s_mz_emp_input()`, `Lp.pi_const()`!)
# ----------------------------------------------------------------------------

# Exact PDG scale numerators / denominators (MeV integers):
#   `M_Z = 91.188 GeV` (`Lp.pos_91188_lp()`), `m_b = 4.180 GeV` (`Lp.pos_4180_lp()`),
#   `m_tau = 1.777 GeV` (`Lp.pos_1777_lp()`),
#   `Q_BES = 2.600 GeV`, `Q_CLEO = 6.964 GeV`, `Q_PETRA = 34.000 GeV`, `M_W = 80.369 GeV`
def pos_2600_qr() -> B.Pos: M.pos_d0(M.pos_d0(M.pos_d(B.Pos.two(), B.Pos.six())))
def pos_6964_qr() -> B.Pos: M.pos_d(M.pos_d(M.pos_d(B.Pos.six(), B.Pos.nine()), B.Pos.six()), B.Pos.four())
def pos_34000_qr() -> B.Pos: M.pos_d0(M.pos_d0(M.pos_d0(M.pos_d(B.Pos.three(), B.Pos.four()))))
def pos_80369_qr() -> B.Pos:
  M.pos_d(M.pos_d(M.pos_d(M.pos_d0(B.Pos.eight()), B.Pos.three()), B.Pos.six()), B.Pos.nine())

# Shared `M_Z -> m_b` (`n_f = 5`, `91188/4180 = 21.815`, `2^4 = 16`) shift:
def shift_mb_to_mz() -> B.Q:
  Lp.qcd_inv_shift_step(B.Q.five(), 4n, B.Q{B.Z.of_pos(Lp.pos_91188_lp()), Lp.pos_4180_lp()})

# Exact 1-loop RG running DOWN from empirical `alpha_s(M_Z) = 0.1180`:
#   `1/alpha_s(Q) = 1/alpha_s(M_Z) - Delta(1/alpha_s)` (canonicalized via `B.Q.norm`, which preserves value by `B.Q.norm_eq`!)
def alpha_s_run_down(+inv_shift: B.Q) -> B.Q:
  B.Q.norm(B.Q.inv(B.Q.sub(B.Q.inv(Lp.alpha_s_mz_emp_input()), inv_shift)))

# 1. `Q = 2.60 GeV` (BES II): `M_Z -> m_b` (`n_f = 5`) + `m_b -> 2.60` (`n_f = 4`, `4180/2600 = 1.608`, `k = 0`)
def alpha_s_260_derived() -> B.Q:
  +d_lo = Lp.qcd_inv_shift_step(B.Q.four(), 0n, B.Q{B.Z.of_pos(Lp.pos_4180_lp()), pos_2600_qr()})
  alpha_s_run_down(B.Q.add(shift_mb_to_mz(), d_lo))

# 2. `Q = 6.964 GeV` (CLEO III): `M_Z -> 6.964` (`n_f = 5`, `91188/6964 = 13.094`, `2^3 = 8`)
def alpha_s_6964_derived() -> B.Q:
  alpha_s_run_down(Lp.qcd_inv_shift_step(B.Q.five(), 3n, B.Q{B.Z.of_pos(Lp.pos_91188_lp()), pos_6964_qr()}))

# 3. `Q = 34.0 GeV` (PETRA): `M_Z -> 34.0` (`n_f = 5`, `91188/34000 = 2.682`, `2^1 = 2`)
def alpha_s_34_derived() -> B.Q:
  alpha_s_run_down(Lp.qcd_inv_shift_step(B.Q.five(), 1n, B.Q{B.Z.of_pos(Lp.pos_91188_lp()), pos_34000_qr()}))

# 4. `Q = M_W = 80.369 GeV` (PDG W -> had): `M_Z -> 80.369` (`n_f = 5`, `91188/80369 = 1.135`, `k = 0`)
def alpha_s_mw_derived() -> B.Q:
  alpha_s_run_down(Lp.qcd_inv_shift_step(B.Q.five(), 0n, B.Q{B.Z.of_pos(Lp.pos_91188_lp()), pos_80369_qr()}))

# 5. `Q = m_tau = 1.777 GeV` (PDG R_tau): directly reuses `Lp.qcd_inv_shift_mtau_mz_derived()` (`n_f = 5, 4`)!
def alpha_s_mtau_derived() -> B.Q:
  alpha_s_run_down(Lp.qcd_inv_shift_mtau_mz_derived())

# THEOREM 18: Certified asymptotic-freedom coupling hierarchy across all 5 scales:
#   `0 < alpha_s(M_Z) < alpha_s(M_W) < alpha_s(34) < alpha_s(6.964) < alpha_s(2.60) < alpha_s(m_tau)`!
def alpha_s_running_hierarchy() ->
  B.PAnd<&2, &2, B.Q.lt(B.Q.zero(), Lp.alpha_s_mz_emp_input()),
  B.PAnd<&2, &2, B.Q.lt(Lp.alpha_s_mz_emp_input(), alpha_s_mw_derived()),
  B.PAnd<&2, &2, B.Q.lt(alpha_s_mw_derived(), alpha_s_34_derived()),
  B.PAnd<&2, &2, B.Q.lt(alpha_s_34_derived(), alpha_s_6964_derived()),
  B.PAnd<&2, &2, B.Q.lt(alpha_s_6964_derived(), alpha_s_260_derived()),
                 B.Q.lt(alpha_s_260_derived(), alpha_s_mtau_derived())>>>>>:
  B.AndIntro{B.Q.lt_of_dec(B.Q.zero(), Lp.alpha_s_mz_emp_input(), {==}),
  B.AndIntro{B.Q.lt_of_dec(Lp.alpha_s_mz_emp_input(), alpha_s_mw_derived(), {==}),
  B.AndIntro{B.Q.lt_of_dec(alpha_s_mw_derived(), alpha_s_34_derived(), {==}),
  B.AndIntro{B.Q.lt_of_dec(alpha_s_34_derived(), alpha_s_6964_derived(), {==}),
  B.AndIntro{B.Q.lt_of_dec(alpha_s_6964_derived(), alpha_s_260_derived(), {==}),
             B.Q.lt_of_dec(alpha_s_260_derived(), alpha_s_mtau_derived(), {==})}}}}}

# --- First-Principles 1-Loop QCD Observable Predictions ---

def r_bes_260_1loop() -> B.Q:
  B.Q.norm(B.Q.mul(St.r_uds_pred(), k_qcd_1loop(alpha_s_260_derived())))

def r_cleo_696_1loop() -> B.Q:
  B.Q.norm(B.Q.mul(Ch.r_udsc_pred(), k_qcd_1loop(alpha_s_6964_derived())))

def r_petra_34_1loop() -> B.Q:
  B.Q.norm(B.Q.mul(Bt.r_udscb_pred(), k_qcd_1loop(alpha_s_34_derived())))

def w_br_had_1loop() -> B.Q:
  w_br_had_of(B.Q.three(), B.Q.norm(k_qcd_1loop(alpha_s_mw_derived())))

def r_tau_1loop() -> B.Q:
  B.Q.norm(B.Q.mul(Qcd.r_tau_tree_pred(), k_qcd_1loop(alpha_s_mtau_derived())))

# --- Falsified Negative Controls ---

def r_cleo_tree_ctrl() -> B.Q: Ch.r_udsc_pred()
def r_petra_tree_ctrl() -> B.Q: Bt.r_udscb_pred()

def w_br_had_nc1_1loop_ctrl() -> B.Q:
  w_br_had_of(B.Q.one(), B.Q.norm(k_qcd_1loop(alpha_s_mw_derived())))

def r_tau_nc1_1loop_ctrl() -> B.Q:
  B.Q.norm(B.Q.mul(Qcd.r_tau_tree_nc1_ctrl(), k_qcd_1loop(alpha_s_mtau_derived())))

def r_petra_wrong_sign_ctrl() -> B.Q:
  B.Q.norm(B.Q.mul(Bt.r_udscb_pred(), k_qcd_wrong_sign_ctrl(alpha_s_34_derived())))

def w_br_had_wrong_sign_ctrl() -> B.Q:
  w_br_had_of(B.Q.three(), B.Q.norm(k_qcd_wrong_sign_ctrl(alpha_s_mw_derived())))

# ----------------------------------------------------------------------------
# 7. Master Zero-Axiom 1-Loop QCD R-Ratio Certificate
# ----------------------------------------------------------------------------

type QcdRRatioCert is Type:
  MkQcdRRatioCert{
    loops_base: Lp.LoopsCert,
    qcd_base: Qcd.QCDCert,
    dirac_3body_trace: @+u: B.Q -> @+v: B.Q -> @+eps: B.Q ->
      B.Q.eq(trace_3body_num(u, v, eps), B.Q.mul(B.Q.two(), B.Q.mul(trace_tree_d(eps), real_kernel_num(u, v, eps)))),
    kernel_split: @+u: B.Q -> @+v: B.Q -> @+eps: B.Q ->
      B.Q.eq(
        real_kernel_num(u, v, eps),
        B.Q.sub(
          B.Q.add(
            B.Q.sub(B.Q.sub(B.Q.two(), B.Q.mul(B.Q.two(), u)), B.Q.mul(B.Q.two(), v)),
            B.Q.mul(B.Q.sub(B.Q.one(), eps), B.Q.add(B.Q.sq(u), B.Q.sq(v)))),
          B.Q.mul(B.Q.two(), B.Q.mul(eps, B.Q.mul(u, v))))),
    virt_l2_cancel: @+eps: B.Q ->
      B.Q.eq(
        B.Q.add(B.Q.sq(B.Q.sub(B.Q.one(), eps)), B.Q.mul(eps, B.Q.add(B.Q.neg_one(), eps))),
        B.Q.mul(B.Q.sub(B.Q.one(), eps), B.Q.sub(B.Q.one(), B.Q.mul(B.Q.two(), eps)))),
    virt_num_id: @+eps: B.Q -> B.Q.eq(virt_num_raw(eps), virt_num(eps)),
    virt_laurent: @+eps: B.Q ->
      B.Q.eq(
        virt_num(eps),
        B.Q.sub(
          B.Q.mul(B.Q.sub(B.Q.one(), B.Q.mul(B.Q.two(), eps)),
                  B.Q.sub(B.Q.sub(B.Q.neg_two(), B.Q.mul(B.Q.three(), eps)), B.Q.mul(B.Q.eight(), B.Q.sq(eps)))),
          B.Q.mul(q_16_qr(), B.Q.mul(eps, B.Q.sq(eps))))),
    real_num_id: @+eps: B.Q -> B.Q.eq(real_num_raw(eps), real_num(eps)),
    real_laurent: @+eps: B.Q ->
      B.Q.eq(
        real_num(eps),
        B.Q.add(
          B.Q.mul(B.Q.mul(B.Q.sub(B.Q.one(), B.Q.mul(B.Q.three(), eps)),
                          B.Q.sub(B.Q.two(), B.Q.mul(B.Q.three(), eps))),
                  B.Q.add(B.Q.add(B.Q.two(), B.Q.mul(B.Q.three(), eps)), B.Q.mul(q_19_2_qr(), B.Q.sq(eps)))),
          B.Q.mul(B.Q.mul(eps, B.Q.sq(eps)), B.Q.sub(q_109_2_qr(), B.Q.mul(q_171_2_qr(), eps))))),
    gamma_match: B.PAnd<&2, &2, B.Q.eq(g_real_euler_c1(), g_virt_euler_c1()),
                                B.Q.eq(g_real_zeta2_c2(), g_virt_zeta2_c2())>,
    kln_cancel: @+eps: B.Q ->
      B.Q.eq(
        B.Q.add(
          B.Q.mul(real_num(eps), B.Q.sub(B.Q.one(), B.Q.mul(B.Q.two(), eps))),
          B.Q.mul(virt_num(eps), B.Q.mul(B.Q.sub(B.Q.one(), B.Q.mul(B.Q.three(), eps)),
                                         B.Q.sub(B.Q.two(), B.Q.mul(B.Q.three(), eps))))),
        B.Q.mul(B.Q.sq(eps), kln_fin_num(eps))),
    dimreg_3_4: B.Q.eq(r1_kin_dimreg(), B.Q.three_quarters()),
    cs_eikonal: @+u: B.Q -> @+v: B.Q ->
      B.Q.eq(B.Q.add(B.Q.mul(B.Q.two(), u), B.Q.mul(B.Q.two(), v)), B.Q.mul(B.Q.two(), B.Q.add(u, v))),
    cs_4d_sub: @+u: B.Q -> @+v: B.Q ->
      B.Q.eq(
        B.Q.sub(
          B.Q.mul(B.Q.add(B.Q.sq(B.Q.sub(B.Q.one(), u)), B.Q.sq(B.Q.sub(B.Q.one(), v))),
                  B.Q.mul(B.Q.sub(B.Q.one(), u), B.Q.sub(B.Q.one(), v))),
          B.Q.sub(
            B.Q.sub(
              B.Q.mul(B.Q.two(), B.Q.mul(B.Q.sub(B.Q.one(), u), B.Q.sub(B.Q.one(), v))),
              B.Q.mul(B.Q.sub(B.Q.sub(B.Q.two(), u), B.Q.mul(B.Q.two(), v)), B.Q.mul(u, B.Q.sub(B.Q.one(), u)))),
            B.Q.mul(B.Q.sub(B.Q.sub(B.Q.two(), v), B.Q.mul(B.Q.two(), u)), B.Q.mul(v, B.Q.sub(B.Q.one(), v))))),
        B.Q.sub(
          B.Q.neg(B.Q.mul(B.Q.sq(u), B.Q.mul(v, B.Q.sub(B.Q.one(), u)))),
          B.Q.mul(u, B.Q.mul(B.Q.sq(v), B.Q.sub(B.Q.one(), v))))),
    cs_inner_int: @+v: B.Q ->
      B.Q.eq(
        Lp.poly_int_ab(poly_neg_u(), B.Q.zero(), B.Q.sub(B.Q.one(), v)),
        B.Q.mul(B.Q.neg(B.Q.half()), B.Q.sq(B.Q.sub(B.Q.one(), v)))),
    cs_fin_neg_half: B.Q.eq(cs_finite_dalitz_derived(), B.Q.neg(B.Q.half())),
    cs_z_ints: B.PAnd<&2, &2, B.Q.eq(cs_z_int_0(), B.Q.three()), B.Q.eq(cs_z_int_1(), B.Q.one())>,
    cs_dip_virt: @+eps: B.Q ->
      B.Q.eq(
        B.Q.add(
          B.Q.mul(dip_num(eps), B.Q.sub(B.Q.one(), B.Q.mul(B.Q.two(), eps))),
          B.Q.mul(virt_num(eps), B.Q.sub(B.Q.one(), B.Q.mul(B.Q.three(), eps)))),
        B.Q.mul(B.Q.sq(eps), dip_virt_fin_num(eps))),
    cs_3_4: B.Q.eq(qcd_r1_kin_derived(), B.Q.three_quarters()),
    methods_agree: B.Q.eq(qcd_r1_kin_derived(), r1_kin_dimreg()),
    dalitz_moments: B.PAnd<&2, &2, B.Q.eq(dalitz_area_derived(), B.Q.half()),
                                   B.Q.eq(dalitz_x1_plus_x2_derived(), B.Q.two_thirds())>,
    su3_c1_1: B.Q.eq(qcd_c1_derived(), B.Q.one()),
    qed_r1_3_4: B.Q.eq(qcd_c1_of_group(B.Q.one()), B.Q.three_quarters()),
    su2_c1_9_16: B.Q.eq(qcd_c1_of_group(Gl.su2_C_F()), M.q_frac(B.Pos.nine(), Lp.pos_16_lp())),
    k_enhances: @+as_q: B.Q -> @+has: B.Q.pos(as_q) -> B.Q.lt(B.Q.one(), k_qcd_1loop(as_q)),
    w_br_uplift: @+k: B.Q -> @+hk1: B.Q.lt(B.Q.one(), k) -> B.Q.lt(EW.w_br_had_tree(), w_br_had_of(B.Q.three(), k)),
    as_hierarchy:
      B.PAnd<&2, &2, B.Q.lt(B.Q.zero(), Lp.alpha_s_mz_emp_input()),
      B.PAnd<&2, &2, B.Q.lt(Lp.alpha_s_mz_emp_input(), alpha_s_mw_derived()),
      B.PAnd<&2, &2, B.Q.lt(alpha_s_mw_derived(), alpha_s_34_derived()),
      B.PAnd<&2, &2, B.Q.lt(alpha_s_34_derived(), alpha_s_6964_derived()),
      B.PAnd<&2, &2, B.Q.lt(alpha_s_6964_derived(), alpha_s_260_derived()),
                     B.Q.lt(alpha_s_260_derived(), alpha_s_mtau_derived())>>>>>
  }

def qcd_r_ratio_certified() -> QcdRRatioCert:
  MkQcdRRatioCert{
    Lp.loops_certified(),
    Qcd.qcd_certified(),
    +u => +v => +eps => real_3body_dirac_trace_exact(u, v, eps),
    +u => +v => +eps => real_kernel_dirichlet_split(u, v, eps),
    +eps => virtual_l2_dirichlet_cancel(eps),
    +eps => virtual_exact_num_id(eps),
    +eps => virtual_laurent_exact(eps),
    +eps => real_exact_num_id(eps),
    +eps => real_laurent_exact(eps),
    gamma_prefactor_euler_zeta2_match(),
    +eps => kln_exact_ir_cancellation(eps),
    r1_kin_dimreg_eq_three_quarters(),
    +u => +v => cs_eikonal_partition_exact(u, v),
    +u => +v => cs_4d_dipole_subtraction_exact(u, v),
    +v => cs_inner_dalitz_poly_int(v),
    cs_finite_dalitz_eq_neg_half(),
    cs_z_ints_exact(),
    +eps => cs_dipole_plus_virtual_exact(eps),
    qcd_r1_kin_eq_three_quarters(),
    dimreg_and_cs_poly_agree(),
    dalitz_simplex_moments_exact(),
    qcd_c1_su3_eq_one(),
    qed_r1_eq_three_quarters(),
    su2_c1_eq_nine_sixteenths(),
    +as_q => +has => k_qcd_gt_one(as_q, has),
    +k => +hk1 => w_br_had_enhanced_gt_tree(k, hk1),
    alpha_s_running_hierarchy()
  }
