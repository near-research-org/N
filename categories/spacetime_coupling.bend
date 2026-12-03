import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./mitosis.bend as M
import ./scales.bend as Sc

# ============================================================================
# Theory of N (`ToN`) - Category Island: Three Dynamical Space-Time Coupling
# Laws (`categories/spacetime_coupling.bend`)
#
# Built directly on `Base`, `rationals.bend`, `polynomials.bend`,
# `mitosis.bend`, and `scales.bend` in 100% pure constructive Bend 2:
# ZERO axioms, ZERO Classical, ZERO `?TODO`, ZERO `@unsafe`, mandatory
# termination.
#
# Proves the Three Dynamical Space-Time Coupling Laws bridging Hurwitz time
# shells `T_p`, spatial cubic mitosis, and multi-scale renormalization towers:
#   1. Theorem 1 — Global Synchronous Clock Scale Invariance:
#      - `mitosis_scale_homogeneous`:
#          `unified(c*vA, c*vB) - mitosis(c*vA, c*vB, c*wCut, beta)
#             == c^3 * (unified(vA, vB) - mitosis(vA, vB, wCut, beta))`
#      - `global_clock_preserves_prime` & `global_clock_preserves_split`
#        (plus bidirectional `global_clock_reflects_prime` / `_split`):
#        ANY uniform clock scaling `c > 0` (e.g. `c = lambda(q)^2 > 0`) leaves
#        ALL spatial prime / composite structure strictly invariant!
#   2. Theorem 2 — Asynchronous Clock-Fusion Law (`T_p ⊗ T_q` on coupled
#      symmetric `d`-regular primes):
#      - `async_clock_reciprocity`: `(y * inv(x)) * (x * inv(y)) == 1`
#      - `async_mitosis_exact_boundary`: `beta_async` is the exact cubic
#        mitosis critical boundary for `(async_vA, async_vB, async_w)`
#      - `async_clock_fusion_exact_shift`:
#          `(d + g0) * (d*(x^2 + y^2) + 2*g0*x*y) - 2*(d*x + g0*y)*(d*y + g0*x)
#             == d * (d - g0) * (x - y)^2`
#      - Exact trichotomy of asynchronous clock desynchronization:
#          * Sub-critical (`g0 < d`, `x != y`) — `async_desync_catalyzes_fusion`:
#              `beta_async < beta_sync` STRICTLY!
#          * Critical (`g0 == d`) — `async_critical_locks_at_three`:
#              `beta_async == 3` IDENTICALLY for EVERY pair of clocks `(x, y)`!
#          * Super-critical (`d < g0`, `x != y`) — `async_desync_destabilizes_bridge`:
#              `beta_sync < beta_async` STRICTLY!
#      - Concrete `T7` (`3/7`) vs `T5` (`1/15`) witness on `K4 ⊗_1 K4`:
#          `beta_sync = 6`, `beta_async = 2343/571 < 5 < 6` by `{==}`!
#   3. Theorem 3 — Topological 2-Cell Core + Decaying Spin Bridge ->
#      Constructive Non-Constant `HasUniformContinuumGap` Tower:
#      - `topologicalCoreTower`: explicit non-constant `Sc.ScaleTower` with
#        `gap(k) = (4/3) + (1/3) * (r2_init * shell_prod(rates, k))`
#      - `topologicalCoreTower_strictly_dec`: `gap(1n+k) < gap(k)` strictly
#        when `r2_init > 0`, `rates(i) > 0`, and `rates(k) < 1`
#      - `topologicalCoreTower_has_continuum_gap`: constructive witness
#        `Sc.HasUniformContinuumGap` at `mu0 = 4/3 > 0`
#      - `topologicalCoreTower_forces_mitosis_prime`: every `beta >= 9/4`
#        maintains `beta * gap(k) >= 3` across ALL scales `k : Nat`, plus
#        concrete Hurwitz `T3` shell core tower instance (`rate = 1/9 <= 1/2`).
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Exact Rational Constants & Algebraic Helpers
# ----------------------------------------------------------------------------

def qSix() -> B.Q: B.Q.of_pos(B.Pos.six())
def qThird() -> B.Q: B.Q{B.Z.one(), B.Pos.three()}
def qNinth() -> B.Q: B.Q{B.Z.one(), B.Pos.nine()}
def qFourThirds() -> B.Q: B.Q{B.Z.of_pos(B.Pos.four()), B.Pos.three()}
def qFourThirdsPos() -> B.PosQ: B.PosQ{B.Pos.four(), B.Pos.three()}
def qNineFourths() -> B.Q: B.Q{B.Z.of_pos(B.Pos.nine()), B.Pos.four()}
def qThreeHalves() -> B.Q: B.Q{B.Z.of_pos(B.Pos.three()), B.Pos.two()}

# Canonical Hurwitz prime shell contraction magnitudes |lambda(T_p)|:
#   |lambda(T3)| = 1/3, |lambda(T5)| = 1/15, |lambda(T7)| = 3/7
def pThird() -> B.PosQ: B.PosQ.third()
def pFifteenth() -> B.PosQ: B.PosQ.fifteenth()
def pThreeSevenths() -> B.PosQ: B.PosQ{B.Pos.three(), B.Pos.seven()}

# Binary Pos literals for the exact T7 vs T5 witness fraction 2343 / 571:
#   2343 = 0b100100100111, 571 = 0b1000111011
def pos2343() -> B.Pos:
  B.PI{B.PI{B.PI{B.P0{B.P0{B.PI{B.P0{B.P0{B.PI{B.P0{B.P0{B.P1{}}}}}}}}}}}}

def pos571() -> B.Pos:
  B.PI{B.PI{B.P0{B.PI{B.PI{B.PI{B.P0{B.P0{B.P0{B.P1{}}}}}}}}}}

def q2343_571() -> B.Q:
  B.Q{B.Z.of_pos(pos2343()), pos571()}

def q_expr_cube(+e: R.QExpr) -> R.QExpr:
  R.QMul{e, R.QExpr.sq(e)}

def q_pos_cube(+c: B.Q, +hc: B.Q.pos(c)) -> B.Q.pos(M.q_cube(c)):
  B.Q.pos_mul_pos(c, B.Q.sq(c), hc, B.Q.pos_sq(c, hc))

def q_sq_sub_pos.go(+a: B.Q, +b: B.Q, hne: B.Not(B.Q.eq(a, b)),
  t: B.POr<&2, &2, B.Q.lt(a, b), B.POr<&2, &2, B.Q.eq(a, b), B.Q.lt(b, a)>>) ->
  B.Q.pos(B.Q.sq(B.Q.sub(a, b))):
  match t:
    case B.OrL{hlt}:
      +hp = B.Q.pos_sq(B.Q.sub(b, a), B.Q.pos_sub_of_lt(a, b, hlt))
      +heq = R.Ring.q_eq({Con{a, Con{b, Nil{}}} : R.QEnv()},
        R.QExpr.sq(R.QSub{R.QV{1}, R.QV{0}}),
        R.QExpr.sq(R.QSub{R.QV{0}, R.QV{1}}), {==})
      B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
        B.Q.sq(B.Q.sub(b, a)), B.Q.sq(B.Q.sub(a, b)),
        B.Q.eq_refl(B.Q.zero()), heq, hp)
    case B.OrR{B.OrL{heq}}:
      B.Empty.elim(B.Q.pos(B.Q.sq(B.Q.sub(a, b))), hne(heq))
    case B.OrR{B.OrR{hgt}}:
      B.Q.pos_sq(B.Q.sub(a, b), B.Q.pos_sub_of_lt(b, a, hgt))

def q_sq_sub_pos(+a: B.Q, +b: B.Q, hne: B.Not(B.Q.eq(a, b))) ->
  B.Q.pos(B.Q.sq(B.Q.sub(a, b))):
  q_sq_sub_pos.go(a, b, hne, B.Q.tri(a, b))

def q_sq_pos_of_ne_zero(+x: B.Q, hne: B.Not(B.Q.eq(x, B.Q.zero()))) ->
  B.Q.pos(B.Q.sq(x)):
  +hp = q_sq_sub_pos(x, B.Q.zero(), hne)
  +heq = R.Ring.q_eq({Con{x, Nil{}} : R.QEnv()},
    R.QExpr.sq(R.QSub{R.QV{0}, R.QC{B.Q.zero()}}),
    R.QExpr.sq(R.QV{0}), {==})
  B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
    B.Q.sq(B.Q.sub(x, B.Q.zero())), B.Q.sq(x),
    B.Q.eq_refl(B.Q.zero()), heq, hp)

# ----------------------------------------------------------------------------
# 1. THEOREM 1 — GLOBAL SYNCHRONOUS CLOCK SCALE INVARIANCE
# ----------------------------------------------------------------------------

# Cubic homogeneity of the mitosis objective under global clock scaling `c`:
#   `unified(c*vA, c*vB) - mitosis(c*vA, c*vB, c*wCut, beta)
#      == c^3 * (unified(vA, vB) - mitosis(vA, vB, wCut, beta))`
def mitosis_scale_homogeneous(+c: B.Q, +vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q) ->
  B.Q.eq(
    B.Q.sub(
      M.spatial_unified_cost(B.Q.mul(c, vA), B.Q.mul(c, vB)),
      M.spatial_mitosis_cost(B.Q.mul(c, vA), B.Q.mul(c, vB), B.Q.mul(c, wCut), beta)),
    B.Q.mul(
      M.q_cube(c),
      B.Q.sub(
        M.spatial_unified_cost(vA, vB),
        M.spatial_mitosis_cost(vA, vB, wCut, beta)))):
  +env = {Con{c, Con{vA, Con{vB, Con{wCut, Con{beta, Nil{}}}}}} : R.QEnv()}
  +ec = {R.QV{0} : R.QExpr}
  +ea = {R.QV{1} : R.QExpr}
  +eb = {R.QV{2} : R.QExpr}
  +ew = {R.QV{3} : R.QExpr}
  +ebeta = {R.QV{4} : R.QExpr}
  +eca = {R.QMul{ec, ea} : R.QExpr}
  +ecb = {R.QMul{ec, eb} : R.QExpr}
  +ecw = {R.QMul{ec, ew} : R.QExpr}
  +lhs = {R.QSub{
    q_expr_cube(R.QAdd{eca, ecb}),
    R.QAdd{R.QAdd{q_expr_cube(eca), q_expr_cube(ecb)},
           R.QMul{ebeta, R.QMul{R.QExpr.sq(R.QAdd{eca, ecb}), ecw}}}} : R.QExpr}
  +rhs = {R.QMul{
    q_expr_cube(ec),
    R.QSub{
      q_expr_cube(R.QAdd{ea, eb}),
      R.QAdd{R.QAdd{q_expr_cube(ea), q_expr_cube(eb)},
             R.QMul{ebeta, R.QMul{R.QExpr.sq(R.QAdd{ea, eb}), ew}}}}} : R.QExpr}
  R.Ring.q_eq(env, lhs, rhs, {==})

# Sign-flipped form: `mitosis_c - unified_c == c^3 * (mitosis - unified)`
def mitosis_scale_homogeneous_rev(+c: B.Q, +vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q) ->
  B.Q.eq(
    B.Q.sub(
      M.spatial_mitosis_cost(B.Q.mul(c, vA), B.Q.mul(c, vB), B.Q.mul(c, wCut), beta),
      M.spatial_unified_cost(B.Q.mul(c, vA), B.Q.mul(c, vB))),
    B.Q.mul(
      M.q_cube(c),
      B.Q.sub(
        M.spatial_mitosis_cost(vA, vB, wCut, beta),
        M.spatial_unified_cost(vA, vB)))):
  +uc = M.spatial_unified_cost(B.Q.mul(c, vA), B.Q.mul(c, vB))
  +mc = M.spatial_mitosis_cost(B.Q.mul(c, vA), B.Q.mul(c, vB), B.Q.mul(c, wCut), beta)
  +u = M.spatial_unified_cost(vA, vB)
  +m = M.spatial_mitosis_cost(vA, vB, wCut, beta)
  +c3 = M.q_cube(c)
  +env = {Con{uc, Con{mc, Con{u, Con{m, Con{c3, Nil{}}}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(env,
    R.QSub{R.QV{1}, R.QV{0}},
    R.QMul{R.QV{4}, R.QSub{R.QV{3}, R.QV{2}}},
    Con{R.EqHyp{R.QC{B.Q.neg_one()},
      R.QSub{R.QV{0}, R.QV{1}},
      R.QMul{R.QV{4}, R.QSub{R.QV{2}, R.QV{3}}},
      mitosis_scale_homogeneous(c, vA, vB, wCut, beta)}, Nil{}}, {==})

# Any positive global synchronous clock scaling `c > 0` preserves primality (`unified <= mitosis`):
def global_clock_preserves_prime(+c: B.Q, +vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q,
  hc: B.Q.pos(c),
  hprime: B.Q.le(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta))) ->
  B.Q.le(
    M.spatial_unified_cost(B.Q.mul(c, vA), B.Q.mul(c, vB)),
    M.spatial_mitosis_cost(B.Q.mul(c, vA), B.Q.mul(c, vB), B.Q.mul(c, wCut), beta)):
  +uc = M.spatial_unified_cost(B.Q.mul(c, vA), B.Q.mul(c, vB))
  +mc = M.spatial_mitosis_cost(B.Q.mul(c, vA), B.Q.mul(c, vB), B.Q.mul(c, wCut), beta)
  +u = M.spatial_unified_cost(vA, vB)
  +m = M.spatial_mitosis_cost(vA, vB, wCut, beta)
  +c3 = M.q_cube(c)
  +hc3_nn = B.Q.le_of_lt(B.Q.zero(), c3, q_pos_cube(c, hc))
  +hdiff = B.Q.nonneg_sub_of_le(u, m, hprime)
  +hprod = B.Q.mul_nonneg(c3, B.Q.sub(m, u), hc3_nn, hdiff)
  B.Q.le_of_nonneg_sub(uc, mc,
    B.Q.le_rw(B.Q.zero(), B.Q.zero(),
      B.Q.mul(c3, B.Q.sub(m, u)), B.Q.sub(mc, uc),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(mc, uc), B.Q.mul(c3, B.Q.sub(m, u)),
        mitosis_scale_homogeneous_rev(c, vA, vB, wCut, beta)), hprod))

# Any positive global synchronous clock scaling `c > 0` preserves splits (`mitosis < unified`):
def global_clock_preserves_split(+c: B.Q, +vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q,
  hc: B.Q.pos(c),
  hsplit: B.Q.lt(M.spatial_mitosis_cost(vA, vB, wCut, beta), M.spatial_unified_cost(vA, vB))) ->
  B.Q.lt(
    M.spatial_mitosis_cost(B.Q.mul(c, vA), B.Q.mul(c, vB), B.Q.mul(c, wCut), beta),
    M.spatial_unified_cost(B.Q.mul(c, vA), B.Q.mul(c, vB))):
  +uc = M.spatial_unified_cost(B.Q.mul(c, vA), B.Q.mul(c, vB))
  +mc = M.spatial_mitosis_cost(B.Q.mul(c, vA), B.Q.mul(c, vB), B.Q.mul(c, wCut), beta)
  +u = M.spatial_unified_cost(vA, vB)
  +m = M.spatial_mitosis_cost(vA, vB, wCut, beta)
  +c3 = M.q_cube(c)
  +hprod = B.Q.pos_mul_pos(c3, B.Q.sub(u, m), q_pos_cube(c, hc), B.Q.pos_sub_of_lt(m, u, hsplit))
  B.Q.lt_of_pos_sub(mc, uc,
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
      B.Q.mul(c3, B.Q.sub(u, m)), B.Q.sub(uc, mc),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(uc, mc), B.Q.mul(c3, B.Q.sub(u, m)),
        mitosis_scale_homogeneous(c, vA, vB, wCut, beta)), hprod))

# Converse reflection (full iff invariance for every `c > 0`):
def global_clock_reflects_prime(+c: B.Q, +vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q,
  hc: B.Q.pos(c),
  hprime_c: B.Q.le(
    M.spatial_unified_cost(B.Q.mul(c, vA), B.Q.mul(c, vB)),
    M.spatial_mitosis_cost(B.Q.mul(c, vA), B.Q.mul(c, vB), B.Q.mul(c, wCut), beta))) ->
  B.Q.le(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta)):
  +uc = M.spatial_unified_cost(B.Q.mul(c, vA), B.Q.mul(c, vB))
  +mc = M.spatial_mitosis_cost(B.Q.mul(c, vA), B.Q.mul(c, vB), B.Q.mul(c, wCut), beta)
  +u = M.spatial_unified_cost(vA, vB)
  +m = M.spatial_mitosis_cost(vA, vB, wCut, beta)
  +c3 = M.q_cube(c)
  +hnn = B.Q.le_rw(B.Q.zero(), B.Q.mul(c3, B.Q.zero()),
    B.Q.sub(mc, uc), B.Q.mul(c3, B.Q.sub(m, u)),
    B.Q.eq_sym(B.Q.mul(c3, B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(c3)),
    mitosis_scale_homogeneous_rev(c, vA, vB, wCut, beta),
    B.Q.nonneg_sub_of_le(uc, mc, hprime_c))
  B.Q.le_of_nonneg_sub(u, m,
    B.Q.le_mul_pos_cancel_left(c3, B.Q.zero(), B.Q.sub(m, u), q_pos_cube(c, hc), hnn))

def global_clock_reflects_split.go(+c: B.Q, +vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q,
  hc: B.Q.pos(c),
  hsplit_c: B.Q.lt(
    M.spatial_mitosis_cost(B.Q.mul(c, vA), B.Q.mul(c, vB), B.Q.mul(c, wCut), beta),
    M.spatial_unified_cost(B.Q.mul(c, vA), B.Q.mul(c, vB))),
  t: B.POr<&2, &2,
    B.Q.lt(M.spatial_mitosis_cost(vA, vB, wCut, beta), M.spatial_unified_cost(vA, vB)),
    B.POr<&2, &2,
      B.Q.eq(M.spatial_mitosis_cost(vA, vB, wCut, beta), M.spatial_unified_cost(vA, vB)),
      B.Q.lt(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta))>>) ->
  B.Q.lt(M.spatial_mitosis_cost(vA, vB, wCut, beta), M.spatial_unified_cost(vA, vB)):
  match t:
    case B.OrL{hlt}:
      hlt
    case B.OrR{B.OrL{heq}}:
      +uc = M.spatial_unified_cost(B.Q.mul(c, vA), B.Q.mul(c, vB))
      +mc = M.spatial_mitosis_cost(B.Q.mul(c, vA), B.Q.mul(c, vB), B.Q.mul(c, wCut), beta)
      +u = M.spatial_unified_cost(vA, vB)
      +m = M.spatial_mitosis_cost(vA, vB, wCut, beta)
      +hp = global_clock_preserves_prime(c, vA, vB, wCut, beta, hc,
        B.Q.le_of_eq(u, m, B.Q.eq_sym(m, u, heq)))
      B.Empty.elim(B.Q.lt(m, u), B.Q.lt_not_le(mc, uc, hsplit_c, hp))
    case B.OrR{B.OrR{hgt}}:
      +uc = M.spatial_unified_cost(B.Q.mul(c, vA), B.Q.mul(c, vB))
      +mc = M.spatial_mitosis_cost(B.Q.mul(c, vA), B.Q.mul(c, vB), B.Q.mul(c, wCut), beta)
      +u = M.spatial_unified_cost(vA, vB)
      +m = M.spatial_mitosis_cost(vA, vB, wCut, beta)
      +hp = global_clock_preserves_prime(c, vA, vB, wCut, beta, hc, B.Q.le_of_lt(u, m, hgt))
      B.Empty.elim(B.Q.lt(m, u), B.Q.lt_not_le(mc, uc, hsplit_c, hp))

def global_clock_reflects_split(+c: B.Q, +vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q,
  hc: B.Q.pos(c),
  hsplit_c: B.Q.lt(
    M.spatial_mitosis_cost(B.Q.mul(c, vA), B.Q.mul(c, vB), B.Q.mul(c, wCut), beta),
    M.spatial_unified_cost(B.Q.mul(c, vA), B.Q.mul(c, vB)))) ->
  B.Q.lt(M.spatial_mitosis_cost(vA, vB, wCut, beta), M.spatial_unified_cost(vA, vB)):
  global_clock_reflects_split.go(c, vA, vB, wCut, beta, hc, hsplit_c,
    B.Q.tri(M.spatial_mitosis_cost(vA, vB, wCut, beta), M.spatial_unified_cost(vA, vB)))

# Direct specialization to any nonzero Hurwitz shell eigenvalue squared `c = lam^2 > 0`:
def synchronous_shell_sq_preserves_prime(+lam: B.Q, +vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q,
  hne: B.Not(B.Q.eq(lam, B.Q.zero())),
  hprime: B.Q.le(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta))) ->
  B.Q.le(
    M.spatial_unified_cost(B.Q.mul(B.Q.sq(lam), vA), B.Q.mul(B.Q.sq(lam), vB)),
    M.spatial_mitosis_cost(B.Q.mul(B.Q.sq(lam), vA), B.Q.mul(B.Q.sq(lam), vB), B.Q.mul(B.Q.sq(lam), wCut), beta)):
  global_clock_preserves_prime(B.Q.sq(lam), vA, vB, wCut, beta, q_sq_pos_of_ne_zero(lam, hne), hprime)

# ----------------------------------------------------------------------------
# 2. THEOREM 2 — ASYNCHRONOUS CLOCK-FUSION LAW (`T_p ⊗ T_q`)
# ----------------------------------------------------------------------------

# Coupled symmetric `d`-regular primes under distinct clock contraction
# magnitudes `x = |lambda_A|`, `y = |lambda_B|` and base bridge weight `g0`:
def async_vA(+d: B.PosQ, +g0: B.PosQ, +x: B.PosQ, +y: B.PosQ) -> B.Q:
  +qd = B.Q.of_posq(d)
  +qg = B.Q.of_posq(g0)
  +qx = B.Q.of_posq(x)
  +qy = B.Q.of_posq(y)
  B.Q.mul(qx, B.Q.add(B.Q.mul(qd, qx), B.Q.mul(qg, qy)))

def async_vB(+d: B.PosQ, +g0: B.PosQ, +x: B.PosQ, +y: B.PosQ) -> B.Q:
  +qd = B.Q.of_posq(d)
  +qg = B.Q.of_posq(g0)
  +qx = B.Q.of_posq(x)
  +qy = B.Q.of_posq(y)
  B.Q.mul(qy, B.Q.add(B.Q.mul(qd, qy), B.Q.mul(qg, qx)))

def async_w(+g0: B.PosQ, +x: B.PosQ, +y: B.PosQ) -> B.Q:
  B.Q.mul(B.Q.of_posq(g0), B.Q.mul(B.Q.of_posq(x), B.Q.of_posq(y)))

# Positive denominators for synchronous and asynchronous critical couplings:
def sync_denom_posq(+g0: B.PosQ) -> B.PosQ:
  B.PosQ.mul(B.PosQ.two(), g0)

def async_sum_vol_posq(+d: B.PosQ, +g0: B.PosQ, +x: B.PosQ, +y: B.PosQ) -> B.PosQ:
  B.PosQ.add(
    B.PosQ.mul(d, B.PosQ.add(B.PosQ.mul(x, x), B.PosQ.mul(y, y))),
    B.PosQ.mul(B.PosQ.two(), B.PosQ.mul(g0, B.PosQ.mul(x, y))))

def async_denom_posq(+d: B.PosQ, +g0: B.PosQ, +x: B.PosQ, +y: B.PosQ) -> B.PosQ:
  B.PosQ.mul(g0, async_sum_vol_posq(d, g0, x, y))

def beta_sync(+d: B.PosQ, +g0: B.PosQ) -> B.Q:
  B.Q.div_posq(
    B.Q.mul(B.Q.three(), B.Q.add(B.Q.of_posq(d), B.Q.of_posq(g0))),
    sync_denom_posq(g0))

def beta_async(+d: B.PosQ, +g0: B.PosQ, +x: B.PosQ, +y: B.PosQ) -> B.Q:
  +qd = B.Q.of_posq(d)
  +qg = B.Q.of_posq(g0)
  +qx = B.Q.of_posq(x)
  +qy = B.Q.of_posq(y)
  B.Q.div_posq(
    B.Q.mul(B.Q.three(),
      B.Q.mul(
        B.Q.add(B.Q.mul(qd, qx), B.Q.mul(qg, qy)),
        B.Q.add(B.Q.mul(qd, qy), B.Q.mul(qg, qx)))),
    async_denom_posq(d, g0, x, y))

# 2.1 Adelic Clock Reciprocity:
#   `(y * inv(x)) * (x * inv(y)) == 1` identically for ALL `x, y : B.PosQ`,
#   and bridge-to-internal ratios `rA = (g0*x*y)/x^2`, `rB = (g0*x*y)/y^2`
#   satisfy `rA == g0*(y/x)`, `rB == g0*(x/y)`, and `rA * rB == g0^2`!
def async_clock_reciprocity(+x: B.PosQ, +y: B.PosQ) ->
  B.Q.eq(
    B.Q.mul(
      B.Q.div_posq(B.Q.of_posq(y), x),
      B.Q.div_posq(B.Q.of_posq(x), y)),
    B.Q.one()):
  +qx = B.Q.of_posq(x)
  +qy = B.Q.of_posq(y)
  +ix = B.Q.inv_posq(x)
  +iy = B.Q.inv_posq(y)
  +env = {Con{qx, Con{qy, Con{ix, Con{iy, Nil{}}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(env,
    R.QMul{R.QMul{R.QV{1}, R.QV{2}}, R.QMul{R.QV{0}, R.QV{3}}},
    R.QC{B.Q.one()},
    Con{R.EqHyp{R.QMul{R.QV{1}, R.QV{3}}, R.QMul{R.QV{0}, R.QV{2}}, R.QC{B.Q.one()}, B.Q.mul_inv_posq(x)},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QMul{R.QV{1}, R.QV{3}}, R.QC{B.Q.one()}, B.Q.mul_inv_posq(y)}, Nil{}}}, {==})

def async_bridge_ratio_A(+g0: B.PosQ, +x: B.PosQ, +y: B.PosQ) ->
  B.Q.eq(
    B.Q.div_posq(async_w(g0, x, y), B.PosQ.mul(x, x)),
    B.Q.mul(B.Q.of_posq(g0), B.Q.div_posq(B.Q.of_posq(y), x))):
  +qg = B.Q.of_posq(g0)
  +qx = B.Q.of_posq(x)
  +qy = B.Q.of_posq(y)
  +ix = B.Q.inv_posq(x)
  +x2 = B.PosQ.mul(x, x)
  +qx2 = B.Q.of_posq(x2)
  +ix2 = B.Q.inv_posq(x2)
  +env = {Con{qg, Con{qx, Con{qy, Con{ix, Con{qx2, Con{ix2, Nil{}}}}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(env,
    R.QMul{R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}}, R.QV{5}},
    R.QMul{R.QV{0}, R.QMul{R.QV{2}, R.QV{3}}},
    Con{R.EqHyp{R.QMul{R.QV{0}, R.QMul{R.QV{2}, R.QV{3}}},
      R.QMul{R.QV{4}, R.QV{5}}, R.QC{B.Q.one()}, B.Q.mul_inv_posq(x2)},
    Con{R.EqHyp{R.QNeg{R.QMul{R.QV{0}, R.QMul{R.QV{2}, R.QMul{R.QV{3}, R.QV{5}}}}},
      R.QV{4}, R.QMul{R.QV{1}, R.QV{1}}, B.PosQ.q_mul(x, x)},
    Con{R.EqHyp{R.QNeg{R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QMul{R.QV{2}, R.QV{5}}}}},
      R.QMul{R.QV{1}, R.QV{3}}, R.QC{B.Q.one()}, B.Q.mul_inv_posq(x)}, Nil{}}}}, {==})

def async_bridge_ratio_B(+g0: B.PosQ, +x: B.PosQ, +y: B.PosQ) ->
  B.Q.eq(
    B.Q.div_posq(async_w(g0, x, y), B.PosQ.mul(y, y)),
    B.Q.mul(B.Q.of_posq(g0), B.Q.div_posq(B.Q.of_posq(x), y))):
  +qg = B.Q.of_posq(g0)
  +qx = B.Q.of_posq(x)
  +qy = B.Q.of_posq(y)
  +iy = B.Q.inv_posq(y)
  +y2 = B.PosQ.mul(y, y)
  +qy2 = B.Q.of_posq(y2)
  +iy2 = B.Q.inv_posq(y2)
  +env = {Con{qg, Con{qx, Con{qy, Con{iy, Con{qy2, Con{iy2, Nil{}}}}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(env,
    R.QMul{R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}}, R.QV{5}},
    R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{3}}},
    Con{R.EqHyp{R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{3}}},
      R.QMul{R.QV{4}, R.QV{5}}, R.QC{B.Q.one()}, B.Q.mul_inv_posq(y2)},
    Con{R.EqHyp{R.QNeg{R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QMul{R.QV{3}, R.QV{5}}}}},
      R.QV{4}, R.QMul{R.QV{2}, R.QV{2}}, B.PosQ.q_mul(y, y)},
    Con{R.EqHyp{R.QNeg{R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QMul{R.QV{2}, R.QV{5}}}}},
      R.QMul{R.QV{2}, R.QV{3}}, R.QC{B.Q.one()}, B.Q.mul_inv_posq(y)}, Nil{}}}}, {==})

def async_bridge_ratios_product(+g0: B.PosQ, +x: B.PosQ, +y: B.PosQ) ->
  B.Q.eq(
    B.Q.mul(
      B.Q.div_posq(async_w(g0, x, y), B.PosQ.mul(x, x)),
      B.Q.div_posq(async_w(g0, x, y), B.PosQ.mul(y, y))),
    B.Q.sq(B.Q.of_posq(g0))):
  +qg = B.Q.of_posq(g0)
  +rA = B.Q.div_posq(async_w(g0, x, y), B.PosQ.mul(x, x))
  +rB = B.Q.div_posq(async_w(g0, x, y), B.PosQ.mul(y, y))
  +uA = B.Q.div_posq(B.Q.of_posq(y), x)
  +uB = B.Q.div_posq(B.Q.of_posq(x), y)
  +env = {Con{rA, Con{rB, Con{qg, Con{uA, Con{uB, Nil{}}}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(env,
    R.QMul{R.QV{0}, R.QV{1}},
    R.QExpr.sq(R.QV{2}),
    Con{R.EqHyp{R.QV{1}, R.QV{0}, R.QMul{R.QV{2}, R.QV{3}}, async_bridge_ratio_A(g0, x, y)},
    Con{R.EqHyp{R.QMul{R.QV{2}, R.QV{3}}, R.QV{1}, R.QMul{R.QV{2}, R.QV{4}}, async_bridge_ratio_B(g0, x, y)},
    Con{R.EqHyp{R.QExpr.sq(R.QV{2}), R.QMul{R.QV{3}, R.QV{4}}, R.QC{B.Q.one()}, async_clock_reciprocity(x, y)}, Nil{}}}}, {==})

# 2.2 PosQ -> Q Embedding of `async_denom_posq` & Exact Mitosis Boundary:
def async_sum_vol_q(+d: B.Q, +g0: B.Q, +x: B.Q, +y: B.Q) -> B.Q:
  B.Q.add(
    B.Q.mul(d, B.Q.add(B.Q.sq(x), B.Q.sq(y))),
    B.Q.mul(B.Q.two(), B.Q.mul(g0, B.Q.mul(x, y))))

def async_denom_q_eq(+d: B.PosQ, +g0: B.PosQ, +x: B.PosQ, +y: B.PosQ) ->
  B.Q.eq(
    B.Q.of_posq(async_denom_posq(d, g0, x, y)),
    B.Q.mul(B.Q.of_posq(g0),
      async_sum_vol_q(B.Q.of_posq(d), B.Q.of_posq(g0), B.Q.of_posq(x), B.Q.of_posq(y)))):
  +qd = B.Q.of_posq(d)
  +qg = B.Q.of_posq(g0)
  +qx = B.Q.of_posq(x)
  +qy = B.Q.of_posq(y)
  +px2 = B.PosQ.mul(x, x)
  +py2 = B.PosQ.mul(y, y)
  +pxy = B.PosQ.mul(x, y)
  +px2y2 = B.PosQ.add(px2, py2)
  +pdx = B.PosQ.mul(d, px2y2)
  +pgxy = B.PosQ.mul(g0, pxy)
  +p2gxy = B.PosQ.mul(B.PosQ.two(), pgxy)
  +pS = async_sum_vol_posq(d, g0, x, y)
  +hx2y2 = B.Q.eq_trans(
    B.Q.of_posq(px2y2),
    B.Q.add(B.Q.of_posq(px2), B.Q.of_posq(py2)),
    B.Q.add(B.Q.sq(qx), B.Q.sq(qy)),
    B.PosQ.q_add(px2, py2),
    B.Q.add_congr(B.Q.of_posq(px2), B.Q.sq(qx), B.Q.of_posq(py2), B.Q.sq(qy),
      B.PosQ.q_mul(x, x), B.PosQ.q_mul(y, y)))
  +hdx = B.Q.eq_trans(
    B.Q.of_posq(pdx),
    B.Q.mul(qd, B.Q.of_posq(px2y2)),
    B.Q.mul(qd, B.Q.add(B.Q.sq(qx), B.Q.sq(qy))),
    B.PosQ.q_mul(d, px2y2),
    B.Q.mul_congr_r(qd, B.Q.of_posq(px2y2), B.Q.add(B.Q.sq(qx), B.Q.sq(qy)), hx2y2))
  +hgxy = B.Q.eq_trans(
    B.Q.of_posq(pgxy),
    B.Q.mul(qg, B.Q.of_posq(pxy)),
    B.Q.mul(qg, B.Q.mul(qx, qy)),
    B.PosQ.q_mul(g0, pxy),
    B.Q.mul_congr_r(qg, B.Q.of_posq(pxy), B.Q.mul(qx, qy), B.PosQ.q_mul(x, y)))
  +h2gxy = B.Q.eq_trans(
    B.Q.of_posq(p2gxy),
    B.Q.mul(B.Q.two(), B.Q.of_posq(pgxy)),
    B.Q.mul(B.Q.two(), B.Q.mul(qg, B.Q.mul(qx, qy))),
    B.PosQ.q_mul(B.PosQ.two(), pgxy),
    B.Q.mul_congr_r(B.Q.two(), B.Q.of_posq(pgxy), B.Q.mul(qg, B.Q.mul(qx, qy)), hgxy))
  +hS = B.Q.eq_trans(
    B.Q.of_posq(pS),
    B.Q.add(B.Q.of_posq(pdx), B.Q.of_posq(p2gxy)),
    async_sum_vol_q(qd, qg, qx, qy),
    B.PosQ.q_add(pdx, p2gxy),
    B.Q.add_congr(B.Q.of_posq(pdx), B.Q.mul(qd, B.Q.add(B.Q.sq(qx), B.Q.sq(qy))),
      B.Q.of_posq(p2gxy), B.Q.mul(B.Q.two(), B.Q.mul(qg, B.Q.mul(qx, qy))), hdx, h2gxy))
  B.Q.eq_trans(
    B.Q.of_posq(async_denom_posq(d, g0, x, y)),
    B.Q.mul(qg, B.Q.of_posq(pS)),
    B.Q.mul(qg, async_sum_vol_q(qd, qg, qx, qy)),
    B.PosQ.q_mul(g0, pS),
    B.Q.mul_congr_r(qg, B.Q.of_posq(pS), async_sum_vol_q(qd, qg, qx, qy), hS))

# Exact identification of `beta_async` as the cubic mitosis boundary for `(async_vA, async_vB, async_w)`:
def async_mitosis_exact_boundary(+d: B.PosQ, +g0: B.PosQ, +x: B.PosQ, +y: B.PosQ) ->
  B.Q.eq(
    B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(async_vA(d, g0, x, y), async_vB(d, g0, x, y)),
      B.Q.add(async_vA(d, g0, x, y), async_vB(d, g0, x, y)))),
    B.Q.mul(beta_async(d, g0, x, y),
      B.Q.mul(B.Q.sq(B.Q.add(async_vA(d, g0, x, y), async_vB(d, g0, x, y))), async_w(g0, x, y)))):
  +qd = B.Q.of_posq(d)
  +qg = B.Q.of_posq(g0)
  +qx = B.Q.of_posq(x)
  +qy = B.Q.of_posq(y)
  +vA = async_vA(d, g0, x, y)
  +vB = async_vB(d, g0, x, y)
  +sumV = B.Q.add(vA, vB)
  +prodV = B.Q.mul(vA, vB)
  +qS = async_sum_vol_q(qd, qg, qx, qy)
  +qP = B.Q.mul(B.Q.add(B.Q.mul(qd, qx), B.Q.mul(qg, qy)), B.Q.add(B.Q.mul(qd, qy), B.Q.mul(qg, qx)))
  +qxy = B.Q.mul(qx, qy)
  +dA = async_denom_posq(d, g0, x, y)
  +qDA = B.Q.of_posq(dA)
  +iA = B.Q.inv_posq(dA)
  +env4 = {Con{qd, Con{qg, Con{qx, Con{qy, Nil{}}}}} : R.QEnv()}
  +efA = {R.QAdd{R.QMul{R.QV{0}, R.QV{2}}, R.QMul{R.QV{1}, R.QV{3}}} : R.QExpr}
  +efB = {R.QAdd{R.QMul{R.QV{0}, R.QV{3}}, R.QMul{R.QV{1}, R.QV{2}}} : R.QExpr}
  +evA = {R.QMul{R.QV{2}, efA} : R.QExpr}
  +evB = {R.QMul{R.QV{3}, efB} : R.QExpr}
  +hSum = R.Ring.q_eq(env4,
    R.QAdd{evA, evB},
    R.QAdd{R.QMul{R.QV{0}, R.QAdd{R.QExpr.sq(R.QV{2}), R.QExpr.sq(R.QV{3})}},
           R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{1}, R.QMul{R.QV{2}, R.QV{3}}}}}, {==})
  +hProd = R.Ring.q_eq(env4,
    R.QMul{evA, evB},
    R.QMul{R.QMul{R.QV{2}, R.QV{3}}, R.QMul{efA, efB}}, {==})
  # Vars: 0:sumV, 1:qS, 2:prodV, 3:qP, 4:qxy, 5:qg, 6:iA, 7:qDA
  +env8 = {Con{sumV, Con{qS, Con{prodV, Con{qP, Con{qxy, Con{qg, Con{iA, Con{qDA, Nil{}}}}}}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(env8,
    R.QMul{R.QC{B.Q.three()}, R.QMul{R.QV{2}, R.QV{0}}},
    R.QMul{R.QMul{R.QMul{R.QC{B.Q.three()}, R.QV{3}}, R.QV{6}},
           R.QMul{R.QExpr.sq(R.QV{0}), R.QMul{R.QV{5}, R.QV{4}}}},
    Con{R.EqHyp{R.QMul{R.QC{B.Q.three()}, R.QV{0}},
      R.QV{2}, R.QMul{R.QV{4}, R.QV{3}}, hProd},
    Con{R.EqHyp{R.QNeg{R.QMul{R.QC{B.Q.three()}, R.QMul{R.QV{3}, R.QMul{R.QV{6}, R.QMul{R.QV{0}, R.QMul{R.QV{5}, R.QV{4}}}}}}},
      R.QV{0}, R.QV{1}, hSum},
    Con{R.EqHyp{R.QMul{R.QC{B.Q.three()}, R.QMul{R.QV{3}, R.QMul{R.QV{6}, R.QMul{R.QV{0}, R.QV{4}}}}},
      R.QV{7}, R.QMul{R.QV{5}, R.QV{1}}, async_denom_q_eq(d, g0, x, y)},
    Con{R.EqHyp{R.QNeg{R.QMul{R.QC{B.Q.three()}, R.QMul{R.QV{3}, R.QMul{R.QV{0}, R.QV{4}}}}},
      R.QMul{R.QV{7}, R.QV{6}}, R.QC{B.Q.one()}, B.Q.mul_inv_posq(dA)}, Nil{}}}}}, {==})

def async_cut_coeff_pos(+d: B.PosQ, +g0: B.PosQ, +x: B.PosQ, +y: B.PosQ) ->
  B.Q.pos(B.Q.mul(B.Q.sq(B.Q.add(async_vA(d, g0, x, y), async_vB(d, g0, x, y))), async_w(g0, x, y))):
  +qd = B.Q.of_posq(d)
  +qg = B.Q.of_posq(g0)
  +qx = B.Q.of_posq(x)
  +qy = B.Q.of_posq(y)
  +hd = B.PosQ.q_pos(d)
  +hg = B.PosQ.q_pos(g0)
  +hx = B.PosQ.q_pos(x)
  +hy = B.PosQ.q_pos(y)
  +hvA = B.Q.pos_mul_pos(qx, B.Q.add(B.Q.mul(qd, qx), B.Q.mul(qg, qy)), hx,
    B.Q.pos_add_pos(B.Q.mul(qd, qx), B.Q.mul(qg, qy),
      B.Q.pos_mul_pos(qd, qx, hd, hx), B.Q.pos_mul_pos(qg, qy, hg, hy)))
  +hvB = B.Q.pos_mul_pos(qy, B.Q.add(B.Q.mul(qd, qy), B.Q.mul(qg, qx)), hy,
    B.Q.pos_add_pos(B.Q.mul(qd, qy), B.Q.mul(qg, qx),
      B.Q.pos_mul_pos(qd, qy, hd, hy), B.Q.pos_mul_pos(qg, qx, hg, hx)))
  +hw = B.Q.pos_mul_pos(qg, B.Q.mul(qx, qy), hg, B.Q.pos_mul_pos(qx, qy, hx, hy))
  B.Q.pos_mul_pos(
    B.Q.sq(B.Q.add(async_vA(d, g0, x, y), async_vB(d, g0, x, y))),
    async_w(g0, x, y),
    B.Q.pos_sq(B.Q.add(async_vA(d, g0, x, y), async_vB(d, g0, x, y)),
      B.Q.pos_add_pos(async_vA(d, g0, x, y), async_vB(d, g0, x, y), hvA, hvB)),
    hw)

def async_fuses_above_beta_async(+d: B.PosQ, +g0: B.PosQ, +x: B.PosQ, +y: B.PosQ, +beta: B.Q,
  hge: B.Q.le(beta_async(d, g0, x, y), beta)) ->
  B.Q.le(
    M.spatial_unified_cost(async_vA(d, g0, x, y), async_vB(d, g0, x, y)),
    M.spatial_mitosis_cost(async_vA(d, g0, x, y), async_vB(d, g0, x, y), async_w(g0, x, y), beta)):
  +vA = async_vA(d, g0, x, y)
  +vB = async_vB(d, g0, x, y)
  +w = async_w(g0, x, y)
  M.unified_le_mitosis_of_ge_crit(vA, vB, w, beta_async(d, g0, x, y), beta,
    B.Q.le_of_lt(B.Q.zero(), B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), w), async_cut_coeff_pos(d, g0, x, y)),
    async_mitosis_exact_boundary(d, g0, x, y), hge)

def async_splits_below_beta_async(+d: B.PosQ, +g0: B.PosQ, +x: B.PosQ, +y: B.PosQ, +beta: B.Q,
  hlt: B.Q.lt(beta, beta_async(d, g0, x, y))) ->
  B.Q.lt(
    M.spatial_mitosis_cost(async_vA(d, g0, x, y), async_vB(d, g0, x, y), async_w(g0, x, y), beta),
    M.spatial_unified_cost(async_vA(d, g0, x, y), async_vB(d, g0, x, y))):
  +vA = async_vA(d, g0, x, y)
  +vB = async_vB(d, g0, x, y)
  +w = async_w(g0, x, y)
  M.mitosis_lt_unified_of_lt_crit(vA, vB, w, beta_async(d, g0, x, y), beta,
    async_cut_coeff_pos(d, g0, x, y),
    async_mitosis_exact_boundary(d, g0, x, y), hlt)

# 2.3 Exact Clock-Desync Algebraic Identity & Quotient Shift:
#   `(d + g0) * (d*(x^2 + y^2) + 2*g0*x*y) - 2*(d*x + g0*y)*(d*y + g0*x)
#      == d * (d - g0) * (x - y)^2`
def async_clock_fusion_exact_shift(+d: B.Q, +g0: B.Q, +x: B.Q, +y: B.Q) ->
  B.Q.eq(
    B.Q.sub(
      B.Q.mul(
        B.Q.add(d, g0),
        async_sum_vol_q(d, g0, x, y)),
      B.Q.mul(
        B.Q.two(),
        B.Q.mul(B.Q.add(B.Q.mul(d, x), B.Q.mul(g0, y)), B.Q.add(B.Q.mul(d, y), B.Q.mul(g0, x))))),
    B.Q.mul(d, B.Q.mul(B.Q.sub(d, g0), B.Q.sq(B.Q.sub(x, y))))):
  +env = {Con{d, Con{g0, Con{x, Con{y, Nil{}}}}} : R.QEnv()}
  +ed = {R.QV{0} : R.QExpr}
  +eg = {R.QV{1} : R.QExpr}
  +ex = {R.QV{2} : R.QExpr}
  +ey = {R.QV{3} : R.QExpr}
  +eS = {R.QAdd{R.QMul{ed, R.QAdd{R.QExpr.sq(ex), R.QExpr.sq(ey)}},
                R.QMul{R.QC{B.Q.two()}, R.QMul{eg, R.QMul{ex, ey}}}} : R.QExpr}
  +eP = {R.QMul{R.QAdd{R.QMul{ed, ex}, R.QMul{eg, ey}},
                R.QAdd{R.QMul{ed, ey}, R.QMul{eg, ex}}} : R.QExpr}
  R.Ring.q_eq(env,
    R.QSub{R.QMul{R.QAdd{ed, eg}, eS}, R.QMul{R.QC{B.Q.two()}, eP}},
    R.QMul{ed, R.QMul{R.QSub{ed, eg}, R.QExpr.sq(R.QSub{ex, ey})}}, {==})

# Exact quotient shift:
#   `beta_sync(d, g0) - beta_async(d, g0, x, y)
#      == (3/2) * d * (d - g0) * (x - y)^2 * inv(async_denom_posq(d, g0, x, y))`
def async_beta_shift_exact(+d: B.PosQ, +g0: B.PosQ, +x: B.PosQ, +y: B.PosQ) ->
  B.Q.eq(
    B.Q.sub(beta_sync(d, g0), beta_async(d, g0, x, y)),
    B.Q.mul(
      B.Q.mul(qThreeHalves(),
        B.Q.mul(B.Q.of_posq(d),
          B.Q.mul(B.Q.sub(B.Q.of_posq(d), B.Q.of_posq(g0)),
            B.Q.sq(B.Q.sub(B.Q.of_posq(x), B.Q.of_posq(y)))))),
      B.Q.inv_posq(async_denom_posq(d, g0, x, y)))):
  +qd = B.Q.of_posq(d)
  +qg = B.Q.of_posq(g0)
  +qx = B.Q.of_posq(x)
  +qy = B.Q.of_posq(y)
  +qN1 = B.Q.add(qd, qg)
  +qS = async_sum_vol_q(qd, qg, qx, qy)
  +qP = B.Q.mul(B.Q.add(B.Q.mul(qd, qx), B.Q.mul(qg, qy)), B.Q.add(B.Q.mul(qd, qy), B.Q.mul(qg, qx)))
  +qRhs = B.Q.mul(qd, B.Q.mul(B.Q.sub(qd, qg), B.Q.sq(B.Q.sub(qx, qy))))
  +dS = sync_denom_posq(g0)
  +dA = async_denom_posq(d, g0, x, y)
  +iS = B.Q.inv_posq(dS)
  +iA = B.Q.inv_posq(dA)
  +qDS = B.Q.of_posq(dS)
  +qDA = B.Q.of_posq(dA)
  # Vars: 0:qN1, 1:qS, 2:qP, 3:qRhs, 4:qg, 5:iS, 6:iA, 7:qDS, 8:qDA
  +env = {Con{qN1, Con{qS, Con{qP, Con{qRhs, Con{qg, Con{iS, Con{iA, Con{qDS, Con{qDA, Nil{}}}}}}}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(env,
    R.QSub{R.QMul{R.QMul{R.QC{B.Q.three()}, R.QV{0}}, R.QV{5}},
           R.QMul{R.QMul{R.QC{B.Q.three()}, R.QV{2}}, R.QV{6}}},
    R.QMul{R.QMul{R.QC{qThreeHalves()}, R.QV{3}}, R.QV{6}},
    Con{R.EqHyp{R.QNeg{R.QMul{R.QC{B.Q.three()}, R.QMul{R.QV{0}, R.QV{5}}}},
      R.QMul{R.QV{8}, R.QV{6}}, R.QC{B.Q.one()}, B.Q.mul_inv_posq(dA)},
    Con{R.EqHyp{R.QMul{R.QC{B.Q.three()}, R.QMul{R.QV{0}, R.QMul{R.QV{5}, R.QV{6}}}},
      R.QV{8}, R.QMul{R.QV{4}, R.QV{1}}, async_denom_q_eq(d, g0, x, y)},
    Con{R.EqHyp{R.QMul{R.QC{qThreeHalves()}, R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{6}}}},
      R.QMul{R.QV{7}, R.QV{5}}, R.QC{B.Q.one()}, B.Q.mul_inv_posq(dS)},
    Con{R.EqHyp{R.QNeg{R.QMul{R.QC{qThreeHalves()}, R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QMul{R.QV{5}, R.QV{6}}}}}},
      R.QV{7}, R.QMul{R.QC{B.Q.two()}, R.QV{4}}, B.PosQ.q_mul(B.PosQ.two(), g0)},
    Con{R.EqHyp{R.QMul{R.QC{qThreeHalves()}, R.QV{6}},
      R.QSub{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QC{B.Q.two()}, R.QV{2}}},
      R.QV{3}, async_clock_fusion_exact_shift(qd, qg, qx, qy)}, Nil{}}}}}}, {==})

# 2.4 THE THREE ASYNCHRONOUS REGIMES:
#   (a) Sub-critical (`g0 < d`, `x != y`): clock desynchronization STRICTLY lowers
#       the fusion threshold (`beta_async < beta_sync`) — catalyzing fusion!
def async_desync_catalyzes_fusion(+d: B.PosQ, +g0: B.PosQ, +x: B.PosQ, +y: B.PosQ,
  hsub: B.Q.lt(B.Q.of_posq(g0), B.Q.of_posq(d)),
  hne: B.Not(B.Q.eq(B.Q.of_posq(x), B.Q.of_posq(y)))) ->
  B.Q.lt(beta_async(d, g0, x, y), beta_sync(d, g0)):
  +qd = B.Q.of_posq(d)
  +qg = B.Q.of_posq(g0)
  +qx = B.Q.of_posq(x)
  +qy = B.Q.of_posq(y)
  +dA = async_denom_posq(d, g0, x, y)
  +hpos_num = B.Q.pos_mul_pos(qThreeHalves(),
    B.Q.mul(qd, B.Q.mul(B.Q.sub(qd, qg), B.Q.sq(B.Q.sub(qx, qy)))),
    B.Q.lt_of_dec(B.Q.zero(), qThreeHalves(), {==}),
    B.Q.pos_mul_pos(qd, B.Q.mul(B.Q.sub(qd, qg), B.Q.sq(B.Q.sub(qx, qy))),
      B.PosQ.q_pos(d),
      B.Q.pos_mul_pos(B.Q.sub(qd, qg), B.Q.sq(B.Q.sub(qx, qy)),
        B.Q.pos_sub_of_lt(qg, qd, hsub),
        q_sq_sub_pos(qx, qy, hne))))
  +hpos = B.Q.pos_mul_pos(
    B.Q.mul(qThreeHalves(), B.Q.mul(qd, B.Q.mul(B.Q.sub(qd, qg), B.Q.sq(B.Q.sub(qx, qy))))),
    B.Q.inv_posq(dA), hpos_num, B.PosQ.q_pos(B.PosQ.inv(dA)))
  B.Q.lt_of_pos_sub(beta_async(d, g0, x, y), beta_sync(d, g0),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
      B.Q.mul(B.Q.mul(qThreeHalves(), B.Q.mul(qd, B.Q.mul(B.Q.sub(qd, qg), B.Q.sq(B.Q.sub(qx, qy))))), B.Q.inv_posq(dA)),
      B.Q.sub(beta_sync(d, g0), beta_async(d, g0, x, y)),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(beta_sync(d, g0), beta_async(d, g0, x, y)),
        B.Q.mul(B.Q.mul(qThreeHalves(), B.Q.mul(qd, B.Q.mul(B.Q.sub(qd, qg), B.Q.sq(B.Q.sub(qx, qy))))), B.Q.inv_posq(dA)),
        async_beta_shift_exact(d, g0, x, y)), hpos))

#   (b) Critical (`g0 == d`): `beta_async == 3` IDENTICALLY for EVERY pair of clocks `(x, y)`!
def async_critical_locks_at_three(+d: B.PosQ, +g0: B.PosQ, +x: B.PosQ, +y: B.PosQ,
  +hcrit: B.Q.eq(B.Q.of_posq(g0), B.Q.of_posq(d))) ->
  B.Q.eq(beta_async(d, g0, x, y), B.Q.three()):
  +qd = B.Q.of_posq(d)
  +qg = B.Q.of_posq(g0)
  +qx = B.Q.of_posq(x)
  +qy = B.Q.of_posq(y)
  +dS = sync_denom_posq(g0)
  +dA = async_denom_posq(d, g0, x, y)
  +bS = beta_sync(d, g0)
  +bA = beta_async(d, g0, x, y)
  +hSync3 = R.Ring.q_eq_ideal(
    {Con{qd, Con{qg, Con{B.Q.inv_posq(dS), Con{B.Q.of_posq(dS), Nil{}}}}} : R.QEnv()},
    R.QMul{R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{0}, R.QV{1}}}, R.QV{2}},
    R.QC{B.Q.three()},
    Con{R.EqHyp{R.QNeg{R.QMul{R.QC{B.Q.three()}, R.QV{2}}}, R.QV{1}, R.QV{0}, hcrit},
    Con{R.EqHyp{R.QNeg{R.QMul{R.QC{B.Q.three()}, R.QV{2}}}, R.QV{3}, R.QMul{R.QC{B.Q.two()}, R.QV{1}}, B.PosQ.q_mul(B.PosQ.two(), g0)},
    Con{R.EqHyp{R.QC{B.Q.three()}, R.QMul{R.QV{3}, R.QV{2}}, R.QC{B.Q.one()}, B.Q.mul_inv_posq(dS)}, Nil{}}}}, {==})
  +sqXY = B.Q.sq(B.Q.sub(qx, qy))
  +iA = B.Q.inv_posq(dA)
  # Vars: 0:bS, 1:bA, 2:qd, 3:qg, 4:sqXY, 5:iA
  R.Ring.q_eq_ideal(
    {Con{bS, Con{bA, Con{qd, Con{qg, Con{sqXY, Con{iA, Nil{}}}}}}} : R.QEnv()},
    R.QV{1}, R.QC{B.Q.three()},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QC{B.Q.three()}, hSync3},
    Con{R.EqHyp{R.QC{B.Q.neg_one()},
      R.QSub{R.QV{0}, R.QV{1}},
      R.QMul{R.QMul{R.QC{qThreeHalves()}, R.QMul{R.QV{2}, R.QMul{R.QSub{R.QV{2}, R.QV{3}}, R.QV{4}}}}, R.QV{5}},
      async_beta_shift_exact(d, g0, x, y)},
    Con{R.EqHyp{R.QMul{R.QC{qThreeHalves()}, R.QMul{R.QV{2}, R.QMul{R.QV{4}, R.QV{5}}}},
      R.QV{3}, R.QV{2}, hcrit}, Nil{}}}}, {==})

#   (c) Super-critical (`d < g0`, `x != y`): clock desynchronization STRICTLY raises
#       the fusion threshold (`beta_sync < beta_async`) — destabilizing the bridge!
def async_desync_destabilizes_bridge(+d: B.PosQ, +g0: B.PosQ, +x: B.PosQ, +y: B.PosQ,
  hsup: B.Q.lt(B.Q.of_posq(d), B.Q.of_posq(g0)),
  hne: B.Not(B.Q.eq(B.Q.of_posq(x), B.Q.of_posq(y)))) ->
  B.Q.lt(beta_sync(d, g0), beta_async(d, g0, x, y)):
  +qd = B.Q.of_posq(d)
  +qg = B.Q.of_posq(g0)
  +qx = B.Q.of_posq(x)
  +qy = B.Q.of_posq(y)
  +dA = async_denom_posq(d, g0, x, y)
  +iA = B.Q.inv_posq(dA)
  +sqXY = B.Q.sq(B.Q.sub(qx, qy))
  +bS = beta_sync(d, g0)
  +bA = beta_async(d, g0, x, y)
  +rhs = B.Q.mul(B.Q.mul(qThreeHalves(), B.Q.mul(qd, B.Q.mul(B.Q.sub(qg, qd), sqXY))), iA)
  +hrev = R.Ring.q_eq_ideal(
    {Con{bS, Con{bA, Con{qd, Con{qg, Con{sqXY, Con{iA, Nil{}}}}}}} : R.QEnv()},
    R.QSub{R.QV{1}, R.QV{0}},
    R.QMul{R.QMul{R.QC{qThreeHalves()}, R.QMul{R.QV{2}, R.QMul{R.QSub{R.QV{3}, R.QV{2}}, R.QV{4}}}}, R.QV{5}},
    Con{R.EqHyp{R.QC{B.Q.neg_one()},
      R.QSub{R.QV{0}, R.QV{1}},
      R.QMul{R.QMul{R.QC{qThreeHalves()}, R.QMul{R.QV{2}, R.QMul{R.QSub{R.QV{2}, R.QV{3}}, R.QV{4}}}}, R.QV{5}},
      async_beta_shift_exact(d, g0, x, y)}, Nil{}}, {==})
  +hpos = B.Q.pos_mul_pos(
    B.Q.mul(qThreeHalves(), B.Q.mul(qd, B.Q.mul(B.Q.sub(qg, qd), sqXY))),
    iA,
    B.Q.pos_mul_pos(qThreeHalves(), B.Q.mul(qd, B.Q.mul(B.Q.sub(qg, qd), sqXY)),
      B.Q.lt_of_dec(B.Q.zero(), qThreeHalves(), {==}),
      B.Q.pos_mul_pos(qd, B.Q.mul(B.Q.sub(qg, qd), sqXY), B.PosQ.q_pos(d),
        B.Q.pos_mul_pos(B.Q.sub(qg, qd), sqXY, B.Q.pos_sub_of_lt(qd, qg, hsup), q_sq_sub_pos(qx, qy, hne)))),
    B.PosQ.q_pos(B.PosQ.inv(dA)))
  B.Q.lt_of_pos_sub(bS, bA,
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(), rhs, B.Q.sub(bA, bS),
      B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(B.Q.sub(bA, bS), rhs, hrev), hpos))

# 2.5 Concrete `T7` (|lambda| = 3/7) vs `T5` (|lambda| = 1/15) Fusion Witness on `K4 ⊗_1 K4`:
#   Synchronous `K4 ⊗_1 K4` (`d = 3`, `g0 = 1`) has `beta_sync = 6`;
#   Asynchronous `T7 ⊗ T5` lowers it to `beta_async = 2343 / 571 ≈ 4.1033 < 5 < 6`!
def K4_sync_beta_eq_six() ->
  B.Q.eq(beta_sync(B.PosQ.three(), B.PosQ.one()), qSix()):
  {==}

def K4_T7_T5_beta_async_exact() ->
  B.Q.eq(beta_async(B.PosQ.three(), B.PosQ.one(), pThreeSevenths(), pFifteenth()), q2343_571()):
  {==}

def K4_T7_T5_async_fusion_lt_six() ->
  B.Q.lt(beta_async(B.PosQ.three(), B.PosQ.one(), pThreeSevenths(), pFifteenth()), qSix()):
  B.Q.lt_of_dec(beta_async(B.PosQ.three(), B.PosQ.one(), pThreeSevenths(), pFifteenth()), qSix(), {==})

def K4_T7_T5_async_fusion_lt_five() ->
  B.Q.lt(beta_async(B.PosQ.three(), B.PosQ.one(), pThreeSevenths(), pFifteenth()), B.Q.five()):
  B.Q.lt_of_dec(beta_async(B.PosQ.three(), B.PosQ.one(), pThreeSevenths(), pFifteenth()), B.Q.five(), {==})

# At `beta = 5`, synchronous `K4 ⊗_1 K4` SPLITS while asynchronous `T7 ⊗ T5` FUSES!
def K4_sync_splits_at_beta_five() ->
  B.Q.lt(
    M.spatial_mitosis_cost(B.Q.four(), B.Q.four(), B.Q.one(), B.Q.five()),
    M.spatial_unified_cost(B.Q.four(), B.Q.four())):
  B.Q.lt_of_dec(
    M.spatial_mitosis_cost(B.Q.four(), B.Q.four(), B.Q.one(), B.Q.five()),
    M.spatial_unified_cost(B.Q.four(), B.Q.four()), {==})

def K4_T7_T5_fuses_at_beta_five() ->
  B.Q.le(
    M.spatial_unified_cost(
      async_vA(B.PosQ.three(), B.PosQ.one(), pThreeSevenths(), pFifteenth()),
      async_vB(B.PosQ.three(), B.PosQ.one(), pThreeSevenths(), pFifteenth())),
    M.spatial_mitosis_cost(
      async_vA(B.PosQ.three(), B.PosQ.one(), pThreeSevenths(), pFifteenth()),
      async_vB(B.PosQ.three(), B.PosQ.one(), pThreeSevenths(), pFifteenth()),
      async_w(B.PosQ.one(), pThreeSevenths(), pFifteenth()),
      B.Q.five())):
  async_fuses_above_beta_async(B.PosQ.three(), B.PosQ.one(), pThreeSevenths(), pFifteenth(), B.Q.five(),
    B.Q.le_of_lt(beta_async(B.PosQ.three(), B.PosQ.one(), pThreeSevenths(), pFifteenth()), B.Q.five(),
      K4_T7_T5_async_fusion_lt_five()))

# ----------------------------------------------------------------------------
# 3. THEOREM 3 — TOPOLOGICAL 2-CELL CORE + DECAYING SPIN BRIDGE ->
#    CONSTRUCTIVE NON-CONSTANT `HasUniformContinuumGap` TOWER
# ----------------------------------------------------------------------------

# Cumulative shell contraction product `shell_prod(rates, k) = prod_{i < k} rates(i)`:
def shell_prod(~rates: Nat -> B.Q, +k: Nat) -> B.Q:
  match k:
    case 0n:
      B.Q.one()
    case 1n+p:
      B.Q.mul(shell_prod(~rates, p), rates(p))

def shell_prod_nonneg(
  ~rates: Nat -> B.Q,
  ~hr_nn: @i: Nat -> B.Q.nonneg(rates(i)),
  +k: Nat
) -> B.Q.nonneg(shell_prod(~rates, k)):
  match k:
    case 0n:
      B.Q.nonneg_one()
    case 1n+p:
      B.Q.mul_nonneg(shell_prod(~rates, p), rates(p),
        shell_prod_nonneg(~rates, ~hr_nn, p), hr_nn(p))

def shell_prod_pos(
  ~rates: Nat -> B.Q,
  ~hr_pos: @i: Nat -> B.Q.pos(rates(i)),
  +k: Nat
) -> B.Q.pos(shell_prod(~rates, k)):
  match k:
    case 0n:
      B.Q.pos_one()
    case 1n+p:
      B.Q.pos_mul_pos(shell_prod(~rates, p), rates(p),
        shell_prod_pos(~rates, ~hr_pos, p), hr_pos(p))

# Decaying spin perturbation `r2(k) = r2_init * shell_prod(rates, k)` and
# effective topological K4 core gap `core_gap(k) = (4/3) + (1/3) * r2(k)`:
def spin_decay(~rates: Nat -> B.Q, +r2_init: B.Q, k: Nat) -> B.Q:
  B.Q.mul(r2_init, shell_prod(~rates, k))

def core_gap(~rates: Nat -> B.Q, +r2_init: B.Q, k: Nat) -> B.Q:
  B.Q.add(qFourThirds(), B.Q.mul(qThird(), spin_decay(~rates, r2_init, k)))

# Bridge to multiplicative core coupling form `w_int(k) = 1 + r0 * shell_prod(rates, k)`:
#   `core_gap(rates, 4*r0, k) == (4/3) * (1 + r0 * shell_prod(rates, k))`
def core_gap_eq_four_thirds_scaled(~rates: Nat -> B.Q, +r0: B.Q, +k: Nat) ->
  B.Q.eq(
    core_gap(~rates, B.Q.mul(B.Q.four(), r0), k),
    B.Q.mul(qFourThirds(), B.Q.add(B.Q.one(), B.Q.mul(r0, shell_prod(~rates, k))))):
  +p = shell_prod(~rates, k)
  R.Ring.q_eq({Con{r0, Con{p, Nil{}}} : R.QEnv()},
    R.QAdd{R.QC{qFourThirds()}, R.QMul{R.QC{qThird()}, R.QMul{R.QMul{R.QC{B.Q.four()}, R.QV{0}}, R.QV{1}}}},
    R.QMul{R.QC{qFourThirds()}, R.QAdd{R.QC{B.Q.one()}, R.QMul{R.QV{0}, R.QV{1}}}}, {==})

# Exact one-step decay difference:
#   `core_gap(k) - core_gap(k+1) == (1/3) * r2_init * shell_prod(k) * (1 - rates(k))`
def core_gap_step_diff(+r2_init: B.Q, +p: B.Q, +r: B.Q) ->
  B.Q.eq(
    B.Q.sub(
      B.Q.add(qFourThirds(), B.Q.mul(qThird(), B.Q.mul(r2_init, p))),
      B.Q.add(qFourThirds(), B.Q.mul(qThird(), B.Q.mul(r2_init, B.Q.mul(p, r))))),
    B.Q.mul(qThird(), B.Q.mul(r2_init, B.Q.mul(p, B.Q.sub(B.Q.one(), r))))):
  R.Ring.q_eq({Con{r2_init, Con{p, Con{r, Nil{}}}} : R.QEnv()},
    R.QSub{
      R.QAdd{R.QC{qFourThirds()}, R.QMul{R.QC{qThird()}, R.QMul{R.QV{0}, R.QV{1}}}},
      R.QAdd{R.QC{qFourThirds()}, R.QMul{R.QC{qThird()}, R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}}}}},
    R.QMul{R.QC{qThird()}, R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QSub{R.QC{B.Q.one()}, R.QV{2}}}}}, {==})

def core_gap_ge_four_thirds(
  ~rates: Nat -> B.Q,
  ~hr_nn: @i: Nat -> B.Q.nonneg(rates(i)),
  +r2_init: B.Q,
  +hr0: B.Q.nonneg(r2_init),
  +k: Nat
) -> B.Q.le(B.Q.of_posq(qFourThirdsPos()), core_gap(~rates, r2_init, k)):
  +sp = B.Q.mul(qThird(), spin_decay(~rates, r2_init, k))
  +hnn = B.Q.mul_nonneg(qThird(), spin_decay(~rates, r2_init, k),
    B.Q.le_of_dec(B.Q.zero(), qThird(), {==}),
    B.Q.mul_nonneg(r2_init, shell_prod(~rates, k), hr0, shell_prod_nonneg(~rates, ~hr_nn, k)))
  +hsub = R.Ring.q_eq({Con{sp, Nil{}} : R.QEnv()},
    R.QSub{R.QAdd{R.QC{qFourThirds()}, R.QV{0}}, R.QC{qFourThirds()}},
    R.QV{0}, {==})
  B.Q.le_of_nonneg_sub(qFourThirds(), core_gap(~rates, r2_init, k),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(), sp, B.Q.sub(core_gap(~rates, r2_init, k), qFourThirds()),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(core_gap(~rates, r2_init, k), qFourThirds()), sp, hsub), hnn))

def core_gap_nonneg(
  ~rates: Nat -> B.Q,
  ~hr_nn: @i: Nat -> B.Q.nonneg(rates(i)),
  +r2_init: B.Q,
  +hr0: B.Q.nonneg(r2_init),
  +k: Nat
) -> B.Q.nonneg(core_gap(~rates, r2_init, k)):
  B.Q.le_trans(B.Q.zero(), B.Q.of_posq(qFourThirdsPos()), core_gap(~rates, r2_init, k),
    B.PosQ.q_nonneg(qFourThirdsPos()), core_gap_ge_four_thirds(~rates, ~hr_nn, r2_init, hr0, k))

def core_gap_noninc(
  ~rates: Nat -> B.Q,
  ~hr_nn: @i: Nat -> B.Q.nonneg(rates(i)),
  ~hr_le1: @i: Nat -> B.Q.le(rates(i), B.Q.one()),
  +r2_init: B.Q,
  +hr0: B.Q.nonneg(r2_init),
  +k: Nat
) -> B.Q.le(core_gap(~rates, r2_init, 1n+k), core_gap(~rates, r2_init, k)):
  +p = shell_prod(~rates, k)
  +r = rates(k)
  +rhs = B.Q.mul(qThird(), B.Q.mul(r2_init, B.Q.mul(p, B.Q.sub(B.Q.one(), r))))
  +hnn = B.Q.mul_nonneg(qThird(), B.Q.mul(r2_init, B.Q.mul(p, B.Q.sub(B.Q.one(), r))),
    B.Q.le_of_dec(B.Q.zero(), qThird(), {==}),
    B.Q.mul_nonneg(r2_init, B.Q.mul(p, B.Q.sub(B.Q.one(), r)), hr0,
      B.Q.mul_nonneg(p, B.Q.sub(B.Q.one(), r),
        shell_prod_nonneg(~rates, ~hr_nn, k),
        B.Q.nonneg_sub_of_le(r, B.Q.one(), hr_le1(k)))))
  B.Q.le_of_nonneg_sub(core_gap(~rates, r2_init, 1n+k), core_gap(~rates, r2_init, k),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(), rhs,
      B.Q.sub(core_gap(~rates, r2_init, k), core_gap(~rates, r2_init, 1n+k)),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(core_gap(~rates, r2_init, k), core_gap(~rates, r2_init, 1n+k)), rhs,
        core_gap_step_diff(r2_init, p, r)), hnn))

# Explicit NON-CONSTANT `Sc.ScaleTower` for a topological K4 core + decaying spin bridge:
def topologicalCoreTower(
  ~rates: Nat -> B.Q,
  ~hr_nn: @i: Nat -> B.Q.nonneg(rates(i)),
  ~hr_le1: @i: Nat -> B.Q.le(rates(i), B.Q.one()),
  +r2_init: B.Q,
  +hr0: B.Q.nonneg(r2_init)
) -> Sc.ScaleTower:
  Sc.ScaleTower{
    k => core_gap(~rates, r2_init, k),
    +k => core_gap_nonneg(~rates, ~hr_nn, r2_init, hr0, k),
    +k => core_gap_noninc(~rates, ~hr_nn, ~hr_le1, r2_init, hr0, k)
  }

# Strict monotonicity at every step `k` when `r2_init > 0`, `rates(i) > 0`, and `rates(k) < 1`:
# proves the tower is genuinely non-constant and strictly decreasing as time runs!
def topologicalCoreTower_strictly_dec(
  ~rates: Nat -> B.Q,
  ~hr_nn: @i: Nat -> B.Q.nonneg(rates(i)),
  ~hr_le1: @i: Nat -> B.Q.le(rates(i), B.Q.one()),
  ~h_rates_pos: @i: Nat -> B.Q.pos(rates(i)),
  +r2_init: B.Q,
  +hr0: B.Q.nonneg(r2_init),
  +hr_pos: B.Q.pos(r2_init),
  +k: Nat,
  h_lt1: B.Q.lt(rates(k), B.Q.one())
) ->
  B.Q.lt(
    Sc.ScaleTower.gap(topologicalCoreTower(~rates, ~hr_nn, ~hr_le1, r2_init, hr0), 1n+k),
    Sc.ScaleTower.gap(topologicalCoreTower(~rates, ~hr_nn, ~hr_le1, r2_init, hr0), k)):
  +p = shell_prod(~rates, k)
  +r = rates(k)
  +rhs = B.Q.mul(qThird(), B.Q.mul(r2_init, B.Q.mul(p, B.Q.sub(B.Q.one(), r))))
  +hpos = B.Q.pos_mul_pos(qThird(), B.Q.mul(r2_init, B.Q.mul(p, B.Q.sub(B.Q.one(), r))),
    B.Q.lt_of_dec(B.Q.zero(), qThird(), {==}),
    B.Q.pos_mul_pos(r2_init, B.Q.mul(p, B.Q.sub(B.Q.one(), r)), hr_pos,
      B.Q.pos_mul_pos(p, B.Q.sub(B.Q.one(), r),
        shell_prod_pos(~rates, ~h_rates_pos, k),
        B.Q.pos_sub_of_lt(r, B.Q.one(), h_lt1))))
  B.Q.lt_of_pos_sub(core_gap(~rates, r2_init, 1n+k), core_gap(~rates, r2_init, k),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(), rhs,
      B.Q.sub(core_gap(~rates, r2_init, k), core_gap(~rates, r2_init, 1n+k)),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(core_gap(~rates, r2_init, k), core_gap(~rates, r2_init, 1n+k)), rhs,
        core_gap_step_diff(r2_init, p, r)), hpos))

# Constructive uniform continuum gap witnessed explicitly by `mu0 = 4/3 > 0`:
def topologicalCoreTower_has_continuum_gap(
  ~rates: Nat -> B.Q,
  ~hr_nn: @i: Nat -> B.Q.nonneg(rates(i)),
  ~hr_le1: @i: Nat -> B.Q.le(rates(i), B.Q.one()),
  +r2_init: B.Q,
  +hr0: B.Q.nonneg(r2_init)
) -> Sc.HasUniformContinuumGap(topologicalCoreTower(~rates, ~hr_nn, ~hr_le1, r2_init, hr0)):
  B.ExIntro{
    qFourThirdsPos(),
    +k => core_gap_ge_four_thirds(~rates, ~hr_nn, r2_init, hr0, k)
  }

# Shell-tower half-rate adapter: any contraction schedule `0 <= rates(i) <= 1/2`
# automatically satisfies `rates(i) <= 1` and `rates(i) < 1`:
def rates_le_one_of_le_half(
  ~rates: Nat -> B.Q,
  ~hr_half: @i: Nat -> B.Q.le(rates(i), B.Q.half()),
  +i: Nat
) -> B.Q.le(rates(i), B.Q.one()):
  B.Q.le_trans(rates(i), B.Q.half(), B.Q.one(), hr_half(i), B.Q.le_of_dec(B.Q.half(), B.Q.one(), {==}))

def rates_lt_one_of_le_half(
  ~rates: Nat -> B.Q,
  ~hr_half: @i: Nat -> B.Q.le(rates(i), B.Q.half()),
  +i: Nat
) -> B.Q.lt(rates(i), B.Q.one()):
  B.Q.le_lt_trans(rates(i), B.Q.half(), B.Q.one(), hr_half(i), B.Q.lt_of_dec(B.Q.half(), B.Q.one(), {==}))

# Direct bridge to spatial mitosis (`M.spectral_gap_forces_prime`):
# For EVERY `beta >= 9/4` and EVERY scale `k : Nat`, `beta * gap(k) >= (9/4) * (4/3) == 3`,
# so the topological K4 core remains `beta`-prime at ALL scales as time runs to infinity!
def topologicalCoreTower_beta_gap_ge_three(
  ~rates: Nat -> B.Q,
  ~hr_nn: @i: Nat -> B.Q.nonneg(rates(i)),
  ~hr_le1: @i: Nat -> B.Q.le(rates(i), B.Q.one()),
  +r2_init: B.Q,
  +hr0: B.Q.nonneg(r2_init),
  +beta: B.Q,
  +hbeta: B.Q.le(qNineFourths(), beta),
  +k: Nat
) -> B.Q.le(B.Q.three(), B.Q.mul(beta, Sc.ScaleTower.gap(topologicalCoreTower(~rates, ~hr_nn, ~hr_le1, r2_init, hr0), k))):
  +gk = core_gap(~rates, r2_init, k)
  +hgk = core_gap_ge_four_thirds(~rates, ~hr_nn, r2_init, hr0, k)
  +hbeta_nn = B.Q.le_trans(B.Q.zero(), qNineFourths(), beta,
    B.Q.le_of_dec(B.Q.zero(), qNineFourths(), {==}), hbeta)
  +h1 = B.Q.le_rw(
    B.Q.mul(qNineFourths(), qFourThirds()), B.Q.three(),
    B.Q.mul(beta, qFourThirds()), B.Q.mul(beta, qFourThirds()),
    {==}, B.Q.eq_refl(B.Q.mul(beta, qFourThirds())),
    B.Q.le_mul_nonneg(qNineFourths(), beta, qFourThirds(), hbeta, B.PosQ.q_nonneg(qFourThirdsPos())))
  +h2 = B.Q.le_rw(
    B.Q.mul(qFourThirds(), beta), B.Q.mul(beta, qFourThirds()),
    B.Q.mul(gk, beta), B.Q.mul(beta, gk),
    B.Q.mul_comm(qFourThirds(), beta), B.Q.mul_comm(gk, beta),
    B.Q.le_mul_nonneg(qFourThirds(), gk, beta, hgk, hbeta_nn))
  B.Q.le_trans(B.Q.three(), B.Q.mul(beta, qFourThirds()), B.Q.mul(beta, gk), h1, h2)

def topologicalCoreTower_forces_mitosis_prime(
  ~rates: Nat -> B.Q,
  ~hr_nn: @i: Nat -> B.Q.nonneg(rates(i)),
  ~hr_le1: @i: Nat -> B.Q.le(rates(i), B.Q.one()),
  +r2_init: B.Q,
  +hr0: B.Q.nonneg(r2_init),
  +vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q, +k: Nat,
  hns_nn: B.Q.nonneg(B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))),
  +hbeta: B.Q.le(qNineFourths(), beta),
  hgap: B.Q.le(
    B.Q.mul(Sc.ScaleTower.gap(topologicalCoreTower(~rates, ~hr_nn, ~hr_le1, r2_init, hr0), k),
      B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))),
    B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut))
) -> B.Q.le(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta)):
  +hbeta_nn = B.Q.le_trans(B.Q.zero(), qNineFourths(), beta,
    B.Q.le_of_dec(B.Q.zero(), qNineFourths(), {==}), hbeta)
  M.spectral_gap_forces_prime(vA, vB, wCut, beta,
    Sc.ScaleTower.gap(topologicalCoreTower(~rates, ~hr_nn, ~hr_le1, r2_init, hr0), k),
    hns_nn, hbeta_nn, hgap,
    topologicalCoreTower_beta_gap_ge_three(~rates, ~hr_nn, ~hr_le1, r2_init, hr0, beta, hbeta, k))

# Concrete non-constant Hurwitz T3 shell tower (`r2_init = 1`, `rates(i) = lambda(T3)^2 = 1/9 <= 1/2`):
#   `gap(k) = (4/3) + (1/3) * (1/9)^k` — strictly decreasing at EVERY `k : Nat`,
#   yet constructively holding `Sc.HasUniformContinuumGap` at `mu0 = 4/3 > 0`!
def hurwitz_T3_rate(_: Nat) -> B.Q: qNinth()
def hurwitz_T3_rate_pos(_: Nat) -> B.Q.pos(qNinth()): B.Q.lt_of_dec(B.Q.zero(), qNinth(), {==})
def hurwitz_T3_rate_nonneg(_: Nat) -> B.Q.nonneg(qNinth()): B.Q.le_of_dec(B.Q.zero(), qNinth(), {==})
def hurwitz_T3_rate_le_half(_: Nat) -> B.Q.le(qNinth(), B.Q.half()): B.Q.le_of_dec(qNinth(), B.Q.half(), {==})
def hurwitz_T3_rate_le_one(i: Nat) -> B.Q.le(hurwitz_T3_rate(i), B.Q.one()):
  rates_le_one_of_le_half(~hurwitz_T3_rate, ~hurwitz_T3_rate_le_half, i)

def hurwitz_T3_core_tower() -> Sc.ScaleTower:
  topologicalCoreTower(
    ~hurwitz_T3_rate,
    ~hurwitz_T3_rate_nonneg,
    ~hurwitz_T3_rate_le_one,
    B.Q.one(),
    B.Q.nonneg_one())

def hurwitz_T3_core_tower_strictly_dec(+k: Nat) ->
  B.Q.lt(Sc.ScaleTower.gap(hurwitz_T3_core_tower(), 1n+k), Sc.ScaleTower.gap(hurwitz_T3_core_tower(), k)):
  topologicalCoreTower_strictly_dec(
    ~hurwitz_T3_rate,
    ~hurwitz_T3_rate_nonneg,
    ~hurwitz_T3_rate_le_one,
    ~hurwitz_T3_rate_pos,
    B.Q.one(),
    B.Q.nonneg_one(),
    B.Q.pos_one(),
    k,
    rates_lt_one_of_le_half(~hurwitz_T3_rate, ~hurwitz_T3_rate_le_half, k))

def hurwitz_T3_core_tower_has_continuum_gap() -> Sc.HasUniformContinuumGap(hurwitz_T3_core_tower()):
  topologicalCoreTower_has_continuum_gap(
    ~hurwitz_T3_rate,
    ~hurwitz_T3_rate_nonneg,
    ~hurwitz_T3_rate_le_one,
    B.Q.one(),
    B.Q.nonneg_one())
