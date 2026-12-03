import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./mitosis.bend as M

# ============================================================================
# Theory of N (`ToN`) - Category Island: Universal Goldilocks Coupling Window
# & Non-Monotonic Over-Coupling Theorem for `K_n ⊗_g K_n`
# (`categories/fusion_window.bend`)
#
# Built directly on `Base`, `categories/rationals.bend`,
# `categories/polynomials.bend`, and `categories/mitosis.bend` in 100% pure
# constructive Bend 2: ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, ZERO
# Classical, mandatory termination.
#
# Proves UNIVERSALLY over ALL rational `n > 0`, `d = n - 1 > 0`, `g > 0`, and
# `beta` for two complete primes `K_n ⊗_g K_n` coupled by a matching bridge of
# weight `g > 0` (degree `d + g`, total volume `2*n*(d + g)`):
#   1. Exact Bridge Cut & Transverse Cut Volumes and Cubic Mitosis
#      Factorizations + Complete Iff Characterizations:
#        - Bridge cut (`vA = vB = n*(d+g)`, `wCut = n*g`):
#            unified - mitosis == 2 * n^3 * (d+g)^2 * (3*(d+g) - 2*beta*g)
#        - Transverse cut (`vA = 2*d*(d+g)`, `vB = 2*(d+g)`, `wCut = 2*d`):
#            unified - mitosis == 8 * d * n * (d+g)^2 * (3*(d+g) - n*beta)
#   2. Non-Monotonic Crossover & Exact Universal Sweet Spot `g* = n / 2`:
#        - Below sweet spot (`2*g <= n`): `beta_trans <= beta_bridge`, and
#          `beta_bridge` strictly decreases with `g`
#        - Above sweet spot (`n <= 2*g`): `beta_bridge <= beta_trans`, and
#          `beta_trans` strictly increases with `g` (over-coupling!)
#        - At exact sweet spot (`2*g == n`): both thresholds tie identically
#          at `beta_min = 3*(2*d + n)/(2*n) = 3*(3*n - 2)/(2*n)`
#        - Global optimality: `beta_min` is the sharp universal lower bound
#          across ALL couplings `g > 0`
#   3. Exact Goldilocks Stability Window & Over-Coupling Tearing Theorems:
#        - `goldilocks_window_fuses_both` & `goldilocks_window_iff`
#        - `goldilocks_window_nonempty_at_sweet_spot` & `below_beta_min_always_splits`
#        - `overcoupling_tears_internal_primes` & `overcoupling_bridge_fuses_yet_primes_tear`
#        - `overcoupling_inevitable_above_beta_min`
#   4. Exact `K_4 ⊗_g K_4` Instantiation (`k4_sweet_spot_at_g2_beta_15_4`):
#        - `n = 4, d = 3, g = 2, beta = 15/4`: both thresholds equal `15/4`
#          and both cuts fuse simultaneously
#        - `n = 4, d = 3, g = 4, beta = 15/4`: bridge holds while the
#          transverse cut strictly tears (`mitosis < unified`)
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Constants, Order Cancellation & Generic Factored-Cost Helpers
# ----------------------------------------------------------------------------

def q_six() -> B.Q: B.Q.of_pos(B.Pos.six())
def q_eight() -> B.Q: B.Q.of_pos(B.Pos.eight())
def q_fifteen_fourths() -> B.Q: B.Q{B.Z.of_pos(B.Pos.fifteen()), B.Pos.four()}
def posq_four() -> B.PosQ: B.PosQ.of_pos(B.Pos.four())

def q_pos_three() -> B.Q.pos(B.Q.three()): B.Q.lt_of_dec(B.Q.zero(), B.Q.three(), {==})
def q_pos_eight() -> B.Q.pos(q_eight()): B.Q.lt_of_dec(B.Q.zero(), q_eight(), {==})
def q_nonneg_two() -> B.Q.nonneg(B.Q.two()): B.Q.le_of_dec(B.Q.zero(), B.Q.two(), {==})
def q_nonneg_three() -> B.Q.nonneg(B.Q.three()): B.Q.le_of_dec(B.Q.zero(), B.Q.three(), {==})
def q_nonneg_six() -> B.Q.nonneg(q_six()): B.Q.le_of_dec(B.Q.zero(), q_six(), {==})
def q_nonneg_eight() -> B.Q.nonneg(q_eight()): B.Q.le_of_dec(B.Q.zero(), q_eight(), {==})

def q_cube_nonneg(+x: B.Q, hx: B.Q.nonneg(x)) -> B.Q.nonneg(M.q_cube(x)):
  B.Q.mul_nonneg(x, B.Q.sq(x), hx, B.Q.sq_nonneg(x))

def q_cube_pos(+x: B.Q, +hx: B.Q.pos(x)) -> B.Q.pos(M.q_cube(x)):
  B.Q.pos_mul_pos(x, B.Q.sq(x), hx, B.Q.pos_sq(x, hx))

def q_nonneg_of_pos_mul_nonneg(+p: B.Q, +x: B.Q, +hp: B.Q.pos(p), hpx: B.Q.nonneg(B.Q.mul(p, x))) -> B.Q.nonneg(x):
  B.Q.le_mul_pos_cancel_left(p, B.Q.zero(), x, hp,
    B.Q.le_rw(B.Q.zero(), B.Q.mul(p, B.Q.zero()), B.Q.mul(p, x), B.Q.mul(p, x),
      B.Q.eq_sym(B.Q.mul(p, B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(p)),
      B.Q.eq_refl(B.Q.mul(p, x)), hpx))

def q_pos_of_pos_mul_pos(+p: B.Q, +x: B.Q, +hp: B.Q.pos(p), +hpx: B.Q.pos(B.Q.mul(p, x))) -> B.Q.pos(x):
  hnn = q_nonneg_of_pos_mul_nonneg(p, x, hp, B.Q.le_of_lt(B.Q.zero(), B.Q.mul(p, x), hpx))
  B.Q.lt_of_le_ne(B.Q.zero(), x, hnn,
    hzero => B.Q.lt_not_le(B.Q.zero(), B.Q.mul(p, x), hpx,
      B.Q.le_of_eq(B.Q.mul(p, x), B.Q.zero(),
        B.Q.eq_trans(B.Q.mul(p, x), B.Q.mul(p, B.Q.zero()), B.Q.zero(),
          B.Q.mul_congr_r(p, x, B.Q.zero(), B.Q.eq_sym(B.Q.zero(), x, hzero)),
          B.Q.mul_zero_r(p)))))

def q_eq_mul_pos_cancel_left(+p: B.Q, +a: B.Q, +b: B.Q, +hp: B.Q.pos(p), +h: B.Q.eq(B.Q.mul(p, a), B.Q.mul(p, b))) -> B.Q.eq(a, b):
  B.Q.le_antisymm(a, b,
    B.Q.le_mul_pos_cancel_left(p, a, b, hp, B.Q.le_of_eq(B.Q.mul(p, a), B.Q.mul(p, b), h)),
    B.Q.le_mul_pos_cancel_left(p, b, a, hp, B.Q.le_of_eq(B.Q.mul(p, b), B.Q.mul(p, a), B.Q.eq_sym(B.Q.mul(p, a), B.Q.mul(p, b), h))))

def q_lt_mul_pos_cancel_left(+p: B.Q, +a: B.Q, +b: B.Q, +hp: B.Q.pos(p), +h: B.Q.lt(B.Q.mul(p, a), B.Q.mul(p, b))) -> B.Q.lt(a, b):
  hsub = B.Q.pos_sub_of_lt(B.Q.mul(p, a), B.Q.mul(p, b), h)
  heq = B.Q.eq_sym(B.Q.mul(p, B.Q.sub(b, a)), B.Q.sub(B.Q.mul(p, b), B.Q.mul(p, a)), B.Q.mul_sub(p, b, a))
  hpos = q_pos_of_pos_mul_pos(p, B.Q.sub(b, a), hp,
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.sub(B.Q.mul(p, b), B.Q.mul(p, a)), B.Q.mul(p, B.Q.sub(b, a)),
      B.Q.eq_refl(B.Q.zero()), heq, hsub))
  B.Q.lt_of_pos_sub(a, b, hpos)

def q_le_mul_nonneg_l(+p: B.Q, +a: B.Q, +b: B.Q, hp: B.Q.nonneg(p), hab: B.Q.le(a, b)) -> B.Q.le(B.Q.mul(p, a), B.Q.mul(p, b)):
  B.Q.le_rw(B.Q.mul(a, p), B.Q.mul(p, a), B.Q.mul(b, p), B.Q.mul(p, b),
    B.Q.mul_comm(a, p), B.Q.mul_comm(b, p), B.Q.le_mul_nonneg(a, b, p, hab, hp))

# Generic factored-cost bridges for `u - m == P * (A - B)`:
def le_of_factored_diff(+u: B.Q, +m: B.Q, +P: B.Q, +A: B.Q, +B2: B.Q,
  hfac: B.Q.eq(B.Q.sub(u, m), B.Q.mul(P, B.Q.sub(A, B2))),
  hP: B.Q.nonneg(P),
  hle: B.Q.le(A, B2)) -> B.Q.le(u, m):
  +env = {Con{u, Con{m, Con{P, Con{A, Con{B2, Nil{}}}}}} : R.QEnv()}
  R.Ring.q_le_farkas(env, R.QV{0}, R.QV{1}, B.Q.zero(), B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QV{2}, hP, R.QV{3}, R.QV{4}, hle}, Nil{}},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QSub{R.QV{0}, R.QV{1}}, R.QMul{R.QV{2}, R.QSub{R.QV{3}, R.QV{4}}}, hfac}, Nil{}},
    Nil{}, {==})

def bound_of_factored_le(+u: B.Q, +m: B.Q, +P: B.Q, +A: B.Q, +B2: B.Q,
  hfac: B.Q.eq(B.Q.sub(u, m), B.Q.mul(P, B.Q.sub(A, B2))),
  +hP: B.Q.pos(P),
  hle: B.Q.le(u, m)) -> B.Q.le(A, B2):
  +env = {Con{u, Con{m, Con{P, Con{A, Con{B2, Nil{}}}}}} : R.QEnv()}
  hneg = R.Ring.q_eq_ideal(env,
    R.QSub{R.QV{1}, R.QV{0}},
    R.QMul{R.QV{2}, R.QSub{R.QV{4}, R.QV{3}}},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QSub{R.QV{0}, R.QV{1}}, R.QMul{R.QV{2}, R.QSub{R.QV{3}, R.QV{4}}}, hfac}, Nil{}},
    {==})
  hnn = B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.sub(m, u), B.Q.mul(P, B.Q.sub(B2, A)),
    B.Q.eq_refl(B.Q.zero()), hneg, B.Q.nonneg_sub_of_le(u, m, hle))
  B.Q.le_of_nonneg_sub(A, B2, q_nonneg_of_pos_mul_nonneg(P, B.Q.sub(B2, A), hP, hnn))

def lt_of_factored_diff(+u: B.Q, +m: B.Q, +P: B.Q, +A: B.Q, +B2: B.Q,
  hfac: B.Q.eq(B.Q.sub(u, m), B.Q.mul(P, B.Q.sub(A, B2))),
  hP: B.Q.pos(P),
  hlt: B.Q.lt(B2, A)) -> B.Q.lt(m, u):
  +env = {Con{u, Con{m, Con{P, Con{A, Con{B2, Nil{}}}}}} : R.QEnv()}
  R.Ring.q_lt_farkas(env, R.QV{1}, R.QV{0},
    R.LtHyp{R.QV{2}, hP, R.QV{4}, R.QV{3}, hlt},
    B.Q.zero(), B.Q.nonneg_zero(),
    Nil{},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QSub{R.QV{0}, R.QV{1}}, R.QMul{R.QV{2}, R.QSub{R.QV{3}, R.QV{4}}}, hfac}, Nil{}},
    Nil{}, {==})

def lt_bound_of_factored_lt(+u: B.Q, +m: B.Q, +P: B.Q, +A: B.Q, +B2: B.Q,
  hfac: B.Q.eq(B.Q.sub(u, m), B.Q.mul(P, B.Q.sub(A, B2))),
  +hP: B.Q.pos(P),
  hlt: B.Q.lt(m, u)) -> B.Q.lt(B2, A):
  hpos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.sub(u, m), B.Q.mul(P, B.Q.sub(A, B2)),
    B.Q.eq_refl(B.Q.zero()), hfac, B.Q.pos_sub_of_lt(m, u, hlt))
  B.Q.lt_of_pos_sub(B2, A, q_pos_of_pos_mul_pos(P, B.Q.sub(A, B2), hP, hpos))

# ----------------------------------------------------------------------------
# 2. Exact Bridge Cut & Transverse Cut Volumes and Factorizations (`K_n ⊗_g K_n`)
# ----------------------------------------------------------------------------

def kn_deg(+n: B.Q) -> B.Q: B.Q.sub(n, B.Q.one())
def vertex_deg(+d: B.Q, +g: B.Q) -> B.Q: B.Q.add(d, g)
def coupled_total_vol(+n: B.Q, +d: B.Q, +g: B.Q) -> B.Q:
  B.Q.mul(B.Q.two(), B.Q.mul(n, B.Q.add(d, g)))

# Bridge cut (separating the two `K_n` primes across the `n` weight-`g` bridges)
def bridge_vA(+n: B.Q, +d: B.Q, +g: B.Q) -> B.Q: B.Q.mul(n, B.Q.add(d, g))
def bridge_vB(+n: B.Q, +d: B.Q, +g: B.Q) -> B.Q: B.Q.mul(n, B.Q.add(d, g))
def bridge_wCut(+n: B.Q, +g: B.Q) -> B.Q: B.Q.mul(n, g)

# Transverse cut (peeling 1 matched bridge pair `[i, i']` off BOTH `K_n`'s)
def trans_vA(+d: B.Q, +g: B.Q) -> B.Q: B.Q.mul(B.Q.mul(B.Q.two(), d), B.Q.add(d, g))
def trans_vB(+d: B.Q, +g: B.Q) -> B.Q: B.Q.mul(B.Q.two(), B.Q.add(d, g))
def trans_wCut(+d: B.Q) -> B.Q: B.Q.mul(B.Q.two(), d)

def bridge_vol_sum(+n: B.Q, +d: B.Q, +g: B.Q) ->
  B.Q.eq(B.Q.add(bridge_vA(n, d, g), bridge_vB(n, d, g)), coupled_total_vol(n, d, g)):
  +s = B.Q.add(d, g)
  +env = {Con{n, Con{s, Nil{}}} : R.QEnv()}
  R.Ring.q_eq(env,
    R.QAdd{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QV{0}, R.QV{1}}},
    R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{0}, R.QV{1}}}, {==})

def trans_vol_sum(+n: B.Q, +d: B.Q, +g: B.Q, hdn: B.Q.eq(B.Q.add(d, B.Q.one()), n)) ->
  B.Q.eq(B.Q.add(trans_vA(d, g), trans_vB(d, g)), coupled_total_vol(n, d, g)):
  +s = B.Q.add(d, g)
  +env = {Con{n, Con{d, Con{s, Nil{}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(env,
    R.QAdd{R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{2}}, R.QMul{R.QC{B.Q.two()}, R.QV{2}}},
    R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{0}, R.QV{2}}},
    Con{R.EqHyp{R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QAdd{R.QV{1}, R.QC{B.Q.one()}}, R.QV{0}, hdn}, Nil{}},
    {==})

# --- Bridge Cut Exact Factorization & Complete Iff Characterization ---

def bridge_cut_exact_factorization(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q) ->
  B.Q.eq(
    B.Q.sub(
      M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g)),
      M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta)),
    B.Q.mul(
      B.Q.mul(B.Q.mul(B.Q.two(), M.q_cube(n)), B.Q.sq(B.Q.add(d, g))),
      B.Q.sub(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))))):
  +s = B.Q.add(d, g)
  +v = B.Q.mul(n, s)
  +wc = B.Q.mul(n, g)
  h1 = M.two_prime_fusion_exact(v, wc, beta)
  +env = {Con{n, Con{s, Con{g, Con{beta, Nil{}}}}} : R.QEnv()}
  +en = R.QExpr.v(0)
  +es = R.QExpr.v(1)
  +eg = R.QExpr.v(2)
  +eb = R.QExpr.v(3)
  h2 = R.Ring.q_eq(env,
    R.QMul{R.QMul{R.QC{B.Q.two()}, R.QExpr.sq(R.QMul{en, es})},
           R.QSub{R.QMul{R.QC{B.Q.three()}, R.QMul{en, es}},
                  R.QMul{R.QC{B.Q.two()}, R.QMul{eb, R.QMul{en, eg}}}}},
    R.QMul{R.QMul{R.QMul{R.QC{B.Q.two()}, R.QMul{en, R.QExpr.sq(en)}}, R.QExpr.sq(es)},
           R.QSub{R.QMul{R.QC{B.Q.three()}, es}, R.QMul{R.QC{B.Q.two()}, R.QMul{eb, eg}}}},
    {==})
  B.Q.eq_trans(
    B.Q.sub(M.spatial_unified_cost(v, v), M.spatial_mitosis_cost(v, v, wc, beta)),
    B.Q.mul(B.Q.mul(B.Q.two(), B.Q.sq(v)), B.Q.sub(B.Q.mul(B.Q.three(), v), B.Q.mul(B.Q.two(), B.Q.mul(beta, wc)))),
    B.Q.mul(B.Q.mul(B.Q.mul(B.Q.two(), M.q_cube(n)), B.Q.sq(s)),
      B.Q.sub(B.Q.mul(B.Q.three(), s), B.Q.mul(B.Q.two(), B.Q.mul(beta, g)))),
    h1, h2)

def bridge_fuses_of_bound(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  hn: B.Q.nonneg(n),
  hbound: B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), B.Q.mul(beta, g)))) ->
  B.Q.le(
    M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g)),
    M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta)):
  +hP = B.Q.mul_nonneg(B.Q.mul(B.Q.two(), M.q_cube(n)), B.Q.sq(B.Q.add(d, g)),
    B.Q.mul_nonneg(B.Q.two(), M.q_cube(n), q_nonneg_two(), q_cube_nonneg(n, hn)),
    B.Q.sq_nonneg(B.Q.add(d, g)))
  le_of_factored_diff(
    M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g)),
    M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta),
    B.Q.mul(B.Q.mul(B.Q.two(), M.q_cube(n)), B.Q.sq(B.Q.add(d, g))),
    B.Q.mul(B.Q.three(), B.Q.add(d, g)),
    B.Q.mul(B.Q.two(), B.Q.mul(beta, g)),
    bridge_cut_exact_factorization(n, d, g, beta), hP, hbound)

def bridge_bound_of_fuses(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  +hn: B.Q.pos(n),
  +hdg: B.Q.pos(B.Q.add(d, g)),
  hfuse: B.Q.le(
    M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g)),
    M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta))) ->
  B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))):
  +hP = B.Q.pos_mul_pos(B.Q.mul(B.Q.two(), M.q_cube(n)), B.Q.sq(B.Q.add(d, g)),
    B.Q.pos_mul_pos(B.Q.two(), M.q_cube(n), B.Q.pos_two(), q_cube_pos(n, hn)),
    B.Q.pos_sq(B.Q.add(d, g), hdg))
  bound_of_factored_le(
    M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g)),
    M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta),
    B.Q.mul(B.Q.mul(B.Q.two(), M.q_cube(n)), B.Q.sq(B.Q.add(d, g))),
    B.Q.mul(B.Q.three(), B.Q.add(d, g)),
    B.Q.mul(B.Q.two(), B.Q.mul(beta, g)),
    bridge_cut_exact_factorization(n, d, g, beta), hP, hfuse)

def bridge_fuses_iff(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  +hn: B.Q.pos(n), +hdg: B.Q.pos(B.Q.add(d, g))) ->
  B.PAnd<&0, &0,
    B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))) ->
      B.Q.le(M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g)),
             M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta)),
    B.Q.le(M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g)),
           M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta)) ->
      B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), B.Q.mul(beta, g)))>:
  B.AndIntro{
    h => bridge_fuses_of_bound(n, d, g, beta, B.Q.le_of_lt(B.Q.zero(), n, hn), h),
    h => bridge_bound_of_fuses(n, d, g, beta, hn, hdg, h)
  }

def bridge_bound_linear_iff(+d: B.Q, +g: B.Q, +beta: B.Q) ->
  B.PAnd<&0, &0,
    B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))) ->
      B.Q.le(B.Q.mul(B.Q.three(), d), B.Q.mul(B.Q.sub(B.Q.mul(B.Q.two(), beta), B.Q.three()), g)),
    B.Q.le(B.Q.mul(B.Q.three(), d), B.Q.mul(B.Q.sub(B.Q.mul(B.Q.two(), beta), B.Q.three()), g)) ->
      B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), B.Q.mul(beta, g)))>:
  +env = {Con{d, Con{g, Con{beta, Nil{}}}} : R.QEnv()}
  +ea = R.QExpr.mul(R.QC{B.Q.three()}, R.QAdd{R.QV{0}, R.QV{1}})
  +eb = R.QExpr.mul(R.QC{B.Q.two()}, R.QMul{R.QV{2}, R.QV{1}})
  +ec = R.QExpr.mul(R.QC{B.Q.three()}, R.QV{0})
  +ed = R.QExpr.mul(R.QSub{R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QC{B.Q.three()}}, R.QV{1})
  B.AndIntro{
    h => R.Ring.q_le_farkas(env, ec, ed, B.Q.zero(), B.Q.nonneg_zero(),
      Con{R.LeHyp.const(env, B.Q.one(), B.Q.nonneg_one(), ea, eb, h), Nil{}}, Nil{}, Nil{}, {==}),
    h => R.Ring.q_le_farkas(env, ea, eb, B.Q.zero(), B.Q.nonneg_zero(),
      Con{R.LeHyp.const(env, B.Q.one(), B.Q.nonneg_one(), ec, ed, h), Nil{}}, Nil{}, Nil{}, {==})
  }

def bridge_breaks_of_lt(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  +hn: B.Q.pos(n),
  +hdg: B.Q.pos(B.Q.add(d, g)),
  hlt: B.Q.lt(B.Q.mul(B.Q.two(), B.Q.mul(beta, g)), B.Q.mul(B.Q.three(), B.Q.add(d, g)))) ->
  B.Q.lt(
    M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta),
    M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g))):
  +hP = B.Q.pos_mul_pos(B.Q.mul(B.Q.two(), M.q_cube(n)), B.Q.sq(B.Q.add(d, g)),
    B.Q.pos_mul_pos(B.Q.two(), M.q_cube(n), B.Q.pos_two(), q_cube_pos(n, hn)),
    B.Q.pos_sq(B.Q.add(d, g), hdg))
  lt_of_factored_diff(
    M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g)),
    M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta),
    B.Q.mul(B.Q.mul(B.Q.two(), M.q_cube(n)), B.Q.sq(B.Q.add(d, g))),
    B.Q.mul(B.Q.three(), B.Q.add(d, g)),
    B.Q.mul(B.Q.two(), B.Q.mul(beta, g)),
    bridge_cut_exact_factorization(n, d, g, beta), hP, hlt)

def bridge_lt_of_breaks(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  +hn: B.Q.pos(n),
  +hdg: B.Q.pos(B.Q.add(d, g)),
  hbrk: B.Q.lt(
    M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta),
    M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g)))) ->
  B.Q.lt(B.Q.mul(B.Q.two(), B.Q.mul(beta, g)), B.Q.mul(B.Q.three(), B.Q.add(d, g))):
  +hP = B.Q.pos_mul_pos(B.Q.mul(B.Q.two(), M.q_cube(n)), B.Q.sq(B.Q.add(d, g)),
    B.Q.pos_mul_pos(B.Q.two(), M.q_cube(n), B.Q.pos_two(), q_cube_pos(n, hn)),
    B.Q.pos_sq(B.Q.add(d, g), hdg))
  lt_bound_of_factored_lt(
    M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g)),
    M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta),
    B.Q.mul(B.Q.mul(B.Q.two(), M.q_cube(n)), B.Q.sq(B.Q.add(d, g))),
    B.Q.mul(B.Q.three(), B.Q.add(d, g)),
    B.Q.mul(B.Q.two(), B.Q.mul(beta, g)),
    bridge_cut_exact_factorization(n, d, g, beta), hP, hbrk)

def bridge_breaks_iff(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  +hn: B.Q.pos(n), +hdg: B.Q.pos(B.Q.add(d, g))) ->
  B.PAnd<&0, &0,
    B.Q.lt(B.Q.mul(B.Q.two(), B.Q.mul(beta, g)), B.Q.mul(B.Q.three(), B.Q.add(d, g))) ->
      B.Q.lt(M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta),
             M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g))),
    B.Q.lt(M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta),
           M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g))) ->
      B.Q.lt(B.Q.mul(B.Q.two(), B.Q.mul(beta, g)), B.Q.mul(B.Q.three(), B.Q.add(d, g)))>:
  B.AndIntro{
    h => bridge_breaks_of_lt(n, d, g, beta, hn, hdg, h),
    h => bridge_lt_of_breaks(n, d, g, beta, hn, hdg, h)
  }

# --- Transverse Cut Exact Factorization & Complete Iff Characterization ---

def trans_cut_exact_factorization_d(+d: B.Q, +g: B.Q, +beta: B.Q) ->
  B.Q.eq(
    B.Q.sub(
      M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g)),
      M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta)),
    B.Q.mul(
      B.Q.mul(B.Q.mul(q_eight(), B.Q.mul(d, B.Q.add(d, B.Q.one()))), B.Q.sq(B.Q.add(d, g))),
      B.Q.sub(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.add(d, B.Q.one()), beta)))):
  +s = B.Q.add(d, g)
  +vA = B.Q.mul(B.Q.mul(B.Q.two(), d), s)
  +vB = B.Q.mul(B.Q.two(), s)
  +wc = B.Q.mul(B.Q.two(), d)
  h1 = M.spatial_mitosis_exact_laplacian(vA, vB, wc, beta)
  +env = {Con{d, Con{s, Con{beta, Nil{}}}} : R.QEnv()}
  +ed = R.QExpr.v(0)
  +es = R.QExpr.v(1)
  +eb = R.QExpr.v(2)
  +evA = R.QExpr.mul(R.QMul{R.QC{B.Q.two()}, ed}, es)
  +evB = R.QExpr.mul(R.QC{B.Q.two()}, es)
  +ewc = R.QExpr.mul(R.QC{B.Q.two()}, ed)
  +ed1 = R.QExpr.add(ed, R.QC{B.Q.one()})
  h2 = R.Ring.q_eq(env,
    R.QSub{
      R.QMul{R.QC{B.Q.three()}, R.QMul{R.QMul{evA, evB}, R.QAdd{evA, evB}}},
      R.QMul{eb, R.QMul{R.QExpr.sq(R.QAdd{evA, evB}), ewc}}},
    R.QMul{
      R.QMul{R.QMul{R.QC{q_eight()}, R.QMul{ed, ed1}}, R.QExpr.sq(es)},
      R.QSub{R.QMul{R.QC{B.Q.three()}, es}, R.QMul{ed1, eb}}},
    {==})
  B.Q.eq_trans(
    B.Q.sub(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wc, beta)),
    B.Q.sub(B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))),
            B.Q.mul(beta, B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wc))),
    B.Q.mul(
      B.Q.mul(B.Q.mul(q_eight(), B.Q.mul(d, B.Q.add(d, B.Q.one()))), B.Q.sq(s)),
      B.Q.sub(B.Q.mul(B.Q.three(), s), B.Q.mul(B.Q.add(d, B.Q.one()), beta))),
    h1, h2)

def trans_cut_exact_factorization(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  +hdn: B.Q.eq(B.Q.add(d, B.Q.one()), n)) ->
  B.Q.eq(
    B.Q.sub(
      M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g)),
      M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta)),
    B.Q.mul(
      B.Q.mul(B.Q.mul(q_eight(), B.Q.mul(d, n)), B.Q.sq(B.Q.add(d, g))),
      B.Q.sub(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(n, beta)))):
  +s = B.Q.add(d, g)
  +d1 = B.Q.add(d, B.Q.one())
  h1 = trans_cut_exact_factorization_d(d, g, beta)
  hPref = B.Q.mul_congr(
    B.Q.mul(q_eight(), B.Q.mul(d, d1)), B.Q.mul(q_eight(), B.Q.mul(d, n)),
    B.Q.sq(s), B.Q.sq(s),
    B.Q.mul_congr_r(q_eight(), B.Q.mul(d, d1), B.Q.mul(d, n), B.Q.mul_congr_r(d, d1, n, hdn)),
    B.Q.eq_refl(B.Q.sq(s)))
  hFac = B.Q.sub_congr(
    B.Q.mul(B.Q.three(), s), B.Q.mul(B.Q.three(), s),
    B.Q.mul(d1, beta), B.Q.mul(n, beta),
    B.Q.eq_refl(B.Q.mul(B.Q.three(), s)),
    B.Q.mul_congr(d1, n, beta, beta, hdn, B.Q.eq_refl(beta)))
  B.Q.eq_trans(
    B.Q.sub(M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g)),
            M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta)),
    B.Q.mul(B.Q.mul(B.Q.mul(q_eight(), B.Q.mul(d, d1)), B.Q.sq(s)),
            B.Q.sub(B.Q.mul(B.Q.three(), s), B.Q.mul(d1, beta))),
    B.Q.mul(B.Q.mul(B.Q.mul(q_eight(), B.Q.mul(d, n)), B.Q.sq(s)),
            B.Q.sub(B.Q.mul(B.Q.three(), s), B.Q.mul(n, beta))),
    h1,
    B.Q.mul_congr(
      B.Q.mul(B.Q.mul(q_eight(), B.Q.mul(d, d1)), B.Q.sq(s)),
      B.Q.mul(B.Q.mul(q_eight(), B.Q.mul(d, n)), B.Q.sq(s)),
      B.Q.sub(B.Q.mul(B.Q.three(), s), B.Q.mul(d1, beta)),
      B.Q.sub(B.Q.mul(B.Q.three(), s), B.Q.mul(n, beta)),
      hPref, hFac))

def trans_holds_of_bound(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  hdn: B.Q.eq(B.Q.add(d, B.Q.one()), n),
  hn: B.Q.nonneg(n),
  hd: B.Q.nonneg(d),
  hbound: B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(n, beta))) ->
  B.Q.le(
    M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g)),
    M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta)):
  +hP = B.Q.mul_nonneg(B.Q.mul(q_eight(), B.Q.mul(d, n)), B.Q.sq(B.Q.add(d, g)),
    B.Q.mul_nonneg(q_eight(), B.Q.mul(d, n), q_nonneg_eight(), B.Q.mul_nonneg(d, n, hd, hn)),
    B.Q.sq_nonneg(B.Q.add(d, g)))
  le_of_factored_diff(
    M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g)),
    M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta),
    B.Q.mul(B.Q.mul(q_eight(), B.Q.mul(d, n)), B.Q.sq(B.Q.add(d, g))),
    B.Q.mul(B.Q.three(), B.Q.add(d, g)),
    B.Q.mul(n, beta),
    trans_cut_exact_factorization(n, d, g, beta, hdn), hP, hbound)

def trans_bound_of_holds(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  hdn: B.Q.eq(B.Q.add(d, B.Q.one()), n),
  +hn: B.Q.pos(n),
  +hd: B.Q.pos(d),
  +hdg: B.Q.pos(B.Q.add(d, g)),
  hhold: B.Q.le(
    M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g)),
    M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta))) ->
  B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(n, beta)):
  +hP = B.Q.pos_mul_pos(B.Q.mul(q_eight(), B.Q.mul(d, n)), B.Q.sq(B.Q.add(d, g)),
    B.Q.pos_mul_pos(q_eight(), B.Q.mul(d, n), q_pos_eight(), B.Q.pos_mul_pos(d, n, hd, hn)),
    B.Q.pos_sq(B.Q.add(d, g), hdg))
  bound_of_factored_le(
    M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g)),
    M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta),
    B.Q.mul(B.Q.mul(q_eight(), B.Q.mul(d, n)), B.Q.sq(B.Q.add(d, g))),
    B.Q.mul(B.Q.three(), B.Q.add(d, g)),
    B.Q.mul(n, beta),
    trans_cut_exact_factorization(n, d, g, beta, hdn), hP, hhold)

def trans_holds_iff(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  +hdn: B.Q.eq(B.Q.add(d, B.Q.one()), n),
  +hn: B.Q.pos(n), +hd: B.Q.pos(d), +hdg: B.Q.pos(B.Q.add(d, g))) ->
  B.PAnd<&0, &0,
    B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(n, beta)) ->
      B.Q.le(M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g)),
             M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta)),
    B.Q.le(M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g)),
           M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta)) ->
      B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(n, beta))>:
  B.AndIntro{
    h => trans_holds_of_bound(n, d, g, beta, hdn,
      B.Q.le_of_lt(B.Q.zero(), n, hn), B.Q.le_of_lt(B.Q.zero(), d, hd), h),
    h => trans_bound_of_holds(n, d, g, beta, hdn, hn, hd, hdg, h)
  }

def trans_tears_of_lt(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  hdn: B.Q.eq(B.Q.add(d, B.Q.one()), n),
  +hn: B.Q.pos(n),
  +hd: B.Q.pos(d),
  +hdg: B.Q.pos(B.Q.add(d, g)),
  hlt: B.Q.lt(B.Q.mul(n, beta), B.Q.mul(B.Q.three(), B.Q.add(d, g)))) ->
  B.Q.lt(
    M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta),
    M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g))):
  +hP = B.Q.pos_mul_pos(B.Q.mul(q_eight(), B.Q.mul(d, n)), B.Q.sq(B.Q.add(d, g)),
    B.Q.pos_mul_pos(q_eight(), B.Q.mul(d, n), q_pos_eight(), B.Q.pos_mul_pos(d, n, hd, hn)),
    B.Q.pos_sq(B.Q.add(d, g), hdg))
  lt_of_factored_diff(
    M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g)),
    M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta),
    B.Q.mul(B.Q.mul(q_eight(), B.Q.mul(d, n)), B.Q.sq(B.Q.add(d, g))),
    B.Q.mul(B.Q.three(), B.Q.add(d, g)),
    B.Q.mul(n, beta),
    trans_cut_exact_factorization(n, d, g, beta, hdn), hP, hlt)

def trans_lt_of_tears(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  hdn: B.Q.eq(B.Q.add(d, B.Q.one()), n),
  +hn: B.Q.pos(n),
  +hd: B.Q.pos(d),
  +hdg: B.Q.pos(B.Q.add(d, g)),
  htear: B.Q.lt(
    M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta),
    M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g)))) ->
  B.Q.lt(B.Q.mul(n, beta), B.Q.mul(B.Q.three(), B.Q.add(d, g))):
  +hP = B.Q.pos_mul_pos(B.Q.mul(q_eight(), B.Q.mul(d, n)), B.Q.sq(B.Q.add(d, g)),
    B.Q.pos_mul_pos(q_eight(), B.Q.mul(d, n), q_pos_eight(), B.Q.pos_mul_pos(d, n, hd, hn)),
    B.Q.pos_sq(B.Q.add(d, g), hdg))
  lt_bound_of_factored_lt(
    M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g)),
    M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta),
    B.Q.mul(B.Q.mul(q_eight(), B.Q.mul(d, n)), B.Q.sq(B.Q.add(d, g))),
    B.Q.mul(B.Q.three(), B.Q.add(d, g)),
    B.Q.mul(n, beta),
    trans_cut_exact_factorization(n, d, g, beta, hdn), hP, htear)

def trans_tears_iff(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  +hdn: B.Q.eq(B.Q.add(d, B.Q.one()), n),
  +hn: B.Q.pos(n), +hd: B.Q.pos(d), +hdg: B.Q.pos(B.Q.add(d, g))) ->
  B.PAnd<&0, &0,
    B.Q.lt(B.Q.mul(n, beta), B.Q.mul(B.Q.three(), B.Q.add(d, g))) ->
      B.Q.lt(M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta),
             M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g))),
    B.Q.lt(M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta),
           M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g))) ->
      B.Q.lt(B.Q.mul(n, beta), B.Q.mul(B.Q.three(), B.Q.add(d, g)))>:
  B.AndIntro{
    h => trans_tears_of_lt(n, d, g, beta, hdn, hn, hd, hdg, h),
    h => trans_lt_of_tears(n, d, g, beta, hdn, hn, hd, hdg, h)
  }

# ----------------------------------------------------------------------------
# 3. Non-Monotonic Crossover & Exact Universal Sweet Spot `g* = n / 2`
# ----------------------------------------------------------------------------

# Exact critical thresholds via `B.PosQ` inverses:
#   `beta_bridge(d, g) = 3*(d + g) / (2*g)`
#   `beta_trans(n, d, g) = 3*(d + g) / n`
#   `beta_min(n, d) = 3*(2*d + n) / (2*n)`
#   `beta_min_kn(n) = 3*(3*n - 2) / (2*n)`
def beta_bridge(+d: B.Q, +gp: B.PosQ) -> B.Q:
  B.Q.div_posq(B.Q.mul(B.Q.three(), B.Q.add(d, B.Q.of_posq(gp))), B.PosQ.mul(B.PosQ.two(), gp))

def beta_trans(+np: B.PosQ, +d: B.Q, +gp: B.PosQ) -> B.Q:
  B.Q.div_posq(B.Q.mul(B.Q.three(), B.Q.add(d, B.Q.of_posq(gp))), np)

def beta_min(+np: B.PosQ, +d: B.Q) -> B.Q:
  B.Q.div_posq(B.Q.mul(B.Q.three(), B.Q.add(B.Q.mul(B.Q.two(), d), B.Q.of_posq(np))), B.PosQ.mul(B.PosQ.two(), np))

def beta_min_kn(+np: B.PosQ) -> B.Q:
  B.Q.div_posq(B.Q.mul(B.Q.three(), B.Q.sub(B.Q.mul(B.Q.three(), B.Q.of_posq(np)), B.Q.two())), B.PosQ.mul(B.PosQ.two(), np))

def beta_bridge_spec(+d: B.Q, +gp: B.PosQ) ->
  B.Q.eq(
    B.Q.mul(B.Q.mul(B.Q.two(), B.Q.of_posq(gp)), beta_bridge(d, gp)),
    B.Q.mul(B.Q.three(), B.Q.add(d, B.Q.of_posq(gp)))):
  +two_g = B.PosQ.mul(B.PosQ.two(), gp)
  +rhs = B.Q.mul(B.Q.three(), B.Q.add(d, B.Q.of_posq(gp)))
  B.Q.eq_trans(
    B.Q.mul(B.Q.mul(B.Q.two(), B.Q.of_posq(gp)), beta_bridge(d, gp)),
    B.Q.mul(B.Q.of_posq(two_g), beta_bridge(d, gp)),
    rhs,
    B.Q.mul_congr(
      B.Q.mul(B.Q.two(), B.Q.of_posq(gp)), B.Q.of_posq(two_g),
      beta_bridge(d, gp), beta_bridge(d, gp),
      B.Q.eq_sym(B.Q.of_posq(two_g), B.Q.mul(B.Q.two(), B.Q.of_posq(gp)), B.PosQ.q_mul(B.PosQ.two(), gp)),
      B.Q.eq_refl(beta_bridge(d, gp))),
    B.Q.div_posq_cancel_left(two_g, rhs))

def beta_trans_spec(+np: B.PosQ, +d: B.Q, +gp: B.PosQ) ->
  B.Q.eq(
    B.Q.mul(B.Q.of_posq(np), beta_trans(np, d, gp)),
    B.Q.mul(B.Q.three(), B.Q.add(d, B.Q.of_posq(gp)))):
  B.Q.div_posq_cancel_left(np, B.Q.mul(B.Q.three(), B.Q.add(d, B.Q.of_posq(gp))))

def beta_min_spec(+np: B.PosQ, +d: B.Q) ->
  B.Q.eq(
    B.Q.mul(B.Q.mul(B.Q.two(), B.Q.of_posq(np)), beta_min(np, d)),
    B.Q.mul(B.Q.three(), B.Q.add(B.Q.mul(B.Q.two(), d), B.Q.of_posq(np)))):
  +two_n = B.PosQ.mul(B.PosQ.two(), np)
  +rhs = B.Q.mul(B.Q.three(), B.Q.add(B.Q.mul(B.Q.two(), d), B.Q.of_posq(np)))
  B.Q.eq_trans(
    B.Q.mul(B.Q.mul(B.Q.two(), B.Q.of_posq(np)), beta_min(np, d)),
    B.Q.mul(B.Q.of_posq(two_n), beta_min(np, d)),
    rhs,
    B.Q.mul_congr(
      B.Q.mul(B.Q.two(), B.Q.of_posq(np)), B.Q.of_posq(two_n),
      beta_min(np, d), beta_min(np, d),
      B.Q.eq_sym(B.Q.of_posq(two_n), B.Q.mul(B.Q.two(), B.Q.of_posq(np)), B.PosQ.q_mul(B.PosQ.two(), np)),
      B.Q.eq_refl(beta_min(np, d))),
    B.Q.div_posq_cancel_left(two_n, rhs))

def beta_min_kn_spec(+np: B.PosQ) ->
  B.Q.eq(
    B.Q.mul(B.Q.mul(B.Q.two(), B.Q.of_posq(np)), beta_min_kn(np)),
    B.Q.mul(B.Q.three(), B.Q.sub(B.Q.mul(B.Q.three(), B.Q.of_posq(np)), B.Q.two()))):
  +two_n = B.PosQ.mul(B.PosQ.two(), np)
  +rhs = B.Q.mul(B.Q.three(), B.Q.sub(B.Q.mul(B.Q.three(), B.Q.of_posq(np)), B.Q.two()))
  B.Q.eq_trans(
    B.Q.mul(B.Q.mul(B.Q.two(), B.Q.of_posq(np)), beta_min_kn(np)),
    B.Q.mul(B.Q.of_posq(two_n), beta_min_kn(np)),
    rhs,
    B.Q.mul_congr(
      B.Q.mul(B.Q.two(), B.Q.of_posq(np)), B.Q.of_posq(two_n),
      beta_min_kn(np), beta_min_kn(np),
      B.Q.eq_sym(B.Q.of_posq(two_n), B.Q.mul(B.Q.two(), B.Q.of_posq(np)), B.PosQ.q_mul(B.PosQ.two(), np)),
      B.Q.eq_refl(beta_min_kn(np))),
    B.Q.div_posq_cancel_left(two_n, rhs))

def beta_min_kn_eq(+np: B.PosQ, +d: B.Q, hdn: B.Q.eq(B.Q.add(d, B.Q.one()), B.Q.of_posq(np))) ->
  B.Q.eq(beta_min(np, d), beta_min_kn(np)):
  +n = B.Q.of_posq(np)
  +p = B.Q.mul(B.Q.two(), n)
  +hp = B.Q.pos_mul_pos(B.Q.two(), n, B.Q.pos_two(), B.PosQ.q_pos(np))
  +m1 = beta_min(np, d)
  +m2 = beta_min_kn(np)
  +env = {Con{n, Con{d, Con{m1, Con{m2, Nil{}}}}} : R.QEnv()}
  +hm = R.Ring.q_eq_ideal(env,
    R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{2}},
    R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{3}},
    Con{R.EqHyp{R.QC{B.Q.one()},
      R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{2}},
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{0}}},
      beta_min_spec(np, d)},
    Con{R.EqHyp{R.QC{B.Q.neg_one()},
      R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{3}},
      R.QMul{R.QC{B.Q.three()}, R.QSub{R.QMul{R.QC{B.Q.three()}, R.QV{0}}, R.QC{B.Q.two()}}},
      beta_min_kn_spec(np)},
    Con{R.EqHyp{R.QC{q_six()}, R.QAdd{R.QV{1}, R.QC{B.Q.one()}}, R.QV{0}, hdn}, Nil{}}}},
    {==})
  q_eq_mul_pos_cancel_left(p, m1, m2, hp, hm)

# --- Division-Free Cross-Multiplied Threshold Comparison ---

def crossover_below_sweet_spot_cross(+n: B.Q, +d: B.Q, +g: B.Q,
  hdg: B.Q.nonneg(B.Q.add(d, g)),
  hbelow: B.Q.le(B.Q.mul(B.Q.two(), g), n)) ->
  B.Q.le(
    B.Q.mul(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), g)),
    B.Q.mul(B.Q.mul(B.Q.three(), B.Q.add(d, g)), n)):
  q_le_mul_nonneg_l(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), g), n,
    B.Q.mul_nonneg(B.Q.three(), B.Q.add(d, g), q_nonneg_three(), hdg), hbelow)

def crossover_above_sweet_spot_cross(+n: B.Q, +d: B.Q, +g: B.Q,
  hdg: B.Q.nonneg(B.Q.add(d, g)),
  habove: B.Q.le(n, B.Q.mul(B.Q.two(), g))) ->
  B.Q.le(
    B.Q.mul(B.Q.mul(B.Q.three(), B.Q.add(d, g)), n),
    B.Q.mul(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), g))):
  q_le_mul_nonneg_l(B.Q.mul(B.Q.three(), B.Q.add(d, g)), n, B.Q.mul(B.Q.two(), g),
    B.Q.mul_nonneg(B.Q.three(), B.Q.add(d, g), q_nonneg_three(), hdg), habove)

# --- Exact Quotient Crossover (`beta_bridge` vs `beta_trans`) ---

# Below sweet spot (`2*g <= n`): bridge threshold >= transverse threshold
def below_sweet_spot_bridge_ge_trans(+np: B.PosQ, +d: B.Q, +gp: B.PosQ,
  hdg: B.Q.nonneg(B.Q.add(d, B.Q.of_posq(gp))),
  hbelow: B.Q.le(B.Q.mul(B.Q.two(), B.Q.of_posq(gp)), B.Q.of_posq(np))) ->
  B.Q.le(beta_trans(np, d, gp), beta_bridge(d, gp)):
  +n = B.Q.of_posq(np)
  +g = B.Q.of_posq(gp)
  +bb = beta_bridge(d, gp)
  +bt = beta_trans(np, d, gp)
  +p = B.Q.mul(B.Q.mul(B.Q.two(), g), n)
  +hp = B.Q.pos_mul_pos(B.Q.mul(B.Q.two(), g), n,
    B.Q.pos_mul_pos(B.Q.two(), g, B.Q.pos_two(), B.PosQ.q_pos(gp)), B.PosQ.q_pos(np))
  +env = {Con{n, Con{d, Con{g, Con{bb, Con{bt, Nil{}}}}}} : R.QEnv()}
  +ep = R.QExpr.mul(R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{0})
  +h3dg = B.Q.mul_nonneg(B.Q.three(), B.Q.add(d, g), q_nonneg_three(), hdg)
  +hscaled = R.Ring.q_le_farkas(env, R.QMul{ep, R.QV{4}}, R.QMul{ep, R.QV{3}},
    B.Q.zero(), B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}}, h3dg,
      R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{0}, hbelow}, Nil{}},
    Con{R.EqHyp{R.QV{0},
      R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{3}},
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}},
      beta_bridge_spec(d, gp)},
    Con{R.EqHyp{R.QNeg{R.QMul{R.QC{B.Q.two()}, R.QV{2}}},
      R.QMul{R.QV{0}, R.QV{4}},
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}},
      beta_trans_spec(np, d, gp)}, Nil{}}},
    Nil{}, {==})
  B.Q.le_mul_pos_cancel_left(p, bt, bb, hp, hscaled)

# Strictly below sweet spot (`2*g < n`): bridge threshold > transverse threshold
def below_sweet_spot_bridge_gt_trans(+np: B.PosQ, +d: B.Q, +gp: B.PosQ,
  hdg: B.Q.pos(B.Q.add(d, B.Q.of_posq(gp))),
  hbelow: B.Q.lt(B.Q.mul(B.Q.two(), B.Q.of_posq(gp)), B.Q.of_posq(np))) ->
  B.Q.lt(beta_trans(np, d, gp), beta_bridge(d, gp)):
  +n = B.Q.of_posq(np)
  +g = B.Q.of_posq(gp)
  +bb = beta_bridge(d, gp)
  +bt = beta_trans(np, d, gp)
  +p = B.Q.mul(B.Q.mul(B.Q.two(), g), n)
  +hp = B.Q.pos_mul_pos(B.Q.mul(B.Q.two(), g), n,
    B.Q.pos_mul_pos(B.Q.two(), g, B.Q.pos_two(), B.PosQ.q_pos(gp)), B.PosQ.q_pos(np))
  +env = {Con{n, Con{d, Con{g, Con{bb, Con{bt, Nil{}}}}}} : R.QEnv()}
  +ep = R.QExpr.mul(R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{0})
  +h3dg = B.Q.pos_mul_pos(B.Q.three(), B.Q.add(d, g), q_pos_three(), hdg)
  +hscaled = R.Ring.q_lt_farkas(env, R.QMul{ep, R.QV{4}}, R.QMul{ep, R.QV{3}},
    R.LtHyp{R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}}, h3dg,
      R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{0}, hbelow},
    B.Q.zero(), B.Q.nonneg_zero(), Nil{},
    Con{R.EqHyp{R.QV{0},
      R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{3}},
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}},
      beta_bridge_spec(d, gp)},
    Con{R.EqHyp{R.QNeg{R.QMul{R.QC{B.Q.two()}, R.QV{2}}},
      R.QMul{R.QV{0}, R.QV{4}},
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}},
      beta_trans_spec(np, d, gp)}, Nil{}}},
    Nil{}, {==})
  q_lt_mul_pos_cancel_left(p, bt, bb, hp, hscaled)

# Above sweet spot (`n <= 2*g`): transverse threshold >= bridge threshold
def above_sweet_spot_trans_ge_bridge(+np: B.PosQ, +d: B.Q, +gp: B.PosQ,
  hdg: B.Q.nonneg(B.Q.add(d, B.Q.of_posq(gp))),
  habove: B.Q.le(B.Q.of_posq(np), B.Q.mul(B.Q.two(), B.Q.of_posq(gp)))) ->
  B.Q.le(beta_bridge(d, gp), beta_trans(np, d, gp)):
  +n = B.Q.of_posq(np)
  +g = B.Q.of_posq(gp)
  +bb = beta_bridge(d, gp)
  +bt = beta_trans(np, d, gp)
  +p = B.Q.mul(B.Q.mul(B.Q.two(), g), n)
  +hp = B.Q.pos_mul_pos(B.Q.mul(B.Q.two(), g), n,
    B.Q.pos_mul_pos(B.Q.two(), g, B.Q.pos_two(), B.PosQ.q_pos(gp)), B.PosQ.q_pos(np))
  +env = {Con{n, Con{d, Con{g, Con{bb, Con{bt, Nil{}}}}}} : R.QEnv()}
  +ep = R.QExpr.mul(R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{0})
  +h3dg = B.Q.mul_nonneg(B.Q.three(), B.Q.add(d, g), q_nonneg_three(), hdg)
  +hscaled = R.Ring.q_le_farkas(env, R.QMul{ep, R.QV{3}}, R.QMul{ep, R.QV{4}},
    B.Q.zero(), B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}}, h3dg,
      R.QV{0}, R.QMul{R.QC{B.Q.two()}, R.QV{2}}, habove}, Nil{}},
    Con{R.EqHyp{R.QNeg{R.QV{0}},
      R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{3}},
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}},
      beta_bridge_spec(d, gp)},
    Con{R.EqHyp{R.QMul{R.QC{B.Q.two()}, R.QV{2}},
      R.QMul{R.QV{0}, R.QV{4}},
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}},
      beta_trans_spec(np, d, gp)}, Nil{}}},
    Nil{}, {==})
  B.Q.le_mul_pos_cancel_left(p, bb, bt, hp, hscaled)

# Strictly above sweet spot (`n < 2*g`): transverse threshold > bridge threshold
def above_sweet_spot_trans_gt_bridge(+np: B.PosQ, +d: B.Q, +gp: B.PosQ,
  hdg: B.Q.pos(B.Q.add(d, B.Q.of_posq(gp))),
  habove: B.Q.lt(B.Q.of_posq(np), B.Q.mul(B.Q.two(), B.Q.of_posq(gp)))) ->
  B.Q.lt(beta_bridge(d, gp), beta_trans(np, d, gp)):
  +n = B.Q.of_posq(np)
  +g = B.Q.of_posq(gp)
  +bb = beta_bridge(d, gp)
  +bt = beta_trans(np, d, gp)
  +p = B.Q.mul(B.Q.mul(B.Q.two(), g), n)
  +hp = B.Q.pos_mul_pos(B.Q.mul(B.Q.two(), g), n,
    B.Q.pos_mul_pos(B.Q.two(), g, B.Q.pos_two(), B.PosQ.q_pos(gp)), B.PosQ.q_pos(np))
  +env = {Con{n, Con{d, Con{g, Con{bb, Con{bt, Nil{}}}}}} : R.QEnv()}
  +ep = R.QExpr.mul(R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{0})
  +h3dg = B.Q.pos_mul_pos(B.Q.three(), B.Q.add(d, g), q_pos_three(), hdg)
  +hscaled = R.Ring.q_lt_farkas(env, R.QMul{ep, R.QV{3}}, R.QMul{ep, R.QV{4}},
    R.LtHyp{R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}}, h3dg,
      R.QV{0}, R.QMul{R.QC{B.Q.two()}, R.QV{2}}, habove},
    B.Q.zero(), B.Q.nonneg_zero(), Nil{},
    Con{R.EqHyp{R.QNeg{R.QV{0}},
      R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{3}},
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}},
      beta_bridge_spec(d, gp)},
    Con{R.EqHyp{R.QMul{R.QC{B.Q.two()}, R.QV{2}},
      R.QMul{R.QV{0}, R.QV{4}},
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}},
      beta_trans_spec(np, d, gp)}, Nil{}}},
    Nil{}, {==})
  q_lt_mul_pos_cancel_left(p, bb, bt, hp, hscaled)

# --- Strict Opposite Monotonicity (V-Shaped Critical Curve) ---

# Stronger coupling strictly LOWERS `beta_bridge` (when `d > 0`)
def bridge_threshold_decreases_with_g(+d: B.Q, +gp1: B.PosQ, +gp2: B.PosQ,
  hd: B.Q.pos(d),
  hg: B.Q.lt(B.Q.of_posq(gp1), B.Q.of_posq(gp2))) ->
  B.Q.lt(beta_bridge(d, gp2), beta_bridge(d, gp1)):
  +g1 = B.Q.of_posq(gp1)
  +g2 = B.Q.of_posq(gp2)
  +b1 = beta_bridge(d, gp1)
  +b2 = beta_bridge(d, gp2)
  +p = B.Q.mul(B.Q.mul(B.Q.two(), g1), g2)
  +hp = B.Q.pos_mul_pos(B.Q.mul(B.Q.two(), g1), g2,
    B.Q.pos_mul_pos(B.Q.two(), g1, B.Q.pos_two(), B.PosQ.q_pos(gp1)), B.PosQ.q_pos(gp2))
  +env = {Con{d, Con{g1, Con{g2, Con{b1, Con{b2, Nil{}}}}}} : R.QEnv()}
  +ep = R.QExpr.mul(R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{2})
  +h3d = B.Q.pos_mul_pos(B.Q.three(), d, q_pos_three(), hd)
  +hscaled = R.Ring.q_lt_farkas(env, R.QMul{ep, R.QV{4}}, R.QMul{ep, R.QV{3}},
    R.LtHyp{R.QMul{R.QC{B.Q.three()}, R.QV{0}}, h3d, R.QV{1}, R.QV{2}, hg},
    B.Q.zero(), B.Q.nonneg_zero(), Nil{},
    Con{R.EqHyp{R.QV{2},
      R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{3}},
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{0}, R.QV{1}}},
      beta_bridge_spec(d, gp1)},
    Con{R.EqHyp{R.QNeg{R.QV{1}},
      R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{4}},
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{0}, R.QV{2}}},
      beta_bridge_spec(d, gp2)}, Nil{}}},
    Nil{}, {==})
  q_lt_mul_pos_cancel_left(p, b2, b1, hp, hscaled)

# Stronger coupling strictly RAISES `beta_trans` (over-coupling tears internal primes!)
def trans_threshold_increases_with_g(+np: B.PosQ, +d: B.Q, +gp1: B.PosQ, +gp2: B.PosQ,
  hg: B.Q.lt(B.Q.of_posq(gp1), B.Q.of_posq(gp2))) ->
  B.Q.lt(beta_trans(np, d, gp1), beta_trans(np, d, gp2)):
  +n = B.Q.of_posq(np)
  +g1 = B.Q.of_posq(gp1)
  +g2 = B.Q.of_posq(gp2)
  +t1 = beta_trans(np, d, gp1)
  +t2 = beta_trans(np, d, gp2)
  +env = {Con{n, Con{d, Con{g1, Con{g2, Con{t1, Con{t2, Nil{}}}}}}} : R.QEnv()}
  +hscaled = R.Ring.q_lt_farkas(env, R.QMul{R.QV{0}, R.QV{4}}, R.QMul{R.QV{0}, R.QV{5}},
    R.LtHyp{R.QC{B.Q.three()}, q_pos_three(), R.QV{2}, R.QV{3}, hg},
    B.Q.zero(), B.Q.nonneg_zero(), Nil{},
    Con{R.EqHyp{R.QC{B.Q.one()},
      R.QMul{R.QV{0}, R.QV{5}},
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{3}}},
      beta_trans_spec(np, d, gp2)},
    Con{R.EqHyp{R.QC{B.Q.neg_one()},
      R.QMul{R.QV{0}, R.QV{4}},
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}},
      beta_trans_spec(np, d, gp1)}, Nil{}}},
    Nil{}, {==})
  q_lt_mul_pos_cancel_left(n, t1, t2, B.PosQ.q_pos(np), hscaled)

# --- Exact Tie at Universal Sweet Spot `2*g == n` ---

def sweet_spot_bridge_eq_min(+np: B.PosQ, +d: B.Q, +gp: B.PosQ,
  hsw: B.Q.eq(B.Q.mul(B.Q.two(), B.Q.of_posq(gp)), B.Q.of_posq(np))) ->
  B.Q.eq(beta_bridge(d, gp), beta_min(np, d)):
  +n = B.Q.of_posq(np)
  +g = B.Q.of_posq(gp)
  +bb = beta_bridge(d, gp)
  +bm = beta_min(np, d)
  +p = B.Q.mul(B.Q.two(), n)
  +hp = B.Q.pos_mul_pos(B.Q.two(), n, B.Q.pos_two(), B.PosQ.q_pos(np))
  +env = {Con{n, Con{d, Con{g, Con{bb, Con{bm, Nil{}}}}}} : R.QEnv()}
  +hm = R.Ring.q_eq_ideal(env,
    R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{3}},
    R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{4}},
    Con{R.EqHyp{R.QC{B.Q.two()},
      R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{3}},
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}},
      beta_bridge_spec(d, gp)},
    Con{R.EqHyp{R.QC{B.Q.neg_one()},
      R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{4}},
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{0}}},
      beta_min_spec(np, d)},
    Con{R.EqHyp{R.QSub{R.QC{B.Q.three()}, R.QMul{R.QC{B.Q.two()}, R.QV{3}}},
      R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{0}, hsw}, Nil{}}}},
    {==})
  q_eq_mul_pos_cancel_left(p, bb, bm, hp, hm)

def sweet_spot_trans_eq_min(+np: B.PosQ, +d: B.Q, +gp: B.PosQ,
  hsw: B.Q.eq(B.Q.mul(B.Q.two(), B.Q.of_posq(gp)), B.Q.of_posq(np))) ->
  B.Q.eq(beta_trans(np, d, gp), beta_min(np, d)):
  +n = B.Q.of_posq(np)
  +g = B.Q.of_posq(gp)
  +bt = beta_trans(np, d, gp)
  +bm = beta_min(np, d)
  +p = B.Q.mul(B.Q.two(), n)
  +hp = B.Q.pos_mul_pos(B.Q.two(), n, B.Q.pos_two(), B.PosQ.q_pos(np))
  +env = {Con{n, Con{d, Con{g, Con{bt, Con{bm, Nil{}}}}}} : R.QEnv()}
  +hm = R.Ring.q_eq_ideal(env,
    R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{3}},
    R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{4}},
    Con{R.EqHyp{R.QC{B.Q.two()},
      R.QMul{R.QV{0}, R.QV{3}},
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}},
      beta_trans_spec(np, d, gp)},
    Con{R.EqHyp{R.QC{B.Q.neg_one()},
      R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{4}},
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{0}}},
      beta_min_spec(np, d)},
    Con{R.EqHyp{R.QC{B.Q.three()},
      R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{0}, hsw}, Nil{}}}},
    {==})
  q_eq_mul_pos_cancel_left(p, bt, bm, hp, hm)

def sweet_spot_thresholds_tie(+np: B.PosQ, +d: B.Q, +gp: B.PosQ,
  +hsw: B.Q.eq(B.Q.mul(B.Q.two(), B.Q.of_posq(gp)), B.Q.of_posq(np))) ->
  B.PAnd<&2, &2,
    B.Q.eq(beta_bridge(d, gp), beta_min(np, d)),
    B.PAnd<&2, &2,
      B.Q.eq(beta_trans(np, d, gp), beta_min(np, d)),
      B.Q.eq(beta_bridge(d, gp), beta_trans(np, d, gp))>>:
  +hb = sweet_spot_bridge_eq_min(np, d, gp, hsw)
  +ht = sweet_spot_trans_eq_min(np, d, gp, hsw)
  B.AndIntro{hb, B.AndIntro{ht,
    B.Q.eq_trans(beta_bridge(d, gp), beta_min(np, d), beta_trans(np, d, gp),
      hb, B.Q.eq_sym(beta_trans(np, d, gp), beta_min(np, d), ht))}}

def sweet_spot_kn_formula(+np: B.PosQ, +d: B.Q, +gp: B.PosQ,
  +hdn: B.Q.eq(B.Q.add(d, B.Q.one()), B.Q.of_posq(np)),
  +hsw: B.Q.eq(B.Q.mul(B.Q.two(), B.Q.of_posq(gp)), B.Q.of_posq(np))) ->
  B.PAnd<&2, &2,
    B.Q.eq(beta_bridge(d, gp), beta_min_kn(np)),
    B.Q.eq(beta_trans(np, d, gp), beta_min_kn(np))>:
  +hkn = beta_min_kn_eq(np, d, hdn)
  B.AndIntro{
    B.Q.eq_trans(beta_bridge(d, gp), beta_min(np, d), beta_min_kn(np),
      sweet_spot_bridge_eq_min(np, d, gp, hsw), hkn),
    B.Q.eq_trans(beta_trans(np, d, gp), beta_min(np, d), beta_min_kn(np),
      sweet_spot_trans_eq_min(np, d, gp, hsw), hkn)
  }

# --- Global Optimality of `beta_min` across ALL Couplings `g > 0` ---

def universal_beta_min_lower_bound.go(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  hn: B.Q.pos(n), hd: B.Q.nonneg(d), +hg: B.Q.pos(g),
  hbridge: B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))),
  htrans: B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(n, beta)),
  t: B.POr<&2, &2, B.Q.lt(B.Q.mul(B.Q.two(), g), n),
     B.POr<&2, &2, B.Q.eq(B.Q.mul(B.Q.two(), g), n), B.Q.lt(n, B.Q.mul(B.Q.two(), g))>>) ->
  B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(B.Q.mul(B.Q.two(), d), n)), B.Q.mul(B.Q.mul(B.Q.two(), n), beta)):
  match t:
    case B.OrL{hlt}:
      +env = {Con{n, Con{d, Con{g, Con{beta, Nil{}}}}} : R.QEnv()}
      +lhs = R.QExpr.mul(R.QC{B.Q.three()}, R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{0}})
      +rhs = R.QExpr.mul(R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{3})
      +p = B.Q.mul(B.Q.two(), g)
      +hp = B.Q.pos_mul_pos(B.Q.two(), g, B.Q.pos_two(), hg)
      +ep = R.QExpr.mul(R.QC{B.Q.two()}, R.QV{2})
      +h2n = B.Q.mul_nonneg(B.Q.two(), n, q_nonneg_two(), B.Q.le_of_lt(B.Q.zero(), n, hn))
      +h6d = B.Q.mul_nonneg(q_six(), d, q_nonneg_six(), hd)
      +hscaled = R.Ring.q_le_farkas(env, R.QMul{ep, lhs}, R.QMul{ep, rhs},
        B.Q.zero(), B.Q.nonneg_zero(),
        Con{R.LeHyp{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, h2n,
          R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}},
          R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{3}, R.QV{2}}}, hbridge},
        Con{R.LeHyp{R.QMul{R.QC{q_six()}, R.QV{1}}, h6d,
          R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{0},
          B.Q.le_of_lt(B.Q.mul(B.Q.two(), g), n, hlt)}, Nil{}}},
        Nil{}, Nil{}, {==})
      B.Q.le_mul_pos_cancel_left(p,
        B.Q.mul(B.Q.three(), B.Q.add(B.Q.mul(B.Q.two(), d), n)),
        B.Q.mul(B.Q.mul(B.Q.two(), n), beta), hp, hscaled)
    case B.OrR{B.OrL{heq}}:
      +env = {Con{n, Con{d, Con{g, Con{beta, Nil{}}}}} : R.QEnv()}
      +lhs = R.QExpr.mul(R.QC{B.Q.three()}, R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{0}})
      +rhs = R.QExpr.mul(R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{3})
      R.Ring.q_le_farkas(env, lhs, rhs, B.Q.zero(), B.Q.nonneg_zero(),
        Con{R.LeHyp.const(env, B.Q.two(), q_nonneg_two(),
          R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}},
          R.QMul{R.QV{0}, R.QV{3}}, htrans), Nil{}},
        Con{R.EqHyp{R.QC{B.Q.three()}, R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{0}, heq}, Nil{}},
        Nil{}, {==})
    case B.OrR{B.OrR{hgt}}:
      +env = {Con{n, Con{d, Con{g, Con{beta, Nil{}}}}} : R.QEnv()}
      +lhs = R.QExpr.mul(R.QC{B.Q.three()}, R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{0}})
      +rhs = R.QExpr.mul(R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{3})
      R.Ring.q_le_farkas(env, lhs, rhs, B.Q.zero(), B.Q.nonneg_zero(),
        Con{R.LeHyp.const(env, B.Q.two(), q_nonneg_two(),
          R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}},
          R.QMul{R.QV{0}, R.QV{3}}, htrans),
        Con{R.LeHyp.const(env, B.Q.three(), q_nonneg_three(),
          R.QV{0}, R.QMul{R.QC{B.Q.two()}, R.QV{2}},
          B.Q.le_of_lt(n, B.Q.mul(B.Q.two(), g), hgt)), Nil{}}},
        Nil{}, Nil{}, {==})

def universal_beta_min_lower_bound(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  hn: B.Q.pos(n), hd: B.Q.nonneg(d), +hg: B.Q.pos(g),
  hbridge: B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))),
  htrans: B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(n, beta))) ->
  B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(B.Q.mul(B.Q.two(), d), n)), B.Q.mul(B.Q.mul(B.Q.two(), n), beta)):
  universal_beta_min_lower_bound.go(n, d, g, beta, hn, hd, hg, hbridge, htrans,
    B.Q.tri(B.Q.mul(B.Q.two(), g), n))

def universal_beta_min_kn_lower_bound(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  hdn: B.Q.eq(B.Q.add(d, B.Q.one()), n),
  hn: B.Q.pos(n), hd: B.Q.nonneg(d), +hg: B.Q.pos(g),
  hbridge: B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))),
  htrans: B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(n, beta))) ->
  B.Q.le(B.Q.mul(B.Q.three(), B.Q.sub(B.Q.mul(B.Q.three(), n), B.Q.two())), B.Q.mul(B.Q.mul(B.Q.two(), n), beta)):
  +hb = universal_beta_min_lower_bound(n, d, g, beta, hn, hd, hg, hbridge, htrans)
  +env = {Con{n, Con{d, Con{beta, Nil{}}}} : R.QEnv()}
  R.Ring.q_le_farkas(env,
    R.QMul{R.QC{B.Q.three()}, R.QSub{R.QMul{R.QC{B.Q.three()}, R.QV{0}}, R.QC{B.Q.two()}}},
    R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{2}},
    B.Q.zero(), B.Q.nonneg_zero(),
    Con{R.LeHyp.const(env, B.Q.one(), B.Q.nonneg_one(),
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{0}}},
      R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{2}}, hb), Nil{}},
    Con{R.EqHyp{R.QC{q_six()}, R.QAdd{R.QV{1}, R.QC{B.Q.one()}}, R.QV{0}, hdn}, Nil{}},
    Nil{}, {==})

# ----------------------------------------------------------------------------
# 4. Exact Goldilocks Stability Window & Over-Coupling Tearing Theorems
# ----------------------------------------------------------------------------

# THEOREM (GOLDILOCKS STABILITY WINDOW FUSES BOTH CUTS SIMULTANEOUSLY):
# Whenever `n > 0`, `d > 0`, `g > 0`, `d + 1 == n`, `3*(d+g) <= 2*beta*g`
# (lower coupling bound: strong enough to hold bridge), AND `3*(d+g) <= n*beta`
# (upper coupling bound: weak enough not to tear internal primes), BOTH the
# bridge cut AND the transverse cut satisfy `unified <= mitosis` simultaneously!
def goldilocks_window_fuses_both(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  hdn: B.Q.eq(B.Q.add(d, B.Q.one()), n),
  +hn: B.Q.pos(n),
  +hd: B.Q.pos(d),
  hg: B.Q.pos(g),
  hlow: B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))),
  hhigh: B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(n, beta))) ->
  B.PAnd<&2, &2,
    B.Q.le(M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g)),
           M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta)),
    B.Q.le(M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g)),
           M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta))>:
  +hn_nn = B.Q.le_of_lt(B.Q.zero(), n, hn)
  +hd_nn = B.Q.le_of_lt(B.Q.zero(), d, hd)
  B.AndIntro{
    bridge_fuses_of_bound(n, d, g, beta, hn_nn, hlow),
    trans_holds_of_bound(n, d, g, beta, hdn, hn_nn, hd_nn, hhigh)
  }

def goldilocks_window_iff.fwd(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  hdn: B.Q.eq(B.Q.add(d, B.Q.one()), n),
  +hn: B.Q.pos(n), +hd: B.Q.pos(d), hg: B.Q.pos(g),
  pr: B.PAnd<&2, &2,
    B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))),
    B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(n, beta))>) ->
  B.PAnd<&2, &2,
    B.Q.le(M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g)),
           M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta)),
    B.Q.le(M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g)),
           M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta))>:
  match pr:
    case B.AndIntro{hlow, hhigh}:
      goldilocks_window_fuses_both(n, d, g, beta, hdn, hn, hd, hg, hlow, hhigh)

def goldilocks_window_iff.bwd(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  hdn: B.Q.eq(B.Q.add(d, B.Q.one()), n),
  +hn: B.Q.pos(n), +hd: B.Q.pos(d), +hg: B.Q.pos(g),
  pr: B.PAnd<&2, &2,
    B.Q.le(M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g)),
           M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta)),
    B.Q.le(M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g)),
           M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta))>) ->
  B.PAnd<&2, &2,
    B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))),
    B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(n, beta))>:
  match pr:
    case B.AndIntro{hb, ht}:
      +hdg = B.Q.pos_add_pos(d, g, hd, hg)
      B.AndIntro{
        bridge_bound_of_fuses(n, d, g, beta, hn, hdg, hb),
        trans_bound_of_holds(n, d, g, beta, hdn, hn, hd, hdg, ht)
      }

def goldilocks_window_iff(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  +hdn: B.Q.eq(B.Q.add(d, B.Q.one()), n),
  +hn: B.Q.pos(n), +hd: B.Q.pos(d), +hg: B.Q.pos(g)) ->
  B.PAnd<&0, &0,
    B.PAnd<&2, &2,
      B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))),
      B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(n, beta))> ->
    B.PAnd<&2, &2,
      B.Q.le(M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g)),
             M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta)),
      B.Q.le(M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g)),
             M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta))>,
    B.PAnd<&2, &2,
      B.Q.le(M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g)),
             M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta)),
      B.Q.le(M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g)),
             M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta))> ->
    B.PAnd<&2, &2,
      B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))),
      B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(n, beta))>>:
  B.AndIntro{
    pr => goldilocks_window_iff.fwd(n, d, g, beta, hdn, hn, hd, hg, pr),
    pr => goldilocks_window_iff.bwd(n, d, g, beta, hdn, hn, hd, hg, pr)
  }

# Achievability: for EVERY `beta >= beta_min` (`3*(2*d+n) <= 2*n*beta`), the
# exact sweet spot `g* = n/2` sits inside the Goldilocks window and fuses BOTH cuts!
def goldilocks_window_nonempty_at_sweet_spot(+n: B.Q, +d: B.Q, +beta: B.Q,
  hdn: B.Q.eq(B.Q.add(d, B.Q.one()), n),
  +hn: B.Q.pos(n),
  +hd: B.Q.pos(d),
  +hbeta: B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(B.Q.mul(B.Q.two(), d), n)), B.Q.mul(B.Q.mul(B.Q.two(), n), beta))) ->
  B.PAnd<&2, &2,
    B.Q.le(M.spatial_unified_cost(bridge_vA(n, d, B.Q.mul(n, B.Q.half())), bridge_vB(n, d, B.Q.mul(n, B.Q.half()))),
           M.spatial_mitosis_cost(bridge_vA(n, d, B.Q.mul(n, B.Q.half())), bridge_vB(n, d, B.Q.mul(n, B.Q.half())),
             bridge_wCut(n, B.Q.mul(n, B.Q.half())), beta)),
    B.Q.le(M.spatial_unified_cost(trans_vA(d, B.Q.mul(n, B.Q.half())), trans_vB(d, B.Q.mul(n, B.Q.half()))),
           M.spatial_mitosis_cost(trans_vA(d, B.Q.mul(n, B.Q.half())), trans_vB(d, B.Q.mul(n, B.Q.half())),
             trans_wCut(d), beta))>:
  +g = B.Q.mul(n, B.Q.half())
  +hg = B.Q.pos_mul_pos(n, B.Q.half(), hn, B.Q.pos_half())
  +env = {Con{n, Con{d, Con{beta, Nil{}}}} : R.QEnv()}
  +eg = R.QExpr.mul(R.QV{0}, R.QC{B.Q.half()})
  +hlow = R.Ring.q_le_farkas(env,
    R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, eg}},
    R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{2}, eg}},
    B.Q.zero(), B.Q.nonneg_zero(),
    Con{R.LeHyp.const(env, B.Q.half(), B.Q.nonneg_half(),
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{0}}},
      R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{2}}, hbeta), Nil{}},
    Nil{}, Nil{}, {==})
  +hhigh = R.Ring.q_le_farkas(env,
    R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, eg}},
    R.QMul{R.QV{0}, R.QV{2}},
    B.Q.zero(), B.Q.nonneg_zero(),
    Con{R.LeHyp.const(env, B.Q.half(), B.Q.nonneg_half(),
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{0}}},
      R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{2}}, hbeta), Nil{}},
    Nil{}, Nil{}, {==})
  goldilocks_window_fuses_both(n, d, g, beta, hdn, hn, hd, hg, hlow, hhigh)

# Sharpness below `beta_min`: whenever `2*n*beta < 3*(2*d + n)`, EVERY `g > 0`
# constructively breaks strictly on EITHER the bridge cut OR the transverse cut!
def below_beta_min_always_splits.go(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  hdn: B.Q.eq(B.Q.add(d, B.Q.one()), n),
  +hn: B.Q.pos(n), +hd: B.Q.pos(d), +hg: B.Q.pos(g),
  hsub: B.Q.lt(B.Q.mul(B.Q.mul(B.Q.two(), n), beta), B.Q.mul(B.Q.three(), B.Q.add(B.Q.mul(B.Q.two(), d), n))),
  t: B.POr<&2, &2, B.Q.lt(B.Q.mul(B.Q.two(), g), n),
     B.POr<&2, &2, B.Q.eq(B.Q.mul(B.Q.two(), g), n), B.Q.lt(n, B.Q.mul(B.Q.two(), g))>>) ->
  B.POr<&2, &2,
    B.Q.lt(M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta),
           M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g))),
    B.Q.lt(M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta),
           M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g)))>:
  match t:
    case B.OrL{hlt}:
      +hdg = B.Q.pos_add_pos(d, g, hd, hg)
      +env = {Con{n, Con{d, Con{g, Con{beta, Nil{}}}}} : R.QEnv()}
      +ebmin = R.QExpr.mul(R.QC{B.Q.three()}, R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{0}})
      +e2nb = R.QExpr.mul(R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{3})
      +p = B.Q.mul(B.Q.two(), n)
      +hp = B.Q.pos_mul_pos(B.Q.two(), n, B.Q.pos_two(), hn)
      +h2g = B.Q.pos_mul_pos(B.Q.two(), g, B.Q.pos_two(), hg)
      +h6d = B.Q.mul_nonneg(q_six(), d, q_nonneg_six(), B.Q.le_of_lt(B.Q.zero(), d, hd))
      +hscaled = R.Ring.q_lt_farkas(env,
        R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{3}, R.QV{2}}}},
        R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}}},
        R.LtHyp{R.QMul{R.QC{B.Q.two()}, R.QV{2}}, h2g, e2nb, ebmin, hsub},
        B.Q.zero(), B.Q.nonneg_zero(),
        Con{R.LeHyp{R.QMul{R.QC{q_six()}, R.QV{1}}, h6d,
          R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{0}, B.Q.le_of_lt(B.Q.mul(B.Q.two(), g), n, hlt)}, Nil{}},
        Nil{}, Nil{}, {==})
      +hblt = q_lt_mul_pos_cancel_left(p,
        B.Q.mul(B.Q.two(), B.Q.mul(beta, g)), B.Q.mul(B.Q.three(), B.Q.add(d, g)), hp, hscaled)
      B.OrL{bridge_breaks_of_lt(n, d, g, beta, hn, hdg, hblt)}
    case B.OrR{B.OrL{heq}}:
      +hdg = B.Q.pos_add_pos(d, g, hd, hg)
      +env = {Con{n, Con{d, Con{g, Con{beta, Nil{}}}}} : R.QEnv()}
      +ebmin = R.QExpr.mul(R.QC{B.Q.three()}, R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{0}})
      +e2nb = R.QExpr.mul(R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{3})
      +htlt = R.Ring.q_lt_farkas(env,
        R.QMul{R.QV{0}, R.QV{3}},
        R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}},
        R.LtHyp{R.QC{B.Q.half()}, B.Q.pos_half(), e2nb, ebmin, hsub},
        B.Q.zero(), B.Q.nonneg_zero(), Nil{},
        Con{R.EqHyp{R.QMul{R.QC{B.Q.three()}, R.QC{B.Q.half()}}, R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{0}, heq}, Nil{}},
        Nil{}, {==})
      B.OrR{trans_tears_of_lt(n, d, g, beta, hdn, hn, hd, hdg, htlt)}
    case B.OrR{B.OrR{hgt}}:
      +hdg = B.Q.pos_add_pos(d, g, hd, hg)
      +env = {Con{n, Con{d, Con{g, Con{beta, Nil{}}}}} : R.QEnv()}
      +ebmin = R.QExpr.mul(R.QC{B.Q.three()}, R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{0}})
      +e2nb = R.QExpr.mul(R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{3})
      +htlt = R.Ring.q_lt_farkas(env,
        R.QMul{R.QV{0}, R.QV{3}},
        R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, R.QV{2}}},
        R.LtHyp{R.QC{B.Q.half()}, B.Q.pos_half(), e2nb, ebmin, hsub},
        B.Q.zero(), B.Q.nonneg_zero(),
        Con{R.LeHyp.const(env, B.Q.mul(B.Q.three(), B.Q.half()),
          B.Q.mul_nonneg(B.Q.three(), B.Q.half(), q_nonneg_three(), B.Q.nonneg_half()),
          R.QV{0}, R.QMul{R.QC{B.Q.two()}, R.QV{2}}, B.Q.le_of_lt(n, B.Q.mul(B.Q.two(), g), hgt)), Nil{}},
        Nil{}, Nil{}, {==})
      B.OrR{trans_tears_of_lt(n, d, g, beta, hdn, hn, hd, hdg, htlt)}

def below_beta_min_always_splits(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  hdn: B.Q.eq(B.Q.add(d, B.Q.one()), n),
  +hn: B.Q.pos(n), +hd: B.Q.pos(d), +hg: B.Q.pos(g),
  hsub: B.Q.lt(B.Q.mul(B.Q.mul(B.Q.two(), n), beta), B.Q.mul(B.Q.three(), B.Q.add(B.Q.mul(B.Q.two(), d), n)))) ->
  B.POr<&2, &2,
    B.Q.lt(M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta),
           M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g))),
    B.Q.lt(M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta),
           M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g)))>:
  below_beta_min_always_splits.go(n, d, g, beta, hdn, hn, hd, hg, hsub, B.Q.tri(B.Q.mul(B.Q.two(), g), n))

# THEOREM (OVER-COUPLING TEARS INTERNAL PRIMES):
# For ANY fixed `beta`, `n > 0`, `d > 0`, `g > 0`, `d + 1 == n`, whenever
# `n*beta < 3*(d + g)` (over-coupled!), the transverse cut strictly beats
# staying unified (`mitosis < unified`)!
def overcoupling_tears_internal_primes(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  hdn: B.Q.eq(B.Q.add(d, B.Q.one()), n),
  +hn: B.Q.pos(n),
  +hd: B.Q.pos(d),
  +hg: B.Q.pos(g),
  hover: B.Q.lt(B.Q.mul(n, beta), B.Q.mul(B.Q.three(), B.Q.add(d, g)))) ->
  B.Q.lt(
    M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta),
    M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g))):
  trans_tears_of_lt(n, d, g, beta, hdn, hn, hd, B.Q.pos_add_pos(d, g, hd, hg), hover)

# Simultaneous Paradox: EVEN WHEN the bridge is arbitrarily strong
# (`3*(d + g) <= 2*beta*g`, so the bridge holds), over-coupling
# (`n*beta < 3*(d + g)`) strictly tears the internal primes apart!
def overcoupling_bridge_fuses_yet_primes_tear(+n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  hdn: B.Q.eq(B.Q.add(d, B.Q.one()), n),
  +hn: B.Q.pos(n),
  +hd: B.Q.pos(d),
  +hg: B.Q.pos(g),
  hbridge: B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))),
  hover: B.Q.lt(B.Q.mul(n, beta), B.Q.mul(B.Q.three(), B.Q.add(d, g)))) ->
  B.PAnd<&2, &2,
    B.Q.le(M.spatial_unified_cost(bridge_vA(n, d, g), bridge_vB(n, d, g)),
           M.spatial_mitosis_cost(bridge_vA(n, d, g), bridge_vB(n, d, g), bridge_wCut(n, g), beta)),
    B.Q.lt(M.spatial_mitosis_cost(trans_vA(d, g), trans_vB(d, g), trans_wCut(d), beta),
           M.spatial_unified_cost(trans_vA(d, g), trans_vB(d, g)))>:
  B.AndIntro{
    bridge_fuses_of_bound(n, d, g, beta, B.Q.le_of_lt(B.Q.zero(), n, hn), hbridge),
    overcoupling_tears_internal_primes(n, d, g, beta, hdn, hn, hd, hg, hover)
  }

# Inevitability: at EVERY `beta >= beta_min`, over-coupling at `g = n*beta > 0`
# holds the bridge fused YET strictly tears the internal primes apart!
def overcoupling_inevitable_above_beta_min(+n: B.Q, +d: B.Q, +beta: B.Q,
  hdn: B.Q.eq(B.Q.add(d, B.Q.one()), n),
  +hn: B.Q.pos(n),
  +hd: B.Q.pos(d),
  +hbeta: B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(B.Q.mul(B.Q.two(), d), n)), B.Q.mul(B.Q.mul(B.Q.two(), n), beta))) ->
  B.PAnd<&2, &2,
    B.Q.pos(B.Q.mul(n, beta)),
    B.PAnd<&2, &2,
      B.Q.le(M.spatial_unified_cost(bridge_vA(n, d, B.Q.mul(n, beta)), bridge_vB(n, d, B.Q.mul(n, beta))),
             M.spatial_mitosis_cost(bridge_vA(n, d, B.Q.mul(n, beta)), bridge_vB(n, d, B.Q.mul(n, beta)),
               bridge_wCut(n, B.Q.mul(n, beta)), beta)),
      B.Q.lt(M.spatial_mitosis_cost(trans_vA(d, B.Q.mul(n, beta)), trans_vB(d, B.Q.mul(n, beta)), trans_wCut(d), beta),
             M.spatial_unified_cost(trans_vA(d, B.Q.mul(n, beta)), trans_vB(d, B.Q.mul(n, beta))))>>:
  +g = B.Q.mul(n, beta)
  +h2nb_pos = B.Q.lt_le_trans(B.Q.zero(),
    B.Q.mul(B.Q.three(), B.Q.add(B.Q.mul(B.Q.two(), d), n)),
    B.Q.mul(B.Q.mul(B.Q.two(), n), beta),
    B.Q.pos_mul_pos(B.Q.three(), B.Q.add(B.Q.mul(B.Q.two(), d), n), q_pos_three(),
      B.Q.pos_add_pos(B.Q.mul(B.Q.two(), d), n, B.Q.pos_mul_pos(B.Q.two(), d, B.Q.pos_two(), hd), hn)),
    hbeta)
  +hg = q_pos_of_pos_mul_pos(B.Q.two(), g, B.Q.pos_two(),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
      B.Q.mul(B.Q.mul(B.Q.two(), n), beta), B.Q.mul(B.Q.two(), g),
      B.Q.eq_refl(B.Q.zero()), B.Q.mul_assoc(B.Q.two(), n, beta), h2nb_pos))
  +env = {Con{n, Con{d, Con{beta, Nil{}}}} : R.QEnv()}
  +eg = R.QExpr.mul(R.QV{0}, R.QV{2})
  +eslack = R.QExpr.sub(R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{2}},
                        R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{0}}})
  +h12d3n = B.Q.add_nonneg(
    B.Q.mul(B.Q.of_pos(B.Pos.twelve()), d), B.Q.mul(B.Q.three(), n),
    B.Q.mul_nonneg(B.Q.of_pos(B.Pos.twelve()), d, B.Q.le_of_dec(B.Q.zero(), B.Q.of_pos(B.Pos.twelve()), {==}), B.Q.le_of_lt(B.Q.zero(), d, hd)),
    B.Q.mul_nonneg(B.Q.three(), n, q_nonneg_three(), B.Q.le_of_lt(B.Q.zero(), n, hn)))
  +h12dn = B.Q.mul_nonneg(B.Q.of_pos(B.Pos.twelve()), B.Q.mul(d, n),
    B.Q.le_of_dec(B.Q.zero(), B.Q.of_pos(B.Pos.twelve()), {==}),
    B.Q.mul_nonneg(d, n, B.Q.le_of_lt(B.Q.zero(), d, hd), B.Q.le_of_lt(B.Q.zero(), n, hn)))
  +h2n_pos = B.Q.pos_mul_pos(B.Q.two(), n, B.Q.pos_two(), hn)
  +hbridge_scaled = R.Ring.q_le_farkas(env,
    R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, eg}}},
    R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{2}, eg}}},
    B.Q.zero(), B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QAdd{R.QMul{R.QC{B.Q.of_pos(B.Pos.twelve())}, R.QV{1}}, R.QMul{R.QC{B.Q.three()}, R.QV{0}}}, h12d3n,
      R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{0}}},
      R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{2}}, hbeta},
    Con{R.LeHyp{R.QMul{R.QC{B.Q.of_pos(B.Pos.twelve())}, R.QMul{R.QV{1}, R.QV{0}}}, h12dn,
      R.QC{B.Q.zero()}, R.QC{B.Q.one()}, B.Q.nonneg_one()}, Nil{}}},
    Nil{},
    Con{eslack, Con{R.QMul{R.QC{q_six()}, R.QV{1}}, Nil{}}},
    {==})
  +hbridge = B.Q.le_mul_pos_cancel_left(B.Q.mul(B.Q.two(), n),
    B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), B.Q.mul(beta, g)), h2n_pos, hbridge_scaled)
  +hover = R.Ring.q_lt_farkas(env,
    eg, R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{1}, eg}},
    R.LtHyp{R.QC{B.Q.three()}, q_pos_three(), R.QC{B.Q.zero()}, R.QV{1}, hd},
    B.Q.zero(), B.Q.nonneg_zero(),
    Con{R.LeHyp.const(env, B.Q.two(), q_nonneg_two(), R.QC{B.Q.zero()}, eg, B.Q.le_of_lt(B.Q.zero(), g, hg)), Nil{}},
    Nil{}, Nil{}, {==})
  B.AndIntro{hg, overcoupling_bridge_fuses_yet_primes_tear(n, d, g, beta, hdn, hn, hd, hg, hbridge, hover)}

# ----------------------------------------------------------------------------
# 5. Exact `K_4 ⊗_g K_4` Instantiation (`k4_sweet_spot_at_g2_beta_15_4`)
# ----------------------------------------------------------------------------

def k4_beta_min_eq_15_4() ->
  B.PAnd<&2, &2,
    B.Q.eq(beta_min(posq_four(), B.Q.three()), q_fifteen_fourths()),
    B.Q.eq(beta_min_kn(posq_four()), q_fifteen_fourths())>:
  B.AndIntro{{==}, {==}}

def k4_g2_thresholds_equal_15_4() ->
  B.PAnd<&2, &2,
    B.Q.eq(beta_bridge(B.Q.three(), B.PosQ.two()), q_fifteen_fourths()),
    B.Q.eq(beta_trans(posq_four(), B.Q.three(), B.PosQ.two()), q_fifteen_fourths())>:
  +hmin = B.Q.eq_trans(beta_min(posq_four(), B.Q.three()), beta_min_kn(posq_four()), q_fifteen_fourths(),
    beta_min_kn_eq(posq_four(), B.Q.three(), {==}), {==})
  B.AndIntro{
    B.Q.eq_trans(beta_bridge(B.Q.three(), B.PosQ.two()), beta_min(posq_four(), B.Q.three()), q_fifteen_fourths(),
      sweet_spot_bridge_eq_min(posq_four(), B.Q.three(), B.PosQ.two(), {==}), hmin),
    B.Q.eq_trans(beta_trans(posq_four(), B.Q.three(), B.PosQ.two()), beta_min(posq_four(), B.Q.three()), q_fifteen_fourths(),
      sweet_spot_trans_eq_min(posq_four(), B.Q.three(), B.PosQ.two(), {==}), hmin)
  }

def k4_g2_fuses_both_at_15_4() ->
  B.PAnd<&2, &2,
    B.Q.le(M.spatial_unified_cost(bridge_vA(B.Q.four(), B.Q.three(), B.Q.two()), bridge_vB(B.Q.four(), B.Q.three(), B.Q.two())),
           M.spatial_mitosis_cost(bridge_vA(B.Q.four(), B.Q.three(), B.Q.two()), bridge_vB(B.Q.four(), B.Q.three(), B.Q.two()),
             bridge_wCut(B.Q.four(), B.Q.two()), q_fifteen_fourths())),
    B.Q.le(M.spatial_unified_cost(trans_vA(B.Q.three(), B.Q.two()), trans_vB(B.Q.three(), B.Q.two())),
           M.spatial_mitosis_cost(trans_vA(B.Q.three(), B.Q.two()), trans_vB(B.Q.three(), B.Q.two()),
             trans_wCut(B.Q.three()), q_fifteen_fourths()))>:
  goldilocks_window_fuses_both(B.Q.four(), B.Q.three(), B.Q.two(), q_fifteen_fourths(),
    {==},
    B.Q.lt_of_dec(B.Q.zero(), B.Q.four(), {==}),
    q_pos_three(),
    B.Q.pos_two(),
    B.Q.le_of_dec(
      B.Q.mul(B.Q.three(), B.Q.add(B.Q.three(), B.Q.two())),
      B.Q.mul(B.Q.two(), B.Q.mul(q_fifteen_fourths(), B.Q.two())), {==}),
    B.Q.le_of_dec(
      B.Q.mul(B.Q.three(), B.Q.add(B.Q.three(), B.Q.two())),
      B.Q.mul(B.Q.four(), q_fifteen_fourths()), {==}))

def k4_g4_overcoupled_bridge_holds_trans_tears() ->
  B.PAnd<&2, &2,
    B.Q.le(M.spatial_unified_cost(bridge_vA(B.Q.four(), B.Q.three(), B.Q.four()), bridge_vB(B.Q.four(), B.Q.three(), B.Q.four())),
           M.spatial_mitosis_cost(bridge_vA(B.Q.four(), B.Q.three(), B.Q.four()), bridge_vB(B.Q.four(), B.Q.three(), B.Q.four()),
             bridge_wCut(B.Q.four(), B.Q.four()), q_fifteen_fourths())),
    B.Q.lt(M.spatial_mitosis_cost(trans_vA(B.Q.three(), B.Q.four()), trans_vB(B.Q.three(), B.Q.four()),
             trans_wCut(B.Q.three()), q_fifteen_fourths()),
           M.spatial_unified_cost(trans_vA(B.Q.three(), B.Q.four()), trans_vB(B.Q.three(), B.Q.four())))>:
  overcoupling_bridge_fuses_yet_primes_tear(B.Q.four(), B.Q.three(), B.Q.four(), q_fifteen_fourths(),
    {==},
    B.Q.lt_of_dec(B.Q.zero(), B.Q.four(), {==}),
    q_pos_three(),
    B.Q.lt_of_dec(B.Q.zero(), B.Q.four(), {==}),
    B.Q.le_of_dec(
      B.Q.mul(B.Q.three(), B.Q.add(B.Q.three(), B.Q.four())),
      B.Q.mul(B.Q.two(), B.Q.mul(q_fifteen_fourths(), B.Q.four())), {==}),
    B.Q.lt_of_dec(
      B.Q.mul(B.Q.four(), q_fifteen_fourths()),
      B.Q.mul(B.Q.three(), B.Q.add(B.Q.three(), B.Q.four())), {==}))

# Flagship `K_4 ⊗_g K_4` Theorem:
#   1. At sweet spot `g = 2, beta = 15/4`, BOTH `beta_bridge == 15/4` AND `beta_trans == 15/4`
#   2. At sweet spot `g = 2, beta = 15/4`, BOTH bridge and transverse cuts fuse (`unified <= mitosis`)
#   3. At over-coupled `g = 4, beta = 15/4`, bridge holds (`unified <= mitosis`)
#      WHILE the transverse cut strictly tears (`mitosis < unified`)!
def k4_sweet_spot_at_g2_beta_15_4() ->
  B.PAnd<&2, &2,
    B.PAnd<&2, &2,
      B.Q.eq(beta_bridge(B.Q.three(), B.PosQ.two()), q_fifteen_fourths()),
      B.Q.eq(beta_trans(posq_four(), B.Q.three(), B.PosQ.two()), q_fifteen_fourths())>,
    B.PAnd<&2, &2,
      B.PAnd<&2, &2,
        B.Q.le(M.spatial_unified_cost(bridge_vA(B.Q.four(), B.Q.three(), B.Q.two()), bridge_vB(B.Q.four(), B.Q.three(), B.Q.two())),
               M.spatial_mitosis_cost(bridge_vA(B.Q.four(), B.Q.three(), B.Q.two()), bridge_vB(B.Q.four(), B.Q.three(), B.Q.two()),
                 bridge_wCut(B.Q.four(), B.Q.two()), q_fifteen_fourths())),
        B.Q.le(M.spatial_unified_cost(trans_vA(B.Q.three(), B.Q.two()), trans_vB(B.Q.three(), B.Q.two())),
               M.spatial_mitosis_cost(trans_vA(B.Q.three(), B.Q.two()), trans_vB(B.Q.three(), B.Q.two()),
                 trans_wCut(B.Q.three()), q_fifteen_fourths()))>,
      B.PAnd<&2, &2,
        B.Q.le(M.spatial_unified_cost(bridge_vA(B.Q.four(), B.Q.three(), B.Q.four()), bridge_vB(B.Q.four(), B.Q.three(), B.Q.four())),
               M.spatial_mitosis_cost(bridge_vA(B.Q.four(), B.Q.three(), B.Q.four()), bridge_vB(B.Q.four(), B.Q.three(), B.Q.four()),
                 bridge_wCut(B.Q.four(), B.Q.four()), q_fifteen_fourths())),
        B.Q.lt(M.spatial_mitosis_cost(trans_vA(B.Q.three(), B.Q.four()), trans_vB(B.Q.three(), B.Q.four()),
                 trans_wCut(B.Q.three()), q_fifteen_fourths()),
               M.spatial_unified_cost(trans_vA(B.Q.three(), B.Q.four()), trans_vB(B.Q.three(), B.Q.four())))>>>:
  B.AndIntro{
    k4_g2_thresholds_equal_15_4(),
    B.AndIntro{
      k4_g2_fuses_both_at_15_4(),
      k4_g4_overcoupled_bridge_holds_trans_tears()
    }
  }
