import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./naturals.bend as N
import ./primes.bend as P
import ./gauge.bend as G
import ./compass.bend as K

# ============================================================================
# Theory of N (`ToN`) - Category Island: Universal 12-Term A_4 Hurwitz Compass
# Shell Operator (`categories/shells.bend`)
#
# Built directly on `n/base.bend`, `n/ring.bend`, `categories/naturals.bend`,
# and Kernel Pillars (`primes.bend`, `gauge.bend`, `compass.bend`) in 100%
# pure Bend 2: ZERO axioms, ZERO Classical, ZERO `?TODO`, ZERO `@unsafe`,
# mandatory termination.
#
# For EVERY nonzero quaternion `q = (w, x, y, z)` with norm `N(q) = p > 0`
# and EVERY pure spin `v`:
#   - `compass_shell(q, p, v) == compass_eig(q, p) • v`
#   - `compass_shell(q, p, 1) == 1`
#   - Universal shell commutativity `T_{q1} ∘ T_{q2} == T_{q2} ∘ T_{q1}`
#   - Exact specialization to `hecke3` (-1/3), `hecke5` (-1/15), `hecke7` (+3/7)
#   - Universal spectral bounds `-1/3 <= compass_eig(q, p) <= 1` and strict
#     contraction `-1 < -1/3 <= compass_eig(q, p) < 1` for non-scalar `q`,
#     including the infinite anti-boredom breaker family `M + i`.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Universal 12-Term A_4 Hurwitz Compass Shell Operator
# ----------------------------------------------------------------------------

# Klein-4 even sign flips on the pure spin part (x, y, z)
def q_v0(+w: B.Q, +x: B.Q, +y: B.Q, +z: B.Q) -> B.HQ: B.HQ{w, x, y, z}
def q_v1(+w: B.Q, +x: B.Q, +y: B.Q, +z: B.Q) -> B.HQ: B.HQ{w, x, B.Q.neg(y), B.Q.neg(z)}
def q_v2(+w: B.Q, +x: B.Q, +y: B.Q, +z: B.Q) -> B.HQ: B.HQ{w, B.Q.neg(x), y, B.Q.neg(z)}
def q_v3(+w: B.Q, +x: B.Q, +y: B.Q, +z: B.Q) -> B.HQ: B.HQ{w, B.Q.neg(x), B.Q.neg(y), z}

def klein4_conj_sum(+w: B.Q, +x: B.Q, +y: B.Q, +z: B.Q, +v: B.HQ) -> B.HQ:
  B.HQ.add(
    B.HQ.add(G.conjBy(q_v0(w, x, y, z), v), G.conjBy(q_v1(w, x, y, z), v)),
    B.HQ.add(G.conjBy(q_v2(w, x, y, z), v), G.conjBy(q_v3(w, x, y, z), v)))

# Full 12-element alternating tetrahedral group A_4 sum over (x, y, z) cyclic shifts
def a4_conj_sum(+q: B.HQ, +v: B.HQ) -> B.HQ:
  match q:
    case B.HQ{+w, +x, +y, +z}:
      B.HQ.add(
        klein4_conj_sum(w, x, y, z, v),
        B.HQ.add(
          klein4_conj_sum(w, y, z, x, v),
          klein4_conj_sum(w, z, x, y, v)))

def qTwelve() -> B.Q: B.Q.of_pos(B.Pos.of_nat_succ(11n))
def qFour() -> B.Q: B.Q.of_pos(B.Pos.four())
def qNine() -> B.Q: B.Q.of_pos(B.Pos.of_nat_succ(8n))
def qTwelvePos() -> B.PosQ: B.PosQ.of_pos(B.Pos.of_nat_succ(11n))
def qThreePos() -> B.PosQ: B.PosQ.of_pos(B.Pos.three())
def qNineFourths() -> B.Q: B.Q{B.Z.of_pos(B.Pos.of_nat_succ(8n)), B.Pos.four()}
def qFourThirds() -> B.Q: B.Q{B.Z.of_pos(B.Pos.four()), B.Pos.three()}
def qNinth() -> B.Q: B.Q{B.Z.one(), B.Pos.of_nat_succ(8n)}
def qTwoTwoFifth() -> B.Q: B.Q{B.Z.one(), B.Pos.mul(B.Pos.of_nat_succ(14n), B.Pos.of_nat_succ(14n))}
def qNineFortyNinth() -> B.Q: B.Q{B.Z.of_pos(B.Pos.of_nat_succ(8n)), B.Pos.mul(B.Pos.seven(), B.Pos.seven())}
def qFiveTwentyFirst() -> B.Q: B.Q{B.Z.of_pos(B.Pos.five()), B.Pos.mul(B.Pos.three(), B.Pos.seven())}

# Pure spin norm squared: x^2 + y^2 + z^2
def pure_norm_sq(+q: B.HQ) -> B.Q:
  match q:
    case B.HQ{_, +x, +y, +z}:
      B.Q.add(B.Q.sq(x), B.Q.add(B.Q.sq(y), B.Q.sq(z)))

def pure_norm_sq_nonneg(+q: B.HQ) -> B.Q.nonneg(pure_norm_sq(q)):
  match q:
    case B.HQ{_, +x, +y, +z}:
      B.Q.add_nonneg(B.Q.sq(x), B.Q.add(B.Q.sq(y), B.Q.sq(z)),
        B.Q.sq_nonneg(x), B.Q.add_nonneg(B.Q.sq(y), B.Q.sq(z), B.Q.sq_nonneg(y), B.Q.sq_nonneg(z)))

# Exact unnormalized eigenvalue numerator: 4*w^2 - N(q)
def compass_eig_num(+q: B.HQ) -> B.Q:
  B.Q.sub(B.Q.mul(qFour(), B.Q.sq(B.HQ.w(q))), B.HQ.norm_sq(q))

# Exact normalized A_4 Compass Shell operator & exact eigenvalue for any q with norm p > 0
def compass_shell(+q: B.HQ, +p: B.PosQ, +v: B.HQ) -> B.HQ:
  B.HQ.scale(B.Q.inv_posq(B.PosQ.mul(qTwelvePos(), p)), a4_conj_sum(q, v))

def compass_eig(+q: B.HQ, +p: B.PosQ) -> B.Q:
  B.Q.mul(compass_eig_num(q), B.Q.inv_posq(B.PosQ.mul(qThreePos(), p)))

# Exact Compass spectral gap: mu(q) = 1 - lambda(q) = 4*(x^2+y^2+z^2) / (3*N(q))
def compass_gap(+q: B.HQ, +p: B.PosQ) -> B.Q:
  B.Q.sub(B.Q.one(), compass_eig(q, p))

# Reflective HExpr builder for Klein-4 and A_4 conjugation sums
def h_conj_by(+eq: R.HExpr, +ev: R.HExpr) -> R.HExpr:
  R.HExpr.mul(R.HExpr.mul(eq, ev), R.HExpr.conj(eq))

def h_klein4_sum(+ew: R.QExpr, +ex: R.QExpr, +ey: R.QExpr, +ez: R.QExpr, +ev: R.HExpr) -> R.HExpr:
  R.HExpr.add(
    R.HExpr.add(
      h_conj_by(R.HExpr{ew, ex, ey, ez}, ev),
      h_conj_by(R.HExpr{ew, ex, R.QNeg{ey}, R.QNeg{ez}}, ev)),
    R.HExpr.add(
      h_conj_by(R.HExpr{ew, R.QNeg{ex}, ey, R.QNeg{ez}}, ev),
      h_conj_by(R.HExpr{ew, R.QNeg{ex}, R.QNeg{ey}, ez}, ev)))

def h_a4_sum(+ew: R.QExpr, +ex: R.QExpr, +ey: R.QExpr, +ez: R.QExpr, +ev: R.HExpr) -> R.HExpr:
  R.HExpr.add(
    h_klein4_sum(ew, ex, ey, ez, ev),
    R.HExpr.add(
      h_klein4_sum(ew, ey, ez, ex, ev),
      h_klein4_sum(ew, ez, ex, ey, ev)))

# Core algebraic identity for A_4 sum on ANY pure spin `v`:
#   `a4_conj_sum(q, v) == (4 * (4*w^2 - N(q))) • v`!
def a4_conj_sum_pure(+q: B.HQ, +v: B.HQ, hv: B.HQ.is_pure(v)) ->
  B.HQ.eq(a4_conj_sum(q, v), B.HQ.scale(B.Q.mul(qFour(), compass_eig_num(q)), v)):
  match q v hv:
    case B.HQ{+qw, +qx, +qy, +qz} B.HQ{+vw, +vx, +vy, +vz} hv:
      +env = P.h_env2(B.HQ{qw, qx, qy, qz}, B.HQ{vw, vx, vy, vz})
      +ew = {R.QV{0} : R.QExpr}
      +ex = {R.QV{1} : R.QExpr}
      +ey = {R.QV{2} : R.QExpr}
      +ez = {R.QV{3} : R.QExpr}
      +ev = P.h_v1()
      +lhs = h_a4_sum(ew, ex, ey, ez, ev)
      +eq_norm = R.HExpr.norm_sq(P.h_v0())
      +enum = {R.QSub{R.QMul{R.QC{qFour()}, R.QExpr.sq(ew)}, eq_norm} : R.QExpr}
      +rhs = R.HExpr.scale(R.QMul{R.QC{qFour()}, enum}, ev)
      # On w-coordinate: lhs_w = 12 * N(q) * vw, rhs_w = 4 * (4*w^2 - N(q)) * vw;
      # difference = (16*N(q) - 16*w^2) * vw == 0 since vw == 0!
      +cof_w = {R.QSub{R.QMul{R.QC{B.Q.of_pos(B.Pos.of_nat_succ(15n))}, eq_norm},
                       R.QMul{R.QC{B.Q.of_pos(B.Pos.of_nat_succ(15n))}, R.QExpr.sq(ew)}} : R.QExpr}
      +hsw = {Con{R.EqHyp{cof_w, R.QV{4}, R.QC{B.Q.zero()}, hv}, Nil{}} : List<&2, R.EqHyp<env>>}
      R.Ring.h_eq(env, lhs, rhs, hsw, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

# Core algebraic identity for A_4 sum on scalar `1`:
#   `a4_conj_sum(q, 1) == (12 * N(q)) • 1`!
def a4_conj_sum_one(+q: B.HQ) ->
  B.HQ.eq(a4_conj_sum(q, B.HQ.one()), B.HQ.scale(B.Q.mul(qTwelve(), B.HQ.norm_sq(q)), B.HQ.one())):
  match q:
    case B.HQ{+qw, +qx, +qy, +qz}:
      +env = P.h_env1(B.HQ{qw, qx, qy, qz})
      +lhs = h_a4_sum(R.QV{0}, R.QV{1}, R.QV{2}, R.QV{3}, R.HExpr.one())
      +rhs = R.HExpr.scale(R.QMul{R.QC{qTwelve()}, R.HExpr.norm_sq(P.h_v0())}, R.HExpr.one())
      P.h_eq_pure(env, lhs, rhs, {==}, {==}, {==}, {==})

# Helper: `4 * inv(12 * p) == inv(3 * p)`!
def q_four_inv_12p(+p: B.PosQ) ->
  B.Q.eq(B.Q.mul(B.Q.inv_posq(B.PosQ.mul(qTwelvePos(), p)), qFour()), B.Q.inv_posq(B.PosQ.mul(qThreePos(), p))):
  +p12 = B.PosQ.mul(qTwelvePos(), p)
  +p3 = B.PosQ.mul(qThreePos(), p)
  +i12 = B.Q.inv_posq(p12)
  +i3 = B.Q.inv_posq(p3)
  +qp = B.Q.of_posq(p)
  +h12 = B.Q.mul_inv_posq(p12)
  +h3 = B.Q.mul_inv_posq(p3)
  +hm12 = B.PosQ.q_mul(qTwelvePos(), p)
  +hm3 = B.PosQ.q_mul(qThreePos(), p)
  # Vars: 0:i12, 1:i3, 2:q(p12), 3:q(p3), 4:qp
  # e1 - e2 = 4*i12 - i3 = (4*i12 - i3)*(q(p3)*i3 - 1 + 1) ... cleanly:
  # 4*i12 - i3 == (4*i12)*(1 - q(p3)*i3) + i3*(q(p12)*i12 - 1) + i12*i3*(4*q(p3) - q(p12))
  #            == -4*i12*(q(p3)*i3 - 1) + i3*(q(p12)*i12 - 1) + i12*i3*(4*(q(p3) - 3*qp) - (q(p12) - 12*qp))!
  +env = {Con{i12, Con{i3, Con{B.Q.of_posq(p12), Con{B.Q.of_posq(p3), Con{qp, Nil{}}}}}} : R.QEnv()}
  +hs = {Con{R.EqHyp{R.QNeg{R.QMul{R.QC{qFour()}, R.QV{0}}}, R.QMul{R.QV{3}, R.QV{1}}, R.QC{B.Q.one()}, h3},
         Con{R.EqHyp{R.QV{1}, R.QMul{R.QV{2}, R.QV{0}}, R.QC{B.Q.one()}, h12},
         Con{R.EqHyp{R.QMul{R.QC{qFour()}, R.QMul{R.QV{0}, R.QV{1}}}, R.QV{3}, R.QMul{R.QC{B.Q.three()}, R.QV{4}}, hm3},
         Con{R.EqHyp{R.QNeg{R.QMul{R.QV{0}, R.QV{1}}}, R.QV{2}, R.QMul{R.QC{qTwelve()}, R.QV{4}}, hm12}, Nil{}}}}} : List<&2, R.EqHyp<env>>}
  R.Ring.q_eq_ideal(env, R.QMul{R.QV{0}, R.QC{qFour()}}, R.QV{1}, hs, {==})

# THEOREM 1.1 (UNIVERSAL COMPASS SHELL EIGENVALUE THEOREM):
# For EVERY quaternion `q` with norm `N(q) == p > 0` and EVERY pure spin `v`:
#   `compass_shell(q, p, v) == compass_eig(q, p) • v`!
def compass_shell_exact_eigenvalue(+q: B.HQ, +p: B.PosQ, +v: B.HQ, hv: B.HQ.is_pure(v)) ->
  B.HQ.eq(compass_shell(q, p, v), B.HQ.scale(compass_eig(q, p), v)):
  +i12 = B.Q.inv_posq(B.PosQ.mul(qTwelvePos(), p))
  +i3 = B.Q.inv_posq(B.PosQ.mul(qThreePos(), p))
  +en = compass_eig_num(q)
  +hsum = a4_conj_sum_pure(q, v, hv)
  +h4i = q_four_inv_12p(p)
  +hcoef = B.Q.eq_trans(B.Q.mul(i12, B.Q.mul(qFour(), en)), B.Q.mul(B.Q.mul(i12, qFour()), en), B.Q.mul(en, i3),
    R.Ring.q_eq({Con{i12, Con{en, Nil{}}} : R.QEnv()},
      R.QMul{R.QV{0}, R.QMul{R.QC{qFour()}, R.QV{1}}}, R.QMul{R.QMul{R.QV{0}, R.QC{qFour()}}, R.QV{1}}, {==}),
    B.Q.eq_trans(B.Q.mul(B.Q.mul(i12, qFour()), en), B.Q.mul(i3, en), B.Q.mul(en, i3),
      B.Q.mul_congr(B.Q.mul(i12, qFour()), i3, en, en, h4i, B.Q.eq_refl(en)),
      B.Q.mul_comm(i3, en)))
  B.HQ.eq_trans(
    B.HQ.scale(i12, a4_conj_sum(q, v)),
    B.HQ.scale(i12, B.HQ.scale(B.Q.mul(qFour(), en), v)),
    B.HQ.scale(B.Q.mul(en, i3), v),
    P.hScale_congr(i12, i12, a4_conj_sum(q, v), B.HQ.scale(B.Q.mul(qFour(), en), v), B.Q.eq_refl(i12), hsum),
    B.HQ.eq_trans(
      B.HQ.scale(i12, B.HQ.scale(B.Q.mul(qFour(), en), v)),
      B.HQ.scale(B.Q.mul(i12, B.Q.mul(qFour(), en)), v),
      B.HQ.scale(B.Q.mul(en, i3), v),
      P.hScale_scale(i12, B.Q.mul(qFour(), en), v),
      P.hScale_congr(B.Q.mul(i12, B.Q.mul(qFour(), en)), B.Q.mul(en, i3), v, v, hcoef, B.HQ.eq_refl(v))))

# THEOREM 1.2 (UNIVERSAL SCALAR PRESERVATION):
# For EVERY quaternion `q` with `N(q) == of_posq(p)`: `compass_shell(q, p, 1) == 1`!
def compass_shell_preserves_scalar(+q: B.HQ, +p: B.PosQ, hp: B.Q.eq(B.HQ.norm_sq(q), B.Q.of_posq(p))) ->
  B.HQ.eq(compass_shell(q, p, B.HQ.one()), B.HQ.one()):
  +p12 = B.PosQ.mul(qTwelvePos(), p)
  +i12 = B.Q.inv_posq(p12)
  +h12 = B.Q.mul_inv_posq(p12)
  +hm12 = B.PosQ.q_mul(qTwelvePos(), p)
  +env = {Con{i12, Con{B.HQ.norm_sq(q), Con{B.Q.of_posq(p), Con{B.Q.of_posq(p12), Nil{}}}}} : R.QEnv()}
  +hs = {Con{R.EqHyp{R.QMul{R.QC{qTwelve()}, R.QV{0}}, R.QV{1}, R.QV{2}, hp},
         Con{R.EqHyp{R.QNeg{R.QV{0}}, R.QV{3}, R.QMul{R.QC{qTwelve()}, R.QV{2}}, hm12},
         Con{R.EqHyp{R.QC{B.Q.one()}, R.QMul{R.QV{3}, R.QV{0}}, R.QC{B.Q.one()}, h12}, Nil{}}}} : List<&2, R.EqHyp<env>>}
  +h1 = R.Ring.q_eq_ideal(env, R.QMul{R.QV{0}, R.QMul{R.QC{qTwelve()}, R.QV{1}}}, R.QC{B.Q.one()}, hs, {==})
  B.HQ.eq_trans(
    B.HQ.scale(i12, a4_conj_sum(q, B.HQ.one())),
    B.HQ.scale(i12, B.HQ.scale(B.Q.mul(qTwelve(), B.HQ.norm_sq(q)), B.HQ.one())),
    B.HQ.one(),
    P.hScale_congr(i12, i12, a4_conj_sum(q, B.HQ.one()), B.HQ.scale(B.Q.mul(qTwelve(), B.HQ.norm_sq(q)), B.HQ.one()),
      B.Q.eq_refl(i12), a4_conj_sum_one(q)),
    B.HQ.eq_trans(
      B.HQ.scale(i12, B.HQ.scale(B.Q.mul(qTwelve(), B.HQ.norm_sq(q)), B.HQ.one())),
      B.HQ.scale(B.Q.mul(i12, B.Q.mul(qTwelve(), B.HQ.norm_sq(q))), B.HQ.one()),
      B.HQ.one(),
      P.hScale_scale(i12, B.Q.mul(qTwelve(), B.HQ.norm_sq(q)), B.HQ.one()),
      B.HQ.eq_trans(
        B.HQ.scale(B.Q.mul(i12, B.Q.mul(qTwelve(), B.HQ.norm_sq(q))), B.HQ.one()),
        B.HQ.scale(B.Q.one(), B.HQ.one()),
        B.HQ.one(),
        P.hScale_congr(B.Q.mul(i12, B.Q.mul(qTwelve(), B.HQ.norm_sq(q))), B.Q.one(), B.HQ.one(), B.HQ.one(), h1, B.HQ.eq_refl(B.HQ.one())),
        P.hScale_one_id(B.HQ.one()))))

# Helper: congruence of `compass_shell` on its spin argument
def a4_conj_sum_congr(+q: B.HQ, +v1: B.HQ, +v2: B.HQ, +hv: B.HQ.eq(v1, v2)) ->
  B.HQ.eq(a4_conj_sum(q, v1), a4_conj_sum(q, v2)):
  match q:
    case B.HQ{+w, +x, +y, +z}:
      +hk1 = P.hAdd_congr(
        B.HQ.add(G.conjBy(q_v0(w, x, y, z), v1), G.conjBy(q_v1(w, x, y, z), v1)),
        B.HQ.add(G.conjBy(q_v0(w, x, y, z), v2), G.conjBy(q_v1(w, x, y, z), v2)),
        B.HQ.add(G.conjBy(q_v2(w, x, y, z), v1), G.conjBy(q_v3(w, x, y, z), v1)),
        B.HQ.add(G.conjBy(q_v2(w, x, y, z), v2), G.conjBy(q_v3(w, x, y, z), v2)),
        P.hAdd_congr(G.conjBy(q_v0(w, x, y, z), v1), G.conjBy(q_v0(w, x, y, z), v2),
          G.conjBy(q_v1(w, x, y, z), v1), G.conjBy(q_v1(w, x, y, z), v2),
          G.conjBy_congr(q_v0(w, x, y, z), v1, v2, hv), G.conjBy_congr(q_v1(w, x, y, z), v1, v2, hv)),
        P.hAdd_congr(G.conjBy(q_v2(w, x, y, z), v1), G.conjBy(q_v2(w, x, y, z), v2),
          G.conjBy(q_v3(w, x, y, z), v1), G.conjBy(q_v3(w, x, y, z), v2),
          G.conjBy_congr(q_v2(w, x, y, z), v1, v2, hv), G.conjBy_congr(q_v3(w, x, y, z), v1, v2, hv)))
      +hk2 = P.hAdd_congr(
        B.HQ.add(G.conjBy(q_v0(w, y, z, x), v1), G.conjBy(q_v1(w, y, z, x), v1)),
        B.HQ.add(G.conjBy(q_v0(w, y, z, x), v2), G.conjBy(q_v1(w, y, z, x), v2)),
        B.HQ.add(G.conjBy(q_v2(w, y, z, x), v1), G.conjBy(q_v3(w, y, z, x), v1)),
        B.HQ.add(G.conjBy(q_v2(w, y, z, x), v2), G.conjBy(q_v3(w, y, z, x), v2)),
        P.hAdd_congr(G.conjBy(q_v0(w, y, z, x), v1), G.conjBy(q_v0(w, y, z, x), v2),
          G.conjBy(q_v1(w, y, z, x), v1), G.conjBy(q_v1(w, y, z, x), v2),
          G.conjBy_congr(q_v0(w, y, z, x), v1, v2, hv), G.conjBy_congr(q_v1(w, y, z, x), v1, v2, hv)),
        P.hAdd_congr(G.conjBy(q_v2(w, y, z, x), v1), G.conjBy(q_v2(w, y, z, x), v2),
          G.conjBy(q_v3(w, y, z, x), v1), G.conjBy(q_v3(w, y, z, x), v2),
          G.conjBy_congr(q_v2(w, y, z, x), v1, v2, hv), G.conjBy_congr(q_v3(w, y, z, x), v1, v2, hv)))
      +hk3 = P.hAdd_congr(
        B.HQ.add(G.conjBy(q_v0(w, z, x, y), v1), G.conjBy(q_v1(w, z, x, y), v1)),
        B.HQ.add(G.conjBy(q_v0(w, z, x, y), v2), G.conjBy(q_v1(w, z, x, y), v2)),
        B.HQ.add(G.conjBy(q_v2(w, z, x, y), v1), G.conjBy(q_v3(w, z, x, y), v1)),
        B.HQ.add(G.conjBy(q_v2(w, z, x, y), v2), G.conjBy(q_v3(w, z, x, y), v2)),
        P.hAdd_congr(G.conjBy(q_v0(w, z, x, y), v1), G.conjBy(q_v0(w, z, x, y), v2),
          G.conjBy(q_v1(w, z, x, y), v1), G.conjBy(q_v1(w, z, x, y), v2),
          G.conjBy_congr(q_v0(w, z, x, y), v1, v2, hv), G.conjBy_congr(q_v1(w, z, x, y), v1, v2, hv)),
        P.hAdd_congr(G.conjBy(q_v2(w, z, x, y), v1), G.conjBy(q_v2(w, z, x, y), v2),
          G.conjBy(q_v3(w, z, x, y), v1), G.conjBy(q_v3(w, z, x, y), v2),
          G.conjBy_congr(q_v2(w, z, x, y), v1, v2, hv), G.conjBy_congr(q_v3(w, z, x, y), v1, v2, hv)))
      P.hAdd_congr(
        klein4_conj_sum(w, x, y, z, v1), klein4_conj_sum(w, x, y, z, v2),
        B.HQ.add(klein4_conj_sum(w, y, z, x, v1), klein4_conj_sum(w, z, x, y, v1)),
        B.HQ.add(klein4_conj_sum(w, y, z, x, v2), klein4_conj_sum(w, z, x, y, v2)),
        hk1,
        P.hAdd_congr(klein4_conj_sum(w, y, z, x, v1), klein4_conj_sum(w, y, z, x, v2),
          klein4_conj_sum(w, z, x, y, v1), klein4_conj_sum(w, z, x, y, v2), hk2, hk3))

def compass_shell_congr(+q: B.HQ, +p: B.PosQ, +v1: B.HQ, +v2: B.HQ, +hv: B.HQ.eq(v1, v2)) ->
  B.HQ.eq(compass_shell(q, p, v1), compass_shell(q, p, v2)):
  +s = B.Q.inv_posq(B.PosQ.mul(qTwelvePos(), p))
  P.hScale_congr(s, s, a4_conj_sum(q, v1), a4_conj_sum(q, v2), B.Q.eq_refl(s), a4_conj_sum_congr(q, v1, v2, hv))

# THEOREM 1.3 (UNIVERSAL COMPASS SHELL COMMUTATIVITY):
# For EVERY pair of nonzero quaternions (q1, p1), (q2, p2) and EVERY pure spin `v`:
#   `T_{q1}(T_{q2}(v)) == T_{q2}(T_{q1}(v)) == (lambda(q1) * lambda(q2)) • v`!
def compass_shells_commute(+q1: B.HQ, +p1: B.PosQ, +q2: B.HQ, +p2: B.PosQ, +v: B.HQ, +hv: B.HQ.is_pure(v)) ->
  B.PAnd<&2, &2,
    B.HQ.eq(compass_shell(q1, p1, compass_shell(q2, p2, v)), B.HQ.scale(B.Q.mul(compass_eig(q1, p1), compass_eig(q2, p2)), v)),
    B.HQ.eq(compass_shell(q1, p1, compass_shell(q2, p2, v)), compass_shell(q2, p2, compass_shell(q1, p1, v)))>:
  +e1 = compass_eig(q1, p1)
  +e2 = compass_eig(q2, p2)
  +h1 = compass_shell_exact_eigenvalue(q1, p1, v, hv)
  +h2 = compass_shell_exact_eigenvalue(q2, p2, v, hv)
  +h12 = B.HQ.eq_trans(
    compass_shell(q1, p1, compass_shell(q2, p2, v)),
    compass_shell(q1, p1, B.HQ.scale(e2, v)),
    B.HQ.scale(B.Q.mul(e1, e2), v),
    compass_shell_congr(q1, p1, compass_shell(q2, p2, v), B.HQ.scale(e2, v), h2),
    B.HQ.eq_trans(
      compass_shell(q1, p1, B.HQ.scale(e2, v)),
      B.HQ.scale(e1, B.HQ.scale(e2, v)),
      B.HQ.scale(B.Q.mul(e1, e2), v),
      compass_shell_exact_eigenvalue(q1, p1, B.HQ.scale(e2, v), K.pure_scale_is_pure(e2, v, hv)),
      P.hScale_scale(e1, e2, v)))
  +h21 = B.HQ.eq_trans(
    compass_shell(q2, p2, compass_shell(q1, p1, v)),
    compass_shell(q2, p2, B.HQ.scale(e1, v)),
    B.HQ.scale(B.Q.mul(e1, e2), v),
    compass_shell_congr(q2, p2, compass_shell(q1, p1, v), B.HQ.scale(e1, v), h1),
    B.HQ.eq_trans(
      compass_shell(q2, p2, B.HQ.scale(e1, v)),
      B.HQ.scale(e2, B.HQ.scale(e1, v)),
      B.HQ.scale(B.Q.mul(e1, e2), v),
      compass_shell_exact_eigenvalue(q2, p2, B.HQ.scale(e1, v), K.pure_scale_is_pure(e1, v, hv)),
      B.HQ.eq_trans(B.HQ.scale(e2, B.HQ.scale(e1, v)), B.HQ.scale(B.Q.mul(e2, e1), v), B.HQ.scale(B.Q.mul(e1, e2), v),
        P.hScale_scale(e2, e1, v), P.hScale_congr(B.Q.mul(e2, e1), B.Q.mul(e1, e2), v, v, B.Q.mul_comm(e2, e1), B.HQ.eq_refl(v)))))
  B.AndIntro{h12, B.HQ.eq_trans(compass_shell(q1, p1, compass_shell(q2, p2, v)), B.HQ.scale(B.Q.mul(e1, e2), v),
    compass_shell(q2, p2, compass_shell(q1, p1, v)), h12,
    B.HQ.eq_sym(compass_shell(q2, p2, compass_shell(q1, p1, v)), B.HQ.scale(B.Q.mul(e1, e2), v), h21))}

# Exact Specialization to Canonical LPS Hurwitz Primes T3, T5, T7 & Infinite Anti-Boredom Tower M + i!
def q_prime3() -> B.HQ: B.HQ{B.Q.zero(), B.Q.one(), B.Q.one(), B.Q.one()}
def q_prime5() -> B.HQ: B.HQ{B.Q.one(), B.Q.two(), B.Q.zero(), B.Q.zero()}
def q_prime7() -> B.HQ: B.HQ{B.Q.two(), B.Q.one(), B.Q.one(), B.Q.one()}
def p_three() -> B.PosQ: B.PosQ.of_pos(B.Pos.three())
def p_five() -> B.PosQ: B.PosQ.of_pos(B.Pos.five())
def p_seven() -> B.PosQ: B.PosQ.of_pos(B.Pos.seven())

def compass_eig_T3() -> B.Q.eq(compass_eig(q_prime3(), p_three()), G.qNegThird()): {==}
def compass_eig_T5() -> B.Q.eq(compass_eig(q_prime5(), p_five()), G.qNegFifteenth()): {==}
def compass_eig_T7() -> B.Q.eq(compass_eig(q_prime7(), p_seven()), K.qThreeSevenths()): {==}

def compass_shell_matches_hecke3(+v: B.HQ, +hv: B.HQ.is_pure(v)) ->
  B.HQ.eq(compass_shell(q_prime3(), p_three(), v), G.hecke3(v)):
  B.HQ.eq_trans(compass_shell(q_prime3(), p_three(), v), B.HQ.scale(G.qNegThird(), v), G.hecke3(v),
    B.HQ.eq_trans(compass_shell(q_prime3(), p_three(), v), B.HQ.scale(compass_eig(q_prime3(), p_three()), v), B.HQ.scale(G.qNegThird(), v),
      compass_shell_exact_eigenvalue(q_prime3(), p_three(), v, hv),
      P.hScale_congr(compass_eig(q_prime3(), p_three()), G.qNegThird(), v, v, compass_eig_T3(), B.HQ.eq_refl(v))),
    B.HQ.eq_sym(G.hecke3(v), B.HQ.scale(G.qNegThird(), v), G.hecke3_contracts_pure_spin(v, hv)))

def compass_shell_matches_hecke5(+v: B.HQ, +hv: B.HQ.is_pure(v)) ->
  B.HQ.eq(compass_shell(q_prime5(), p_five(), v), G.hecke5(v)):
  B.HQ.eq_trans(compass_shell(q_prime5(), p_five(), v), B.HQ.scale(G.qNegFifteenth(), v), G.hecke5(v),
    B.HQ.eq_trans(compass_shell(q_prime5(), p_five(), v), B.HQ.scale(compass_eig(q_prime5(), p_five()), v), B.HQ.scale(G.qNegFifteenth(), v),
      compass_shell_exact_eigenvalue(q_prime5(), p_five(), v, hv),
      P.hScale_congr(compass_eig(q_prime5(), p_five()), G.qNegFifteenth(), v, v, compass_eig_T5(), B.HQ.eq_refl(v))),
    B.HQ.eq_sym(G.hecke5(v), B.HQ.scale(G.qNegFifteenth(), v), G.hecke5_contracts_pure_spin(v, hv)))

def compass_shell_matches_hecke7(+v: B.HQ, +hv: B.HQ.is_pure(v)) ->
  B.HQ.eq(compass_shell(q_prime7(), p_seven(), v), K.hecke7(v)):
  B.HQ.eq_trans(compass_shell(q_prime7(), p_seven(), v), B.HQ.scale(K.qThreeSevenths(), v), K.hecke7(v),
    B.HQ.eq_trans(compass_shell(q_prime7(), p_seven(), v), B.HQ.scale(compass_eig(q_prime7(), p_seven()), v), B.HQ.scale(K.qThreeSevenths(), v),
      compass_shell_exact_eigenvalue(q_prime7(), p_seven(), v, hv),
      P.hScale_congr(compass_eig(q_prime7(), p_seven()), K.qThreeSevenths(), v, v, compass_eig_T7(), B.HQ.eq_refl(v))),
    B.HQ.eq_sym(K.hecke7(v), B.HQ.scale(K.qThreeSevenths(), v), K.hecke7_contracts_pure_spin(v, hv)))

# Exact Universal Bounds: -1/3 <= compass_eig(q, p) <= 1 AND
#   `compass_gap(q, p) == 4 * pure_norm_sq(q) * inv(3*p)`!
def compass_gap_exact(+q: B.HQ, +p: B.PosQ, hp: B.Q.eq(B.HQ.norm_sq(q), B.Q.of_posq(p))) ->
  B.Q.eq(compass_gap(q, p), B.Q.mul(B.Q.mul(qFour(), pure_norm_sq(q)), B.Q.inv_posq(B.PosQ.mul(qThreePos(), p)))):
  match q hp:
    case B.HQ{+qw, +qx, +qy, +qz} hp:
      +p3 = B.PosQ.mul(qThreePos(), p)
      +i3 = B.Q.inv_posq(p3)
      +h3 = B.Q.mul_inv_posq(p3)
      +hm3 = B.PosQ.q_mul(qThreePos(), p)
      # Vars: 0:qw, 1:qx, 2:qy, 3:qz, 4:i3, 5:q(p3), 6:q(p)
      +env = {Con{qw, Con{qx, Con{qy, Con{qz, Con{i3, Con{B.Q.of_posq(p3), Con{B.Q.of_posq(p), Nil{}}}}}}}} : R.QEnv()}
      +enorm = R.HExpr.norm_sq(P.h_v0())
      +epure = {R.QAdd{R.QExpr.sq(R.QV{1}), R.QAdd{R.QExpr.sq(R.QV{2}), R.QExpr.sq(R.QV{3})}} : R.QExpr}
      +hs = {Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QMul{R.QV{5}, R.QV{4}}, R.QC{B.Q.one()}, h3},
             Con{R.EqHyp{R.QV{4}, R.QV{5}, R.QMul{R.QC{B.Q.three()}, R.QV{6}}, hm3},
             Con{R.EqHyp{R.QNeg{R.QMul{R.QC{B.Q.three()}, R.QV{4}}}, enorm, R.QV{6}, hp}, Nil{}}}} : List<&2, R.EqHyp<env>>}
      R.Ring.q_eq_ideal(env,
        R.QSub{R.QC{B.Q.one()}, R.QMul{R.QSub{R.QMul{R.QC{qFour()}, R.QExpr.sq(R.QV{0})}, enorm}, R.QV{4}}},
        R.QMul{R.QMul{R.QC{qFour()}, epure}, R.QV{4}}, hs, {==})

def compass_eig_add_third_exact(+q: B.HQ, +p: B.PosQ, hp: B.Q.eq(B.HQ.norm_sq(q), B.Q.of_posq(p))) ->
  B.Q.eq(B.Q.add(compass_eig(q, p), G.qThird()), B.Q.mul(B.Q.mul(qFour(), B.Q.sq(B.HQ.w(q))), B.Q.inv_posq(B.PosQ.mul(qThreePos(), p)))):
  +p3 = B.PosQ.mul(qThreePos(), p)
  +i3 = B.Q.inv_posq(p3)
  +h3 = B.Q.mul_inv_posq(p3)
  +hm3 = B.PosQ.q_mul(qThreePos(), p)
  +env = {Con{B.HQ.w(q), Con{B.HQ.norm_sq(q), Con{i3, Con{B.Q.of_posq(p3), Con{B.Q.of_posq(p), Nil{}}}}}} : R.QEnv()}
  +hs = {Con{R.EqHyp{R.QC{G.qNegThird()}, R.QMul{R.QV{3}, R.QV{2}}, R.QC{B.Q.one()}, h3},
         Con{R.EqHyp{R.QMul{R.QC{G.qThird()}, R.QV{2}}, R.QV{3}, R.QMul{R.QC{B.Q.three()}, R.QV{4}}, hm3},
         Con{R.EqHyp{R.QNeg{R.QV{2}}, R.QV{1}, R.QV{4}, hp}, Nil{}}}} : List<&2, R.EqHyp<env>>}
  R.Ring.q_eq_ideal(env,
    R.QAdd{R.QMul{R.QSub{R.QMul{R.QC{qFour()}, R.QExpr.sq(R.QV{0})}, R.QV{1}}, R.QV{2}}, R.QC{G.qThird()}},
    R.QMul{R.QMul{R.QC{qFour()}, R.QExpr.sq(R.QV{0})}, R.QV{2}}, hs, {==})

# THEOREM 1.4 (UNIVERSAL SPECTRAL BOUNDS & NON-SCALAR STRICT CONTRACTION):
# For EVERY nonzero quaternion `q` with norm `p`:
#   `-1/3 <= compass_eig(q, p) <= 1`, and if `pure_norm_sq(q) > 0` (non-scalar),
#   then `-1 < -1/3 <= compass_eig(q, p) < 1` STRICTLY!
def compass_eig_ge_neg_third(+q: B.HQ, +p: B.PosQ, hp: B.Q.eq(B.HQ.norm_sq(q), B.Q.of_posq(p))) ->
  B.Q.le(G.qNegThird(), compass_eig(q, p)):
  +p3 = B.PosQ.mul(qThreePos(), p)
  +i3 = B.Q.inv_posq(p3)
  +hnn = B.Q.mul_nonneg(B.Q.mul(qFour(), B.Q.sq(B.HQ.w(q))), i3,
    B.Q.mul_nonneg(qFour(), B.Q.sq(B.HQ.w(q)), B.Q.le_of_dec(B.Q.zero(), qFour(), {==}), B.Q.sq_nonneg(B.HQ.w(q))),
    B.PosQ.q_nonneg(B.PosQ.inv(p3)))
  +hsub = B.Q.eq_trans(B.Q.sub(compass_eig(q, p), G.qNegThird()), B.Q.add(compass_eig(q, p), G.qThird()),
    B.Q.mul(B.Q.mul(qFour(), B.Q.sq(B.HQ.w(q))), i3),
    R.Ring.q_eq({Con{compass_eig(q, p), Nil{}} : R.QEnv()},
      R.QSub{R.QV{0}, R.QC{G.qNegThird()}}, R.QAdd{R.QV{0}, R.QC{G.qThird()}}, {==}),
    compass_eig_add_third_exact(q, p, hp))
  B.Q.le_of_nonneg_sub(G.qNegThird(), compass_eig(q, p),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.mul(qFour(), B.Q.sq(B.HQ.w(q))), i3),
      B.Q.sub(compass_eig(q, p), G.qNegThird()), B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(compass_eig(q, p), G.qNegThird()), B.Q.mul(B.Q.mul(qFour(), B.Q.sq(B.HQ.w(q))), i3), hsub), hnn))

def compass_eig_gt_neg_one(+q: B.HQ, +p: B.PosQ, hp: B.Q.eq(B.HQ.norm_sq(q), B.Q.of_posq(p))) ->
  B.Q.lt(B.Q.neg_one(), compass_eig(q, p)):
  B.Q.lt_le_trans(B.Q.neg_one(), G.qNegThird(), compass_eig(q, p),
    B.Q.lt_of_dec(B.Q.neg_one(), G.qNegThird(), {==}),
    compass_eig_ge_neg_third(q, p, hp))

def compass_eig_le_one(+q: B.HQ, +p: B.PosQ, hp: B.Q.eq(B.HQ.norm_sq(q), B.Q.of_posq(p))) ->
  B.Q.le(compass_eig(q, p), B.Q.one()):
  +p3 = B.PosQ.mul(qThreePos(), p)
  +i3 = B.Q.inv_posq(p3)
  +hnn = B.Q.mul_nonneg(B.Q.mul(qFour(), pure_norm_sq(q)), i3,
    B.Q.mul_nonneg(qFour(), pure_norm_sq(q), B.Q.le_of_dec(B.Q.zero(), qFour(), {==}), pure_norm_sq_nonneg(q)),
    B.PosQ.q_nonneg(B.PosQ.inv(p3)))
  B.Q.le_of_nonneg_sub(compass_eig(q, p), B.Q.one(),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.mul(qFour(), pure_norm_sq(q)), i3), compass_gap(q, p),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(compass_gap(q, p), B.Q.mul(B.Q.mul(qFour(), pure_norm_sq(q)), i3), compass_gap_exact(q, p, hp)), hnn))

def compass_eig_lt_one_of_non_scalar(+q: B.HQ, +p: B.PosQ,
  hp: B.Q.eq(B.HQ.norm_sq(q), B.Q.of_posq(p)), hns: B.Q.pos(pure_norm_sq(q))) ->
  B.Q.lt(compass_eig(q, p), B.Q.one()):
  +p3 = B.PosQ.mul(qThreePos(), p)
  +i3 = B.Q.inv_posq(p3)
  +hpos = B.Q.pos_mul_pos(B.Q.mul(qFour(), pure_norm_sq(q)), i3,
    B.Q.pos_mul_pos(qFour(), pure_norm_sq(q), B.Q.lt_of_dec(B.Q.zero(), qFour(), {==}), hns),
    B.PosQ.q_pos(B.PosQ.inv(p3)))
  B.Q.lt_of_pos_sub(compass_eig(q, p), B.Q.one(),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.mul(qFour(), pure_norm_sq(q)), i3), compass_gap(q, p),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(compass_gap(q, p), B.Q.mul(B.Q.mul(qFour(), pure_norm_sq(q)), i3), compass_gap_exact(q, p, hp)), hpos))

# Infinite Anti-Boredom Breaker Shell `M + i` (`K.hurwitz_breaker(m)`):
# Norm = M^2 + 1 >= 1, pure_norm_sq = 1 > 0 => EVERY anti-boredom step has `-1/3 <= lambda < 1`!
def breaker_norm_posq(+m: Nat) -> B.PosQ:
  B.PosQ.of_pos(B.Pos.of_nat_succ(N.nat_mul(m, m)))

def nat_to_q_eq_q_of_nat(+m: Nat) -> {K.nat_to_q(m) == N.q_of_nat(m) : B.Q}:
  match m:
    case 0n: {==}
    case 1n+_: {==}

def breaker_norm_eq(+m: Nat) -> B.Q.eq(B.HQ.norm_sq(K.hurwitz_breaker(m)), B.Q.of_posq(breaker_norm_posq(m))):
  +qm = N.q_of_nat(m)
  +hsq = B.Q.eq_trans(N.q_of_nat(N.nat_mul(m, m)), B.Q.mul(qm, qm), B.Q.sq(qm), N.q_of_nat_mul(m, m), B.Q.eq_refl(B.Q.sq(qm)))
  +h1 = B.Q.eq_trans(N.q_of_nat(1n+N.nat_mul(m, m)), B.Q.add(B.Q.one(), N.q_of_nat(N.nat_mul(m, m))), B.Q.add(B.Q.one(), B.Q.sq(qm)),
    N.q_of_nat_succ_eq(N.nat_mul(m, m)), B.Q.add_congr(B.Q.one(), B.Q.one(), N.q_of_nat(N.nat_mul(m, m)), B.Q.sq(qm), B.Q.eq_refl(B.Q.one()), hsq))
  %Equal.sym(B.Q, K.nat_to_q(m), qm, nat_to_q_eq_q_of_nat(m)) :
    B.Q.eq(B.HQ.norm_sq(B.HQ{_, B.Q.one(), B.Q.zero(), B.Q.zero()}), B.Q.of_posq(breaker_norm_posq(m)))
  B.Q.eq_trans(B.HQ.norm_sq(B.HQ{qm, B.Q.one(), B.Q.zero(), B.Q.zero()}), B.Q.add(B.Q.one(), B.Q.sq(qm)), B.Q.of_posq(breaker_norm_posq(m)),
    R.Ring.q_eq({Con{qm, Nil{}} : R.QEnv()},
      R.HExpr.norm_sq(R.HExpr{R.QV{0}, R.QC{B.Q.one()}, R.QC{B.Q.zero()}, R.QC{B.Q.zero()}}),
      R.QAdd{R.QC{B.Q.one()}, R.QExpr.sq(R.QV{0})}, {==}),
    B.Q.eq_sym(B.Q.of_posq(breaker_norm_posq(m)), B.Q.add(B.Q.one(), B.Q.sq(qm)), h1))

def breaker_strict_contraction(+m: Nat) ->
  B.PAnd<&2, &2,
    B.Q.le(G.qNegThird(), compass_eig(K.hurwitz_breaker(m), breaker_norm_posq(m))),
    B.Q.lt(compass_eig(K.hurwitz_breaker(m), breaker_norm_posq(m)), B.Q.one())>:
  +hn = breaker_norm_eq(m)
  B.AndIntro{
    compass_eig_ge_neg_third(K.hurwitz_breaker(m), breaker_norm_posq(m), hn),
    compass_eig_lt_one_of_non_scalar(K.hurwitz_breaker(m), breaker_norm_posq(m), hn, B.Q.lt_of_dec(B.Q.zero(), pure_norm_sq(K.hurwitz_breaker(m)), {==}))}

# ----------------------------------------------------------------------------
# 2. Universal 4D -> 1+3 Spacetime Symmetry Breaking (Four-Axis Cancellation)
# ----------------------------------------------------------------------------
# For EVERY quaternion `q = (w, x, y, z)` and EVERY positive norm `p`:
#   1. `eig_num(w,x,y,z) + eig_num(x,y,z,w) + eig_num(y,z,w,x) + eig_num(z,w,x,y) == 0`
#   2. `lambda(w,x,y,z) + lambda(x,y,z,w) + lambda(y,z,w,x) + lambda(z,w,x,y) == 0`
#   3. On ANY pure spin `v`, the 4-axis averaged shell equals `0`:
#        `T_{wxyz}(v) + T_{xyzw}(v) + T_{yzwx}(v) + T_{zwxy}(v) == 0`!
#
# Meaning: Treating all 4 quaternion axes symmetrically causes instant total
# amnesia (`0`) on every spin. Distinguishing 1 Time axis (`w`) from 3 Space
# axes (`x, y, z`) is strictly forced to obtain a nonzero persistence spectrum.

def rot_x(+q: B.HQ) -> B.HQ:
  match q:
    case B.HQ{+w, +x, +y, +z}: B.HQ{x, y, z, w}

def rot_y(+q: B.HQ) -> B.HQ:
  match q:
    case B.HQ{+w, +x, +y, +z}: B.HQ{y, z, w, x}

def rot_z(+q: B.HQ) -> B.HQ:
  match q:
    case B.HQ{+w, +x, +y, +z}: B.HQ{z, w, x, y}

def four_axis_eig_num_sum(+q: B.HQ) -> B.Q:
  B.Q.add(
    B.Q.add(compass_eig_num(q), compass_eig_num(rot_x(q))),
    B.Q.add(compass_eig_num(rot_y(q)), compass_eig_num(rot_z(q))))

def four_axis_eig_sum(+q: B.HQ, +p: B.PosQ) -> B.Q:
  B.Q.add(
    B.Q.add(compass_eig(q, p), compass_eig(rot_x(q), p)),
    B.Q.add(compass_eig(rot_y(q), p), compass_eig(rot_z(q), p)))

def four_axis_shell_sum(+q: B.HQ, +p: B.PosQ, +v: B.HQ) -> B.HQ:
  B.HQ.add(
    B.HQ.add(compass_shell(q, p, v), compass_shell(rot_x(q), p, v)),
    B.HQ.add(compass_shell(rot_y(q), p, v), compass_shell(rot_z(q), p, v)))

def h_eig_num(+eq: R.HExpr) -> R.QExpr:
  R.QSub{R.QMul{R.QC{qFour()}, R.QExpr.sq(R.HExpr.w(eq))}, R.HExpr.norm_sq(eq)}

# 1. Exact polynomial cancellation of the 4-axis numerator sum:
def four_axis_eig_num_zero(+q: B.HQ) -> B.Q.eq(four_axis_eig_num_sum(q), B.Q.zero()):
  match q:
    case B.HQ{+w, +x, +y, +z}:
      +env = P.h_env1(B.HQ{w, x, y, z})
      +e0 = R.HExpr.vars(0, 1, 2, 3)
      +e1 = R.HExpr.vars(1, 2, 3, 0)
      +e2 = R.HExpr.vars(2, 3, 0, 1)
      +e3 = R.HExpr.vars(3, 0, 1, 2)
      +lhs = {R.QAdd{R.QAdd{h_eig_num(e0), h_eig_num(e1)}, R.QAdd{h_eig_num(e2), h_eig_num(e3)}} : R.QExpr}
      R.Ring.q_eq(env, lhs, R.QC{B.Q.zero()}, {==})

# 2. Exact cancellation of the 4-axis normalized eigenvalue sum:
def four_axis_eig_zero(+q: B.HQ, +p: B.PosQ) -> B.Q.eq(four_axis_eig_sum(q, p), B.Q.zero()):
  +i3 = B.Q.inv_posq(B.PosQ.mul(qThreePos(), p))
  +n0 = compass_eig_num(q)
  +n1 = compass_eig_num(rot_x(q))
  +n2 = compass_eig_num(rot_y(q))
  +n3 = compass_eig_num(rot_z(q))
  +h0 = four_axis_eig_num_zero(q)
  +env = {Con{n0, Con{n1, Con{n2, Con{n3, Con{i3, Nil{}}}}}} : R.QEnv()}
  +lhs = {R.QAdd{R.QAdd{R.QMul{R.QV{0}, R.QV{4}}, R.QMul{R.QV{1}, R.QV{4}}},
                 R.QAdd{R.QMul{R.QV{2}, R.QV{4}}, R.QMul{R.QV{3}, R.QV{4}}}} : R.QExpr}
  +sumN = {R.QAdd{R.QAdd{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{2}, R.QV{3}}} : R.QExpr}
  R.Ring.q_eq_ideal(env, lhs, R.QC{B.Q.zero()},
    Con{R.EqHyp{R.QV{4}, sumN, R.QC{B.Q.zero()}, h0}, Nil{}}, {==})

# 3. Exact 4D spin annihilation: averaging the Compass shell across all 4 axes kills EVERY pure spin!
def hq_scale_add_dist(+a: B.Q, +b: B.Q, +v: B.HQ) ->
  B.HQ.eq(B.HQ.add(B.HQ.scale(a, v), B.HQ.scale(b, v)), B.HQ.scale(B.Q.add(a, b), v)):
  match v:
    case B.HQ{+vw, +vx, +vy, +vz}:
      +env = {Con{a, Con{b, P.h_env1(B.HQ{vw, vx, vy, vz})}} : R.QEnv()}
      +ev = R.HExpr.vars(2, 3, 4, 5)
      P.h_eq_pure(env,
        R.HExpr.add(R.HExpr.scale(R.QV{0}, ev), R.HExpr.scale(R.QV{1}, ev)),
        R.HExpr.scale(R.QAdd{R.QV{0}, R.QV{1}}, ev),
        {==}, {==}, {==}, {==})

def hq_scale_zero(+v: B.HQ) -> B.HQ.eq(B.HQ.scale(B.Q.zero(), v), B.HQ.zero()):
  match v:
    case B.HQ{+vw, +vx, +vy, +vz}:
      +env = P.h_env1(B.HQ{vw, vx, vy, vz})
      P.h_eq_pure(env, R.HExpr.scale(R.QC{B.Q.zero()}, P.h_v0()), R.HExpr.zero(), {==}, {==}, {==}, {==})

def four_axis_shell_annihilates_pure_spin(+q: B.HQ, +p: B.PosQ, +v: B.HQ, +hv: B.HQ.is_pure(v)) ->
  B.HQ.eq(four_axis_shell_sum(q, p, v), B.HQ.zero()):
  +l0 = compass_eig(q, p)
  +l1 = compass_eig(rot_x(q), p)
  +l2 = compass_eig(rot_y(q), p)
  +l3 = compass_eig(rot_z(q), p)
  +h01 = P.hAdd_congr(compass_shell(q, p, v), B.HQ.scale(l0, v),
    compass_shell(rot_x(q), p, v), B.HQ.scale(l1, v),
    compass_shell_exact_eigenvalue(q, p, v, hv),
    compass_shell_exact_eigenvalue(rot_x(q), p, v, hv))
  +h23 = P.hAdd_congr(compass_shell(rot_y(q), p, v), B.HQ.scale(l2, v),
    compass_shell(rot_z(q), p, v), B.HQ.scale(l3, v),
    compass_shell_exact_eigenvalue(rot_y(q), p, v, hv),
    compass_shell_exact_eigenvalue(rot_z(q), p, v, hv))
  +h01s = B.HQ.eq_trans(
    B.HQ.add(compass_shell(q, p, v), compass_shell(rot_x(q), p, v)),
    B.HQ.add(B.HQ.scale(l0, v), B.HQ.scale(l1, v)),
    B.HQ.scale(B.Q.add(l0, l1), v),
    h01, hq_scale_add_dist(l0, l1, v))
  +h23s = B.HQ.eq_trans(
    B.HQ.add(compass_shell(rot_y(q), p, v), compass_shell(rot_z(q), p, v)),
    B.HQ.add(B.HQ.scale(l2, v), B.HQ.scale(l3, v)),
    B.HQ.scale(B.Q.add(l2, l3), v),
    h23, hq_scale_add_dist(l2, l3, v))
  +hsum = B.HQ.eq_trans(
    four_axis_shell_sum(q, p, v),
    B.HQ.add(B.HQ.scale(B.Q.add(l0, l1), v), B.HQ.scale(B.Q.add(l2, l3), v)),
    B.HQ.scale(four_axis_eig_sum(q, p), v),
    P.hAdd_congr(
      B.HQ.add(compass_shell(q, p, v), compass_shell(rot_x(q), p, v)),
      B.HQ.scale(B.Q.add(l0, l1), v),
      B.HQ.add(compass_shell(rot_y(q), p, v), compass_shell(rot_z(q), p, v)),
      B.HQ.scale(B.Q.add(l2, l3), v),
      h01s, h23s),
    hq_scale_add_dist(B.Q.add(l0, l1), B.Q.add(l2, l3), v))
  B.HQ.eq_trans(
    four_axis_shell_sum(q, p, v),
    B.HQ.scale(four_axis_eig_sum(q, p), v),
    B.HQ.zero(),
    hsum,
    B.HQ.eq_trans(
      B.HQ.scale(four_axis_eig_sum(q, p), v),
      B.HQ.scale(B.Q.zero(), v),
      B.HQ.zero(),
      P.hScale_congr(four_axis_eig_sum(q, p), B.Q.zero(), v, v, four_axis_eig_zero(q, p), B.HQ.eq_refl(v)),
      hq_scale_zero(v)))
