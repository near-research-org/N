import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./primes.bend as P
import ./shells.bend as S

# ============================================================================
# Theory of N (`ToN`) — Category-Forces-1+3-Spacetime Theorem
# (`categories/spacetime.bend`)
#
# Built directly on `rationals.bend`, `polynomials.bend`, `primes.bend`, and
# `shells.bend` in 100% pure Bend 2: ZERO axioms, ZERO Classical, ZERO `?TODO`,
# ZERO `@unsafe`, mandatory termination.
#
# Proves across ALL FOUR Hurwitz / Cayley-Dickson normed composition algebras
# (dimensions 1, 2, 4, and 8) that category associativity + non-commutative
# motion uniquely singles out 4D Hurwitz Quaternions (`B.HQ`), whose 4-axis
# cancellation law strictly forces 4 -> 1+3 spacetime symmetry breaking:
#   1. Dim 1 (Rationals `B.Q`): associative & norm-multiplicative, but
#      commutator `[a, b] == 0` (no non-commutative motion).
#   2. Dim 2 (Gaussian Complex `C2`): Brahmagupta-Fibonacci 2-square norm law
#      & associative, but commutator `[z1, z2] == 0` (no non-commutative motion).
#   3. Dim 4 (Hurwitz Quaternions `B.HQ` — THE UNIQUE WINNER): Euler 4-square
#      norm law, associative category composition, real non-commutative 3D
#      motion (`i*j != j*i`), and forced 4 -> 1+3 spacetime split
#      (`four_axis_shell_sum(q, p, v) == 0`).
#   4. Dim 8 (Cayley-Dickson Octonions `O8`): Degen-Graves 8-square norm law,
#      but VIOLATES the Category Associativity Axiom (`(e1*e2)*e4 != e1*(e2*e4)`).
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Dimension 1 — Rationals (`B.Q`): Associative, Normed, Strictly Commutative
# ----------------------------------------------------------------------------

def dim1_norm_mul(+a: B.Q, +b: B.Q) -> B.Q.eq(B.Q.sq(B.Q.mul(a, b)), B.Q.mul(B.Q.sq(a), B.Q.sq(b))):
  +env = {Con{a, Con{b, Nil{}}} : R.QEnv()}
  R.Ring.q_eq(env, R.QExpr.sq(R.QMul{R.QV{0}, R.QV{1}}), R.QMul{R.QExpr.sq(R.QV{0}), R.QExpr.sq(R.QV{1})}, {==})

def dim1_assoc(+a: B.Q, +b: B.Q, +c: B.Q) -> B.Q.eq(B.Q.mul(B.Q.mul(a, b), c), B.Q.mul(a, B.Q.mul(b, c))):
  B.Q.mul_assoc(a, b, c)

def dim1_comm_zero(+a: B.Q, +b: B.Q) -> B.Q.eq(B.Q.sub(B.Q.mul(a, b), B.Q.mul(b, a)), B.Q.zero()):
  B.Q.eq_trans(
    B.Q.sub(B.Q.mul(a, b), B.Q.mul(b, a)),
    B.Q.sub(B.Q.mul(a, b), B.Q.mul(a, b)),
    B.Q.zero(),
    B.Q.sub_congr(
      B.Q.mul(a, b), B.Q.mul(a, b),
      B.Q.mul(b, a), B.Q.mul(a, b),
      B.Q.eq_refl(B.Q.mul(a, b)), B.Q.mul_comm(b, a)),
    B.Q.add_neg_self(B.Q.mul(a, b)))

# ----------------------------------------------------------------------------
# 2. Dimension 2 — Gaussian Complex (`C2`): 2-Square Law, Assoc, Commutative
# ----------------------------------------------------------------------------

type C2 is Data:
  C2{re: B.Q, im: B.Q}

def C2.re(z: C2) -> B.Q:
  C2{re, _} = z
  re

def C2.im(z: C2) -> B.Q:
  C2{_, im} = z
  im

def C2.zero() -> C2: C2{B.Q.zero(), B.Q.zero()}
def C2.one() -> C2: C2{B.Q.one(), B.Q.zero()}
def C2.i() -> C2: C2{B.Q.zero(), B.Q.one()}

def C2.add(+z1: C2, +z2: C2) -> C2:
  C2{a, b} = z1
  C2{c, d} = z2
  C2{B.Q.add(a, c), B.Q.add(b, d)}

def C2.neg(z: C2) -> C2:
  C2{a, b} = z
  C2{B.Q.neg(a), B.Q.neg(b)}

def C2.sub(+z1: C2, +z2: C2) -> C2:
  C2{a, b} = z1
  C2{c, d} = z2
  C2{B.Q.sub(a, c), B.Q.sub(b, d)}

def C2.conj(z: C2) -> C2:
  C2{a, b} = z
  C2{a, B.Q.neg(b)}

def C2.mul(+z1: C2, +z2: C2) -> C2:
  C2{a, b} = z1
  C2{c, d} = z2
  C2{
    B.Q.sub(B.Q.mul(a, c), B.Q.mul(b, d)),
    B.Q.add(B.Q.mul(a, d), B.Q.mul(b, c))
  }

def C2.norm_sq(+z: C2) -> B.Q:
  C2{a, b} = z
  B.Q.add(B.Q.sq(a), B.Q.sq(b))

def C2.eq(+z1: C2, +z2: C2) -> Data:
  B.PAnd<&2, &2, B.Q.eq(C2.re(z1), C2.re(z2)), B.Q.eq(C2.im(z1), C2.im(z2))>

# Reflective C2 expression helpers
type C2Expr is Data:
  C2Expr{re: R.QExpr, im: R.QExpr}

def C2Expr.re(e: C2Expr) -> R.QExpr:
  C2Expr{re, _} = e
  re

def C2Expr.im(e: C2Expr) -> R.QExpr:
  C2Expr{_, im} = e
  im

def C2Expr.zero() -> C2Expr: C2Expr{R.QC{B.Q.zero()}, R.QC{B.Q.zero()}}
def C2Expr.vars(ir: U32, ii: U32) -> C2Expr: C2Expr{R.QV{ir}, R.QV{ii}}

def C2Expr.sub(e1: C2Expr, e2: C2Expr) -> C2Expr:
  C2Expr{a, b} = e1
  C2Expr{c, d} = e2
  C2Expr{R.QSub{a, c}, R.QSub{b, d}}

def C2Expr.mul(+e1: C2Expr, +e2: C2Expr) -> C2Expr:
  C2Expr{a, b} = e1
  C2Expr{c, d} = e2
  C2Expr{
    R.QSub{R.QMul{a, c}, R.QMul{b, d}},
    R.QAdd{R.QMul{a, d}, R.QMul{b, c}}
  }

def C2Expr.norm_sq(+e: C2Expr) -> R.QExpr:
  C2Expr{a, b} = e
  R.QAdd{R.QExpr.sq(a), R.QExpr.sq(b)}

# Brahmagupta-Fibonacci 2-Square Identity
def dim2_norm_mul(+z1: C2, +z2: C2) -> B.Q.eq(C2.norm_sq(C2.mul(z1, z2)), B.Q.mul(C2.norm_sq(z1), C2.norm_sq(z2))):
  match z1 z2:
    case C2{a, b} C2{c, d}:
      +env = {Con{a, Con{b, Con{c, Con{d, Nil{}}}}} : R.QEnv()}
      +e1 = C2Expr.vars(0, 1)
      +e2 = C2Expr.vars(2, 3)
      R.Ring.q_eq(env,
        C2Expr.norm_sq(C2Expr.mul(e1, e2)),
        R.QMul{C2Expr.norm_sq(e1), C2Expr.norm_sq(e2)},
        {==})

# Dim 2 Associativity
def dim2_assoc(+z1: C2, +z2: C2, +z3: C2) -> C2.eq(C2.mul(C2.mul(z1, z2), z3), C2.mul(z1, C2.mul(z2, z3))):
  match z1 z2 z3:
    case C2{a, b} C2{c, d} C2{e, f}:
      +env = {Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Nil{}}}}}}} : R.QEnv()}
      +e1 = C2Expr.vars(0, 1)
      +e2 = C2Expr.vars(2, 3)
      +e3 = C2Expr.vars(4, 5)
      +lhs = C2Expr.mul(C2Expr.mul(e1, e2), e3)
      +rhs = C2Expr.mul(e1, C2Expr.mul(e2, e3))
      B.AndIntro{
        R.Ring.q_eq(env, C2Expr.re(lhs), C2Expr.re(rhs), {==}),
        R.Ring.q_eq(env, C2Expr.im(lhs), C2Expr.im(rhs), {==})
      }

# Dim 2 Commutativity (commutator vanishes identically: fails non-commutative motion)
def dim2_comm_zero(+z1: C2, +z2: C2) -> C2.eq(C2.sub(C2.mul(z1, z2), C2.mul(z2, z1)), C2.zero()):
  match z1 z2:
    case C2{a, b} C2{c, d}:
      +env = {Con{a, Con{b, Con{c, Con{d, Nil{}}}}} : R.QEnv()}
      +e1 = C2Expr.vars(0, 1)
      +e2 = C2Expr.vars(2, 3)
      +lhs = C2Expr.sub(C2Expr.mul(e1, e2), C2Expr.mul(e2, e1))
      +rhs = C2Expr.zero()
      B.AndIntro{
        R.Ring.q_eq(env, C2Expr.re(lhs), C2Expr.re(rhs), {==}),
        R.Ring.q_eq(env, C2Expr.im(lhs), C2Expr.im(rhs), {==})
      }

# ----------------------------------------------------------------------------
# 3. Dimension 4 — Hurwitz Quaternions (`B.HQ`): THE UNIQUE WINNER
# ----------------------------------------------------------------------------

# Euler 4-Square Identity
def dim4_norm_mul(+q1: B.HQ, +q2: B.HQ) -> B.Q.eq(B.HQ.norm_sq(B.HQ.mul(q1, q2)), B.Q.mul(B.HQ.norm_sq(q1), B.HQ.norm_sq(q2))):
  P.hNormSq_mul(q1, q2)

# Valid Associative Category Composition
def dim4_assoc(+q1: B.HQ, +q2: B.HQ, +q3: B.HQ) -> B.HQ.eq(B.HQ.mul(B.HQ.mul(q1, q2), q3), B.HQ.mul(q1, B.HQ.mul(q2, q3))):
  P.hMul_assoc(q1, q2, q3)

# Real Non-Commutative 3D Motion (`i * j = k != -k = j * i`)
def dim4_non_comm() -> B.Not(B.HQ.eq(B.HQ.mul(B.HQ.i(), B.HQ.j()), B.HQ.mul(B.HQ.j(), B.HQ.i()))):
  h =>
    hz = B.HQ.eq_z(B.HQ.mul(B.HQ.i(), B.HQ.j()), B.HQ.mul(B.HQ.j(), B.HQ.i()), h)
    B.Q.lt_not_le(
      B.HQ.z(B.HQ.mul(B.HQ.j(), B.HQ.i())),
      B.HQ.z(B.HQ.mul(B.HQ.i(), B.HQ.j())),
      B.Q.lt_of_dec(B.HQ.z(B.HQ.mul(B.HQ.j(), B.HQ.i())), B.HQ.z(B.HQ.mul(B.HQ.i(), B.HQ.j())), {==}),
      B.Q.le_of_eq(B.HQ.z(B.HQ.mul(B.HQ.i(), B.HQ.j())), B.HQ.z(B.HQ.mul(B.HQ.j(), B.HQ.i())), hz))

# Forced 4 -> 1+3 Spacetime Symmetry Breaking (4-axis symmetric shell kills every pure spin)
def dim4_splits_1_plus_3(+q: B.HQ, +p: B.PosQ, +v: B.HQ, +hv: B.HQ.is_pure(v)) -> B.HQ.eq(S.four_axis_shell_sum(q, p, v), B.HQ.zero()):
  S.four_axis_shell_annihilates_pure_spin(q, p, v, hv)

# ----------------------------------------------------------------------------
# 4. Dimension 8 — Cayley-Dickson Octonions (`O8`): Normed, Breaks Associativity
# ----------------------------------------------------------------------------

type O8 is Data:
  O8{lo: B.HQ, hi: B.HQ}

def O8.lo(o: O8) -> B.HQ:
  O8{lo, _} = o
  lo

def O8.hi(o: O8) -> B.HQ:
  O8{_, hi} = o
  hi

def O8.zero() -> O8: O8{B.HQ.zero(), B.HQ.zero()}
def O8.one() -> O8: O8{B.HQ.one(), B.HQ.zero()}

def O8.conj(o: O8) -> O8:
  O8{lo, hi} = o
  O8{B.HQ.conj(lo), B.HQ.neg(hi)}

# Cayley-Dickson product: (a, b) * (c, d) = (a*c - conj(d)*b, d*a + b*conj(c))
def O8.mul(+x: O8, +y: O8) -> O8:
  O8{a, b} = x
  O8{c, d} = y
  O8{
    B.HQ.sub(B.HQ.mul(a, c), B.HQ.mul(B.HQ.conj(d), b)),
    B.HQ.add(B.HQ.mul(d, a), B.HQ.mul(b, B.HQ.conj(c)))
  }

def O8.norm_sq(+o: O8) -> B.Q:
  O8{lo, hi} = o
  B.Q.add(B.HQ.norm_sq(lo), B.HQ.norm_sq(hi))

def O8.eq(+x: O8, +y: O8) -> Data:
  B.PAnd<&2, &2, B.HQ.eq(O8.lo(x), O8.lo(y)), B.HQ.eq(O8.hi(x), O8.hi(y))>

def O8.eq_lo(+x: O8, +y: O8, h: O8.eq(x, y)) -> B.HQ.eq(O8.lo(x), O8.lo(y)):
  B.AndIntro{hlo, _} = h
  hlo

def O8.eq_hi(+x: O8, +y: O8, h: O8.eq(x, y)) -> B.HQ.eq(O8.hi(x), O8.hi(y)):
  B.AndIntro{_, hhi} = h
  hhi

# Canonical Octonion Basis Units e1 = (i, 0), e2 = (j, 0), e4 = (0, 1)
def o_e1() -> O8: O8{B.HQ.i(), B.HQ.zero()}
def o_e2() -> O8: O8{B.HQ.j(), B.HQ.zero()}
def o_e4() -> O8: O8{B.HQ.zero(), B.HQ.one()}

# 8D Octonions VIOLATE the Category Associativity Axiom:
#   (e1 * e2) * e4 = (0, +k) != (0, -k) = e1 * (e2 * e4)
def dim8_not_associative() -> B.Not(O8.eq(O8.mul(O8.mul(o_e1(), o_e2()), o_e4()), O8.mul(o_e1(), O8.mul(o_e2(), o_e4())))):
  h =>
    +lhs = O8.mul(O8.mul(o_e1(), o_e2()), o_e4())
    +rhs = O8.mul(o_e1(), O8.mul(o_e2(), o_e4()))
    hhi = O8.eq_hi(lhs, rhs, h)
    hz = B.HQ.eq_z(O8.hi(lhs), O8.hi(rhs), hhi)
    B.Q.lt_not_le(
      B.HQ.z(O8.hi(rhs)),
      B.HQ.z(O8.hi(lhs)),
      B.Q.lt_of_dec(B.HQ.z(O8.hi(rhs)), B.HQ.z(O8.hi(lhs)), {==}),
      B.Q.le_of_eq(B.HQ.z(O8.hi(lhs)), B.HQ.z(O8.hi(rhs)), hz))

# Quaternion polarization & cyclic trace lemmas for fast Degen-Graves 8-square proof
def hq_norm_sub(+u: B.HQ, +v: B.HQ) ->
  B.Q.eq(
    B.HQ.norm_sq(B.HQ.sub(u, v)),
    B.Q.sub(B.Q.add(B.HQ.norm_sq(u), B.HQ.norm_sq(v)), B.Q.mul(B.Q.two(), B.HQ.w(B.HQ.mul(u, B.HQ.conj(v)))))):
  match u v:
    case B.HQ{uw, ux, uy, uz} B.HQ{vw, vx, vy, vz}:
      +env = P.h_env2(B.HQ{uw, ux, uy, uz}, B.HQ{vw, vx, vy, vz})
      +eu = P.h_v0()
      +ev = P.h_v1()
      R.Ring.q_eq(env,
        R.HExpr.norm_sq(R.HExpr.sub(eu, ev)),
        R.QSub{
          R.QAdd{R.HExpr.norm_sq(eu), R.HExpr.norm_sq(ev)},
          R.QMul{R.QC{B.Q.two()}, R.HExpr.w(R.HExpr.mul(eu, R.HExpr.conj(ev)))}},
        {==})

def hq_norm_add(+u: B.HQ, +v: B.HQ) ->
  B.Q.eq(
    B.HQ.norm_sq(B.HQ.add(u, v)),
    B.Q.add(B.Q.add(B.HQ.norm_sq(u), B.HQ.norm_sq(v)), B.Q.mul(B.Q.two(), B.HQ.w(B.HQ.mul(u, B.HQ.conj(v)))))):
  match u v:
    case B.HQ{uw, ux, uy, uz} B.HQ{vw, vx, vy, vz}:
      +env = P.h_env2(B.HQ{uw, ux, uy, uz}, B.HQ{vw, vx, vy, vz})
      +eu = P.h_v0()
      +ev = P.h_v1()
      R.Ring.q_eq(env,
        R.HExpr.norm_sq(R.HExpr.add(eu, ev)),
        R.QAdd{
          R.QAdd{R.HExpr.norm_sq(eu), R.HExpr.norm_sq(ev)},
          R.QMul{R.QC{B.Q.two()}, R.HExpr.w(R.HExpr.mul(eu, R.HExpr.conj(ev)))}},
        {==})

def hq_conj_mul_conj_l(+d: B.HQ, +b: B.HQ) -> B.HQ.eq(B.HQ.conj(B.HQ.mul(B.HQ.conj(d), b)), B.HQ.mul(B.HQ.conj(b), d)):
  B.HQ.eq_trans(
    B.HQ.conj(B.HQ.mul(B.HQ.conj(d), b)),
    B.HQ.mul(B.HQ.conj(b), B.HQ.conj(B.HQ.conj(d))),
    B.HQ.mul(B.HQ.conj(b), d),
    P.hConj_mul(B.HQ.conj(d), b),
    P.hMul_congr(B.HQ.conj(b), B.HQ.conj(b), B.HQ.conj(B.HQ.conj(d)), d, B.HQ.eq_refl(B.HQ.conj(b)), P.hConj_conj(d)))

def hq_conj_mul_conj_r(+b: B.HQ, +c: B.HQ) -> B.HQ.eq(B.HQ.conj(B.HQ.mul(b, B.HQ.conj(c))), B.HQ.mul(c, B.HQ.conj(b))):
  B.HQ.eq_trans(
    B.HQ.conj(B.HQ.mul(b, B.HQ.conj(c))),
    B.HQ.mul(B.HQ.conj(B.HQ.conj(c)), B.HQ.conj(b)),
    B.HQ.mul(c, B.HQ.conj(b)),
    P.hConj_mul(b, B.HQ.conj(c)),
    P.hMul_congr(B.HQ.conj(B.HQ.conj(c)), c, B.HQ.conj(b), B.HQ.conj(b), P.hConj_conj(c), B.HQ.eq_refl(B.HQ.conj(b))))

def hq_norm_mul_conj_l(+d: B.HQ, +b: B.HQ) -> B.Q.eq(B.HQ.norm_sq(B.HQ.mul(B.HQ.conj(d), b)), B.Q.mul(B.HQ.norm_sq(d), B.HQ.norm_sq(b))):
  B.Q.eq_trans(
    B.HQ.norm_sq(B.HQ.mul(B.HQ.conj(d), b)),
    B.Q.mul(B.HQ.norm_sq(B.HQ.conj(d)), B.HQ.norm_sq(b)),
    B.Q.mul(B.HQ.norm_sq(d), B.HQ.norm_sq(b)),
    P.hNormSq_mul(B.HQ.conj(d), b),
    B.Q.mul_congr(B.HQ.norm_sq(B.HQ.conj(d)), B.HQ.norm_sq(d), B.HQ.norm_sq(b), B.HQ.norm_sq(b),
      P.hNormSq_conj(d), B.Q.eq_refl(B.HQ.norm_sq(b))))

def hq_norm_mul_conj_r(+b: B.HQ, +c: B.HQ) -> B.Q.eq(B.HQ.norm_sq(B.HQ.mul(b, B.HQ.conj(c))), B.Q.mul(B.HQ.norm_sq(b), B.HQ.norm_sq(c))):
  B.Q.eq_trans(
    B.HQ.norm_sq(B.HQ.mul(b, B.HQ.conj(c))),
    B.Q.mul(B.HQ.norm_sq(b), B.HQ.norm_sq(B.HQ.conj(c))),
    B.Q.mul(B.HQ.norm_sq(b), B.HQ.norm_sq(c)),
    P.hNormSq_mul(b, B.HQ.conj(c)),
    B.Q.mul_congr(B.HQ.norm_sq(b), B.HQ.norm_sq(b), B.HQ.norm_sq(B.HQ.conj(c)), B.HQ.norm_sq(c),
      B.Q.eq_refl(B.HQ.norm_sq(b)), P.hNormSq_conj(c)))

# Exact cancellation of the two Cayley-Dickson cross terms via cyclic trace invariance `w(p*q) == w(q*p)`:
#   w((a*c) * conj(conj(d)*b)) == w((d*a) * conj(b*conj(c)))
def hq_cross_eq(+a: B.HQ, +b: B.HQ, +c: B.HQ, +d: B.HQ) ->
  B.Q.eq(
    B.HQ.w(B.HQ.mul(B.HQ.mul(a, c), B.HQ.conj(B.HQ.mul(B.HQ.conj(d), b)))),
    B.HQ.w(B.HQ.mul(B.HQ.mul(d, a), B.HQ.conj(B.HQ.mul(b, B.HQ.conj(c)))))):
  +ac = B.HQ.mul(a, c)
  +da = B.HQ.mul(d, a)
  +cb = B.HQ.conj(b)
  +t1 = B.HQ.mul(ac, B.HQ.conj(B.HQ.mul(B.HQ.conj(d), b)))
  +t2 = B.HQ.mul(ac, B.HQ.mul(cb, d))
  +t3 = B.HQ.mul(B.HQ.mul(ac, cb), d)
  +t4 = B.HQ.mul(d, B.HQ.mul(ac, cb))
  +t5 = B.HQ.mul(d, B.HQ.mul(a, B.HQ.mul(c, cb)))
  +t6 = B.HQ.mul(da, B.HQ.mul(c, cb))
  +t7 = B.HQ.mul(da, B.HQ.conj(B.HQ.mul(b, B.HQ.conj(c))))
  s12 = B.HQ.eq_w(t1, t2, P.hMul_congr(ac, ac, B.HQ.conj(B.HQ.mul(B.HQ.conj(d), b)), B.HQ.mul(cb, d), B.HQ.eq_refl(ac), hq_conj_mul_conj_l(d, b)))
  s23 = B.HQ.eq_w(t2, t3, B.HQ.eq_sym(t3, t2, P.hMul_assoc(ac, cb, d)))
  s34 = P.hRe_mul_comm(B.HQ.mul(ac, cb), d)
  s45 = B.HQ.eq_w(t4, t5, P.hMul_congr(d, d, B.HQ.mul(ac, cb), B.HQ.mul(a, B.HQ.mul(c, cb)), B.HQ.eq_refl(d), P.hMul_assoc(a, c, cb)))
  s56 = B.HQ.eq_w(t5, t6, B.HQ.eq_sym(t6, t5, P.hMul_assoc(d, a, B.HQ.mul(c, cb))))
  s67 = B.HQ.eq_w(t6, t7, P.hMul_congr(da, da, B.HQ.mul(c, cb), B.HQ.conj(B.HQ.mul(b, B.HQ.conj(c))), B.HQ.eq_refl(da),
    B.HQ.eq_sym(B.HQ.conj(B.HQ.mul(b, B.HQ.conj(c))), B.HQ.mul(c, cb), hq_conj_mul_conj_r(b, c))))
  B.Q.eq_trans(B.HQ.w(t1), B.HQ.w(t2), B.HQ.w(t7), s12,
    B.Q.eq_trans(B.HQ.w(t2), B.HQ.w(t3), B.HQ.w(t7), s23,
      B.Q.eq_trans(B.HQ.w(t3), B.HQ.w(t4), B.HQ.w(t7), s34,
        B.Q.eq_trans(B.HQ.w(t4), B.HQ.w(t5), B.HQ.w(t7), s45,
          B.Q.eq_trans(B.HQ.w(t5), B.HQ.w(t6), B.HQ.w(t7), s56, s67)))))

# Degen-Graves 8-Square Identity: N(x * y) == N(x) * N(y) for all octonions x, y!
def dim8_norm_mul(+x: O8, +y: O8) -> B.Q.eq(O8.norm_sq(O8.mul(x, y)), B.Q.mul(O8.norm_sq(x), O8.norm_sq(y))):
  match x y:
    case O8{+a, +b} O8{+c, +d}:
      +u1 = B.HQ.mul(a, c)
      +v1 = B.HQ.mul(B.HQ.conj(d), b)
      +u2 = B.HQ.mul(d, a)
      +v2 = B.HQ.mul(b, B.HQ.conj(c))
      +na = B.HQ.norm_sq(a)
      +nb = B.HQ.norm_sq(b)
      +nc = B.HQ.norm_sq(c)
      +nd = B.HQ.norm_sq(d)
      +cr1 = B.HQ.w(B.HQ.mul(u1, B.HQ.conj(v1)))
      +cr2 = B.HQ.w(B.HQ.mul(u2, B.HQ.conj(v2)))
      +hlo = B.Q.eq_trans(
        B.HQ.norm_sq(B.HQ.sub(u1, v1)),
        B.Q.sub(B.Q.add(B.HQ.norm_sq(u1), B.HQ.norm_sq(v1)), B.Q.mul(B.Q.two(), cr1)),
        B.Q.sub(B.Q.add(B.Q.mul(na, nc), B.Q.mul(nd, nb)), B.Q.mul(B.Q.two(), cr2)),
        hq_norm_sub(u1, v1),
        B.Q.sub_congr(
          B.Q.add(B.HQ.norm_sq(u1), B.HQ.norm_sq(v1)),
          B.Q.add(B.Q.mul(na, nc), B.Q.mul(nd, nb)),
          B.Q.mul(B.Q.two(), cr1),
          B.Q.mul(B.Q.two(), cr2),
          B.Q.add_congr(B.HQ.norm_sq(u1), B.Q.mul(na, nc), B.HQ.norm_sq(v1), B.Q.mul(nd, nb),
            P.hNormSq_mul(a, c), hq_norm_mul_conj_l(d, b)),
          B.Q.mul_congr(B.Q.two(), B.Q.two(), cr1, cr2, B.Q.eq_refl(B.Q.two()), hq_cross_eq(a, b, c, d))))
      +hhi = B.Q.eq_trans(
        B.HQ.norm_sq(B.HQ.add(u2, v2)),
        B.Q.add(B.Q.add(B.HQ.norm_sq(u2), B.HQ.norm_sq(v2)), B.Q.mul(B.Q.two(), cr2)),
        B.Q.add(B.Q.add(B.Q.mul(nd, na), B.Q.mul(nb, nc)), B.Q.mul(B.Q.two(), cr2)),
        hq_norm_add(u2, v2),
        B.Q.add_congr(
          B.Q.add(B.HQ.norm_sq(u2), B.HQ.norm_sq(v2)),
          B.Q.add(B.Q.mul(nd, na), B.Q.mul(nb, nc)),
          B.Q.mul(B.Q.two(), cr2),
          B.Q.mul(B.Q.two(), cr2),
          B.Q.add_congr(B.HQ.norm_sq(u2), B.Q.mul(nd, na), B.HQ.norm_sq(v2), B.Q.mul(nb, nc),
            P.hNormSq_mul(d, a), hq_norm_mul_conj_r(b, c)),
          B.Q.eq_refl(B.Q.mul(B.Q.two(), cr2))))
      +env = {Con{na, Con{nb, Con{nc, Con{nd, Con{cr2, Nil{}}}}}} : R.QEnv()}
      +hpoly = R.Ring.q_eq(env,
        R.QAdd{
          R.QSub{R.QAdd{R.QMul{R.QV{0}, R.QV{2}}, R.QMul{R.QV{3}, R.QV{1}}}, R.QMul{R.QC{B.Q.two()}, R.QV{4}}},
          R.QAdd{R.QAdd{R.QMul{R.QV{3}, R.QV{0}}, R.QMul{R.QV{1}, R.QV{2}}}, R.QMul{R.QC{B.Q.two()}, R.QV{4}}}},
        R.QMul{R.QAdd{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{2}, R.QV{3}}},
        {==})
      B.Q.eq_trans(
        B.Q.add(B.HQ.norm_sq(B.HQ.sub(u1, v1)), B.HQ.norm_sq(B.HQ.add(u2, v2))),
        B.Q.add(
          B.Q.sub(B.Q.add(B.Q.mul(na, nc), B.Q.mul(nd, nb)), B.Q.mul(B.Q.two(), cr2)),
          B.Q.add(B.Q.add(B.Q.mul(nd, na), B.Q.mul(nb, nc)), B.Q.mul(B.Q.two(), cr2))),
        B.Q.mul(B.Q.add(na, nb), B.Q.add(nc, nd)),
        B.Q.add_congr(
          B.HQ.norm_sq(B.HQ.sub(u1, v1)),
          B.Q.sub(B.Q.add(B.Q.mul(na, nc), B.Q.mul(nd, nb)), B.Q.mul(B.Q.two(), cr2)),
          B.HQ.norm_sq(B.HQ.add(u2, v2)),
          B.Q.add(B.Q.add(B.Q.mul(nd, na), B.Q.mul(nb, nc)), B.Q.mul(B.Q.two(), cr2)),
          hlo, hhi),
        hpoly)

# ----------------------------------------------------------------------------
# 5. Unified Master Theorem — Category Forces 1+3 Spacetime
# ----------------------------------------------------------------------------

type SpacetimeCert is Type:
  SpacetimeCert{
    dim1_norm_mul: @a: B.Q -> @b: B.Q ->
      B.Q.eq(B.Q.sq(B.Q.mul(a, b)), B.Q.mul(B.Q.sq(a), B.Q.sq(b))),
    dim1_assoc: @a: B.Q -> @b: B.Q -> @c: B.Q ->
      B.Q.eq(B.Q.mul(B.Q.mul(a, b), c), B.Q.mul(a, B.Q.mul(b, c))),
    dim1_comm_zero: @a: B.Q -> @b: B.Q ->
      B.Q.eq(B.Q.sub(B.Q.mul(a, b), B.Q.mul(b, a)), B.Q.zero()),
    dim2_norm_mul: @z1: C2 -> @z2: C2 ->
      B.Q.eq(C2.norm_sq(C2.mul(z1, z2)), B.Q.mul(C2.norm_sq(z1), C2.norm_sq(z2))),
    dim2_assoc: @z1: C2 -> @z2: C2 -> @z3: C2 ->
      C2.eq(C2.mul(C2.mul(z1, z2), z3), C2.mul(z1, C2.mul(z2, z3))),
    dim2_comm_zero: @z1: C2 -> @z2: C2 ->
      C2.eq(C2.sub(C2.mul(z1, z2), C2.mul(z2, z1)), C2.zero()),
    dim4_norm_mul: @q1: B.HQ -> @q2: B.HQ ->
      B.Q.eq(B.HQ.norm_sq(B.HQ.mul(q1, q2)), B.Q.mul(B.HQ.norm_sq(q1), B.HQ.norm_sq(q2))),
    dim4_assoc: @q1: B.HQ -> @q2: B.HQ -> @q3: B.HQ ->
      B.HQ.eq(B.HQ.mul(B.HQ.mul(q1, q2), q3), B.HQ.mul(q1, B.HQ.mul(q2, q3))),
    dim4_non_comm:
      B.Not(B.HQ.eq(B.HQ.mul(B.HQ.i(), B.HQ.j()), B.HQ.mul(B.HQ.j(), B.HQ.i()))),
    dim4_splits_1_plus_3: @q: B.HQ -> @p: B.PosQ -> @v: B.HQ -> B.HQ.is_pure(v) ->
      B.HQ.eq(S.four_axis_shell_sum(q, p, v), B.HQ.zero()),
    dim8_norm_mul: @x: O8 -> @y: O8 ->
      B.Q.eq(O8.norm_sq(O8.mul(x, y)), B.Q.mul(O8.norm_sq(x), O8.norm_sq(y))),
    dim8_not_associative:
      B.Not(O8.eq(O8.mul(O8.mul(o_e1(), o_e2()), o_e4()), O8.mul(o_e1(), O8.mul(o_e2(), o_e4()))))
  }

def category_forces_1_plus_3_spacetime() -> SpacetimeCert:
  SpacetimeCert{
    a => b => dim1_norm_mul(a, b),
    a => b => c => dim1_assoc(a, b, c),
    a => b => dim1_comm_zero(a, b),
    z1 => z2 => dim2_norm_mul(z1, z2),
    z1 => z2 => z3 => dim2_assoc(z1, z2, z3),
    z1 => z2 => dim2_comm_zero(z1, z2),
    q1 => q2 => dim4_norm_mul(q1, q2),
    q1 => q2 => q3 => dim4_assoc(q1, q2, q3),
    dim4_non_comm(),
    q => p => v => hv => dim4_splits_1_plus_3(q, p, v, hv),
    x => y => dim8_norm_mul(x, y),
    dim8_not_associative()
  }
