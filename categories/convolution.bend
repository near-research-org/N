import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./shells.bend as S
import ./primes.bend as P
import ./compass.bend as K

# ============================================================================
# Theory of N (`ToN`) - Category Island: 4D Composite Discovery,
# Non-Multiplicativity & Exact A_4 Group Convolution Law
# (`categories/convolution.bend`)
#
# Built directly on `n/base.bend`, `n/ring.bend`, `categories/shells.bend`,
# `categories/primes.bend`, and `categories/compass.bend` in 100% pure Bend 2:
# ZERO axioms, ZERO Classical, ZERO `?TODO`, ZERO `@unsafe`, mandatory
# termination.
#
# Extracts Section 2 of the Compass Category development:
#   - Theorem 2.1 (`single_product_not_multiplicative`): single Hurwitz
#     products do not multiply shell eigenvalues
#     (`lambda(q3 * q7) == +5/21 != -1/7 == lambda(q3) * lambda(q7)`).
#   - Theorem 2.2 (`compass_shell_convolution_eq_comp`): A_4 group convolution
#     `(1/12) * sum_{sigma in A_4} lambda(q1 * sigma(q2))` identically equals
#     `lambda(q1) * lambda(q2)` for every pair of nonzero quaternions.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Non-Multiplicativity of Single Hurwitz Products & A_4 Convolution Law
# ----------------------------------------------------------------------------

# THEOREM 2.1 (SINGLE HURWITZ PRODUCT IS NOT MULTIPLICATIVE ON SHELL EIGENVALUES):
# For `q3 = (0,1,1,1)` (norm 3, eig -1/3) and `q7 = (2,1,1,1)` (norm 7, eig +3/7):
#   `lambda(q3 * q7) == +5/21 != -1/7 == lambda(q3) * lambda(q7)`!
def p_twenty_one() -> B.PosQ: B.PosQ.of_pos(B.Pos.mul(B.Pos.three(), B.Pos.seven()))

def single_product_q3_q7_eig() -> B.Q.eq(S.compass_eig(B.HQ.mul(S.q_prime3(), S.q_prime7()), p_twenty_one()), S.qFiveTwentyFirst()):
  {==}

def single_product_not_multiplicative() ->
  B.Not(B.Q.eq(S.compass_eig(B.HQ.mul(S.q_prime3(), S.q_prime7()), p_twenty_one()),
               B.Q.mul(S.compass_eig(S.q_prime3(), S.p_three()), S.compass_eig(S.q_prime7(), S.p_seven())))):
  heq =>
    +hneg = B.Q.lt_of_dec(K.qNegSeventh(), S.qFiveTwentyFirst(), {==})
    +hprod = {({==}) : B.Q.eq(B.Q.mul(S.compass_eig(S.q_prime3(), S.p_three()), S.compass_eig(S.q_prime7(), S.p_seven())), K.qNegSeventh())}
    +h5_eq_neg = B.Q.eq_trans(S.qFiveTwentyFirst(), S.compass_eig(B.HQ.mul(S.q_prime3(), S.q_prime7()), p_twenty_one()), K.qNegSeventh(),
      B.Q.eq_sym(S.compass_eig(B.HQ.mul(S.q_prime3(), S.q_prime7()), p_twenty_one()), S.qFiveTwentyFirst(), single_product_q3_q7_eig()),
      B.Q.eq_trans(S.compass_eig(B.HQ.mul(S.q_prime3(), S.q_prime7()), p_twenty_one()),
        B.Q.mul(S.compass_eig(S.q_prime3(), S.p_three()), S.compass_eig(S.q_prime7(), S.p_seven())), K.qNegSeventh(), heq, hprod))
    B.Q.lt_not_le(K.qNegSeventh(), S.qFiveTwentyFirst(), hneg, B.Q.le_of_eq(S.qFiveTwentyFirst(), K.qNegSeventh(), h5_eq_neg))

# Exact A_4 Group Convolution of two Hurwitz shells:
#   `conv_num(q1, q2) = sum_{sigma in A_4} compass_eig_num(q1 * sigma(q2))`
def klein4_conv_num(+q1: B.HQ, +w2: B.Q, +x2: B.Q, +y2: B.Q, +z2: B.Q) -> B.Q:
  B.Q.add(
    B.Q.add(S.compass_eig_num(B.HQ.mul(q1, S.q_v0(w2, x2, y2, z2))), S.compass_eig_num(B.HQ.mul(q1, S.q_v1(w2, x2, y2, z2)))),
    B.Q.add(S.compass_eig_num(B.HQ.mul(q1, S.q_v2(w2, x2, y2, z2))), S.compass_eig_num(B.HQ.mul(q1, S.q_v3(w2, x2, y2, z2)))))

def a4_conv_num(+q1: B.HQ, +q2: B.HQ) -> B.Q:
  match q2:
    case B.HQ{+w2, +x2, +y2, +z2}:
      B.Q.add(
        klein4_conv_num(q1, w2, x2, y2, z2),
        B.Q.add(
          klein4_conv_num(q1, w2, y2, z2, x2),
          klein4_conv_num(q1, w2, z2, x2, y2)))

def a4_conv_eig(+q1: B.HQ, +p1: B.PosQ, +q2: B.HQ, +p2: B.PosQ) -> B.Q:
  B.Q.mul(a4_conv_num(q1, q2), B.Q.inv_posq(B.PosQ.mul(S.qTwelvePos(), B.PosQ.mul(S.qThreePos(), B.PosQ.mul(p1, p2)))))

def h_eig_num(+eq: R.HExpr) -> R.QExpr:
  R.QSub{R.QMul{R.QC{S.qFour()}, R.QExpr.sq(R.HExpr.w(eq))}, R.HExpr.norm_sq(eq)}

def h_klein4_conv(+eq1: R.HExpr, +ew: R.QExpr, +ex: R.QExpr, +ey: R.QExpr, +ez: R.QExpr) -> R.QExpr:
  R.QAdd{
    R.QAdd{h_eig_num(R.HExpr.mul(eq1, R.HExpr{ew, ex, ey, ez})),
           h_eig_num(R.HExpr.mul(eq1, R.HExpr{ew, ex, R.QNeg{ey}, R.QNeg{ez}}))},
    R.QAdd{h_eig_num(R.HExpr.mul(eq1, R.HExpr{ew, R.QNeg{ex}, ey, R.QNeg{ez}})),
           h_eig_num(R.HExpr.mul(eq1, R.HExpr{ew, R.QNeg{ex}, R.QNeg{ey}, ez}))}}

# Core algebraic convolution law:
#   `a4_conv_num(q1, q2) == 4 * compass_eig_num(q1) * compass_eig_num(q2)`!
def a4_conv_num_exact(+q1: B.HQ, +q2: B.HQ) ->
  B.Q.eq(a4_conv_num(q1, q2), B.Q.mul(S.qFour(), B.Q.mul(S.compass_eig_num(q1), S.compass_eig_num(q2)))):
  match q1 q2:
    case B.HQ{+w1, +x1, +y1, +z1} B.HQ{+w2, +x2, +y2, +z2}:
      +env = P.h_env2(B.HQ{w1, x1, y1, z1}, B.HQ{w2, x2, y2, z2})
      +eq1 = P.h_v0()
      +eq2 = P.h_v1()
      +lhs = {R.QAdd{
        h_klein4_conv(eq1, R.QV{4}, R.QV{5}, R.QV{6}, R.QV{7}),
        R.QAdd{h_klein4_conv(eq1, R.QV{4}, R.QV{6}, R.QV{7}, R.QV{5}),
               h_klein4_conv(eq1, R.QV{4}, R.QV{7}, R.QV{5}, R.QV{6})}} : R.QExpr}
      +rhs = {R.QMul{R.QC{S.qFour()}, R.QMul{h_eig_num(eq1), h_eig_num(eq2)}} : R.QExpr}
      R.Ring.q_eq(env, lhs, rhs, {==})

# THEOREM 2.2 (EXACT 4D A_4 CONVOLUTION COMPOSITE LAW):
# For EVERY pair of nonzero quaternions (q1, p1), (q2, p2):
#   `(1/12) * sum_{sigma in A_4} lambda(q1 * sigma(q2)) == lambda(q1) * lambda(q2)`!
def compass_shell_convolution_eq_comp(+q1: B.HQ, +p1: B.PosQ, +q2: B.HQ, +p2: B.PosQ) ->
  B.Q.eq(a4_conv_eig(q1, p1, q2, p2), B.Q.mul(S.compass_eig(q1, p1), S.compass_eig(q2, p2))):
  +n1 = S.compass_eig_num(q1)
  +n2 = S.compass_eig_num(q2)
  +p3_1 = B.PosQ.mul(S.qThreePos(), p1)
  +p3_2 = B.PosQ.mul(S.qThreePos(), p2)
  +p12 = B.PosQ.mul(p1, p2)
  +p36 = B.PosQ.mul(S.qTwelvePos(), B.PosQ.mul(S.qThreePos(), p12))
  +i3_1 = B.Q.inv_posq(p3_1)
  +i3_2 = B.Q.inv_posq(p3_2)
  +i36 = B.Q.inv_posq(p36)
  +h3_1 = B.Q.mul_inv_posq(p3_1)
  +h3_2 = B.Q.mul_inv_posq(p3_2)
  +h36 = B.Q.mul_inv_posq(p36)
  +hm3_1 = B.PosQ.q_mul(S.qThreePos(), p1)
  +hm3_2 = B.PosQ.q_mul(S.qThreePos(), p2)
  +hm12 = B.PosQ.q_mul(p1, p2)
  +hm3_12 = B.PosQ.q_mul(S.qThreePos(), p12)
  +hm36 = B.PosQ.q_mul(S.qTwelvePos(), B.PosQ.mul(S.qThreePos(), p12))
  # Show `4 * i36 == i3_1 * i3_2`:
  # Note `q(p36) == 36*q(p1)*q(p2) == 4 * q(p3_1) * q(p3_2)`!
  # Vars: 0:i36, 1:i3_1, 2:i3_2, 3:q(p36), 4:q(p3_1), 5:q(p3_2), 6:q(p3_12), 7:q(p12), 8:q(p1), 9:q(p2)
  +envI = {Con{i36, Con{i3_1, Con{i3_2, Con{B.Q.of_posq(p36), Con{B.Q.of_posq(p3_1),
           Con{B.Q.of_posq(p3_2), Con{B.Q.of_posq(B.PosQ.mul(S.qThreePos(), p12)), Con{B.Q.of_posq(p12),
           Con{B.Q.of_posq(p1), Con{B.Q.of_posq(p2), Nil{}}}}}}}}}}} : R.QEnv()}
  +q36 = B.Q.of_pos(B.Pos.of_nat_succ(35n))
  # 4*i36 - i3_1*i3_2
  #   = (4*i36)*(1 - q(p3_1)*i3_1) + (4*i36*q(p3_1)*i3_1)*(1 - q(p3_2)*i3_2)
  #     + (i3_1*i3_2)*(q(p36)*i36 - 1)
  #     + (i36*i3_1*i3_2)*(4*q(p3_1)*q(p3_2) - q(p36))
  +h4_p3_eq = R.Ring.q_eq_ideal(envI, R.QMul{R.QC{S.qFour()}, R.QMul{R.QV{4}, R.QV{5}}}, R.QV{3},
    Con{R.EqHyp{R.QMul{R.QC{S.qFour()}, R.QV{5}}, R.QV{4}, R.QMul{R.QC{B.Q.three()}, R.QV{8}}, hm3_1},
    Con{R.EqHyp{R.QMul{R.QC{S.qTwelve()}, R.QV{8}}, R.QV{5}, R.QMul{R.QC{B.Q.three()}, R.QV{9}}, hm3_2},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{3}, R.QMul{R.QC{S.qTwelve()}, R.QV{6}}, hm36},
    Con{R.EqHyp{R.QC{B.Q.neg(S.qTwelve())}, R.QV{6}, R.QMul{R.QC{B.Q.three()}, R.QV{7}}, hm3_12},
    Con{R.EqHyp{R.QC{B.Q.neg(q36)}, R.QV{7}, R.QMul{R.QV{8}, R.QV{9}}, hm12}, Nil{}}}}}}, {==})
  +hinv_eq = R.Ring.q_eq_ideal(envI, R.QMul{R.QC{S.qFour()}, R.QV{0}}, R.QMul{R.QV{1}, R.QV{2}},
    Con{R.EqHyp{R.QNeg{R.QMul{R.QC{S.qFour()}, R.QV{0}}}, R.QMul{R.QV{4}, R.QV{1}}, R.QC{B.Q.one()}, h3_1},
    Con{R.EqHyp{R.QNeg{R.QMul{R.QC{S.qFour()}, R.QMul{R.QV{0}, R.QMul{R.QV{4}, R.QV{1}}}}}, R.QMul{R.QV{5}, R.QV{2}}, R.QC{B.Q.one()}, h3_2},
    Con{R.EqHyp{R.QMul{R.QV{1}, R.QV{2}}, R.QMul{R.QV{3}, R.QV{0}}, R.QC{B.Q.one()}, h36},
    Con{R.EqHyp{R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}}, R.QMul{R.QC{S.qFour()}, R.QMul{R.QV{4}, R.QV{5}}}, R.QV{3}, h4_p3_eq}, Nil{}}}}}, {==})
  +hconv = a4_conv_num_exact(q1, q2)
  B.Q.eq_trans(B.Q.mul(a4_conv_num(q1, q2), i36),
    B.Q.mul(B.Q.mul(S.qFour(), B.Q.mul(n1, n2)), i36),
    B.Q.mul(B.Q.mul(n1, i3_1), B.Q.mul(n2, i3_2)),
    B.Q.mul_congr(a4_conv_num(q1, q2), B.Q.mul(S.qFour(), B.Q.mul(n1, n2)), i36, i36, hconv, B.Q.eq_refl(i36)),
    R.Ring.q_eq_ideal({Con{n1, Con{n2, Con{i36, Con{i3_1, Con{i3_2, Nil{}}}}}} : R.QEnv()},
      R.QMul{R.QMul{R.QC{S.qFour()}, R.QMul{R.QV{0}, R.QV{1}}}, R.QV{2}},
      R.QMul{R.QMul{R.QV{0}, R.QV{3}}, R.QMul{R.QV{1}, R.QV{4}}},
      Con{R.EqHyp{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QC{S.qFour()}, R.QV{2}}, R.QMul{R.QV{3}, R.QV{4}}, hinv_eq}, Nil{}}, {==}))
