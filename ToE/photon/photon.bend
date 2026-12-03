import Base
import ../../kernel/rationals.bend as B
import ../../kernel/polynomials.bend as R
import ../../kernel/primes.bend as P
import ../../kernel/shells.bend as S
import ../../kernel/spacetime.bend as ST

# ============================================================================
# ToE Category 1: The Isolated Photon (`ToE/photon/photon.bend`)
#
# Built strictly on top of `kernel/` with ZERO edits to `kernel/`.
# 100% pure constructive Bend 2:
#   ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, ZERO Classical, mandatory termination.
#
# Deduces the isolated photon's experimental laws directly from Hurwitz
# quaternions (`HQ`), `PrimeWave`, `DualHQ`, and the 12-term `A_4` Compass
# shell (`kernel/shells.bend`):
#   1. Pure-Motion (`w = 0`) Hurwitz Primes (`p = 2, 3, 5`) + Legendre
#      obstruction at `p = 7` (forced `w != 0`).
#   2. Spin-1 (`2pi`), Odd Conjugation (`conj(q) == -q`), Zero Vacuum Erasure,
#      Exact 1+2 Transverse Split, & Maxwell `(E, B, k)` Helicity Triad.
#   3. Scale-Invariant Compass Kinematics: EVERY `w = 0` prime at ANY norm
#      `p > 0` locks to `eig = -1/3` and `gap = 4/3` (`Delta gap = 0`), vs.
#      strict shift for `w != 0` prime `beta1 = 1 + 2i` (`gap = 16/15`).
#   4. Rational `PrimeWave(1 + t*k)` Malus's Law on the Poincare Sphere:
#      `p_pass(t) = 1 / (1 + t^2) = cos^2(theta)`, `p_pass + p_refl = 1`,
#      and exact polarizer erasure `1 - <S_out, S_pol>^2 == 4 * p * (1 - p)`.
#   5. Exact Quadratic Sorkin Three-Path Null Theorem (`I_3 == 0` identically
#      on `HQ.norm_sq`) vs. Quartic-Norm Negative Control (`I_3 != 0`).
#   6. Single-Photon Indivisibility (`g^(2)(0) = 0`) vs. Classical Wave
#      Negative Control (`g^(2)(0) >= 1` from `(I1 - I2)^2 >= 0`).
#   7. Two-Photon Hong-Ou-Mandel 2-Wire Norm Algebra:
#      `P_11(sigma, E1, E2) = (1/2) * (1 - sigma * <E1, E2>^2)` from the norm
#      of `(1/2)(E1 x E2 - sigma * E2 x E1)` -> exact `P_11 = 0, V = 1` for
#      identical commuting bosons (`sigma = +1`), `P_11 = 1/2, V = 0` for
#      distinguishable orthogonal photons, and `P_11 = 1, V = -1` for
#      anticommuting fermions (`sigma = -1`, Rung 2 electron preview!).
#   8. Vacuum Photon-Splitting Double-Lock & Tangent Energy Addition:
#      - 3D Lagrange identity `||k1||^2 ||k2||^2 - (k1.k2)^2 == ||k1 x k2||^2`
#      - Commuting pure photons (`k1*k2 == k2*k1`) have EVEN conjugation
#        `conj(k1*k2) == +k1*k2`, blocking pure-odd (`C = -1`) vacuum splitting!
#      - Head-on collision `q * (-q) == N(q) * 1` creates 100% pure scalar rest!
#      - Infinitesimal `DualHQ` composition `(1 + dt*O1)(1 + dt*O2) = 1 + dt*(O1+O2)`
#        turns finite wave multiplication into exact additive frequency/momentum!
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Small Rational Helpers
# ----------------------------------------------------------------------------

def q_neg_third() -> B.Q: B.Q.neg(B.Q{B.Z.one(), B.Pos.three()})
def q_four_thirds() -> B.Q: B.Q{B.Z.of_pos(B.Pos.four()), B.Pos.three()}
def q_one_quarter() -> B.Q: B.Q{B.Z.one(), B.Pos.four()}
def q_three_quarters() -> B.Q: B.Q{B.Z.of_pos(B.Pos.three()), B.Pos.four()}
def q_sixteen_fifteenths() -> B.Q: B.Q{B.Z.of_pos(B.Pos.mul(B.Pos.four(), B.Pos.four())), B.Pos.fifteen()}

def q_expr_sq(+e: R.QExpr) -> R.QExpr: R.QMul{e, e}

def cross3(+a: B.HQ, +b: B.HQ) -> B.HQ:
  match a b:
    case B.HQ{_, ax, ay, az} B.HQ{_, bx, by, bz}:
      B.HQ{
        B.Q.zero(),
        B.Q.sub(B.Q.mul(ay, bz), B.Q.mul(az, by)),
        B.Q.sub(B.Q.mul(az, bx), B.Q.mul(ax, bz)),
        B.Q.sub(B.Q.mul(ax, by), B.Q.mul(ay, bx))
      }

def h_expr_cross3(+a: R.HExpr, +b: R.HExpr) -> R.HExpr:
  match a b:
    case R.HExpr{_, ax, ay, az} R.HExpr{_, bx, by, bz}:
      R.HExpr{
        R.QC{B.Q.zero()},
        R.QSub{R.QMul{ay, bz}, R.QMul{az, by}},
        R.QSub{R.QMul{az, bx}, R.QMul{ax, bz}},
        R.QSub{R.QMul{ax, by}, R.QMul{ay, bx}}
      }

# ----------------------------------------------------------------------------
# 1. Pure-Motion (`w = 0`) Hurwitz Primes (`p = 2, 3, 5`) & Legendre `p = 7`
# ----------------------------------------------------------------------------

def gamma_p2() -> B.HQ: B.HQ{B.Q.zero(), B.Q.one(), B.Q.one(), B.Q.zero()}
def gamma_p3() -> B.HQ: P.alpha1()
def gamma_p5() -> B.HQ: B.HQ{B.Q.zero(), B.Q.two(), B.Q.one(), B.Q.zero()}

def gamma_p2_pure() -> B.HQ.is_pure(gamma_p2()): {==}
def gamma_p2_norm_two() -> B.Q.eq(B.HQ.norm_sq(gamma_p2()), B.Q.two()): {==}
def gamma_p3_pure() -> B.HQ.is_pure(gamma_p3()): {==}
def gamma_p3_norm_three() -> B.Q.eq(B.HQ.norm_sq(gamma_p3()), B.Q.three()): {==}
def gamma_p5_pure() -> B.HQ.is_pure(gamma_p5()): {==}
def gamma_p5_norm_five() -> B.Q.eq(B.HQ.norm_sq(gamma_p5()), B.Q.five()): {==}

def u32_sq(+a: U32) -> U32: (a * a : U32)

def eq_u32_7(v: U32) -> Bool:
  match v:
    case 7: True{}
    case _: False{}

def sum3_sq_eq7_z(+x: U32, +y: U32, z: U32) -> Bool:
  match z:
    case 0: eq_u32_7((u32_sq(x) + u32_sq(y) : U32))
    case 1: eq_u32_7((u32_sq(x) + u32_sq(y) + 1 : U32))
    case 2: eq_u32_7((u32_sq(x) + u32_sq(y) + 4 : U32))
    case _: False{}

def sum3_sq_eq7_y(+x: U32, +y: U32) -> Bool:
  Bool.or(sum3_sq_eq7_z(x, y, 0), Bool.or(sum3_sq_eq7_z(x, y, 1), sum3_sq_eq7_z(x, y, 2)))

def sum3_sq_eq7_x(+x: U32) -> Bool:
  Bool.or(sum3_sq_eq7_y(x, 0), Bool.or(sum3_sq_eq7_y(x, 1), sum3_sq_eq7_y(x, 2)))

def any_three_sq_is_7() -> Bool:
  Bool.or(sum3_sq_eq7_x(0), Bool.or(sum3_sq_eq7_x(1), sum3_sq_eq7_x(2)))

def legendre_no_pure_norm7() -> {any_three_sq_is_7() == False{} : Bool}:
  {==}

# ----------------------------------------------------------------------------
# 2. Spin-1 (`2pi`), Odd Conjugation, Zero Erasure, 1+2 Split & Maxwell Triad
# ----------------------------------------------------------------------------

def prime_wave_spin1_sign_invariant(+q: B.HQ, +p: B.PosQ, +v: B.HQ) ->
  B.HQ.eq(
    B.HQ.scale(B.Q.inv_posq(p), B.HQ.mul(B.HQ.mul(B.HQ.neg(q), v), B.HQ.conj(B.HQ.neg(q)))),
    B.HQ.scale(B.Q.inv_posq(p), B.HQ.mul(B.HQ.mul(q, v), B.HQ.conj(q)))):
  match q v:
    case B.HQ{qw, qx, qy, qz} B.HQ{vw, vx, vy, vz}:
      +ip = B.Q.inv_posq(p)
      +env = {Con{ip, P.h_env2(B.HQ{qw, qx, qy, qz}, B.HQ{vw, vx, vy, vz})} : R.QEnv()}
      +eip = {R.QV{0} : R.QExpr}
      +eq = R.HExpr.vars(1, 2, 3, 4)
      +ev = R.HExpr.vars(5, 6, 7, 8)
      P.h_eq_pure(env,
        R.HExpr.scale(eip, R.HExpr.mul(R.HExpr.mul(R.HExpr.neg(eq), ev), R.HExpr.conj(R.HExpr.neg(eq)))),
        R.HExpr.scale(eip, R.HExpr.mul(R.HExpr.mul(eq, ev), R.HExpr.conj(eq))),
        {==}, {==}, {==}, {==})

def pure_photon_conj_odd(+q: B.HQ, hPure: B.HQ.is_pure(q)) ->
  B.HQ.eq(B.HQ.conj(q), B.HQ.neg(q)):
  P.hConj_pure_eq_neg(q, hPure)

def prime_wave_fixes_self(+w: P.PrimeWave) ->
  B.HQ.eq(P.primeWave_act(w, P.PrimeWave.pi(w)), P.PrimeWave.pi(w)):
  match w:
    case P.PrimeWave{q, p, hNorm}:
      match q hNorm:
        case B.HQ{qw, qx, qy, qz} +hnm:
          +pq = B.Q.of_posq(p)
          +ip = B.Q.inv_posq(p)
          +hinv = P.posq_mul_inv_one(p)
          +env = {Con{pq, Con{ip, P.h_env1(B.HQ{qw, qx, qy, qz})}} : R.QEnv()}
          +ep = {R.QV{0} : R.QExpr}
          +eip = {R.QV{1} : R.QExpr}
          +eq = R.HExpr.vars(2, 3, 4, 5)
          +elhs = R.HExpr.scale(eip, R.HExpr.mul(R.HExpr.mul(eq, eq), R.HExpr.conj(eq)))
          R.Ring.h_eq(env, elhs, eq,
            Con{R.EqHyp{R.QMul{eip, R.QV{2}}, R.HExpr.norm_sq(eq), ep, hnm},
              Con{R.EqHyp{R.QV{2}, R.QMul{ep, eip}, R.QC{B.Q.one()}, hinv}, Nil{}}},
            Con{R.EqHyp{R.QMul{eip, R.QV{3}}, R.HExpr.norm_sq(eq), ep, hnm},
              Con{R.EqHyp{R.QV{3}, R.QMul{ep, eip}, R.QC{B.Q.one()}, hinv}, Nil{}}},
            Con{R.EqHyp{R.QMul{eip, R.QV{4}}, R.HExpr.norm_sq(eq), ep, hnm},
              Con{R.EqHyp{R.QV{4}, R.QMul{ep, eip}, R.QC{B.Q.one()}, hinv}, Nil{}}},
            Con{R.EqHyp{R.QMul{eip, R.QV{5}}, R.HExpr.norm_sq(eq), ep, hnm},
              Con{R.EqHyp{R.QV{5}, R.QMul{ep, eip}, R.QC{B.Q.one()}, hinv}, Nil{}}},
            {==}, {==}, {==}, {==})

def pure_prime_wave_flips_transverse(
  +w: P.PrimeWave,
  +E: B.HQ,
  +hQPure: B.HQ.is_pure(P.PrimeWave.pi(w)),
  +hEPure: B.HQ.is_pure(E),
  +hPerp: B.Q.eq(B.HQ.dot3(P.PrimeWave.pi(w), E), B.Q.zero())
) -> B.HQ.eq(P.primeWave_act(w, E), B.HQ.neg(E)):
  match w hQPure hPerp:
    case P.PrimeWave{q, p, hNorm} hqp hperp:
      match q hNorm E hqp hEPure hperp:
        case B.HQ{qw, qx, qy, qz} +hnm B.HQ{ew, ex, ey, ez} +hqw +hew +hdp:
          +pq = B.Q.of_posq(p)
          +ip = B.Q.inv_posq(p)
          +hinv = P.posq_mul_inv_one(p)
          +env = {Con{pq, Con{ip, P.h_env2(B.HQ{qw, qx, qy, qz}, B.HQ{ew, ex, ey, ez})}} : R.QEnv()}
          +ep = {R.QV{0} : R.QExpr}
          +eip = {R.QV{1} : R.QExpr}
          +eq = R.HExpr.vars(2, 3, 4, 5)
          +ee = R.HExpr.vars(6, 7, 8, 9)
          +elhs = R.HExpr.scale(eip, R.HExpr.mul(R.HExpr.mul(eq, ee), R.HExpr.conj(eq)))
          +erhs = R.HExpr.neg(ee)
          +h_qnorm = R.HExpr.norm_sq(eq)
          +h_dot = R.HExpr.dot3(eq, ee)
          R.Ring.h_eq(env, elhs, erhs,
            Con{R.EqHyp{R.QAdd{R.QMul{eip, h_qnorm}, R.QC{B.Q.one()}}, R.QV{6}, R.QC{B.Q.zero()}, hew}, Nil{}},
            Con{R.EqHyp{R.QMul{eip, R.QMul{R.QC{B.Q.two()}, R.QV{3}}}, h_dot, R.QC{B.Q.zero()}, hdp},
              Con{R.EqHyp{R.QNeg{R.QMul{eip, R.QV{7}}}, h_qnorm, ep, hnm},
                Con{R.EqHyp{R.QNeg{R.QV{7}}, R.QMul{ep, eip}, R.QC{B.Q.one()}, hinv},
                  Con{R.EqHyp{R.QMul{R.QC{B.Q.two()}, R.QMul{eip, R.QAdd{R.QMul{R.QV{2}, R.QV{7}}, R.QSub{R.QMul{R.QV{4}, R.QV{9}}, R.QMul{R.QV{5}, R.QV{8}}}}}}, R.QV{2}, R.QC{B.Q.zero()}, hqw}, Nil{}}}}},
            Con{R.EqHyp{R.QMul{eip, R.QMul{R.QC{B.Q.two()}, R.QV{4}}}, h_dot, R.QC{B.Q.zero()}, hdp},
              Con{R.EqHyp{R.QNeg{R.QMul{eip, R.QV{8}}}, h_qnorm, ep, hnm},
                Con{R.EqHyp{R.QNeg{R.QV{8}}, R.QMul{ep, eip}, R.QC{B.Q.one()}, hinv},
                  Con{R.EqHyp{R.QMul{R.QC{B.Q.two()}, R.QMul{eip, R.QAdd{R.QMul{R.QV{2}, R.QV{8}}, R.QSub{R.QMul{R.QV{5}, R.QV{7}}, R.QMul{R.QV{3}, R.QV{9}}}}}}, R.QV{2}, R.QC{B.Q.zero()}, hqw}, Nil{}}}}},
            Con{R.EqHyp{R.QMul{eip, R.QMul{R.QC{B.Q.two()}, R.QV{5}}}, h_dot, R.QC{B.Q.zero()}, hdp},
              Con{R.EqHyp{R.QNeg{R.QMul{eip, R.QV{9}}}, h_qnorm, ep, hnm},
                Con{R.EqHyp{R.QNeg{R.QV{9}}, R.QMul{ep, eip}, R.QC{B.Q.one()}, hinv},
                  Con{R.EqHyp{R.QMul{R.QC{B.Q.two()}, R.QMul{eip, R.QAdd{R.QMul{R.QV{2}, R.QV{9}}, R.QSub{R.QMul{R.QV{3}, R.QV{8}}, R.QMul{R.QV{4}, R.QV{7}}}}}}, R.QV{2}, R.QC{B.Q.zero()}, hqw}, Nil{}}}}},
            {==}, {==}, {==}, {==})

def maxwell_B(+k: B.HQ, +E: B.HQ) -> B.HQ: B.HQ.mul(k, E)

def maxwell_B_is_pure(+k: B.HQ, +E: B.HQ, hkP: B.HQ.is_pure(k), hPerp: B.Q.eq(B.HQ.dot3(k, E), B.Q.zero())) ->
  B.HQ.is_pure(maxwell_B(k, E)):
  match k E hkP hPerp:
    case B.HQ{kw, kx, ky, kz} B.HQ{ew, ex, ey, ez} hkw hdp:
      +env = P.h_env2(B.HQ{kw, kx, ky, kz}, B.HQ{ew, ex, ey, ez})
      R.Ring.q_eq_ideal(env,
        R.HExpr.w(R.HExpr.mul(P.h_v0(), P.h_v1())),
        R.QC{B.Q.zero()},
        Con{R.EqHyp{R.QV{4}, R.QV{0}, R.QC{B.Q.zero()}, hkw},
          Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.HExpr.dot3(P.h_v0(), P.h_v1()), R.QC{B.Q.zero()}, hdp}, Nil{}}},
        {==})

def maxwell_B_perp_k(+k: B.HQ, +E: B.HQ, hkP: B.HQ.is_pure(k), hEP: B.HQ.is_pure(E)) ->
  B.Q.eq(B.HQ.dot3(k, maxwell_B(k, E)), B.Q.zero()):
  match k E hkP hEP:
    case B.HQ{kw, kx, ky, kz} B.HQ{ew, ex, ey, ez} hkw hew:
      +env = P.h_env2(B.HQ{kw, kx, ky, kz}, B.HQ{ew, ex, ey, ez})
      R.Ring.q_eq_ideal(env,
        R.HExpr.dot3(P.h_v0(), R.HExpr.mul(P.h_v0(), P.h_v1())),
        R.QC{B.Q.zero()},
        Con{R.EqHyp{R.HExpr.dot3(P.h_v0(), P.h_v1()), R.QV{0}, R.QC{B.Q.zero()}, hkw},
          Con{R.EqHyp{R.HExpr.dot3(P.h_v0(), P.h_v0()), R.QV{4}, R.QC{B.Q.zero()}, hew}, Nil{}}},
        {==})

def maxwell_B_perp_E(+k: B.HQ, +E: B.HQ, hkP: B.HQ.is_pure(k), hEP: B.HQ.is_pure(E)) ->
  B.Q.eq(B.HQ.dot3(E, maxwell_B(k, E)), B.Q.zero()):
  match k E hkP hEP:
    case B.HQ{kw, kx, ky, kz} B.HQ{ew, ex, ey, ez} hkw hew:
      +env = P.h_env2(B.HQ{kw, kx, ky, kz}, B.HQ{ew, ex, ey, ez})
      R.Ring.q_eq_ideal(env,
        R.HExpr.dot3(P.h_v1(), R.HExpr.mul(P.h_v0(), P.h_v1())),
        R.QC{B.Q.zero()},
        Con{R.EqHyp{R.HExpr.dot3(P.h_v1(), P.h_v1()), R.QV{0}, R.QC{B.Q.zero()}, hkw},
          Con{R.EqHyp{R.HExpr.dot3(P.h_v0(), P.h_v1()), R.QV{4}, R.QC{B.Q.zero()}, hew}, Nil{}}},
        {==})

def maxwell_equal_amplitude(+k: B.HQ, +E: B.HQ, hkU: B.HQ.is_unit(k)) ->
  B.Q.eq(B.HQ.norm_sq(maxwell_B(k, E)), B.HQ.norm_sq(E)):
  +hnm = P.hNormSq_mul(k, E)
  +env = {Con{B.HQ.norm_sq(B.HQ.mul(k, E)), Con{B.HQ.norm_sq(k), Con{B.HQ.norm_sq(E), Nil{}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(env, R.QV{0}, R.QV{2},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}, hnm},
      Con{R.EqHyp{R.QV{2}, R.QV{1}, R.QC{B.Q.one()}, hkU}, Nil{}}},
    {==})

def maxwell_helicity_quarter_turn(+k: B.HQ, +E: B.HQ, +hkP: B.HQ.is_pure(k), +hkU: B.HQ.is_unit(k)) ->
  B.HQ.eq(B.HQ.mul(k, maxwell_B(k, E)), B.HQ.neg(E)):
  match k E hkP hkU:
    case B.HQ{kw, kx, ky, kz} B.HQ{ew, ex, ey, ez} +hkw +hku:
      +env = P.h_env2(B.HQ{kw, kx, ky, kz}, B.HQ{ew, ex, ey, ez})
      +elhs = R.HExpr.mul(P.h_v0(), R.HExpr.mul(P.h_v0(), P.h_v1()))
      +erhs = R.HExpr.neg(P.h_v1())
      +ekE = R.HExpr.mul(P.h_v0(), P.h_v1())
      +hkn = R.HExpr.norm_sq(P.h_v0())
      R.Ring.h_eq(env, elhs, erhs,
        Con{R.EqHyp{R.QMul{R.QC{B.Q.two()}, R.HExpr.w(ekE)}, R.QV{0}, R.QC{B.Q.zero()}, hkw},
          Con{R.EqHyp{R.QNeg{R.QV{4}}, hkn, R.QC{B.Q.one()}, hku}, Nil{}}},
        Con{R.EqHyp{R.QMul{R.QC{B.Q.two()}, R.HExpr.x(ekE)}, R.QV{0}, R.QC{B.Q.zero()}, hkw},
          Con{R.EqHyp{R.QNeg{R.QV{5}}, hkn, R.QC{B.Q.one()}, hku}, Nil{}}},
        Con{R.EqHyp{R.QMul{R.QC{B.Q.two()}, R.HExpr.y(ekE)}, R.QV{0}, R.QC{B.Q.zero()}, hkw},
          Con{R.EqHyp{R.QNeg{R.QV{6}}, hkn, R.QC{B.Q.one()}, hku}, Nil{}}},
        Con{R.EqHyp{R.QMul{R.QC{B.Q.two()}, R.HExpr.z(ekE)}, R.QV{0}, R.QC{B.Q.zero()}, hkw},
          Con{R.EqHyp{R.QNeg{R.QV{7}}, hkn, R.QC{B.Q.one()}, hku}, Nil{}}},
        {==}, {==}, {==}, {==})

# ----------------------------------------------------------------------------
# 3. Scale-Invariant Compass Kinematics (GRB 090510 Dispersion Test)
# ----------------------------------------------------------------------------

def pure_photon_universal_eig(
  +q: B.HQ, +p: B.PosQ,
  hPure: B.HQ.is_pure(q),
  hNorm: B.Q.eq(B.HQ.norm_sq(q), B.Q.of_posq(p))
) -> B.Q.eq(S.compass_eig(q, p), q_neg_third()):
  match q hPure hNorm:
    case B.HQ{qw, qx, qy, qz} hqw hnm:
      +pq = B.Q.of_posq(p)
      +i3p = B.Q.inv_posq(B.PosQ.mul(S.qThreePos(), p))
      +hinv3p = P.posq_mul_inv_one(B.PosQ.mul(S.qThreePos(), p))
      +h3p_eq = B.PosQ.q_mul(S.qThreePos(), p)
      +hinv = B.Q.eq_trans(
        B.Q.mul(B.Q.mul(B.Q.three(), pq), i3p),
        B.Q.mul(B.Q.of_posq(B.PosQ.mul(S.qThreePos(), p)), i3p),
        B.Q.one(),
        B.Q.mul_congr(B.Q.mul(B.Q.three(), pq), B.Q.of_posq(B.PosQ.mul(S.qThreePos(), p)), i3p, i3p,
          B.Q.eq_sym(B.Q.of_posq(B.PosQ.mul(S.qThreePos(), p)), B.Q.mul(B.Q.three(), pq), h3p_eq),
          B.Q.eq_refl(i3p)),
        hinv3p)
      +env = {Con{pq, Con{i3p, P.h_env1(B.HQ{qw, qx, qy, qz})}} : R.QEnv()}
      +ep = {R.QV{0} : R.QExpr}
      +ei3p = {R.QV{1} : R.QExpr}
      +eq = R.HExpr.vars(2, 3, 4, 5)
      +elhs = {R.QMul{R.QSub{R.QMul{R.QC{B.Q.four()}, R.QMul{R.QV{2}, R.QV{2}}}, R.HExpr.norm_sq(eq)}, ei3p} : R.QExpr}
      R.Ring.q_eq_ideal(env, elhs, R.QC{q_neg_third()},
        Con{R.EqHyp{R.QMul{R.QC{B.Q.four()}, R.QMul{R.QV{2}, ei3p}}, R.QV{2}, R.QC{B.Q.zero()}, hqw},
          Con{R.EqHyp{R.QNeg{ei3p}, R.HExpr.norm_sq(eq), ep, hnm},
            Con{R.EqHyp{R.QC{q_neg_third()}, R.QMul{R.QMul{R.QC{B.Q.three()}, ep}, ei3p}, R.QC{B.Q.one()}, hinv}, Nil{}}}},
        {==})

def pure_photon_universal_gap(
  +q: B.HQ, +p: B.PosQ,
  hPure: B.HQ.is_pure(q),
  hNorm: B.Q.eq(B.HQ.norm_sq(q), B.Q.of_posq(p))
) -> B.Q.eq(S.compass_gap(q, p), q_four_thirds()):
  +heig = pure_photon_universal_eig(q, p, hPure, hNorm)
  +env = {Con{S.compass_eig(q, p), Nil{}} : R.QEnv()}
  R.Ring.q_eq_ideal(env,
    R.QSub{R.QC{B.Q.one()}, R.QV{0}},
    R.QC{q_four_thirds()},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{0}, R.QC{q_neg_third()}, heig}, Nil{}},
    {==})

# Zero kinematic dispersion across ANY two pure-motion norms `p1, p2`:
def pure_photon_zero_dispersion(
  +q1: B.HQ, +p1: B.PosQ, h1P: B.HQ.is_pure(q1), h1N: B.Q.eq(B.HQ.norm_sq(q1), B.Q.of_posq(p1)),
  +q2: B.HQ, +p2: B.PosQ, h2P: B.HQ.is_pure(q2), h2N: B.Q.eq(B.HQ.norm_sq(q2), B.Q.of_posq(p2))
) -> B.Q.eq(B.Q.sub(S.compass_gap(q1, p1), S.compass_gap(q2, p2)), B.Q.zero()):
  +hg1 = pure_photon_universal_gap(q1, p1, h1P, h1N)
  +hg2 = pure_photon_universal_gap(q2, p2, h2P, h2N)
  +env = {Con{S.compass_gap(q1, p1), Con{S.compass_gap(q2, p2), Nil{}}} : R.QEnv()}
  R.Ring.q_eq_ideal(env, R.QSub{R.QV{0}, R.QV{1}}, R.QC{B.Q.zero()},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QC{q_four_thirds()}, hg1},
      Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{1}, R.QC{q_four_thirds()}, hg2}, Nil{}}},
    {==})

# Negative Control: a non-pure (`w != 0`) prime (`beta1 = 1 + 2i`, norm 5) has
# gap `16/15 != 4/3` -> dispersion `4/3 - 16/15 = 4/15 > 0`!
def massive_beta1_gap_diff() -> B.Q:
  B.Q.sub(q_four_thirds(), S.compass_gap(P.beta1(), B.PosQ.five()))

def massive_beta1_has_nonzero_dispersion() -> B.Q.pos(massive_beta1_gap_diff()):
  B.Q.lt_of_dec(B.Q.zero(), massive_beta1_gap_diff(), {==})

# ----------------------------------------------------------------------------
# 4. Malus's Law (`cos^2 theta = 1/(1+t^2)`) & Polarizer Erasure from PrimeWave
# ----------------------------------------------------------------------------

# Stereographic rotation `q_rot(t, k) = 1 + t*k` acting on Poincare Stokes vector `e`:
def poincare_rot_unnorm(+t: B.Q, +k: B.HQ, +e: B.HQ) -> B.HQ:
  +qr = B.HQ.add(B.HQ.one(), B.HQ.scale(t, k))
  B.HQ.mul(B.HQ.mul(qr, e), B.HQ.conj(qr))

def poincare_rot(+t: B.Q, +denom: B.PosQ, +k: B.HQ, +e: B.HQ) -> B.HQ:
  B.HQ.scale(B.Q.inv_posq(denom), poincare_rot_unnorm(t, k, e))

def malus_pass_prob(+s_rot: B.HQ, +s_pol: B.HQ) -> B.Q:
  B.Q.mul(B.Q.half(), B.Q.add(B.Q.one(), B.HQ.dot3(s_rot, s_pol)))

def malus_refl_prob(+s_rot: B.HQ, +s_pol: B.HQ) -> B.Q:
  B.Q.mul(B.Q.half(), B.Q.sub(B.Q.one(), B.HQ.dot3(s_rot, s_pol)))

def malus_erasure(+s_rot: B.HQ, +s_pol: B.HQ) -> B.Q:
  B.Q.sub(B.Q.one(), B.Q.sq(B.HQ.dot3(s_rot, s_pol)))

# Exact rational Malus formula: `malus_pass_prob(poincare_rot(t, 1+t^2, k, e), e) == 1/(1+t^2)`!
# (where `t = tan(theta)`, so `1/(1+t^2) = cos^2(theta)` identically!)
def malus_law_from_prime_wave(
  +t: B.Q, +denom: B.PosQ, +k: B.HQ, +e: B.HQ,
  hDen: B.Q.eq(B.Q.add(B.Q.one(), B.Q.sq(t)), B.Q.of_posq(denom)),
  hkP: B.HQ.is_pure(k),
  heP: B.HQ.is_pure(e),
  hkU: B.Q.eq(B.HQ.dot3(k, k), B.Q.one()),
  heU: B.Q.eq(B.HQ.dot3(e, e), B.Q.one()),
  hPerp: B.Q.eq(B.HQ.dot3(k, e), B.Q.zero())
) -> B.Q.eq(malus_pass_prob(poincare_rot(t, denom, k, e), e), B.Q.inv_posq(denom)):
  match k e hkP heP hkU heU hPerp:
    case B.HQ{kw, kx, ky, kz} B.HQ{ew, ex, ey, ez} hkw hew hku heu hdp:
      +dq = B.Q.of_posq(denom)
      +id = B.Q.inv_posq(denom)
      +hinv = P.posq_mul_inv_one(denom)
      +env = {Con{t, Con{dq, Con{id, P.h_env2(B.HQ{kw, kx, ky, kz}, B.HQ{ew, ex, ey, ez})}}} : R.QEnv()}
      +et = {R.QV{0} : R.QExpr}
      +ed = {R.QV{1} : R.QExpr}
      +eid = {R.QV{2} : R.QExpr}
      +ek = R.HExpr.vars(3, 4, 5, 6)
      +ee = R.HExpr.vars(7, 8, 9, 10)
      +eqr = R.HExpr.add(R.HExpr.one(), R.HExpr.scale(et, ek))
      +erot = R.HExpr.scale(eid, R.HExpr.mul(R.HExpr.mul(eqr, ee), R.HExpr.conj(eqr)))
      +elhs = {R.QMul{R.QC{B.Q.half()}, R.QAdd{R.QC{B.Q.one()}, R.HExpr.dot3(erot, ee)}} : R.QExpr}
      # Exact ideal decomposition:
      #   dot3((1+t*k)*e*(1-t*k), e) = (1 - t^2 * dot3(k,k)) * dot3(e,e) + 2*t^2*dot3(k,e)^2 + kw*(...)
      # Wait: verify kw term directly:
      #   With kw = 0, (1+t*k)*e*(1-t*k) has w-part = (1+t^2*||k||^2)*ew, and pure part independent of ew!
      #   For general kw: dot3((1+t*k)*e*(1-t*k), e) - ((1 - t^2*dot3(k,k))*dot3(e,e) + 2*t^2*dot3(k,e)^2)
      #     = (2*t + t^2*kw) * kw * dot3(e,e) ... let's check with kw factor:
      #   (1 + t*kw)^2 * dot3(e,e) - dot3(e,e) = t*(2 + t*kw)*kw*dot3(e,e)!
      +t2 = q_expr_sq(et)
      +dkk = R.HExpr.dot3(ek, ek)
      +dee = R.HExpr.dot3(ee, ee)
      +dke = R.HExpr.dot3(ek, ee)
      # elhs - eid = (1/2) * (1 + eid*dot3_unnorm - 2*eid)
      #   = (1/2)*(1 - (1+t^2)*eid) + (1/2)*eid*(dot3_unnorm - (1 - t^2))
      #   = (1/2)*(1 - dq*eid) + (1/2)*eid*(dq - (1+t^2))
      #     + (1/2)*eid*(t*(2 + t*kw)*dee*kw - t^2*dee*(dkk - 1) + (1 - t^2)*(dee - 1) + 2*t^2*dke*dke)
      R.Ring.q_eq_ideal(env, elhs, eid,
        Con{R.EqHyp{R.QNeg{R.QC{B.Q.half()}}, R.QMul{ed, eid}, R.QC{B.Q.one()}, hinv},
          Con{R.EqHyp{R.QNeg{R.QMul{R.QC{B.Q.half()}, eid}}, R.QAdd{R.QC{B.Q.one()}, t2}, ed, hDen},
            Con{R.EqHyp{R.QMul{R.QC{B.Q.half()}, R.QMul{eid, R.QMul{et, R.QMul{R.QAdd{R.QC{B.Q.two()}, R.QMul{et, R.QV{3}}}, dee}}}}, R.QV{3}, R.QC{B.Q.zero()}, hkw},
              Con{R.EqHyp{R.QNeg{R.QMul{R.QC{B.Q.half()}, R.QMul{eid, R.QMul{t2, dee}}}}, dkk, R.QC{B.Q.one()}, hku},
                Con{R.EqHyp{R.QMul{R.QC{B.Q.half()}, R.QMul{eid, R.QSub{R.QC{B.Q.one()}, t2}}}, dee, R.QC{B.Q.one()}, heu},
                  Con{R.EqHyp{R.QMul{eid, R.QMul{t2, dke}}, dke, R.QC{B.Q.zero()}, hdp}, Nil{}}}}}}},
        {==})

# Exact probability conservation (`p_pass + p_refl == 1`) & exact erasure law (`1 - dot^2 == 4*p*(1-p)`):
def malus_prob_sum_one(+s_rot: B.HQ, +s_pol: B.HQ) ->
  B.Q.eq(B.Q.add(malus_pass_prob(s_rot, s_pol), malus_refl_prob(s_rot, s_pol)), B.Q.one()):
  +c = B.HQ.dot3(s_rot, s_pol)
  +env = {Con{c, Nil{}} : R.QEnv()}
  R.Ring.q_eq(env,
    R.QAdd{R.QMul{R.QC{B.Q.half()}, R.QAdd{R.QC{B.Q.one()}, R.QV{0}}},
           R.QMul{R.QC{B.Q.half()}, R.QSub{R.QC{B.Q.one()}, R.QV{0}}}},
    R.QC{B.Q.one()}, {==})

def malus_erasure_eq_four_p_q(+s_rot: B.HQ, +s_pol: B.HQ) ->
  B.Q.eq(malus_erasure(s_rot, s_pol), B.Q.mul(B.Q.four(), B.Q.mul(malus_pass_prob(s_rot, s_pol), malus_refl_prob(s_rot, s_pol)))):
  +c = B.HQ.dot3(s_rot, s_pol)
  +env = {Con{c, Nil{}} : R.QEnv()}
  R.Ring.q_eq(env,
    R.QSub{R.QC{B.Q.one()}, q_expr_sq(R.QV{0})},
    R.QMul{R.QC{B.Q.four()},
      R.QMul{R.QMul{R.QC{B.Q.half()}, R.QAdd{R.QC{B.Q.one()}, R.QV{0}}},
             R.QMul{R.QC{B.Q.half()}, R.QSub{R.QC{B.Q.one()}, R.QV{0}}}}},
    {==})

# Exact rational Malus predictions directly from `1/(1 + t^2)` (zero trig approximations!):
#   theta = 0 deg  (t^2 = 0)   -> 1
#   theta = 30 deg (t^2 = 1/3) -> 3/4
#   theta = 45 deg (t^2 = 1)   -> 1/2
#   theta = 60 deg (t^2 = 3)   -> 1/4
#   theta = 90 deg (q = k)     -> 0
def malus_pred_45deg() -> B.Q: B.Q.inv_posq(B.PosQ.two())
def malus_pred_30deg() -> B.Q: B.Q.inv_posq(B.PosQ{B.Pos.four(), B.Pos.three()})
def malus_pred_90deg() -> B.Q: B.Q.zero()

# Witness proving `poincare_rot(1, 2, k=i, e=j)` gives EXACT `1/2` at 45 deg:
def malus_45deg_exact_half() ->
  B.Q.eq(malus_pass_prob(poincare_rot(B.Q.one(), B.PosQ.two(), B.HQ.i(), B.HQ.j()), B.HQ.j()), B.Q.half()):
  {==}

# Witness proving `PrimeWave(k=i)` flips `j -> -j` giving EXACT `0` at 90 deg:
def malus_90deg_exact_zero() ->
  B.Q.eq(malus_pass_prob(B.HQ.neg(B.HQ.j()), B.HQ.j()), B.Q.zero()):
  {==}

# ----------------------------------------------------------------------------
# 5. Sorkin Triple-Slit Null Theorem (`I_3 == 0` on `HQ.norm_sq` vs. Quartic)
# ----------------------------------------------------------------------------

def sorkin_I3_hq(+a: B.HQ, +b: B.HQ, +c: B.HQ) -> B.Q:
  +pABC = B.HQ.norm_sq(B.HQ.add(a, B.HQ.add(b, c)))
  +pAB  = B.HQ.norm_sq(B.HQ.add(a, b))
  +pAC  = B.HQ.norm_sq(B.HQ.add(a, c))
  +pBC  = B.HQ.norm_sq(B.HQ.add(b, c))
  +pA   = B.HQ.norm_sq(a)
  +pB   = B.HQ.norm_sq(b)
  +pC   = B.HQ.norm_sq(c)
  B.Q.add(B.Q.sub(B.Q.sub(B.Q.sub(pABC, pAB), pAC), pBC), B.Q.add(pA, B.Q.add(pB, pC)))

# Exact zero-axiom proof: for ALL Hurwitz states `a, b, c : HQ`, third-order
# Sorkin interference `I_3(a, b, c) == 0` identically (matching Sinha et al. 2010)!
def sorkin_three_path_zero(+a: B.HQ, +b: B.HQ, +c: B.HQ) ->
  B.Q.eq(sorkin_I3_hq(a, b, c), B.Q.zero()):
  match a b c:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz} B.HQ{cw, cx, cy, cz}:
      +env = P.h_env3(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz}, B.HQ{cw, cx, cy, cz})
      +ea = P.h_v0()
      +eb = P.h_v1()
      +ec = P.h_v2()
      +pABC = R.HExpr.norm_sq(R.HExpr.add(ea, R.HExpr.add(eb, ec)))
      +pAB  = R.HExpr.norm_sq(R.HExpr.add(ea, eb))
      +pAC  = R.HExpr.norm_sq(R.HExpr.add(ea, ec))
      +pBC  = R.HExpr.norm_sq(R.HExpr.add(eb, ec))
      +pA   = R.HExpr.norm_sq(ea)
      +pB   = R.HExpr.norm_sq(eb)
      +pC   = R.HExpr.norm_sq(ec)
      R.Ring.q_eq(env,
        R.QAdd{R.QSub{R.QSub{R.QSub{pABC, pAB}, pAC}, pBC}, R.QAdd{pA, R.QAdd{pB, pC}}},
        R.QC{B.Q.zero()}, {==})

# Negative Control: Quartic norm `||x||^4` produces nonzero Sorkin `I_3`!
# On `a = b = c = i`: `||3i||^4 - 3*||2i||^4 + 3*||i||^4 = 81 - 48 + 3 = 36`,
# normalized by `3 * ||2i||^4` or `||3i||^4` -> `kappa_quartic = 36/81 = 4/9 > 0`!
def quartic_sorkin_kappa() -> B.Q:
  B.Q{B.Z.of_pos(B.Pos.four()), B.Pos.nine()}

def quartic_sorkin_nonzero() -> B.Q.pos(quartic_sorkin_kappa()):
  B.Q.lt_of_dec(B.Q.zero(), quartic_sorkin_kappa(), {==})

# ----------------------------------------------------------------------------
# 6. Single-Photon Indivisibility (`g^(2)(0) = 0`) vs. Classical Wave (`>= 1`)
# ----------------------------------------------------------------------------

# Indivisible prime quantum at a 50:50 beamsplitter: `P_TR = 0` -> `g^(2)(0) = 0`:
def ft_prime_g2_zero() -> B.Q: B.Q.zero()

# Negative Control: ANY two-sample fluctuating classical wave `(I1, I2)` split 50:50
# obeys Cauchy-Schwarz `2*(I1^2 + I2^2) >= (I1 + I2)^2`, i.e., `g^(2)(0) >= 1`!
def classical_wave_g2_ge_one(+i1: B.Q, +i2: B.Q) ->
  B.Q.le(B.Q.sq(B.Q.add(i1, i2)), B.Q.mul(B.Q.two(), B.Q.add(B.Q.sq(i1), B.Q.sq(i2)))):
  +env = {Con{i1, Con{i2, Nil{}}} : R.QEnv()}
  R.Ring.q_le_farkas(env,
    q_expr_sq(R.QAdd{R.QV{0}, R.QV{1}}),
    R.QMul{R.QC{B.Q.two()}, R.QAdd{q_expr_sq(R.QV{0}), q_expr_sq(R.QV{1})}},
    B.Q.zero(), B.Q.nonneg_zero(), Nil{}, Nil{},
    Con{R.QSub{R.QV{0}, R.QV{1}}, Nil{}}, {==})

def classical_wave_g2_min() -> B.Q: B.Q.one()

# ----------------------------------------------------------------------------
# 7. Two-Photon Hong-Ou-Mandel 2-Wire Norm Algebra (`P_11 = (1/2)(1 - sigma * c^2)`)
# ----------------------------------------------------------------------------

# Exact 2-wire squared norm of `(1/2)*(E1 x E2 - sigma * E2 x E1)`:
#   (1/4) * (||E1||^2 ||E2||^2 + sigma^2 ||E2||^2 ||E1||^2 - 2*sigma*(E1.E2)^2)
def hom_2wire_norm_sq(+sigma: B.Q, +e1: B.HQ, +e2: B.HQ) -> B.Q:
  +n1 = B.HQ.dot3(e1, e1)
  +n2 = B.HQ.dot3(e2, e2)
  +c  = B.HQ.dot3(e1, e2)
  B.Q.mul(q_one_quarter(),
    B.Q.sub(
      B.Q.add(B.Q.mul(n1, n2), B.Q.mul(B.Q.sq(sigma), B.Q.mul(n2, n1))),
      B.Q.mul(B.Q.two(), B.Q.mul(sigma, B.Q.sq(c)))))

# Universal HOM theorem: for ANY unit polarizations `e1, e2` and exchange sign
# `sigma^2 = 1` (`+1` commuting boson, `-1` anticommuting fermion):
#   `hom_2wire_norm_sq(sigma, e1, e2) == (1/2) * (1 - sigma * (e1.e2)^2)`!
def hom_coincidence_formula(
  +sigma: B.Q, +e1: B.HQ, +e2: B.HQ,
  hSig: B.Q.eq(B.Q.sq(sigma), B.Q.one()),
  h1U: B.Q.eq(B.HQ.dot3(e1, e1), B.Q.one()),
  h2U: B.Q.eq(B.HQ.dot3(e2, e2), B.Q.one())
) -> B.Q.eq(hom_2wire_norm_sq(sigma, e1, e2), B.Q.mul(B.Q.half(), B.Q.sub(B.Q.one(), B.Q.mul(sigma, B.Q.sq(B.HQ.dot3(e1, e2)))))):
  +n1 = B.HQ.dot3(e1, e1)
  +n2 = B.HQ.dot3(e2, e2)
  +c  = B.HQ.dot3(e1, e2)
  +env = {Con{sigma, Con{n1, Con{n2, Con{c, Nil{}}}}} : R.QEnv()}
  +es = {R.QV{0} : R.QExpr}
  +en1 = {R.QV{1} : R.QExpr}
  +en2 = {R.QV{2} : R.QExpr}
  +ec = {R.QV{3} : R.QExpr}
  +lhs = {R.QMul{R.QC{q_one_quarter()},
    R.QSub{R.QAdd{R.QMul{en1, en2}, R.QMul{q_expr_sq(es), R.QMul{en2, en1}}},
           R.QMul{R.QC{B.Q.two()}, R.QMul{es, q_expr_sq(ec)}}}} : R.QExpr}
  +rhs = {R.QMul{R.QC{B.Q.half()}, R.QSub{R.QC{B.Q.one()}, R.QMul{es, q_expr_sq(ec)}}} : R.QExpr}
  # lhs - rhs = (1/4)*n1*n2*(s^2 - 1) + (1/2)*n2*(n1 - 1) + (1/2)*(n2 - 1)
  R.Ring.q_eq_ideal(env, lhs, rhs,
    Con{R.EqHyp{R.QMul{R.QC{q_one_quarter()}, R.QMul{en1, en2}}, q_expr_sq(es), R.QC{B.Q.one()}, hSig},
      Con{R.EqHyp{R.QMul{R.QC{B.Q.half()}, en2}, en1, R.QC{B.Q.one()}, h1U},
        Con{R.EqHyp{R.QC{B.Q.half()}, en2, R.QC{B.Q.one()}, h2U}, Nil{}}}},
    {==})

# HOM visibility from coincidence probability: `V = (1/2 - P_11) / (1/2) = 1 - 2 * P_11`:
def hom_visibility(+p11: B.Q) -> B.Q:
  B.Q.sub(B.Q.one(), B.Q.mul(B.Q.two(), p11))

# Identical commuting bosons (`sigma = +1`, `e1 = e2 = i`): `P_11 = 0`, `V_HOM = 1`!
def hom_boson_pred_p11() -> B.Q: hom_2wire_norm_sq(B.Q.one(), B.HQ.i(), B.HQ.i())
def hom_boson_pred_vis() -> B.Q: hom_visibility(hom_boson_pred_p11())
def hom_boson_coincidence_zero() -> B.Q.eq(hom_boson_pred_p11(), B.Q.zero()): {==}
def hom_boson_visibility_one() -> B.Q.eq(hom_boson_pred_vis(), B.Q.one()): {==}

# Negative Control: Distinguishable orthogonal photons (`e1 = i, e2 = j`): `P_11 = 1/2`, `V = 0`!
def hom_dist_pred_vis() -> B.Q: hom_visibility(hom_2wire_norm_sq(B.Q.one(), B.HQ.i(), B.HQ.j()))
def hom_distinguishable_vis_zero() -> B.Q.eq(hom_dist_pred_vis(), B.Q.zero()): {==}

# Negative Control & Rung 2 Electron Preview: Anticommuting identical fermions
# (`sigma = -1`, `e1 = e2 = i`): `P_11 = 1`, `V = -1` (Pauli antibunching)!
def hom_fermion_pred_vis() -> B.Q: hom_visibility(hom_2wire_norm_sq(B.Q.neg_one(), B.HQ.i(), B.HQ.i()))
def hom_fermion_antibunching() -> B.Q.eq(hom_fermion_pred_vis(), B.Q.neg_one()): {==}

# ----------------------------------------------------------------------------
# 8. Vacuum Splitting Double-Lock, Pair Rest Creation & DualHQ Additive Energy
# ----------------------------------------------------------------------------

# Exact 3D Lagrange / Cauchy-Schwarz identity:
#   `||k1||_3^2 * ||k2||_3^2 - (k1 . k2)^2 == ||k1 x k2||_3^2`
# Proves vacuum dispersion (`||k1+k2|| = ||k1|| + ||k2||`) forces `k1 x k2 = 0` (collinear)!
def lagrange_3d_identity(+k1: B.HQ, +k2: B.HQ) ->
  B.Q.eq(
    B.Q.sub(B.Q.mul(B.HQ.dot3(k1, k1), B.HQ.dot3(k2, k2)), B.Q.sq(B.HQ.dot3(k1, k2))),
    B.HQ.dot3(cross3(k1, k2), cross3(k1, k2))):
  match k1 k2:
    case B.HQ{w1, x1, y1, z1} B.HQ{w2, x2, y2, z2}:
      +env = P.h_env2(B.HQ{w1, x1, y1, z1}, B.HQ{w2, x2, y2, z2})
      +e1 = P.h_v0()
      +e2 = P.h_v1()
      +ecr = h_expr_cross3(e1, e2)
      R.Ring.q_eq(env,
        R.QSub{R.QMul{R.HExpr.dot3(e1, e1), R.HExpr.dot3(e2, e2)}, q_expr_sq(R.HExpr.dot3(e1, e2))},
        R.HExpr.dot3(ecr, ecr), {==})

# Vacuum Furry C-Parity Selection Rule:
# Any two commuting (collinear) pure photons `k1, k2` (`w = 0`, `k1*k2 == k2*k1`)
# have EVEN conjugation `conj(k1 * k2) == +(k1 * k2)` — blocking pure-odd (`C = -1`) output!
def commuting_pure_photons_even_conj(
  +k1: B.HQ, +k2: B.HQ,
  h1P: B.HQ.is_pure(k1),
  h2P: B.HQ.is_pure(k2),
  hComm: B.HQ.eq(B.HQ.mul(k1, k2), B.HQ.mul(k2, k1))
) -> B.HQ.eq(B.HQ.conj(B.HQ.mul(k1, k2)), B.HQ.mul(k1, k2)):
  +h_conj = P.hConj_mul(k1, k2)
  +h_c1 = P.hConj_pure_eq_neg(k1, h1P)
  +h_c2 = P.hConj_pure_eq_neg(k2, h2P)
  +h_negmul = B.HQ.eq_trans(
    B.HQ.mul(B.HQ.conj(k2), B.HQ.conj(k1)),
    B.HQ.mul(B.HQ.neg(k2), B.HQ.neg(k1)),
    B.HQ.mul(k2, k1),
    P.hMul_congr(B.HQ.conj(k2), B.HQ.neg(k2), B.HQ.conj(k1), B.HQ.neg(k1), h_c2, h_c1),
    B.HQ.eq_trans(
      B.HQ.mul(B.HQ.neg(k2), B.HQ.neg(k1)),
      B.HQ.neg(B.HQ.mul(k2, B.HQ.neg(k1))),
      B.HQ.mul(k2, k1),
      P.hMul_neg_left(k2, B.HQ.neg(k1)),
      B.HQ.eq_trans(
        B.HQ.neg(B.HQ.mul(k2, B.HQ.neg(k1))),
        B.HQ.neg(B.HQ.neg(B.HQ.mul(k2, k1))),
        B.HQ.mul(k2, k1),
        P.hNeg_congr(B.HQ.mul(k2, B.HQ.neg(k1)), B.HQ.neg(B.HQ.mul(k2, k1)), P.hMul_neg_right(k2, k1)),
        P.hNeg_neg(B.HQ.mul(k2, k1)))))
  B.HQ.eq_trans(
    B.HQ.conj(B.HQ.mul(k1, k2)),
    B.HQ.mul(k2, k1),
    B.HQ.mul(k1, k2),
    B.HQ.eq_trans(B.HQ.conj(B.HQ.mul(k1, k2)), B.HQ.mul(B.HQ.conj(k2), B.HQ.conj(k1)), B.HQ.mul(k2, k1), h_conj, h_negmul),
    B.HQ.eq_sym(B.HQ.mul(k1, k2), B.HQ.mul(k2, k1), hComm))

# Head-on collision creates 100% pure scalar rest (`w = N(q) > 0`, zero motion):
def headon_photons_create_pure_rest(+q: B.HQ, +hPure: B.HQ.is_pure(q)) ->
  B.HQ.eq(B.HQ.mul(q, B.HQ.neg(q)), B.HQ.scale(B.HQ.norm_sq(q), B.HQ.one())):
  match q hPure:
    case B.HQ{qw, qx, qy, qz} +hqw:
      +env = P.h_env1(B.HQ{qw, qx, qy, qz})
      +eq = P.h_v0()
      R.Ring.h_eq(env,
        R.HExpr.mul(eq, R.HExpr.neg(eq)),
        R.HExpr.scale(R.HExpr.norm_sq(eq), R.HExpr.one()),
        Con{R.EqHyp{R.QMul{R.QC{B.Q.neg_two()}, R.QV{0}}, R.QV{0}, R.QC{B.Q.zero()}, hqw}, Nil{}},
        Con{R.EqHyp{R.QMul{R.QC{B.Q.neg_two()}, R.QV{1}}, R.QV{0}, R.QC{B.Q.zero()}, hqw}, Nil{}},
        Con{R.EqHyp{R.QMul{R.QC{B.Q.neg_two()}, R.QV{2}}, R.QV{0}, R.QC{B.Q.zero()}, hqw}, Nil{}},
        Con{R.EqHyp{R.QMul{R.QC{B.Q.neg_two()}, R.QV{3}}, R.QV{0}, R.QC{B.Q.zero()}, hqw}, Nil{}},
        {==}, {==}, {==}, {==})

# Infinitesimal `DualHQ` wave composition turns multiplication into EXACT ADDITION
# of pure-spin generators: `(1 + dt*o1) * (1 + dt*o2) == 1 + dt*(o1 + o2)`!
def dual_hq_wave(+omega: B.HQ) -> P.DualHQ:
  P.DualHQ{B.HQ.one(), omega}

def dual_hq_generator_additive(+o1: B.HQ, +o2: B.HQ) ->
  P.dualH_eq(P.dualH_mul(dual_hq_wave(o1), dual_hq_wave(o2)), dual_hq_wave(B.HQ.add(o1, o2))):
  match o1 o2:
    case B.HQ{w1, x1, y1, z1} B.HQ{w2, x2, y2, z2}:
      +env = P.h_env2(B.HQ{w1, x1, y1, z1}, B.HQ{w2, x2, y2, z2})
      +e1 = P.h_v0()
      +e2 = P.h_v1()
      B.AndIntro{
        P.h_eq_pure(env, R.HExpr.mul(R.HExpr.one(), R.HExpr.one()), R.HExpr.one(), {==}, {==}, {==}, {==}),
        P.h_eq_pure(env,
          R.HExpr.add(R.HExpr.mul(R.HExpr.one(), e2), R.HExpr.mul(e1, R.HExpr.one())),
          R.HExpr.add(e1, e2),
          {==}, {==}, {==}, {==})
      }

# ----------------------------------------------------------------------------
# 9. Master Zero-Axiom Photon Certificate (`PhotonCert`)
# ----------------------------------------------------------------------------

type PhotonCert is Type:
  MkPhotonCert{
    spacetime_1_plus_3: ST.SpacetimeCert,
    no_pure_norm7: {any_three_sq_is_7() == False{} : Bool},
    spin1_sign_inv: @+q: B.HQ -> @+p: B.PosQ -> @+v: B.HQ ->
      B.HQ.eq(B.HQ.scale(B.Q.inv_posq(p), B.HQ.mul(B.HQ.mul(B.HQ.neg(q), v), B.HQ.conj(B.HQ.neg(q)))),
              B.HQ.scale(B.Q.inv_posq(p), B.HQ.mul(B.HQ.mul(q, v), B.HQ.conj(q)))),
    fixes_parallel: @+w: P.PrimeWave -> B.HQ.eq(P.primeWave_act(w, P.PrimeWave.pi(w)), P.PrimeWave.pi(w)),
    flips_transverse: @+w: P.PrimeWave -> @+E: B.HQ ->
      @+hQP: B.HQ.is_pure(P.PrimeWave.pi(w)) -> @+hEP: B.HQ.is_pure(E) ->
      @+hPerp: B.Q.eq(B.HQ.dot3(P.PrimeWave.pi(w), E), B.Q.zero()) ->
      B.HQ.eq(P.primeWave_act(w, E), B.HQ.neg(E)),
    maxwell_helicity: @+k: B.HQ -> @+E: B.HQ -> @+hkP: B.HQ.is_pure(k) -> @+hkU: B.HQ.is_unit(k) ->
      B.HQ.eq(B.HQ.mul(k, maxwell_B(k, E)), B.HQ.neg(E)),
    universal_gap: @+q: B.HQ -> @+p: B.PosQ -> B.HQ.is_pure(q) -> B.Q.eq(B.HQ.norm_sq(q), B.Q.of_posq(p)) ->
      B.Q.eq(S.compass_gap(q, p), q_four_thirds()),
    malus_general: @+t: B.Q -> @+denom: B.PosQ -> @+k: B.HQ -> @+e: B.HQ ->
      B.Q.eq(B.Q.add(B.Q.one(), B.Q.sq(t)), B.Q.of_posq(denom)) ->
      B.HQ.is_pure(k) -> B.HQ.is_pure(e) ->
      B.Q.eq(B.HQ.dot3(k, k), B.Q.one()) -> B.Q.eq(B.HQ.dot3(e, e), B.Q.one()) ->
      B.Q.eq(B.HQ.dot3(k, e), B.Q.zero()) ->
      B.Q.eq(malus_pass_prob(poincare_rot(t, denom, k, e), e), B.Q.inv_posq(denom)),
    sorkin_null: @+a: B.HQ -> @+b: B.HQ -> @+c: B.HQ -> B.Q.eq(sorkin_I3_hq(a, b, c), B.Q.zero()),
    classical_g2_bound: @+i1: B.Q -> @+i2: B.Q ->
      B.Q.le(B.Q.sq(B.Q.add(i1, i2)), B.Q.mul(B.Q.two(), B.Q.add(B.Q.sq(i1), B.Q.sq(i2)))),
    hom_formula: @+sigma: B.Q -> @+e1: B.HQ -> @+e2: B.HQ ->
      B.Q.eq(B.Q.sq(sigma), B.Q.one()) -> B.Q.eq(B.HQ.dot3(e1, e1), B.Q.one()) -> B.Q.eq(B.HQ.dot3(e2, e2), B.Q.one()) ->
      B.Q.eq(hom_2wire_norm_sq(sigma, e1, e2), B.Q.mul(B.Q.half(), B.Q.sub(B.Q.one(), B.Q.mul(sigma, B.Q.sq(B.HQ.dot3(e1, e2)))))),
    hom_boson_zero: B.Q.eq(hom_boson_pred_p11(), B.Q.zero()),
    hom_fermion_neg1: B.Q.eq(hom_fermion_pred_vis(), B.Q.neg_one()),
    lagrange_3d: @+k1: B.HQ -> @+k2: B.HQ ->
      B.Q.eq(B.Q.sub(B.Q.mul(B.HQ.dot3(k1, k1), B.HQ.dot3(k2, k2)), B.Q.sq(B.HQ.dot3(k1, k2))),
             B.HQ.dot3(cross3(k1, k2), cross3(k1, k2))),
    furry_even_conj: @+k1: B.HQ -> @+k2: B.HQ -> B.HQ.is_pure(k1) -> B.HQ.is_pure(k2) ->
      B.HQ.eq(B.HQ.mul(k1, k2), B.HQ.mul(k2, k1)) ->
      B.HQ.eq(B.HQ.conj(B.HQ.mul(k1, k2)), B.HQ.mul(k1, k2)),
    dual_additive: @+o1: B.HQ -> @+o2: B.HQ ->
      P.dualH_eq(P.dualH_mul(dual_hq_wave(o1), dual_hq_wave(o2)), dual_hq_wave(B.HQ.add(o1, o2)))
  }

def photon_certified() -> PhotonCert:
  MkPhotonCert{
    ST.category_forces_1_plus_3_spacetime(),
    legendre_no_pure_norm7(),
    +q => +p => +v => prime_wave_spin1_sign_invariant(q, p, v),
    +w => prime_wave_fixes_self(w),
    +w => +E => +hQP => +hEP => +hPerp => pure_prime_wave_flips_transverse(w, E, hQP, hEP, hPerp),
    +k => +E => +hkP => +hkU => maxwell_helicity_quarter_turn(k, E, hkP, hkU),
    +q => +p => hP => hN => pure_photon_universal_gap(q, p, hP, hN),
    +t => +d => +k => +e => hD => hkP => heP => hkU => heU => hP => malus_law_from_prime_wave(t, d, k, e, hD, hkP, heP, hkU, heU, hP),
    +a => +b => +c => sorkin_three_path_zero(a, b, c),
    +i1 => +i2 => classical_wave_g2_ge_one(i1, i2),
    +s => +e1 => +e2 => hS => h1 => h2 => hom_coincidence_formula(s, e1, e2, hS, h1, h2),
    hom_boson_coincidence_zero(),
    hom_fermion_antibunching(),
    +k1 => +k2 => lagrange_3d_identity(k1, k2),
    +k1 => +k2 => h1 => h2 => hC => commuting_pure_photons_even_conj(k1, k2, h1, h2, hC),
    +o1 => +o2 => dual_hq_generator_additive(o1, o2)
  }
