import Base
import ../kernel/rationals.bend as B
import ../kernel/polynomials.bend as R
import ../kernel/primes.bend as P
import ./entropy.bend as E

# ============================================================================
# Theory of N (`ToN`) — Kernel Pillar 2: Time (`stdlib/time.bend`)
#
# Built directly on `n/base.bend`, `n/ring.bend`, `kernel/primes.bend`, and
# `stdlib/entropy.bend` in 100% pure Bend 2:
# ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, mandatory termination.
#
# Migrates every definition, structure, witness, and theorem from
# `ToN/Kernel/Time.lean`:
#   1. Continuous `dt^2 = 0` Spin Precession (`d/dt (U A U†) = [Omega, A]`,
#      `d/dt ||A||^2 = 0`) & The Compass of Time
#      (`Omega * V = (-<Omega, V>) • 1 + (1/2) • [Omega, V]`).
#   2. Continuous 4D Hurwitz Spin Equidynamics: `SpinState`, Modular Clock
#      `Omega_mod = omega(r) • u`, `||[Omega_mod, B]||^2 = 4 omega^2 ||B||^2`,
#      `d/dt I(r) = omega(r) * rDot`, Exact Log-Sobolev Balance, Strict Arrow
#      of Time, and `SU(2)` Gauge Covariance.
#   3. Spin-Ball Structure Formation:
#      `-d/dt Phi_align(u, v) = 2 ||Omega||^2 = 2 Phi (2 - Phi) >= 0`.
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Small Internal Algebraic Helpers
# ----------------------------------------------------------------------------

def hScale_pure(+c: B.Q, +u: B.HQ, hu: B.HQ.is_pure(u)) -> B.HQ.is_pure(B.HQ.scale(c, u)):
  match u hu:
    case B.HQ{w, x, y, z} hu:
      +env = {Con{c, Con{w, Nil{}}} : R.QEnv()}
      R.Ring.q_eq_ideal(env, R.QMul{R.QV{0}, R.QV{1}}, R.QC{B.Q.zero()},
        Con{R.EqHyp{R.QV{0}, R.QV{1}, R.QC{B.Q.zero()}, hu}, Nil{}}, {==})

def hComm_scale_one_zero(+u: B.HQ, +a: B.Q) -> B.HQ.eq(B.HQ.comm(u, B.HQ.scale(a, B.HQ.one())), B.HQ.zero()):
  match u:
    case B.HQ{uw, ux, uy, uz}:
      +env = {Con{a, P.h_env1(B.HQ{uw, ux, uy, uz})} : R.QEnv()}
      +vu = R.HExpr.vars(1, 2, 3, 4)
      P.h_eq_pure(env,
        R.HExpr.comm(vu, R.HExpr.scale(R.QV{0}, R.HExpr.one())),
        R.HExpr.zero(),
        {==}, {==}, {==}, {==})

def hNormSq_scalar_add_pure(+c: B.Q, +q: B.HQ, hq: B.HQ.is_pure(q)) -> B.Q.eq(B.HQ.norm_sq(B.HQ.add(B.HQ.scale(c, B.HQ.one()), q)), B.Q.add(B.Q.sq(c), B.HQ.norm_sq(q))):
  match q hq:
    case B.HQ{qw, qx, qy, qz} hq:
      +env = {Con{c, P.h_env1(B.HQ{qw, qx, qy, qz})} : R.QEnv()}
      +vq = R.HExpr.vars(1, 2, 3, 4)
      +hs = {Con{R.EqHyp{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{1}, R.QC{B.Q.zero()}, hq}, Nil{}} : List<&2, R.EqHyp<env>>}
      R.Ring.q_eq_ideal(env,
        R.HExpr.norm_sq(R.HExpr.add(R.HExpr.scale(R.QV{0}, R.HExpr.one()), vq)),
        R.QAdd{R.QExpr.sq(R.QV{0}), R.HExpr.norm_sq(vq)},
        hs, {==})

# ----------------------------------------------------------------------------
# 1. Continuous `dt^2 = 0` Spin Precession & The Compass of Time
# ----------------------------------------------------------------------------

def spinTurn(omega: B.HQ) -> P.DualHQ:
  P.DualHQ{B.HQ.one(), omega}

def spinEvolve(+omega: B.HQ, +a: B.HQ) -> P.DualHQ:
  P.dualH_mul(P.dualH_mul(spinTurn(omega), P.dualH_const(a)), P.dualH_conj(spinTurn(omega)))

def dual_spin_unitary(+omega: B.HQ, hPure: B.HQ.is_pure(omega)) -> P.dualH_eq(P.dualH_mul(spinTurn(omega), P.dualH_conj(spinTurn(omega))), P.dualH_one()):
  match omega hPure:
    case B.HQ{ow, ox, oy, oz} hPure:
      +env = P.h_env1(B.HQ{ow, ox, oy, oz})
      +e1 = R.HExpr.one()
      +e1c = R.HExpr.conj(e1)
      hVal = P.h_eq_pure(env, R.HExpr.mul(e1, e1c), e1, {==}, {==}, {==}, {==})
      +hsw = {Con{R.EqHyp{R.QC{B.Q.two()}, R.QV{0}, R.QC{B.Q.zero()}, hPure}, Nil{}} : List<&2, R.EqHyp<env>>}
      hD = R.Ring.h_eq(env,
        R.HExpr.add(R.HExpr.mul(e1, R.HExpr.conj(P.h_v0())), R.HExpr.mul(P.h_v0(), e1c)),
        R.HExpr.zero(),
        hsw, Nil{}, Nil{}, Nil{},
        {==}, {==}, {==}, {==})
      B.AndIntro{hVal, hD}

def continuous_spin_precession_eq_commutator(+omega: B.HQ, +a: B.HQ, +hPure: B.HQ.is_pure(omega)) -> P.dualH_eq(spinEvolve(omega, a), P.DualHQ{a, B.HQ.comm(omega, a)}):
  match omega a hPure:
    case B.HQ{ow, ox, oy, oz} B.HQ{aw, ax, ay, az} hPure:
      +env = P.h_env2(B.HQ{ow, ox, oy, oz}, B.HQ{aw, ax, ay, az})
      +e1 = R.HExpr.one()
      +e1c = R.HExpr.conj(e1)
      +e0 = R.HExpr.zero()
      hVal = P.h_eq_pure(env, R.HExpr.mul(R.HExpr.mul(e1, P.h_v1()), e1c), P.h_v1(), {==}, {==}, {==}, {==})
      +hsw = {Con{R.EqHyp{R.QMul{R.QC{B.Q.two()}, R.QV{4}}, R.QV{0}, R.QC{B.Q.zero()}, hPure}, Nil{}} : List<&2, R.EqHyp<env>>}
      +hsx = {Con{R.EqHyp{R.QMul{R.QC{B.Q.two()}, R.QV{5}}, R.QV{0}, R.QC{B.Q.zero()}, hPure}, Nil{}} : List<&2, R.EqHyp<env>>}
      +hsy = {Con{R.EqHyp{R.QMul{R.QC{B.Q.two()}, R.QV{6}}, R.QV{0}, R.QC{B.Q.zero()}, hPure}, Nil{}} : List<&2, R.EqHyp<env>>}
      +hsz = {Con{R.EqHyp{R.QMul{R.QC{B.Q.two()}, R.QV{7}}, R.QV{0}, R.QC{B.Q.zero()}, hPure}, Nil{}} : List<&2, R.EqHyp<env>>}
      +ed = R.HExpr.add(
        R.HExpr.mul(R.HExpr.mul(e1, P.h_v1()), R.HExpr.conj(P.h_v0())),
        R.HExpr.mul(R.HExpr.add(R.HExpr.mul(e1, e0), R.HExpr.mul(P.h_v0(), P.h_v1())), e1c))
      hD = R.Ring.h_eq(env, ed, R.HExpr.comm(P.h_v0(), P.h_v1()),
        hsw, hsx, hsy, hsz,
        {==}, {==}, {==}, {==})
      B.AndIntro{hVal, hD}

def continuous_spin_preserves_scalar(+omega: B.HQ, +a: B.HQ) -> B.Q.eq(B.HQ.w(B.HQ.comm(omega, a)), B.Q.zero()):
  match omega a:
    case B.HQ{ow, ox, oy, oz} B.HQ{aw, ax, ay, az}:
      R.Ring.q_eq(P.h_env2(B.HQ{ow, ox, oy, oz}, B.HQ{aw, ax, ay, az}),
        R.HExpr.w(R.HExpr.comm(P.h_v0(), P.h_v1())),
        R.QC{B.Q.zero()},
        {==})

def hRe_comm_mul_conj_zero(+omega: B.HQ, +a: B.HQ) -> B.Q.eq(B.HQ.w(B.HQ.mul(B.HQ.comm(omega, a), B.HQ.conj(a))), B.Q.zero()):
  match omega a:
    case B.HQ{ow, ox, oy, oz} B.HQ{aw, ax, ay, az}:
      R.Ring.q_eq(P.h_env2(B.HQ{ow, ox, oy, oz}, B.HQ{aw, ax, ay, az}),
        R.HExpr.w(R.HExpr.mul(R.HExpr.comm(P.h_v0(), P.h_v1()), R.HExpr.conj(P.h_v1()))),
        R.QC{B.Q.zero()},
        {==})

def dualH_normSq_d_zero_of_comm(
  +x: P.DualHQ,
  +omega: B.HQ,
  +a: B.HQ,
  hX: P.dualH_eq(x, P.DualHQ{a, B.HQ.comm(omega, a)})
) -> B.Q.eq(B.HQ.w(P.DualHQ.d(P.dualH_mul(x, P.dualH_conj(x)))), B.Q.zero()):
  match x omega a hX:
    case P.DualHQ{xv, xd} B.HQ{ow, ox, oy, oz} B.HQ{aw, ax, ay, az} B.AndIntro{+hV, +hD}:
      +om = {B.HQ{ow, ox, oy, oz} : B.HQ}
      +qa = {B.HQ{aw, ax, ay, az} : B.HQ}
      +cm = B.HQ.comm(om, qa)
      +lhs = B.HQ.add(B.HQ.mul(xv, B.HQ.conj(xd)), B.HQ.mul(xd, B.HQ.conj(xv)))
      +rhs = B.HQ.add(B.HQ.mul(qa, B.HQ.conj(cm)), B.HQ.mul(cm, B.HQ.conj(qa)))
      hProd = P.hAdd_congr(
        B.HQ.mul(xv, B.HQ.conj(xd)), B.HQ.mul(qa, B.HQ.conj(cm)),
        B.HQ.mul(xd, B.HQ.conj(xv)), B.HQ.mul(cm, B.HQ.conj(qa)),
        P.hMul_congr(xv, qa, B.HQ.conj(xd), B.HQ.conj(cm), hV, P.hConj_congr(xd, cm, hD)),
        P.hMul_congr(xd, cm, B.HQ.conj(xv), B.HQ.conj(qa), hD, P.hConj_congr(xv, qa, hV)))
      +ecm = R.HExpr.comm(P.h_v0(), P.h_v1())
      hZero = R.Ring.q_eq(P.h_env2(om, qa),
        R.HExpr.w(R.HExpr.add(R.HExpr.mul(P.h_v1(), R.HExpr.conj(ecm)), R.HExpr.mul(ecm, R.HExpr.conj(P.h_v1())))),
        R.QC{B.Q.zero()},
        {==})
      B.Q.eq_trans(B.HQ.w(lhs), B.HQ.w(rhs), B.Q.zero(), B.HQ.eq_w(lhs, rhs, hProd), hZero)

def continuous_spin_preserves_normSq(+omega: B.HQ, +a: B.HQ, +hPure: B.HQ.is_pure(omega)) -> B.Q.eq(B.HQ.w(P.DualHQ.d(P.dualH_mul(spinEvolve(omega, a), P.dualH_conj(spinEvolve(omega, a))))), B.Q.zero()):
  dualH_normSq_d_zero_of_comm(spinEvolve(omega, a), omega, a, continuous_spin_precession_eq_commutator(omega, a, hPure))

def pure_mul_w_eq_neg_dot3(+a: B.HQ, +b: B.HQ, ha: B.HQ.is_pure(a), hb: B.HQ.is_pure(b)) -> B.Q.eq(B.HQ.w(B.HQ.mul(a, b)), B.Q.neg(B.HQ.dot3(a, b))):
  match a b ha:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz} ha:
      +env = P.h_env2(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz})
      +hs = {Con{R.EqHyp{R.QV{4}, R.QV{0}, R.QC{B.Q.zero()}, ha}, Nil{}} : List<&2, R.EqHyp<env>>}
      R.Ring.q_eq_ideal(env,
        R.HExpr.w(R.HExpr.mul(P.h_v0(), P.h_v1())),
        R.QNeg{R.HExpr.dot3(P.h_v0(), P.h_v1())},
        hs, {==})

# The Compass of Time: `Omega * V = (-<Omega, V>) • 1 + (1/2) • [Omega, V]` for all pure spins `Omega, V`.
def compass_of_time_split(
  +omega: B.HQ,
  +v: B.HQ,
  +hOmega: B.HQ.is_pure(omega),
  +hV: B.HQ.is_pure(v)
) -> B.HQ.eq(B.HQ.mul(omega, v), B.HQ.add(B.HQ.scale(B.Q.neg(B.HQ.dot3(omega, v)), B.HQ.one()), B.HQ.scale(B.Q.half(), B.HQ.comm(omega, v)))):
  match omega v hOmega hV:
    case B.HQ{ow, ox, oy, oz} B.HQ{vw, vx, vy, vz} hOmega hV:
      +env = P.h_env2(B.HQ{ow, ox, oy, oz}, B.HQ{vw, vx, vy, vz})
      +hsw = {Con{R.EqHyp{R.QV{4}, R.QV{0}, R.QC{B.Q.zero()}, hOmega}, Nil{}} : List<&2, R.EqHyp<env>>}
      +hsx = {Con{R.EqHyp{R.QV{5}, R.QV{0}, R.QC{B.Q.zero()}, hOmega}, Con{R.EqHyp{R.QV{1}, R.QV{4}, R.QC{B.Q.zero()}, hV}, Nil{}}} : List<&2, R.EqHyp<env>>}
      +hsy = {Con{R.EqHyp{R.QV{6}, R.QV{0}, R.QC{B.Q.zero()}, hOmega}, Con{R.EqHyp{R.QV{2}, R.QV{4}, R.QC{B.Q.zero()}, hV}, Nil{}}} : List<&2, R.EqHyp<env>>}
      +hsz = {Con{R.EqHyp{R.QV{7}, R.QV{0}, R.QC{B.Q.zero()}, hOmega}, Con{R.EqHyp{R.QV{3}, R.QV{4}, R.QC{B.Q.zero()}, hV}, Nil{}}} : List<&2, R.EqHyp<env>>}
      R.Ring.h_eq(env,
        R.HExpr.mul(P.h_v0(), P.h_v1()),
        R.HExpr.add(
          R.HExpr.scale(R.QNeg{R.HExpr.dot3(P.h_v0(), P.h_v1())}, R.HExpr.one()),
          R.HExpr.scale(R.QC{B.Q.half()}, R.HExpr.comm(P.h_v0(), P.h_v1()))),
        hsw, hsx, hsy, hsz,
        {==}, {==}, {==}, {==})

# ----------------------------------------------------------------------------
# 2. Continuous 4D Hurwitz Spin Equidynamics, Modular Clock & Log-Sobolev
# ----------------------------------------------------------------------------

type SpinState is Data:
  SpinState{
    axis: B.HQ,
    axis_pure: B.HQ.is_pure(axis),
    axis_unit: B.HQ.is_unit(axis),
    r: B.Q,
    r_nonneg: B.Q.nonneg(r),
    pPlus: B.PosQ,
    pMinus: B.PosQ,
    pPlus_eq: B.Q.eq(B.Q.of_posq(pPlus), B.Q.mul(B.Q.half(), B.Q.add(B.Q.one(), r))),
    pMinus_eq: B.Q.eq(B.Q.of_posq(pMinus), B.Q.mul(B.Q.half(), B.Q.sub(B.Q.one(), r)))
  }

def SpinState.axis(s: SpinState) -> B.HQ:
  SpinState{axis, _, _, _, _, _, _, _, _} = s
  axis

def SpinState.axis_pure(+s: SpinState) -> B.HQ.is_pure(SpinState.axis(s)):
  match s:
    case SpinState{_, axis_pure, _, _, _, _, _, _, _}:
      axis_pure

def SpinState.axis_unit(+s: SpinState) -> B.HQ.is_unit(SpinState.axis(s)):
  match s:
    case SpinState{_, _, axis_unit, _, _, _, _, _, _}:
      axis_unit

def SpinState.r(s: SpinState) -> B.Q:
  SpinState{_, _, _, r, _, _, _, _, _} = s
  r

def SpinState.r_nonneg(+s: SpinState) -> B.Q.nonneg(SpinState.r(s)):
  match s:
    case SpinState{_, _, _, _, r_nonneg, _, _, _, _}:
      r_nonneg

def SpinState.pPlus(s: SpinState) -> B.PosQ:
  SpinState{_, _, _, _, _, pPlus, _, _, _} = s
  pPlus

def SpinState.pMinus(s: SpinState) -> B.PosQ:
  SpinState{_, _, _, _, _, _, pMinus, _, _} = s
  pMinus

def SpinState.pPlus_eq(+s: SpinState) -> B.Q.eq(B.Q.of_posq(SpinState.pPlus(s)), B.Q.mul(B.Q.half(), B.Q.add(B.Q.one(), SpinState.r(s)))):
  match s:
    case SpinState{_, _, _, _, _, _, _, pPlus_eq, _}:
      pPlus_eq

def SpinState.pMinus_eq(+s: SpinState) -> B.Q.eq(B.Q.of_posq(SpinState.pMinus(s)), B.Q.mul(B.Q.half(), B.Q.sub(B.Q.one(), SpinState.r(s)))):
  match s:
    case SpinState{_, _, _, _, _, _, _, _, pMinus_eq}:
      pMinus_eq

def spinDistPairs(+s: SpinState) -> List<&2, E.PairWeight>:
  Con{E.PairWeight{SpinState.pPlus(s), B.PosQ.half()}, Con{E.PairWeight{SpinState.pMinus(s), B.PosQ.half()}, Nil{}}}

def spinNegentropy(~L: E.LogSystem, +s: SpinState) -> B.Q:
  E.klDiv(~L, spinDistPairs(s))

def modularSpeed(~L: E.LogSystem, +s: SpinState) -> B.Q:
  B.Q.mul(B.Q.half(), E.LogSystem.ln(L, B.PosQ.div(SpinState.pPlus(s), SpinState.pMinus(s))))

def modularGenerator(~L: E.LogSystem, +s: SpinState) -> B.HQ:
  B.HQ.scale(modularSpeed(~L, s), SpinState.axis(s))

def spin_eigen_sum(+s: SpinState) -> B.Q.eq(B.Q.add(B.Q.of_posq(SpinState.pPlus(s)), B.Q.of_posq(SpinState.pMinus(s))), B.Q.one()):
  +env = {Con{B.Q.of_posq(SpinState.pPlus(s)), Con{B.Q.of_posq(SpinState.pMinus(s)), Con{SpinState.r(s), Nil{}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(
    env,
    R.QAdd{R.QV{0}, R.QV{1}},
    R.QC{B.Q.one()},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QMul{R.QC{B.Q.half()}, R.QAdd{R.QC{B.Q.one()}, R.QV{2}}}, SpinState.pPlus_eq(s)},
      Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QMul{R.QC{B.Q.half()}, R.QSub{R.QC{B.Q.one()}, R.QV{2}}}, SpinState.pMinus_eq(s)}, Nil{}}},
    {==})

def spin_eigen_diff(+s: SpinState) -> B.Q.eq(B.Q.sub(B.Q.of_posq(SpinState.pPlus(s)), B.Q.of_posq(SpinState.pMinus(s))), SpinState.r(s)):
  +env = {Con{B.Q.of_posq(SpinState.pPlus(s)), Con{B.Q.of_posq(SpinState.pMinus(s)), Con{SpinState.r(s), Nil{}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(
    env,
    R.QSub{R.QV{0}, R.QV{1}},
    R.QV{2},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QMul{R.QC{B.Q.half()}, R.QAdd{R.QC{B.Q.one()}, R.QV{2}}}, SpinState.pPlus_eq(s)},
      Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{1}, R.QMul{R.QC{B.Q.half()}, R.QSub{R.QC{B.Q.one()}, R.QV{2}}}, SpinState.pMinus_eq(s)}, Nil{}}},
    {==})

def spin_dist_normalized(+s: SpinState) -> B.Q.eq(E.sumP(spinDistPairs(s)), E.sumQ(spinDistPairs(s))):
  +env = {Con{B.Q.of_posq(SpinState.pPlus(s)), Con{B.Q.of_posq(SpinState.pMinus(s)), Nil{}}} : R.QEnv()}
  +qH = B.Q.of_posq(B.PosQ.half())
  R.Ring.q_eq_ideal(
    env,
    R.QAdd{R.QV{0}, R.QAdd{R.QV{1}, R.QC{B.Q.zero()}}},
    R.QAdd{R.QC{qH}, R.QAdd{R.QC{qH}, R.QC{B.Q.zero()}}},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QAdd{R.QV{0}, R.QV{1}}, R.QC{B.Q.one()}, spin_eigen_sum(s)}, Nil{}},
    {==})

def spin_negentropy_nonneg(~L: E.LogSystem, +s: SpinState) -> B.Q.nonneg(spinNegentropy(~L, s)):
  E.gibbs_kl_nonneg(~L, spinDistPairs(s), spin_dist_normalized(s))

def spin_zero_negentropy_forces_heat_death.go(
  +s: SpinState,
  hAll: E.AllSlotsEqual(spinDistPairs(s))
) -> B.Q.eq(SpinState.r(s), B.Q.zero()):
  match hAll:
    case B.AndIntro{hP, B.AndIntro{hM, _}}:
      hqP = B.PosQ.q_eq_of_eq(SpinState.pPlus(s), B.PosQ.half(), hP)
      hqM = B.PosQ.q_eq_of_eq(SpinState.pMinus(s), B.PosQ.half(), hM)
      +qH = B.Q.of_posq(B.PosQ.half())
      +env = {Con{B.Q.of_posq(SpinState.pPlus(s)), Con{B.Q.of_posq(SpinState.pMinus(s)), Con{SpinState.r(s), Nil{}}}} : R.QEnv()}
      R.Ring.q_eq_ideal(
        env,
        R.QV{2},
        R.QC{B.Q.zero()},
        Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QSub{R.QV{0}, R.QV{1}}, R.QV{2}, spin_eigen_diff(s)},
          Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QC{qH}, hqP},
            Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{1}, R.QC{qH}, hqM}, Nil{}}}},
        {==})

def spin_zero_negentropy_forces_heat_death(
  ~L: E.LogSystem,
  +s: SpinState,
  hZero: B.Q.eq(spinNegentropy(~L, s), B.Q.zero())
) -> B.Q.eq(SpinState.r(s), B.Q.zero()):
  spin_zero_negentropy_forces_heat_death.go(s, E.proof_of_equality_by_entropy(~L, spinDistPairs(s), spin_dist_normalized(s), hZero))

def modular_clock_pos_of_ordered(
  ~L: E.LogSystem,
  +s: SpinState,
  hOrd: B.Q.pos(SpinState.r(s))
) -> B.Q.pos(modularSpeed(~L, s)):
  +pP = SpinState.pPlus(s)
  +pM = SpinState.pMinus(s)
  hLn = E.LogSystem.ln_le_sub_one(L, B.PosQ.div(pM, pP))
  hFlip = E.ln_div_flip(~L, pP, pM)
  hDivMul = B.PosQ.q_mul(pM, B.PosQ.inv(pP))
  hCanc = E.qMul_qInvPos_cancel(pP)
  hDiff = spin_eigen_diff(s)
  hWPos = B.Q.pos_mul_pos(B.Q.half(), B.Q.inv_posq(pP), B.Q.pos_half(), B.PosQ.q_pos(B.PosQ.inv(pP)))
  +env = {Con{B.Q.of_posq(pP),
    Con{B.Q.of_posq(pM),
    Con{SpinState.r(s),
    Con{B.Q.inv_posq(pP),
    Con{B.Q.of_posq(B.PosQ.div(pM, pP)),
    Con{E.LogSystem.ln(L, B.PosQ.div(pP, pM)),
    Con{E.LogSystem.ln(L, B.PosQ.div(pM, pP)), Nil{}}}}}}}} : R.QEnv()}
  R.Ring.q_lt_farkas(
    env,
    R.QC{B.Q.zero()},
    R.QMul{R.QC{B.Q.half()}, R.QV{5}},
    R.LtHyp{R.QMul{R.QC{B.Q.half()}, R.QV{3}}, hWPos, R.QC{B.Q.zero()}, R.QV{2}, hOrd},
    B.Q.zero(),
    B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QC{B.Q.half()}, B.Q.nonneg_half(), R.QV{6}, R.QSub{R.QV{4}, R.QC{B.Q.one()}}, hLn}, Nil{}},
    Con{R.EqHyp{R.QC{B.Q.half()}, R.QV{5}, R.QNeg{R.QV{6}}, hFlip},
      Con{R.EqHyp{R.QC{B.Q.neg(B.Q.half())}, R.QV{4}, R.QMul{R.QV{1}, R.QV{3}}, hDivMul},
        Con{R.EqHyp{R.QC{B.Q.neg(B.Q.half())}, R.QMul{R.QV{0}, R.QV{3}}, R.QC{B.Q.one()}, hCanc},
          Con{R.EqHyp{R.QMul{R.QC{B.Q.half()}, R.QV{3}}, R.QSub{R.QV{0}, R.QV{1}}, R.QV{2}, hDiff}, Nil{}}}}},
    Nil{},
    {==})

def modular_clock_zero_imp_heat_death.go(
  ~L: E.LogSystem,
  +s: SpinState,
  hStop: B.Q.eq(modularSpeed(~L, s), B.Q.zero()),
  t: B.POr<&2, &2, B.Q.lt(B.Q.zero(), SpinState.r(s)), B.POr<&2, &2, B.Q.eq(B.Q.zero(), SpinState.r(s)), B.Q.lt(SpinState.r(s), B.Q.zero())>>
) -> B.Q.eq(SpinState.r(s), B.Q.zero()):
  match t:
    case B.OrL{hPos}:
      B.Empty.elim(B.Q.eq(SpinState.r(s), B.Q.zero()),
        B.Q.lt_not_le(B.Q.zero(), modularSpeed(~L, s),
          modular_clock_pos_of_ordered(~L, s, hPos),
          B.Q.le_of_eq(modularSpeed(~L, s), B.Q.zero(), hStop)))
    case B.OrR{B.OrL{hEq}}:
      B.Q.eq_sym(B.Q.zero(), SpinState.r(s), hEq)
    case B.OrR{B.OrR{hNeg}}:
      B.Empty.elim(B.Q.eq(SpinState.r(s), B.Q.zero()),
        B.Q.lt_not_le(SpinState.r(s), B.Q.zero(), hNeg, SpinState.r_nonneg(s)))

def modular_clock_zero_imp_heat_death(
  ~L: E.LogSystem,
  +s: SpinState,
  hStop: B.Q.eq(modularSpeed(~L, s), B.Q.zero())
) -> B.Q.eq(SpinState.r(s), B.Q.zero()):
  modular_clock_zero_imp_heat_death.go(~L, s, hStop, B.Q.tri(B.Q.zero(), SpinState.r(s)))

def modular_clock_heat_death_stops(
  ~L: E.LogSystem,
  +s: SpinState,
  hHeatDeath: B.Q.eq(SpinState.r(s), B.Q.zero())
) -> B.Q.eq(modularSpeed(~L, s), B.Q.zero()):
  +pP = SpinState.pPlus(s)
  +pM = SpinState.pMinus(s)
  hMul = B.PosQ.q_mul(pP, B.PosQ.inv(pM))
  hCanc = E.qMul_qInvPos_cancel(pM)
  hDiff = spin_eigen_diff(s)
  +env1 = {Con{B.Q.of_posq(pP),
    Con{B.Q.of_posq(pM),
    Con{SpinState.r(s),
    Con{B.Q.inv_posq(pM),
    Con{B.Q.of_posq(B.PosQ.div(pP, pM)), Nil{}}}}}} : R.QEnv()}
  hRatioQ = R.Ring.q_eq_ideal(
    env1,
    R.QV{4},
    R.QC{B.Q.of_posq(B.PosQ.one())},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{4}, R.QMul{R.QV{0}, R.QV{3}}, hMul},
      Con{R.EqHyp{R.QV{3}, R.QSub{R.QV{0}, R.QV{1}}, R.QV{2}, hDiff},
        Con{R.EqHyp{R.QV{3}, R.QV{2}, R.QC{B.Q.zero()}, hHeatDeath},
          Con{R.EqHyp{R.QC{B.Q.one()}, R.QMul{R.QV{1}, R.QV{3}}, R.QC{B.Q.one()}, hCanc}, Nil{}}}}},
    {==})
  hRatio1 = B.PosQ.eq_of_q_eq(B.PosQ.div(pP, pM), B.PosQ.one(), hRatioQ)
  hLnCongr = E.LogSystem.ln_congr(L, B.PosQ.div(pP, pM), B.PosQ.one(), hRatio1)
  hLnOne = E.LogSystem.ln_one(L)
  +env2 = {Con{E.LogSystem.ln(L, B.PosQ.div(pP, pM)), Con{E.LogSystem.ln(L, B.PosQ.one()), Nil{}}} : R.QEnv()}
  R.Ring.q_eq_ideal(
    env2,
    R.QMul{R.QC{B.Q.half()}, R.QV{0}},
    R.QC{B.Q.zero()},
    Con{R.EqHyp{R.QC{B.Q.half()}, R.QV{0}, R.QV{1}, hLnCongr},
      Con{R.EqHyp{R.QC{B.Q.half()}, R.QV{1}, R.QC{B.Q.zero()}, hLnOne}, Nil{}}},
    {==})

def modular_generator_is_pure_spin(~L: E.LogSystem, +s: SpinState) -> B.HQ.is_pure(modularGenerator(~L, s)):
  hScale_pure(modularSpeed(~L, s), SpinState.axis(s), SpinState.axis_pure(s))

def commutative_observable_frozen(~L: E.LogSystem, +s: SpinState, +a: B.Q) -> B.HQ.eq(B.HQ.comm(modularGenerator(~L, s), B.HQ.scale(a, B.HQ.one())), B.HQ.zero()):
  hComm_scale_one_zero(modularGenerator(~L, s), a)

def hScale_zero_add(+a: B.HQ) -> B.HQ.eq(B.HQ.add(B.HQ.scale(B.Q.zero(), B.HQ.one()), a), a):
  match a:
    case B.HQ{w, x, y, z}:
      P.h_eq_pure(P.h_env1(B.HQ{w, x, y, z}),
        R.HExpr.add(R.HExpr.scale(R.QC{B.Q.zero()}, R.HExpr.one()), P.h_v0()),
        P.h_v0(),
        {==}, {==}, {==}, {==})

def qTwo_mul_qHalf() -> B.Q.eq(B.Q.mul(B.Q.two(), B.Q.half()), B.Q.one()):
  B.Q.mul_two_half()

def pure_orthogonal_comm_eq_two_mul(
  +u: B.HQ,
  +b: B.HQ,
  +hu: B.HQ.is_pure(u),
  +hb: B.HQ.is_pure(b),
  hOrth: B.Q.eq(B.HQ.w(B.HQ.mul(u, b)), B.Q.zero())
) -> B.HQ.eq(B.HQ.comm(u, b), B.HQ.scale(B.Q.two(), B.HQ.mul(u, b))):
  +ub = B.HQ.mul(u, b)
  +cm = B.HQ.comm(u, b)
  +nd = B.Q.neg(B.HQ.dot3(u, b))
  hNegDot0 = B.Q.eq_trans(nd, B.HQ.w(ub), B.Q.zero(),
    B.Q.eq_sym(B.HQ.w(ub), nd, pure_mul_w_eq_neg_dot3(u, b, hu, hb)), hOrth)
  hHalf = B.HQ.eq_trans(
    ub,
    B.HQ.add(B.HQ.scale(nd, B.HQ.one()), B.HQ.scale(B.Q.half(), cm)),
    B.HQ.scale(B.Q.half(), cm),
    compass_of_time_split(u, b, hu, hb),
    B.HQ.eq_trans(
      B.HQ.add(B.HQ.scale(nd, B.HQ.one()), B.HQ.scale(B.Q.half(), cm)),
      B.HQ.add(B.HQ.scale(B.Q.zero(), B.HQ.one()), B.HQ.scale(B.Q.half(), cm)),
      B.HQ.scale(B.Q.half(), cm),
      P.hAdd_congr(
        B.HQ.scale(nd, B.HQ.one()), B.HQ.scale(B.Q.zero(), B.HQ.one()),
        B.HQ.scale(B.Q.half(), cm), B.HQ.scale(B.Q.half(), cm),
        P.hScale_congr(nd, B.Q.zero(), B.HQ.one(), B.HQ.one(), hNegDot0, B.HQ.eq_refl(B.HQ.one())),
        B.HQ.eq_refl(B.HQ.scale(B.Q.half(), cm))),
      hScale_zero_add(B.HQ.scale(B.Q.half(), cm))))
  B.HQ.eq_sym(
    B.HQ.scale(B.Q.two(), ub),
    cm,
    B.HQ.eq_trans(
      B.HQ.scale(B.Q.two(), ub),
      B.HQ.scale(B.Q.two(), B.HQ.scale(B.Q.half(), cm)),
      cm,
      P.hScale_congr(B.Q.two(), B.Q.two(), ub, B.HQ.scale(B.Q.half(), cm), B.Q.eq_refl(B.Q.two()), hHalf),
      B.HQ.eq_trans(
        B.HQ.scale(B.Q.two(), B.HQ.scale(B.Q.half(), cm)),
        B.HQ.scale(B.Q.mul(B.Q.two(), B.Q.half()), cm),
        cm,
        P.hScale_scale(B.Q.two(), B.Q.half(), cm),
        B.HQ.eq_trans(
          B.HQ.scale(B.Q.mul(B.Q.two(), B.Q.half()), cm),
          B.HQ.scale(B.Q.one(), cm),
          cm,
          P.hScale_congr(B.Q.mul(B.Q.two(), B.Q.half()), B.Q.one(), cm, cm, qTwo_mul_qHalf(), B.HQ.eq_refl(cm)),
          P.hScale_one_id(cm)))))

def hComm_scale_left(+c: B.Q, +u: B.HQ, +b: B.HQ) -> B.HQ.eq(B.HQ.comm(B.HQ.scale(c, u), b), B.HQ.scale(c, B.HQ.comm(u, b))):
  match u b:
    case B.HQ{uw, ux, uy, uz} B.HQ{bw, bx, by, bz}:
      +env = {Con{c, P.h_env2(B.HQ{uw, ux, uy, uz}, B.HQ{bw, bx, by, bz})} : R.QEnv()}
      +vu = R.HExpr.vars(1, 2, 3, 4)
      +vb = R.HExpr.vars(5, 6, 7, 8)
      P.h_eq_pure(env,
        R.HExpr.comm(R.HExpr.scale(R.QV{0}, vu), vb),
        R.HExpr.scale(R.QV{0}, R.HExpr.comm(vu, vb)),
        {==}, {==}, {==}, {==})

def transverse_spin_clock_speed(
  ~L: E.LogSystem,
  +s: SpinState,
  +b: B.HQ,
  hBPure: B.HQ.is_pure(b),
  hOrth: B.Q.eq(B.HQ.w(B.HQ.mul(SpinState.axis(s), b)), B.Q.zero())
) -> B.Q.eq(B.HQ.norm_sq(B.HQ.comm(modularGenerator(~L, s), b)), B.Q.mul(B.Q.four(), B.Q.mul(B.Q.sq(modularSpeed(~L, s)), B.HQ.norm_sq(b)))):
  +w = modularSpeed(~L, s)
  +u = SpinState.axis(s)
  +ub = B.HQ.mul(u, b)
  h2 = pure_orthogonal_comm_eq_two_mul(u, b, SpinState.axis_pure(s), hBPure, hOrth)
  hComm = B.HQ.eq_trans(
    B.HQ.comm(B.HQ.scale(w, u), b),
    B.HQ.scale(w, B.HQ.comm(u, b)),
    B.HQ.scale(B.Q.mul(B.Q.two(), w), ub),
    hComm_scale_left(w, u, b),
    B.HQ.eq_trans(
      B.HQ.scale(w, B.HQ.comm(u, b)),
      B.HQ.scale(w, B.HQ.scale(B.Q.two(), ub)),
      B.HQ.scale(B.Q.mul(B.Q.two(), w), ub),
      P.hScale_congr(w, w, B.HQ.comm(u, b), B.HQ.scale(B.Q.two(), ub), B.Q.eq_refl(w), h2),
      B.HQ.eq_trans(
        B.HQ.scale(w, B.HQ.scale(B.Q.two(), ub)),
        B.HQ.scale(B.Q.mul(w, B.Q.two()), ub),
        B.HQ.scale(B.Q.mul(B.Q.two(), w), ub),
        P.hScale_scale(w, B.Q.two(), ub),
        P.hScale_congr(B.Q.mul(w, B.Q.two()), B.Q.mul(B.Q.two(), w), ub, ub, B.Q.mul_comm(w, B.Q.two()), B.HQ.eq_refl(ub)))))
  hN1 = P.hNormSq_congr(B.HQ.comm(B.HQ.scale(w, u), b), B.HQ.scale(B.Q.mul(B.Q.two(), w), ub), hComm)
  hN2 = P.hNormSq_scale(B.Q.mul(B.Q.two(), w), ub)
  hN3 = P.hNormSq_mul(u, b)
  hUnit = SpinState.axis_unit(s)
  +env = {Con{B.HQ.norm_sq(B.HQ.comm(B.HQ.scale(w, u), b)),
    Con{B.HQ.norm_sq(B.HQ.scale(B.Q.mul(B.Q.two(), w), ub)),
    Con{w,
    Con{B.HQ.norm_sq(ub),
    Con{B.HQ.norm_sq(u),
    Con{B.HQ.norm_sq(b), Nil{}}}}}}} : R.QEnv()}
  +twoW = {R.QMul{R.QC{B.Q.two()}, R.QV{2}} : R.QExpr}
  R.Ring.q_eq_ideal(
    env,
    R.QV{0},
    R.QMul{R.QC{B.Q.four()}, R.QMul{R.QExpr.sq(R.QV{2}), R.QV{5}}},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QV{1}, hN1},
      Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QMul{R.QExpr.sq(twoW), R.QV{3}}, hN2},
        Con{R.EqHyp{R.QExpr.sq(twoW), R.QV{3}, R.QMul{R.QV{4}, R.QV{5}}, hN3},
          Con{R.EqHyp{R.QMul{R.QC{B.Q.four()}, R.QMul{R.QExpr.sq(R.QV{2}), R.QV{5}}}, R.QV{4}, R.QC{B.Q.one()}, hUnit}, Nil{}}}}},
    {==})

def transverse_spin_clock_strictly_ticks(
  ~L: E.LogSystem,
  +s: SpinState,
  +b: B.HQ,
  hBPure: B.HQ.is_pure(b),
  hOrth: B.Q.eq(B.HQ.w(B.HQ.mul(SpinState.axis(s), b)), B.Q.zero()),
  hOrd: B.Q.pos(SpinState.r(s)),
  hBNonzero: B.Q.pos(B.HQ.norm_sq(b))
) -> B.Q.pos(B.HQ.norm_sq(B.HQ.comm(modularGenerator(~L, s), b))):
  +w = modularSpeed(~L, s)
  +lhs = B.HQ.norm_sq(B.HQ.comm(modularGenerator(~L, s), b))
  +rhs = B.Q.mul(B.Q.four(), B.Q.mul(B.Q.sq(w), B.HQ.norm_sq(b)))
  hEq = transverse_spin_clock_speed(~L, s, b, hBPure, hOrth)
  hWPos = modular_clock_pos_of_ordered(~L, s, hOrd)
  hProdPos = B.Q.pos_mul_pos(
    B.Q.four(),
    B.Q.mul(B.Q.sq(w), B.HQ.norm_sq(b)),
    B.Q.lt_of_dec(B.Q.zero(), B.Q.four(), {==}),
    B.Q.pos_mul_pos(B.Q.sq(w), B.HQ.norm_sq(b), B.Q.pos_sq(w, hWPos), hBNonzero))
  B.Q.lt_rw(B.Q.zero(), B.Q.zero(), rhs, lhs, B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(lhs, rhs, hEq), hProdPos)

# Continuous `dt^2 = 0` Spin Entropy Derivative & Log-Sobolev Balance

def dualQ_ln(~L: E.LogSystem, +x: B.PosQ, +v: B.Q) -> P.DualQ:
  P.DualQ{E.LogSystem.ln(L, x), B.Q.div_posq(v, x)}

def dualQ_klTerm(~L: E.LogSystem, +p: B.PosQ, +dp: B.Q, +q: B.PosQ) -> P.DualQ:
  P.dualQ_mul(P.DualQ{B.Q.of_posq(p), dp}, dualQ_ln(~L, B.PosQ.div(p, q), B.Q.div_posq(dp, q)))

def dualSpinNegentropy(~L: E.LogSystem, +s: SpinState, +rDot: B.Q) -> P.DualQ:
  +dp = B.Q.mul(B.Q.half(), rDot)
  P.dualQ_add(
    dualQ_klTerm(~L, SpinState.pPlus(s), dp, B.PosQ.half()),
    dualQ_klTerm(~L, SpinState.pMinus(s), B.Q.neg(dp), B.PosQ.half()))

def spinDet4(+s: SpinState) -> B.PosQ:
  B.PosQ.mul(B.PosQ.div(SpinState.pPlus(s), B.PosQ.half()), B.PosQ.div(SpinState.pMinus(s), B.PosQ.half()))

def spinGeometricExcess(~L: E.LogSystem, +s: SpinState) -> B.Q:
  B.Q.mul(B.Q.half(), E.LogSystem.ln(L, B.PosQ.inv(spinDet4(s))))

def continuous_entropy_derivative_eq_clock_work(
  ~L: E.LogSystem,
  +s: SpinState,
  +rDot: B.Q
) -> B.Q.eq(P.DualQ.d(dualSpinNegentropy(~L, s, rDot)), B.Q.mul(modularSpeed(~L, s), rDot)):
  +dp = B.Q.mul(B.Q.half(), rDot)
  +pP = SpinState.pPlus(s)
  +pM = SpinState.pMinus(s)
  +h = B.PosQ.half()
  +tP = B.Q.mul(B.Q.of_posq(pP), B.Q.div_posq(B.Q.div_posq(dp, h), B.PosQ.div(pP, h)))
  +tM = B.Q.mul(B.Q.of_posq(pM), B.Q.div_posq(B.Q.div_posq(B.Q.neg(dp), h), B.PosQ.div(pM, h)))
  hP1 = B.Q.eq_trans(tP, B.Q.mul(B.Q.of_posq(pP), B.Q.div_posq(dp, pP)), dp,
    B.Q.mul_congr_r(B.Q.of_posq(pP), B.Q.div_posq(B.Q.div_posq(dp, h), B.PosQ.div(pP, h)), B.Q.div_posq(dp, pP),
      B.Q.div_posq_div_cancel(dp, pP, h)),
    B.Q.div_posq_cancel_left(pP, dp))
  hP2 = B.Q.eq_trans(tM, B.Q.mul(B.Q.of_posq(pM), B.Q.div_posq(B.Q.neg(dp), pM)), B.Q.neg(dp),
    B.Q.mul_congr_r(B.Q.of_posq(pM), B.Q.div_posq(B.Q.div_posq(B.Q.neg(dp), h), B.PosQ.div(pM, h)), B.Q.div_posq(B.Q.neg(dp), pM),
      B.Q.div_posq_div_cancel(B.Q.neg(dp), pM, h)),
    B.Q.div_posq_cancel_left(pM, B.Q.neg(dp)))
  hD1 = E.ln_div(~L, pP, h)
  hD2 = E.ln_div(~L, pM, h)
  hD3 = E.ln_div(~L, pP, pM)
  +env = {Con{rDot,
    Con{tP,
    Con{tM,
    Con{E.LogSystem.ln(L, B.PosQ.div(pP, h)),
    Con{E.LogSystem.ln(L, B.PosQ.div(pM, h)),
    Con{E.LogSystem.ln(L, B.PosQ.div(pP, pM)),
    Con{E.LogSystem.ln(L, pP),
    Con{E.LogSystem.ln(L, pM),
    Con{E.LogSystem.ln(L, h), Nil{}}}}}}}}}} : R.QEnv()}
  +edp = {R.QMul{R.QC{B.Q.half()}, R.QV{0}} : R.QExpr}
  R.Ring.q_eq_ideal(
    env,
    R.QAdd{R.QAdd{R.QV{1}, R.QMul{edp, R.QV{3}}}, R.QAdd{R.QV{2}, R.QMul{R.QNeg{edp}, R.QV{4}}}},
    R.QMul{R.QMul{R.QC{B.Q.half()}, R.QV{5}}, R.QV{0}},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, edp, hP1},
      Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{2}, R.QNeg{edp}, hP2},
        Con{R.EqHyp{edp, R.QV{3}, R.QSub{R.QV{6}, R.QV{8}}, hD1},
          Con{R.EqHyp{R.QNeg{edp}, R.QV{4}, R.QSub{R.QV{7}, R.QV{8}}, hD2},
            Con{R.EqHyp{R.QNeg{edp}, R.QV{5}, R.QSub{R.QV{6}, R.QV{7}}, hD3}, Nil{}}}}}},
    {==})

def spinDet4_eq_one_sub_rSq(+s: SpinState) -> B.Q.eq(B.Q.of_posq(spinDet4(s)), B.Q.sub(B.Q.one(), B.Q.sq(SpinState.r(s)))):
  +pP = SpinState.pPlus(s)
  +pM = SpinState.pMinus(s)
  +h = B.PosQ.half()
  +k2 = {R.QC{B.Q.inv_posq(h)} : R.QExpr}
  hMul = B.PosQ.q_mul(B.PosQ.div(pP, h), B.PosQ.div(pM, h))
  hPdiv = B.PosQ.q_mul(pP, B.PosQ.inv(h))
  hMdiv = B.PosQ.q_mul(pM, B.PosQ.inv(h))
  hPp = SpinState.pPlus_eq(s)
  hPm = SpinState.pMinus_eq(s)
  +env = {Con{B.Q.of_posq(spinDet4(s)),
    Con{B.Q.of_posq(B.PosQ.div(pP, h)),
    Con{B.Q.of_posq(B.PosQ.div(pM, h)),
    Con{B.Q.of_posq(pP),
    Con{B.Q.of_posq(pM),
    Con{SpinState.r(s), Nil{}}}}}}} : R.QEnv()}
  +ePlus = {R.QMul{R.QC{B.Q.half()}, R.QAdd{R.QC{B.Q.one()}, R.QV{5}}} : R.QExpr}
  +eMinus = {R.QMul{R.QC{B.Q.half()}, R.QSub{R.QC{B.Q.one()}, R.QV{5}}} : R.QExpr}
  R.Ring.q_eq_ideal(
    env,
    R.QV{0},
    R.QSub{R.QC{B.Q.one()}, R.QExpr.sq(R.QV{5})},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}, hMul},
      Con{R.EqHyp{R.QV{2}, R.QV{1}, R.QMul{R.QV{3}, k2}, hPdiv},
        Con{R.EqHyp{R.QMul{R.QV{3}, k2}, R.QV{2}, R.QMul{R.QV{4}, k2}, hMdiv},
          Con{R.EqHyp{R.QMul{R.QMul{k2, k2}, R.QV{4}}, R.QV{3}, ePlus, hPp},
            Con{R.EqHyp{R.QMul{R.QMul{k2, k2}, ePlus}, R.QV{4}, eMinus, hPm}, Nil{}}}}}},
    {==})

def spin_clock_work_exact_balance(
  ~L: E.LogSystem,
  +s: SpinState
) -> B.Q.eq(B.Q.mul(SpinState.r(s), modularSpeed(~L, s)), B.Q.add(spinNegentropy(~L, s), spinGeometricExcess(~L, s))):
  +pP = SpinState.pPlus(s)
  +pM = SpinState.pMinus(s)
  +h = B.PosQ.half()
  +det = spinDet4(s)
  hInv = E.LogSystem.ln_inv(L, det)
  hMul = E.LogSystem.ln_mul(L, B.PosQ.div(pP, h), B.PosQ.div(pM, h))
  hD1 = E.ln_div(~L, pP, h)
  hD2 = E.ln_div(~L, pM, h)
  hD3 = E.ln_div(~L, pP, pM)
  hPp = SpinState.pPlus_eq(s)
  hPm = SpinState.pMinus_eq(s)
  +env = {Con{SpinState.r(s),
    Con{B.Q.of_posq(pP),
    Con{B.Q.of_posq(pM),
    Con{E.LogSystem.ln(L, B.PosQ.div(pP, pM)),
    Con{E.LogSystem.ln(L, B.PosQ.div(pP, h)),
    Con{E.LogSystem.ln(L, B.PosQ.div(pM, h)),
    Con{E.LogSystem.ln(L, det),
    Con{E.LogSystem.ln(L, B.PosQ.inv(det)),
    Con{E.LogSystem.ln(L, pP),
    Con{E.LogSystem.ln(L, pM),
    Con{E.LogSystem.ln(L, h), Nil{}}}}}}}}}}}} : R.QEnv()}
  +halfR = {R.QMul{R.QC{B.Q.half()}, R.QV{0}} : R.QExpr}
  R.Ring.q_eq_ideal(
    env,
    R.QMul{R.QV{0}, R.QMul{R.QC{B.Q.half()}, R.QV{3}}},
    R.QAdd{
      R.QAdd{R.QMul{R.QV{1}, R.QV{4}}, R.QAdd{R.QMul{R.QV{2}, R.QV{5}}, R.QC{B.Q.zero()}}},
      R.QMul{R.QC{B.Q.half()}, R.QV{7}}},
    Con{R.EqHyp{R.QNeg{R.QV{4}}, R.QV{1}, R.QMul{R.QC{B.Q.half()}, R.QAdd{R.QC{B.Q.one()}, R.QV{0}}}, hPp},
      Con{R.EqHyp{R.QNeg{R.QV{5}}, R.QV{2}, R.QMul{R.QC{B.Q.half()}, R.QSub{R.QC{B.Q.one()}, R.QV{0}}}, hPm},
        Con{R.EqHyp{R.QC{B.Q.neg(B.Q.half())}, R.QV{7}, R.QNeg{R.QV{6}}, hInv},
          Con{R.EqHyp{R.QC{B.Q.half()}, R.QV{6}, R.QAdd{R.QV{4}, R.QV{5}}, hMul},
            Con{R.EqHyp{halfR, R.QV{3}, R.QSub{R.QV{8}, R.QV{9}}, hD3},
              Con{R.EqHyp{R.QNeg{halfR}, R.QV{4}, R.QSub{R.QV{8}, R.QV{10}}, hD1},
                Con{R.EqHyp{halfR, R.QV{5}, R.QSub{R.QV{9}, R.QV{10}}, hD2}, Nil{}}}}}}}},
    {==})

def spin_geometric_excess_ge_half_rSq(
  ~L: E.LogSystem,
  +s: SpinState
) -> B.Q.le(B.Q.mul(B.Q.half(), B.Q.sq(SpinState.r(s))), spinGeometricExcess(~L, s)):
  +det = spinDet4(s)
  hLn = E.LogSystem.ln_le_sub_one(L, det)
  hInv = E.LogSystem.ln_inv(L, det)
  hDet = spinDet4_eq_one_sub_rSq(s)
  +env = {Con{SpinState.r(s),
    Con{B.Q.of_posq(det),
    Con{E.LogSystem.ln(L, det),
    Con{E.LogSystem.ln(L, B.PosQ.inv(det)), Nil{}}}}} : R.QEnv()}
  R.Ring.q_le_farkas(
    env,
    R.QMul{R.QC{B.Q.half()}, R.QExpr.sq(R.QV{0})},
    R.QMul{R.QC{B.Q.half()}, R.QV{3}},
    B.Q.zero(),
    B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QC{B.Q.half()}, B.Q.nonneg_half(), R.QV{2}, R.QSub{R.QV{1}, R.QC{B.Q.one()}}, hLn}, Nil{}},
    Con{R.EqHyp{R.QC{B.Q.half()}, R.QV{3}, R.QNeg{R.QV{2}}, hInv},
      Con{R.EqHyp{R.QC{B.Q.neg(B.Q.half())}, R.QV{1}, R.QSub{R.QC{B.Q.one()}, R.QExpr.sq(R.QV{0})}, hDet}, Nil{}}},
    Nil{},
    {==})

def continuous_spin_dissipation_balance(
  ~L: E.LogSystem,
  +s: SpinState,
  +gamma: B.Q
) -> B.Q.eq(B.Q.neg(P.DualQ.d(dualSpinNegentropy(~L, s, B.Q.neg(B.Q.mul(gamma, SpinState.r(s)))))), B.Q.add(B.Q.mul(gamma, spinNegentropy(~L, s)), B.Q.mul(gamma, spinGeometricExcess(~L, s)))):
  +rDot = B.Q.neg(B.Q.mul(gamma, SpinState.r(s)))
  hDeriv = continuous_entropy_derivative_eq_clock_work(~L, s, rDot)
  hBal = spin_clock_work_exact_balance(~L, s)
  +env = {Con{P.DualQ.d(dualSpinNegentropy(~L, s, rDot)),
    Con{gamma,
    Con{SpinState.r(s),
    Con{modularSpeed(~L, s),
    Con{spinNegentropy(~L, s),
    Con{spinGeometricExcess(~L, s), Nil{}}}}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(
    env,
    R.QNeg{R.QV{0}},
    R.QAdd{R.QMul{R.QV{1}, R.QV{4}}, R.QMul{R.QV{1}, R.QV{5}}},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{0}, R.QMul{R.QV{3}, R.QNeg{R.QMul{R.QV{1}, R.QV{2}}}}, hDeriv},
      Con{R.EqHyp{R.QV{1}, R.QMul{R.QV{2}, R.QV{3}}, R.QAdd{R.QV{4}, R.QV{5}}, hBal}, Nil{}}},
    {==})

def continuous_spin_log_sobolev(
  ~L: E.LogSystem,
  +s: SpinState,
  +gamma: B.Q,
  hGamma: B.Q.nonneg(gamma)
) -> B.Q.le(B.Q.add(B.Q.mul(gamma, spinNegentropy(~L, s)), B.Q.mul(gamma, B.Q.mul(B.Q.half(), B.Q.sq(SpinState.r(s))))), B.Q.neg(P.DualQ.d(dualSpinNegentropy(~L, s, B.Q.neg(B.Q.mul(gamma, SpinState.r(s))))))):
  +rDot = B.Q.neg(B.Q.mul(gamma, SpinState.r(s)))
  hExcess = spin_geometric_excess_ge_half_rSq(~L, s)
  hDiss = continuous_spin_dissipation_balance(~L, s, gamma)
  +env = {Con{gamma,
    Con{SpinState.r(s),
    Con{spinNegentropy(~L, s),
    Con{spinGeometricExcess(~L, s),
    Con{P.DualQ.d(dualSpinNegentropy(~L, s, rDot)), Nil{}}}}}} : R.QEnv()}
  R.Ring.q_le_farkas(
    env,
    R.QAdd{R.QMul{R.QV{0}, R.QV{2}}, R.QMul{R.QV{0}, R.QMul{R.QC{B.Q.half()}, R.QExpr.sq(R.QV{1})}}},
    R.QNeg{R.QV{4}},
    B.Q.zero(),
    B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QV{0}, hGamma, R.QMul{R.QC{B.Q.half()}, R.QExpr.sq(R.QV{1})}, R.QV{3}, hExcess}, Nil{}},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QNeg{R.QV{4}}, R.QAdd{R.QMul{R.QV{0}, R.QV{2}}, R.QMul{R.QV{0}, R.QV{3}}}, hDiss}, Nil{}},
    Nil{},
    {==})

def continuous_strict_arrow_of_time(
  ~L: E.LogSystem,
  +s: SpinState,
  +gamma: B.Q,
  hGamma: B.Q.pos(gamma),
  +hOrd: B.Q.pos(SpinState.r(s))
) -> B.Q.lt(P.DualQ.d(dualSpinNegentropy(~L, s, B.Q.neg(B.Q.mul(gamma, SpinState.r(s))))), B.Q.zero()):
  +rDot = B.Q.neg(B.Q.mul(gamma, SpinState.r(s)))
  hDeriv = continuous_entropy_derivative_eq_clock_work(~L, s, rDot)
  hW = modular_clock_pos_of_ordered(~L, s, hOrd)
  hWGamma = B.Q.pos_mul_pos(modularSpeed(~L, s), gamma, hW, hGamma)
  +env = {Con{P.DualQ.d(dualSpinNegentropy(~L, s, rDot)),
    Con{gamma,
    Con{SpinState.r(s),
    Con{modularSpeed(~L, s), Nil{}}}}} : R.QEnv()}
  R.Ring.q_lt_farkas(
    env,
    R.QV{0},
    R.QC{B.Q.zero()},
    R.LtHyp{R.QMul{R.QV{3}, R.QV{1}}, hWGamma, R.QC{B.Q.zero()}, R.QV{2}, hOrd},
    B.Q.zero(),
    B.Q.nonneg_zero(),
    Nil{},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{0}, R.QMul{R.QV{3}, R.QNeg{R.QMul{R.QV{1}, R.QV{2}}}}, hDeriv}, Nil{}},
    Nil{},
    {==})

# `SU(2)` Gauge Covariance of Spin States

def rotateSpinAxis(+g: B.HQ, +u: B.HQ) -> B.HQ:
  B.HQ.mul(B.HQ.mul(g, u), B.HQ.conj(g))

def rotateSpinAxis_pure(+g: B.HQ, +u: B.HQ, hg: B.HQ.is_unit(g), hu: B.HQ.is_pure(u)) -> B.HQ.is_pure(rotateSpinAxis(g, u)):
  B.Q.eq_trans(B.HQ.w(rotateSpinAxis(g, u)), B.HQ.w(u), B.Q.zero(), P.hRe_conj_invariant(g, u, hg), hu)

def rotateSpinAxis_unit(+g: B.HQ, +u: B.HQ, hg: B.HQ.is_unit(g), hu: B.HQ.is_unit(u)) -> B.HQ.is_unit(rotateSpinAxis(g, u)):
  +gu = B.HQ.mul(g, u)
  +gc = B.HQ.conj(g)
  h1 = P.hNormSq_mul(gu, gc)
  h2 = P.hNormSq_mul(g, u)
  h3 = P.hNormSq_conj(g)
  +env = {Con{B.HQ.norm_sq(B.HQ.mul(gu, gc)),
    Con{B.HQ.norm_sq(gu),
    Con{B.HQ.norm_sq(gc),
    Con{B.HQ.norm_sq(g),
    Con{B.HQ.norm_sq(u), Nil{}}}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(
    env,
    R.QV{0},
    R.QC{B.Q.one()},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}, h1},
      Con{R.EqHyp{R.QV{2}, R.QV{1}, R.QMul{R.QV{3}, R.QV{4}}, h2},
        Con{R.EqHyp{R.QMul{R.QV{3}, R.QV{4}}, R.QV{2}, R.QV{3}, h3},
          Con{R.EqHyp{R.QAdd{R.QMul{R.QV{3}, R.QV{4}}, R.QV{4}}, R.QV{3}, R.QC{B.Q.one()}, hg},
            Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{4}, R.QC{B.Q.one()}, hu}, Nil{}}}}}},
    {==})

def rotateSpinState(+g: B.HQ, +hg: B.HQ.is_unit(g), +s: SpinState) -> SpinState:
  SpinState{
    rotateSpinAxis(g, SpinState.axis(s)),
    rotateSpinAxis_pure(g, SpinState.axis(s), hg, SpinState.axis_pure(s)),
    rotateSpinAxis_unit(g, SpinState.axis(s), hg, SpinState.axis_unit(s)),
    SpinState.r(s),
    SpinState.r_nonneg(s),
    SpinState.pPlus(s),
    SpinState.pMinus(s),
    SpinState.pPlus_eq(s),
    SpinState.pMinus_eq(s)
  }

def su2_gauge_covariance_of_spin_clock(
  ~L: E.LogSystem,
  +g: B.HQ,
  +hg: B.HQ.is_unit(g),
  +s: SpinState
) -> B.HQ.eq(modularGenerator(~L, rotateSpinState(g, hg, s)), B.HQ.mul(B.HQ.mul(g, modularGenerator(~L, s)), B.HQ.conj(g))):
  +w = modularSpeed(~L, s)
  +u = SpinState.axis(s)
  B.HQ.eq_sym(
    B.HQ.mul(B.HQ.mul(g, B.HQ.scale(w, u)), B.HQ.conj(g)),
    B.HQ.scale(w, B.HQ.mul(B.HQ.mul(g, u), B.HQ.conj(g))),
    B.HQ.eq_trans(
      B.HQ.mul(B.HQ.mul(g, B.HQ.scale(w, u)), B.HQ.conj(g)),
      B.HQ.mul(B.HQ.scale(w, B.HQ.mul(g, u)), B.HQ.conj(g)),
      B.HQ.scale(w, B.HQ.mul(B.HQ.mul(g, u), B.HQ.conj(g))),
      P.hMul_congr(
        B.HQ.mul(g, B.HQ.scale(w, u)), B.HQ.scale(w, B.HQ.mul(g, u)),
        B.HQ.conj(g), B.HQ.conj(g),
        P.hMul_scale_right(w, g, u), B.HQ.eq_refl(B.HQ.conj(g))),
      P.hMul_scale_left(w, B.HQ.mul(g, u), B.HQ.conj(g))))

# ----------------------------------------------------------------------------
# 3. Two Unit Quaternion Spin Balls Aligning & Forming Structure
# ----------------------------------------------------------------------------

def alignPhi(u: B.HQ, v: B.HQ) -> B.Q:
  B.Q.sub(B.Q.one(), B.HQ.dot3(u, v))

def alignTorque(+u: B.HQ, +v: B.HQ) -> B.HQ:
  B.HQ.scale(B.Q.half(), B.HQ.comm(u, v))

def alignTorque_pure(+u: B.HQ, +v: B.HQ) -> B.HQ.is_pure(alignTorque(u, v)):
  hScale_pure(B.Q.half(), B.HQ.comm(u, v), continuous_spin_preserves_scalar(u, v))

def align_dist_sq_eq_two_phi(
  +u: B.HQ,
  +v: B.HQ,
  huP: B.HQ.is_pure(u),
  hvP: B.HQ.is_pure(v),
  huU: B.HQ.is_unit(u),
  hvU: B.HQ.is_unit(v)
) -> B.Q.eq(B.HQ.norm_sq(B.HQ.sub(u, v)), B.Q.mul(B.Q.two(), alignPhi(u, v))):
  match u v huP huU hvU:
    case B.HQ{uw, ux, uy, uz} B.HQ{vw, vx, vy, vz} huP huU hvU:
      +env = P.h_env2(B.HQ{uw, ux, uy, uz}, B.HQ{vw, vx, vy, vz})
      +hs = {
        Con{R.EqHyp{R.QC{B.Q.one()}, R.HExpr.norm_sq(P.h_v0()), R.QC{B.Q.one()}, huU},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.HExpr.norm_sq(P.h_v1()), R.QC{B.Q.one()}, hvU},
        Con{R.EqHyp{R.QMul{R.QC{B.Q.neg_two()}, R.QV{4}}, R.QV{0}, R.QC{B.Q.zero()}, huP}, Nil{}}}}
        : List<&2, R.EqHyp<env>>}
      R.Ring.q_eq_ideal(env,
        R.HExpr.norm_sq(R.HExpr.sub(P.h_v0(), P.h_v1())),
        R.QMul{R.QC{B.Q.two()}, R.QSub{R.QC{B.Q.one()}, R.HExpr.dot3(P.h_v0(), P.h_v1())}},
        hs, {==})

def spin_ball_alignment_nonneg(
  +u: B.HQ,
  +v: B.HQ,
  huP: B.HQ.is_pure(u),
  hvP: B.HQ.is_pure(v),
  huU: B.HQ.is_unit(u),
  hvU: B.HQ.is_unit(v)
) -> B.Q.nonneg(alignPhi(u, v)):
  hDist = align_dist_sq_eq_two_phi(u, v, huP, hvP, huU, hvU)
  hNN = P.hNormSq_nonneg(B.HQ.sub(u, v))
  +env = {Con{B.HQ.norm_sq(B.HQ.sub(u, v)), Con{alignPhi(u, v), Nil{}}} : R.QEnv()}
  R.Ring.q_le_farkas(
    env,
    R.QC{B.Q.zero()},
    R.QV{1},
    B.Q.zero(),
    B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QC{B.Q.half()}, B.Q.nonneg_half(), R.QC{B.Q.zero()}, R.QV{0}, hNN}, Nil{}},
    Con{R.EqHyp{R.QC{B.Q.neg(B.Q.half())}, R.QV{0}, R.QMul{R.QC{B.Q.two()}, R.QV{1}}, hDist}, Nil{}},
    Nil{},
    {==})

def spin_ball_pythagoras(
  +u: B.HQ,
  +v: B.HQ,
  +huP: B.HQ.is_pure(u),
  +hvP: B.HQ.is_pure(v),
  huU: B.HQ.is_unit(u),
  hvU: B.HQ.is_unit(v)
) -> B.Q.eq(B.Q.add(B.Q.sq(B.HQ.dot3(u, v)), B.HQ.norm_sq(alignTorque(u, v))), B.Q.one()):
  +dot = B.HQ.dot3(u, v)
  +t = alignTorque(u, v)
  +split = B.HQ.add(B.HQ.scale(B.Q.neg(dot), B.HQ.one()), t)
  hSplit = P.hNormSq_congr(B.HQ.mul(u, v), split, compass_of_time_split(u, v, huP, hvP))
  hRHS = hNormSq_scalar_add_pure(B.Q.neg(dot), t, alignTorque_pure(u, v))
  hMul = P.hNormSq_mul(u, v)
  +env = {Con{dot,
    Con{B.HQ.norm_sq(t),
    Con{B.HQ.norm_sq(split),
    Con{B.HQ.norm_sq(B.HQ.mul(u, v)),
    Con{B.HQ.norm_sq(u),
    Con{B.HQ.norm_sq(v), Nil{}}}}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(
    env,
    R.QAdd{R.QExpr.sq(R.QV{0}), R.QV{1}},
    R.QC{B.Q.one()},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{2}, R.QAdd{R.QExpr.sq(R.QNeg{R.QV{0}}), R.QV{1}}, hRHS},
      Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{3}, R.QV{2}, hSplit},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{3}, R.QMul{R.QV{4}, R.QV{5}}, hMul},
          Con{R.EqHyp{R.QV{5}, R.QV{4}, R.QC{B.Q.one()}, huU},
            Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{5}, R.QC{B.Q.one()}, hvU}, Nil{}}}}}},
    {==})

def spin_ball_stays_unit(+u: B.HQ, +v: B.HQ) -> B.Q.eq(B.HQ.w(P.DualHQ.d(P.dualH_mul(spinEvolve(alignTorque(u, v), u), P.dualH_conj(spinEvolve(alignTorque(u, v), u))))), B.Q.zero()):
  continuous_spin_preserves_normSq(alignTorque(u, v), u, alignTorque_pure(u, v))

def hRe_comm_mul_eq(+omega: B.HQ, +u: B.HQ, +v: B.HQ) -> B.Q.eq(B.HQ.w(B.HQ.mul(B.HQ.comm(omega, u), v)), B.HQ.w(B.HQ.mul(omega, B.HQ.comm(u, v)))):
  match omega u v:
    case B.HQ{ow, ox, oy, oz} B.HQ{uw, ux, uy, uz} B.HQ{vw, vx, vy, vz}:
      R.Ring.q_eq(
        P.h_env3(B.HQ{ow, ox, oy, oz}, B.HQ{uw, ux, uy, uz}, B.HQ{vw, vx, vy, vz}),
        R.HExpr.w(R.HExpr.mul(R.HExpr.comm(P.h_v0(), P.h_v1()), P.h_v2())),
        R.HExpr.w(R.HExpr.mul(P.h_v0(), R.HExpr.comm(P.h_v1(), P.h_v2()))),
        {==})

def hRe_pure_sq(+omega: B.HQ, hOmegaP: B.HQ.is_pure(omega)) -> B.Q.eq(B.HQ.w(B.HQ.mul(omega, omega)), B.Q.neg(B.HQ.norm_sq(omega))):
  match omega hOmegaP:
    case B.HQ{ow, ox, oy, oz} hOmegaP:
      +env = P.h_env1(B.HQ{ow, ox, oy, oz})
      +hs = {Con{R.EqHyp{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{0}, R.QC{B.Q.zero()}, hOmegaP}, Nil{}} : List<&2, R.EqHyp<env>>}
      R.Ring.q_eq_ideal(env,
        R.HExpr.w(R.HExpr.mul(P.h_v0(), P.h_v0())),
        R.QNeg{R.HExpr.norm_sq(P.h_v0())},
        hs, {==})

def hRe_mul_two_self(
  +omega: B.HQ,
  +c: B.HQ,
  hOmegaP: B.HQ.is_pure(omega),
  hC: B.HQ.eq(c, B.HQ.scale(B.Q.two(), omega))
) -> B.Q.eq(B.HQ.w(B.HQ.mul(omega, c)), B.Q.neg(B.Q.mul(B.Q.two(), B.HQ.norm_sq(omega)))):
  match omega c hOmegaP hC:
    case B.HQ{ow, ox, oy, oz} B.HQ{cw, cx, cy, cz} hOmegaP B.AndIntro{hcw, B.AndIntro{hcx, B.AndIntro{hcy, hcz}}}:
      +env = P.h_env2(B.HQ{ow, ox, oy, oz}, B.HQ{cw, cx, cy, cz})
      +hs = {
        Con{R.EqHyp{R.QV{0}, R.QV{4}, R.QMul{R.QC{B.Q.two()}, R.QV{0}}, hcw},
        Con{R.EqHyp{R.QNeg{R.QV{1}}, R.QV{5}, R.QMul{R.QC{B.Q.two()}, R.QV{1}}, hcx},
        Con{R.EqHyp{R.QNeg{R.QV{2}}, R.QV{6}, R.QMul{R.QC{B.Q.two()}, R.QV{2}}, hcy},
        Con{R.EqHyp{R.QNeg{R.QV{3}}, R.QV{7}, R.QMul{R.QC{B.Q.two()}, R.QV{3}}, hcz},
        Con{R.EqHyp{R.QMul{R.QC{B.Q.four()}, R.QV{0}}, R.QV{0}, R.QC{B.Q.zero()}, hOmegaP}, Nil{}}}}}}
        : List<&2, R.EqHyp<env>>}
      R.Ring.q_eq_ideal(env,
        R.HExpr.w(R.HExpr.mul(P.h_v0(), P.h_v1())),
        R.QNeg{R.QMul{R.QC{B.Q.two()}, R.HExpr.norm_sq(P.h_v0())}},
        hs, {==})

def spin_ball_alignment_rate_eq_two_torque_sq(
  +u: B.HQ,
  +v: B.HQ,
  huP: B.HQ.is_pure(u),
  hvP: B.HQ.is_pure(v)
) -> B.Q.eq(B.HQ.dot3(B.HQ.comm(alignTorque(u, v), u), v), B.Q.mul(B.Q.two(), B.HQ.norm_sq(alignTorque(u, v)))):
  +t = alignTorque(u, v)
  +cm = B.HQ.comm(u, v)
  h1 = pure_mul_w_eq_neg_dot3(B.HQ.comm(t, u), v, continuous_spin_preserves_scalar(t, u), hvP)
  h2 = hRe_comm_mul_eq(t, u, v)
  hTwoT = B.HQ.eq_sym(
    B.HQ.scale(B.Q.two(), t),
    cm,
    B.HQ.eq_trans(
      B.HQ.scale(B.Q.two(), B.HQ.scale(B.Q.half(), cm)),
      B.HQ.scale(B.Q.mul(B.Q.two(), B.Q.half()), cm),
      cm,
      P.hScale_scale(B.Q.two(), B.Q.half(), cm),
      B.HQ.eq_trans(
        B.HQ.scale(B.Q.mul(B.Q.two(), B.Q.half()), cm),
        B.HQ.scale(B.Q.one(), cm),
        cm,
        P.hScale_congr(B.Q.mul(B.Q.two(), B.Q.half()), B.Q.one(), cm, cm, qTwo_mul_qHalf(), B.HQ.eq_refl(cm)),
        P.hScale_one_id(cm))))
  h3 = hRe_mul_two_self(t, cm, alignTorque_pure(u, v), hTwoT)
  +env = {Con{B.HQ.dot3(B.HQ.comm(t, u), v),
    Con{B.HQ.norm_sq(t),
    Con{B.HQ.w(B.HQ.mul(B.HQ.comm(t, u), v)),
    Con{B.HQ.w(B.HQ.mul(t, cm)), Nil{}}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(
    env,
    R.QV{0},
    R.QMul{R.QC{B.Q.two()}, R.QV{1}},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{2}, R.QNeg{R.QV{0}}, h1},
      Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{2}, R.QV{3}, h2},
        Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{3}, R.QNeg{R.QMul{R.QC{B.Q.two()}, R.QV{1}}}, h3}, Nil{}}}},
    {==})

def spin_ball_alignment_dissipation(
  +u: B.HQ,
  +v: B.HQ,
  +huP: B.HQ.is_pure(u),
  +hvP: B.HQ.is_pure(v),
  huU: B.HQ.is_unit(u),
  hvU: B.HQ.is_unit(v)
) -> B.PAnd<&2, &2,
       B.Q.eq(B.HQ.dot3(B.HQ.comm(alignTorque(u, v), u), v), B.Q.mul(B.Q.two(), B.Q.mul(alignPhi(u, v), B.Q.sub(B.Q.two(), alignPhi(u, v))))),
       B.Q.nonneg(B.HQ.dot3(B.HQ.comm(alignTorque(u, v), u), v))>:
  +t = alignTorque(u, v)
  +rate = B.HQ.dot3(B.HQ.comm(t, u), v)
  +hRate = spin_ball_alignment_rate_eq_two_torque_sq(u, v, huP, hvP)
  hPyth = spin_ball_pythagoras(u, v, huP, hvP, huU, hvU)
  hNN = P.hNormSq_nonneg(t)
  +env1 = {Con{rate, Con{B.HQ.norm_sq(t), Con{B.HQ.dot3(u, v), Nil{}}}} : R.QEnv()}
  +ephi = {R.QSub{R.QC{B.Q.one()}, R.QV{2}} : R.QExpr}
  hEq = R.Ring.q_eq_ideal(
    env1,
    R.QV{0},
    R.QMul{R.QC{B.Q.two()}, R.QMul{ephi, R.QSub{R.QC{B.Q.two()}, ephi}}},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QMul{R.QC{B.Q.two()}, R.QV{1}}, hRate},
      Con{R.EqHyp{R.QC{B.Q.two()}, R.QAdd{R.QExpr.sq(R.QV{2}), R.QV{1}}, R.QC{B.Q.one()}, hPyth}, Nil{}}},
    {==})
  +env2 = {Con{rate, Con{B.HQ.norm_sq(t), Nil{}}} : R.QEnv()}
  hNonneg = R.Ring.q_le_farkas(
    env2,
    R.QC{B.Q.zero()},
    R.QV{0},
    B.Q.zero(),
    B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QC{B.Q.two()}, B.Q.le_of_lt(B.Q.zero(), B.Q.two(), B.Q.pos_two()), R.QC{B.Q.zero()}, R.QV{1}, hNN}, Nil{}},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QMul{R.QC{B.Q.two()}, R.QV{1}}, hRate}, Nil{}},
    Nil{},
    {==})
  B.AndIntro{hEq, hNonneg}

def spin_ball_strictly_aligns(
  +u: B.HQ,
  +v: B.HQ,
  huP: B.HQ.is_pure(u),
  hvP: B.HQ.is_pure(v),
  hTorquePos: B.Q.pos(B.HQ.norm_sq(alignTorque(u, v)))
) -> B.Q.pos(B.HQ.dot3(B.HQ.comm(alignTorque(u, v), u), v)):
  +lhs = B.HQ.dot3(B.HQ.comm(alignTorque(u, v), u), v)
  +rhs = B.Q.mul(B.Q.two(), B.HQ.norm_sq(alignTorque(u, v)))
  hRate = spin_ball_alignment_rate_eq_two_torque_sq(u, v, huP, hvP)
  hPos = B.Q.pos_mul_pos(B.Q.two(), B.HQ.norm_sq(alignTorque(u, v)), B.Q.pos_two(), hTorquePos)
  B.Q.lt_rw(B.Q.zero(), B.Q.zero(), rhs, lhs, B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(lhs, rhs, hRate), hPos)
