import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./naturals.bend as N
import ./shells.bend as S
import ./primes.bend as P
import ./entropy.bend as E
import ./equidynamics.bend as EC
import ./wallets.bend as W
import ./gauge.bend as G
import ./time.bend as T
import ./compass.bend as K

# ============================================================================
# Theory of N (`ToN`) - Category Island: Exact Signed Compass Contractions,
# Unified `compassExchCat`, 2-Wire Bilateral Trade & Adelic Spin Wallets
# (`categories/spin_exchange.bend`)
#
# Built directly on `categories/rationals.bend`, `categories/polynomials.bend`,
# `categories/naturals.bend`, `categories/shells.bend`, and Kernel Pillars
# (`primes.bend`, `entropy.bend`, `equidynamics.bend`, `wallets.bend`,
# `gauge.bend`, `time.bend`, `compass.bend`) in 100% pure Bend 2: ZERO axioms,
# ZERO Classical, ZERO `?TODO`, ZERO `@unsafe`, mandatory termination.
#
# Consolidates the clean spin-contraction, bilateral-trade, and multi-place
# adelic wallet machinery with the unified exact signed 1-wire spin exchange
# category `compassExchCat` (dropping the old buggy unsigned `SpinMorph` /
# `spinExchCat`):
#   1. Unsigned Spin Contraction Channels (`SpinContraction`, `applyContraction`,
#      `contractionErased`, `hecke_erasure_exact_balance`,
#      `hecke_strict_entropy_drop`, `hecke_no_undo_after_erasure`,
#      `hecke3Contraction`, `hecke5Contraction`, `applyContraction_decreases`).
#   2. Exact Signed Compass Contractions (`-1 < c < 1`, flipping the spin axis
#      `u -> -u` iff `c < 0`, closed under composition).
#   3. Canonical Hurwitz Prime Contractions (T3 = -1/3, T5 = -1/15, T7 = +3/7)
#      & Infinite Anti-Boredom Breaker Family (`M + i`).
#   4. Unified 1-Wire Compass Exchange Category (`CompassMorph`, `compassExchCat`,
#      `compass_shell_not_iso`, canonical unique prime factorization &
#      anti-boredom escape into fresh irreversible morphisms).
#   5. 2-Wire Monoidal Web (`A ⊗ B`), Interchange Law & Coupled Bilateral Trade
#      (`TwoSpin`, `TradeWeight`, `runBilateralTrade`,
#      `bilateral_trade_conserves_total_spin`, `bilateral_trade_erasure_balance`,
#      `TwoSpinMorph` over `CompassMorph`, `twoSpinExchCat`, `interchange_law`,
#      `par_erasure_additive`, `bilateral_trade_strict_drop`,
#      `bilateral_trade_zero_erasure_forces_eq`, `bilateral_trade_not_iso`,
#      `marginalize_wire1_le`).
#   6. Multi-Place Adelic Spin Wallets (`PlaceSpin`, `adelicNegentropy`,
#      `adelicRadiusSqSum`, `adelicDissipation`, `AllPlacesHeatDeath`,
#      `AllGammaGe`, `adelic_wallet_negentropy_nonneg`,
#      `adelic_wallet_zero_forces_global_heat_death`,
#      `adelic_wallet_global_log_sobolev`).
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Spin Contraction Channels (`r ↦ c·r`) & Exact Erasure Balance
# ----------------------------------------------------------------------------

type SpinContraction is Data:
  SpinContraction{
    wPlus: B.PosQ,
    wMinus: B.PosQ,
    wSum_one: B.Q.eq(B.Q.add(B.Q.of_posq(wPlus), B.Q.of_posq(wMinus)), B.Q.one()),
    c: B.Q,
    c_eq: B.Q.eq(c, B.Q.sub(B.Q.of_posq(wPlus), B.Q.of_posq(wMinus))),
    c_nonneg: B.Q.nonneg(c)
  }

def SpinContraction.wPlus(C: SpinContraction) -> B.PosQ:
  SpinContraction{wPlus, _, _, _, _, _} = C
  wPlus

def SpinContraction.wMinus(C: SpinContraction) -> B.PosQ:
  SpinContraction{_, wMinus, _, _, _, _} = C
  wMinus

def SpinContraction.wSum_one(+C: SpinContraction) -> B.Q.eq(B.Q.add(B.Q.of_posq(SpinContraction.wPlus(C)), B.Q.of_posq(SpinContraction.wMinus(C))), B.Q.one()):
  match C:
    case SpinContraction{_, _, wSum_one, _, _, _}:
      wSum_one

def SpinContraction.c(C: SpinContraction) -> B.Q:
  SpinContraction{_, _, _, c, _, _} = C
  c

def SpinContraction.c_eq(+C: SpinContraction) -> B.Q.eq(SpinContraction.c(C), B.Q.sub(B.Q.of_posq(SpinContraction.wPlus(C)), B.Q.of_posq(SpinContraction.wMinus(C)))):
  match C:
    case SpinContraction{_, _, _, _, c_eq, _}:
      c_eq

def SpinContraction.c_nonneg(+C: SpinContraction) -> B.Q.nonneg(SpinContraction.c(C)):
  match C:
    case SpinContraction{_, _, _, _, _, c_nonneg}:
      c_nonneg

def applyContraction.pPlus_eq(+C: SpinContraction, +s: T.SpinState) -> B.Q.eq(
  B.Q.of_posq(B.PosQ.add(B.PosQ.mul(SpinContraction.wPlus(C), T.SpinState.pPlus(s)), B.PosQ.mul(SpinContraction.wMinus(C), T.SpinState.pMinus(s)))),
  B.Q.mul(B.Q.half(), B.Q.add(B.Q.one(), B.Q.mul(SpinContraction.c(C), T.SpinState.r(s))))
):
  match s:
    case T.SpinState{_, _, _, +r, _, +pP, +pM, hpP, hpM}:
      +wP = SpinContraction.wPlus(C)
      +wM = SpinContraction.wMinus(C)
      +a1 = B.PosQ.mul(wP, pP)
      +a2 = B.PosQ.mul(wM, pM)
      hAdd = B.PosQ.q_add(a1, a2)
      hM1 = B.PosQ.q_mul(wP, pP)
      hM2 = B.PosQ.q_mul(wM, pM)
      hSum = SpinContraction.wSum_one(C)
      hC = SpinContraction.c_eq(C)
      +env = {
        Con{B.Q.of_posq(B.PosQ.add(a1, a2)),
        Con{B.Q.of_posq(a1),
        Con{B.Q.of_posq(a2),
        Con{B.Q.of_posq(wP),
        Con{B.Q.of_posq(wM),
        Con{B.Q.of_posq(pP),
        Con{B.Q.of_posq(pM),
        Con{SpinContraction.c(C),
        Con{r, Nil{}}}}}}}}}} : R.QEnv()}
      R.Ring.q_eq_ideal(
        env,
        R.QV{0},
        R.QMul{R.QC{B.Q.half()}, R.QAdd{R.QC{B.Q.one()}, R.QMul{R.QV{7}, R.QV{8}}}},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}, hAdd},
          Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QMul{R.QV{3}, R.QV{5}}, hM1},
            Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{2}, R.QMul{R.QV{4}, R.QV{6}}, hM2},
              Con{R.EqHyp{R.QV{3}, R.QV{5}, R.QMul{R.QC{B.Q.half()}, R.QAdd{R.QC{B.Q.one()}, R.QV{8}}}, hpP},
                Con{R.EqHyp{R.QV{4}, R.QV{6}, R.QMul{R.QC{B.Q.half()}, R.QSub{R.QC{B.Q.one()}, R.QV{8}}}, hpM},
                  Con{R.EqHyp{R.QC{B.Q.half()}, R.QAdd{R.QV{3}, R.QV{4}}, R.QC{B.Q.one()}, hSum},
                    Con{R.EqHyp{R.QNeg{R.QMul{R.QC{B.Q.half()}, R.QV{8}}}, R.QV{7}, R.QSub{R.QV{3}, R.QV{4}}, hC}, Nil{}}}}}}}},
        {==})

def applyContraction.pMinus_eq(+C: SpinContraction, +s: T.SpinState) -> B.Q.eq(
  B.Q.of_posq(B.PosQ.add(B.PosQ.mul(SpinContraction.wMinus(C), T.SpinState.pPlus(s)), B.PosQ.mul(SpinContraction.wPlus(C), T.SpinState.pMinus(s)))),
  B.Q.mul(B.Q.half(), B.Q.sub(B.Q.one(), B.Q.mul(SpinContraction.c(C), T.SpinState.r(s))))
):
  match s:
    case T.SpinState{_, _, _, +r, _, +pP, +pM, hpP, hpM}:
      +wP = SpinContraction.wPlus(C)
      +wM = SpinContraction.wMinus(C)
      +a3 = B.PosQ.mul(wM, pP)
      +a4 = B.PosQ.mul(wP, pM)
      hAdd = B.PosQ.q_add(a3, a4)
      hM1 = B.PosQ.q_mul(wM, pP)
      hM2 = B.PosQ.q_mul(wP, pM)
      hSum = SpinContraction.wSum_one(C)
      hC = SpinContraction.c_eq(C)
      +env = {
        Con{B.Q.of_posq(B.PosQ.add(a3, a4)),
        Con{B.Q.of_posq(a3),
        Con{B.Q.of_posq(a4),
        Con{B.Q.of_posq(wP),
        Con{B.Q.of_posq(wM),
        Con{B.Q.of_posq(pP),
        Con{B.Q.of_posq(pM),
        Con{SpinContraction.c(C),
        Con{r, Nil{}}}}}}}}}} : R.QEnv()}
      R.Ring.q_eq_ideal(
        env,
        R.QV{0},
        R.QMul{R.QC{B.Q.half()}, R.QSub{R.QC{B.Q.one()}, R.QMul{R.QV{7}, R.QV{8}}}},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}, hAdd},
          Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QMul{R.QV{4}, R.QV{5}}, hM1},
            Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{2}, R.QMul{R.QV{3}, R.QV{6}}, hM2},
              Con{R.EqHyp{R.QV{4}, R.QV{5}, R.QMul{R.QC{B.Q.half()}, R.QAdd{R.QC{B.Q.one()}, R.QV{8}}}, hpP},
                Con{R.EqHyp{R.QV{3}, R.QV{6}, R.QMul{R.QC{B.Q.half()}, R.QSub{R.QC{B.Q.one()}, R.QV{8}}}, hpM},
                  Con{R.EqHyp{R.QC{B.Q.half()}, R.QAdd{R.QV{3}, R.QV{4}}, R.QC{B.Q.one()}, hSum},
                    Con{R.EqHyp{R.QMul{R.QC{B.Q.half()}, R.QV{8}}, R.QV{7}, R.QSub{R.QV{3}, R.QV{4}}, hC}, Nil{}}}}}}}},
        {==})

def applyContraction(+C: SpinContraction, +s: T.SpinState) -> T.SpinState:
  +u = T.SpinState.axis(s)
  T.SpinState{
    B.HQ.neg(u),
    P.hNeg_pure(u, T.SpinState.axis_pure(s)),
    B.Q.eq_trans(B.HQ.norm_sq(B.HQ.neg(u)), B.HQ.norm_sq(u), B.Q.one(), P.hNormSq_neg(u), T.SpinState.axis_unit(s)),
    B.Q.mul(SpinContraction.c(C), T.SpinState.r(s)),
    B.Q.mul_nonneg(SpinContraction.c(C), T.SpinState.r(s), SpinContraction.c_nonneg(C), T.SpinState.r_nonneg(s)),
    B.PosQ.add(B.PosQ.mul(SpinContraction.wPlus(C), T.SpinState.pPlus(s)), B.PosQ.mul(SpinContraction.wMinus(C), T.SpinState.pMinus(s))),
    B.PosQ.add(B.PosQ.mul(SpinContraction.wMinus(C), T.SpinState.pPlus(s)), B.PosQ.mul(SpinContraction.wPlus(C), T.SpinState.pMinus(s))),
    applyContraction.pPlus_eq(C, s),
    applyContraction.pMinus_eq(C, s)
  }

def contractionErased(~L: E.LogSystem, +C: SpinContraction, +s: T.SpinState) -> B.Q:
  +wP = SpinContraction.wPlus(C)
  +wM = SpinContraction.wMinus(C)
  +pP = T.SpinState.pPlus(s)
  +pM = T.SpinState.pMinus(s)
  +h = B.PosQ.half()
  B.Q.add(
    E.erasedInfo(~L, B.PosQ.mul(wP, pP), B.PosQ.mul(wP, h), B.PosQ.mul(wM, pM), B.PosQ.mul(wM, h)),
    E.erasedInfo(~L, B.PosQ.mul(wM, pP), B.PosQ.mul(wM, h), B.PosQ.mul(wP, pM), B.PosQ.mul(wP, h)))

def posAdd_weights_mul(+C: SpinContraction, +h: B.PosQ) -> B.PosQ.eq(B.PosQ.add(B.PosQ.mul(SpinContraction.wPlus(C), h), B.PosQ.mul(SpinContraction.wMinus(C), h)), h):
  +wP = SpinContraction.wPlus(C)
  +wM = SpinContraction.wMinus(C)
  +a = B.PosQ.mul(wP, h)
  +b = B.PosQ.mul(wM, h)
  hAdd = B.PosQ.q_add(a, b)
  hM1 = B.PosQ.q_mul(wP, h)
  hM2 = B.PosQ.q_mul(wM, h)
  hSum = SpinContraction.wSum_one(C)
  +env = {
    Con{B.Q.of_posq(B.PosQ.add(a, b)),
    Con{B.Q.of_posq(a),
    Con{B.Q.of_posq(b),
    Con{B.Q.of_posq(wP),
    Con{B.Q.of_posq(wM),
    Con{B.Q.of_posq(h), Nil{}}}}}}} : R.QEnv()}
  hQ = R.Ring.q_eq_ideal(
    env,
    R.QV{0},
    R.QV{5},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}, hAdd},
      Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QMul{R.QV{3}, R.QV{5}}, hM1},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{2}, R.QMul{R.QV{4}, R.QV{5}}, hM2},
          Con{R.EqHyp{R.QV{5}, R.QAdd{R.QV{3}, R.QV{4}}, R.QC{B.Q.one()}, hSum}, Nil{}}}}},
    {==})
  B.PosQ.eq_of_q_eq(B.PosQ.add(a, b), h, hQ)

def posInv_congr(+b: B.PosQ, +b2: B.PosQ, h: B.PosQ.eq(b, b2)) -> B.PosQ.eq(B.PosQ.inv(b), B.PosQ.inv(b2)):
  match b b2 h:
    case B.PosQ{bn, bd} B.PosQ{b2n, b2d} h:
      Equal.trans(B.Pos,
        B.Pos.mul(bd, b2n),
        B.Pos.mul(b2n, bd),
        B.Pos.mul(b2d, bn),
        B.Pos.mul_comm(bd, b2n),
        Equal.trans(B.Pos,
          B.Pos.mul(b2n, bd),
          B.Pos.mul(bn, b2d),
          B.Pos.mul(b2d, bn),
          Equal.sym(B.Pos, B.Pos.mul(bn, b2d), B.Pos.mul(b2n, bd), h),
          B.Pos.mul_comm(bn, b2d)))

def posDiv_congr_right(+a: B.PosQ, +b: B.PosQ, +b2: B.PosQ, h: B.PosQ.eq(b, b2)) -> B.PosQ.eq(B.PosQ.div(a, b), B.PosQ.div(a, b2)):
  W.PosQ.mul_congr(a, a, B.PosQ.inv(b), B.PosQ.inv(b2), B.PosQ.eq_refl(a), posInv_congr(b, b2, h))

def spinNegentropy_unfold(~L: E.LogSystem, +s: T.SpinState) -> B.Q.eq(
  T.spinNegentropy(~L, s),
  B.Q.add(E.klTerm(~L, T.SpinState.pPlus(s), B.PosQ.half()), E.klTerm(~L, T.SpinState.pMinus(s), B.PosQ.half()))
):
  +kP = E.klTerm(~L, T.SpinState.pPlus(s), B.PosQ.half())
  +kM = E.klTerm(~L, T.SpinState.pMinus(s), B.PosQ.half())
  B.Q.add_congr(kP, kP, B.Q.add(kM, B.Q.zero()), kM, B.Q.eq_refl(kP), B.Q.add_zero_r(kM))

def qLinear4(
  +kP: B.Q, +kM: B.Q, +cP: B.Q, +cM: B.Q, +e1: B.Q, +e2: B.Q, +wp: B.Q, +wm: B.Q,
  hW: B.Q.eq(B.Q.add(wp, wm), B.Q.one()),
  h1: B.Q.eq(B.Q.add(B.Q.mul(wp, kP), B.Q.mul(wm, kM)), B.Q.add(cP, e1)),
  h2: B.Q.eq(B.Q.add(B.Q.mul(wm, kP), B.Q.mul(wp, kM)), B.Q.add(cM, e2))
) -> B.Q.eq(B.Q.add(kP, kM), B.Q.add(B.Q.add(cP, cM), B.Q.add(e1, e2))):
  +env = {Con{kP, Con{kM, Con{cP, Con{cM, Con{e1, Con{e2, Con{wp, Con{wm, Nil{}}}}}}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(
    env,
    R.QAdd{R.QV{0}, R.QV{1}},
    R.QAdd{R.QAdd{R.QV{2}, R.QV{3}}, R.QAdd{R.QV{4}, R.QV{5}}},
    Con{R.EqHyp{R.QNeg{R.QAdd{R.QV{0}, R.QV{1}}}, R.QAdd{R.QV{6}, R.QV{7}}, R.QC{B.Q.one()}, hW},
      Con{R.EqHyp{R.QC{B.Q.one()}, R.QAdd{R.QMul{R.QV{6}, R.QV{0}}, R.QMul{R.QV{7}, R.QV{1}}}, R.QAdd{R.QV{2}, R.QV{4}}, h1},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QAdd{R.QMul{R.QV{7}, R.QV{0}}, R.QMul{R.QV{6}, R.QV{1}}}, R.QAdd{R.QV{3}, R.QV{5}}, h2}, Nil{}}}},
    {==})

def hecke_erasure_exact_balance(~L: E.LogSystem, +C: SpinContraction, +s: T.SpinState) -> B.Q.eq(
  T.spinNegentropy(~L, s),
  B.Q.add(T.spinNegentropy(~L, applyContraction(C, s)), contractionErased(~L, C, s))
):
  +wP = SpinContraction.wPlus(C)
  +wM = SpinContraction.wMinus(C)
  +pP = T.SpinState.pPlus(s)
  +pM = T.SpinState.pMinus(s)
  +h = B.PosQ.half()
  +a1 = B.PosQ.mul(wP, pP)
  +b1 = B.PosQ.mul(wP, h)
  +a2 = B.PosQ.mul(wM, pM)
  +b2 = B.PosQ.mul(wM, h)
  +a3 = B.PosQ.mul(wM, pP)
  +b3 = B.PosQ.mul(wM, h)
  +a4 = B.PosQ.mul(wP, pM)
  +b4 = B.PosQ.mul(wP, h)
  +hB = posAdd_weights_mul(C, h)
  hBp = B.PosQ.eq_of_q_eq(
    B.PosQ.add(b3, b4), h,
    B.Q.eq_trans(
      B.Q.of_posq(B.PosQ.add(b3, b4)),
      B.Q.add(B.Q.of_posq(b3), B.Q.of_posq(b4)),
      B.Q.of_posq(h),
      B.PosQ.q_add(b3, b4),
      B.Q.eq_trans(
        B.Q.add(B.Q.of_posq(b3), B.Q.of_posq(b4)),
        B.Q.add(B.Q.of_posq(b1), B.Q.of_posq(b2)),
        B.Q.of_posq(h),
        B.Q.add_comm(B.Q.of_posq(b3), B.Q.of_posq(b4)),
        B.Q.eq_trans(
          B.Q.add(B.Q.of_posq(b1), B.Q.of_posq(b2)),
          B.Q.of_posq(B.PosQ.add(b1, b2)),
          B.Q.of_posq(h),
          B.Q.eq_sym(B.Q.of_posq(B.PosQ.add(b1, b2)), B.Q.add(B.Q.of_posq(b1), B.Q.of_posq(b2)), B.PosQ.q_add(b1, b2)),
          B.PosQ.q_eq_of_eq(B.PosQ.add(b1, b2), h, hB)))))
  +kP = E.klTerm(~L, pP, h)
  +kM = E.klTerm(~L, pM, h)
  +cP = E.klTerm(~L, B.PosQ.add(a1, a2), h)
  +cM = E.klTerm(~L, B.PosQ.add(a3, a4), h)
  +e1 = E.erasedInfo(~L, a1, b1, a2, b2)
  +e2 = E.erasedInfo(~L, a3, b3, a4, b4)
  hS1 = B.Q.add_congr(
    E.klTerm(~L, a1, b1), B.Q.mul(B.Q.of_posq(wP), kP),
    E.klTerm(~L, a2, b2), B.Q.mul(B.Q.of_posq(wM), kM),
    E.klTerm_scale(~L, wP, pP, h),
    E.klTerm_scale(~L, wM, pM, h))
  hS2 = B.Q.add_congr(
    E.klTerm(~L, a3, b3), B.Q.mul(B.Q.of_posq(wM), kP),
    E.klTerm(~L, a4, b4), B.Q.mul(B.Q.of_posq(wP), kM),
    E.klTerm_scale(~L, wM, pP, h),
    E.klTerm_scale(~L, wP, pM, h))
  hC1 = B.Q.mul_congr_r(
    B.Q.of_posq(B.PosQ.add(a1, a2)),
    E.LogSystem.ln(L, B.PosQ.div(B.PosQ.add(a1, a2), B.PosQ.add(b1, b2))),
    E.LogSystem.ln(L, B.PosQ.div(B.PosQ.add(a1, a2), h)),
    E.LogSystem.ln_congr(L, B.PosQ.div(B.PosQ.add(a1, a2), B.PosQ.add(b1, b2)), B.PosQ.div(B.PosQ.add(a1, a2), h),
      posDiv_congr_right(B.PosQ.add(a1, a2), B.PosQ.add(b1, b2), h, hB)))
  hC2 = B.Q.mul_congr_r(
    B.Q.of_posq(B.PosQ.add(a3, a4)),
    E.LogSystem.ln(L, B.PosQ.div(B.PosQ.add(a3, a4), B.PosQ.add(b3, b4))),
    E.LogSystem.ln(L, B.PosQ.div(B.PosQ.add(a3, a4), h)),
    E.LogSystem.ln_congr(L, B.PosQ.div(B.PosQ.add(a3, a4), B.PosQ.add(b3, b4)), B.PosQ.div(B.PosQ.add(a3, a4), h),
      posDiv_congr_right(B.PosQ.add(a3, a4), B.PosQ.add(b3, b4), h, hBp)))
  h1 = B.Q.eq_trans(
    B.Q.add(B.Q.mul(B.Q.of_posq(wP), kP), B.Q.mul(B.Q.of_posq(wM), kM)),
    B.Q.add(E.klTerm(~L, a1, b1), E.klTerm(~L, a2, b2)),
    B.Q.add(cP, e1),
    B.Q.eq_sym(B.Q.add(E.klTerm(~L, a1, b1), E.klTerm(~L, a2, b2)), B.Q.add(B.Q.mul(B.Q.of_posq(wP), kP), B.Q.mul(B.Q.of_posq(wM), kM)), hS1),
    B.Q.eq_trans(
      B.Q.add(E.klTerm(~L, a1, b1), E.klTerm(~L, a2, b2)),
      B.Q.add(E.klTerm(~L, B.PosQ.add(a1, a2), B.PosQ.add(b1, b2)), e1),
      B.Q.add(cP, e1),
      E.exact_erasure_balance(~L, a1, b1, a2, b2),
      B.Q.add_congr(E.klTerm(~L, B.PosQ.add(a1, a2), B.PosQ.add(b1, b2)), cP, e1, e1, hC1, B.Q.eq_refl(e1))))
  h2 = B.Q.eq_trans(
    B.Q.add(B.Q.mul(B.Q.of_posq(wM), kP), B.Q.mul(B.Q.of_posq(wP), kM)),
    B.Q.add(E.klTerm(~L, a3, b3), E.klTerm(~L, a4, b4)),
    B.Q.add(cM, e2),
    B.Q.eq_sym(B.Q.add(E.klTerm(~L, a3, b3), E.klTerm(~L, a4, b4)), B.Q.add(B.Q.mul(B.Q.of_posq(wM), kP), B.Q.mul(B.Q.of_posq(wP), kM)), hS2),
    B.Q.eq_trans(
      B.Q.add(E.klTerm(~L, a3, b3), E.klTerm(~L, a4, b4)),
      B.Q.add(E.klTerm(~L, B.PosQ.add(a3, a4), B.PosQ.add(b3, b4)), e2),
      B.Q.add(cM, e2),
      E.exact_erasure_balance(~L, a3, b3, a4, b4),
      B.Q.add_congr(E.klTerm(~L, B.PosQ.add(a3, a4), B.PosQ.add(b3, b4)), cM, e2, e2, hC2, B.Q.eq_refl(e2))))
  B.Q.eq_trans(
    T.spinNegentropy(~L, s),
    B.Q.add(kP, kM),
    B.Q.add(T.spinNegentropy(~L, applyContraction(C, s)), B.Q.add(e1, e2)),
    spinNegentropy_unfold(~L, s),
    B.Q.eq_trans(
      B.Q.add(kP, kM),
      B.Q.add(B.Q.add(cP, cM), B.Q.add(e1, e2)),
      B.Q.add(T.spinNegentropy(~L, applyContraction(C, s)), B.Q.add(e1, e2)),
      qLinear4(kP, kM, cP, cM, e1, e2, B.Q.of_posq(wP), B.Q.of_posq(wM), SpinContraction.wSum_one(C), h1, h2),
      B.Q.add_congr(
        B.Q.add(cP, cM), T.spinNegentropy(~L, applyContraction(C, s)),
        B.Q.add(e1, e2), B.Q.add(e1, e2),
        B.Q.eq_sym(T.spinNegentropy(~L, applyContraction(C, s)), B.Q.add(cP, cM), spinNegentropy_unfold(~L, applyContraction(C, s))),
        B.Q.eq_refl(B.Q.add(e1, e2)))))

def hecke_strict_entropy_drop.diff1(
  +C: SpinContraction,
  +s: T.SpinState,
  hOrd: B.Q.pos(T.SpinState.r(s)),
  hEq: B.PosQ.eq(
    B.PosQ.mul(B.PosQ.mul(SpinContraction.wPlus(C), T.SpinState.pPlus(s)), B.PosQ.mul(SpinContraction.wMinus(C), B.PosQ.half())),
    B.PosQ.mul(B.PosQ.mul(SpinContraction.wMinus(C), T.SpinState.pMinus(s)), B.PosQ.mul(SpinContraction.wPlus(C), B.PosQ.half())))
) -> Empty:
  +wP = SpinContraction.wPlus(C)
  +wM = SpinContraction.wMinus(C)
  +pP = T.SpinState.pPlus(s)
  +pM = T.SpinState.pMinus(s)
  +h = B.PosQ.half()
  +a1 = B.PosQ.mul(wP, pP)
  +b1 = B.PosQ.mul(wP, h)
  +a2 = B.PosQ.mul(wM, pM)
  +b2 = B.PosQ.mul(wM, h)
  hPosW = B.Q.pos_mul_pos(
    B.Q.of_posq(wP),
    B.Q.mul(B.Q.of_posq(wM), B.Q.of_posq(h)),
    B.PosQ.q_pos(wP),
    B.Q.pos_mul_pos(B.Q.of_posq(wM), B.Q.of_posq(h), B.PosQ.q_pos(wM), B.PosQ.q_pos(h)))
  +env = {
    Con{B.Q.of_posq(B.PosQ.mul(a1, b2)),
    Con{B.Q.of_posq(B.PosQ.mul(a2, b1)),
    Con{B.Q.of_posq(a1),
    Con{B.Q.of_posq(b2),
    Con{B.Q.of_posq(a2),
    Con{B.Q.of_posq(b1),
    Con{B.Q.of_posq(wP),
    Con{B.Q.of_posq(wM),
    Con{B.Q.of_posq(pP),
    Con{B.Q.of_posq(pM),
    Con{B.Q.of_posq(h),
    Con{T.SpinState.r(s), Nil{}}}}}}}}}}}}} : R.QEnv()}
  +wExpr = {R.QMul{R.QV{6}, R.QMul{R.QV{7}, R.QV{10}}} : R.QExpr}
  R.Ring.q_refute(
    env,
    R.LtHyp{wExpr, hPosW, R.QC{B.Q.zero()}, R.QV{11}, hOrd},
    B.Q.zero(),
    B.Q.nonneg_zero(),
    Nil{},
    Con{R.EqHyp{wExpr, R.QSub{R.QV{8}, R.QV{9}}, R.QV{11}, T.spin_eigen_diff(s)},
      Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{0}, R.QV{1}, B.PosQ.q_eq_of_eq(B.PosQ.mul(a1, b2), B.PosQ.mul(a2, b1), hEq)},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QMul{R.QV{2}, R.QV{3}}, B.PosQ.q_mul(a1, b2)},
          Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{1}, R.QMul{R.QV{4}, R.QV{5}}, B.PosQ.q_mul(a2, b1)},
            Con{R.EqHyp{R.QV{3}, R.QV{2}, R.QMul{R.QV{6}, R.QV{8}}, B.PosQ.q_mul(wP, pP)},
              Con{R.EqHyp{R.QMul{R.QV{6}, R.QV{8}}, R.QV{3}, R.QMul{R.QV{7}, R.QV{10}}, B.PosQ.q_mul(wM, h)},
                Con{R.EqHyp{R.QNeg{R.QV{5}}, R.QV{4}, R.QMul{R.QV{7}, R.QV{9}}, B.PosQ.q_mul(wM, pM)},
                  Con{R.EqHyp{R.QNeg{R.QMul{R.QV{7}, R.QV{9}}}, R.QV{5}, R.QMul{R.QV{6}, R.QV{10}}, B.PosQ.q_mul(wP, h)}, Nil{}}}}}}}}},
    Nil{},
    {==})

def hecke_strict_entropy_drop(
  ~L: E.LogSystem,
  +C: SpinContraction,
  +s: T.SpinState,
  hOrd: B.Q.pos(T.SpinState.r(s))
) -> B.Q.lt(T.spinNegentropy(~L, applyContraction(C, s)), T.spinNegentropy(~L, s)):
  +wP = SpinContraction.wPlus(C)
  +wM = SpinContraction.wMinus(C)
  +pP = T.SpinState.pPlus(s)
  +pM = T.SpinState.pMinus(s)
  +h = B.PosQ.half()
  +a1 = B.PosQ.mul(wP, pP)
  +b1 = B.PosQ.mul(wP, h)
  +a2 = B.PosQ.mul(wM, pM)
  +b2 = B.PosQ.mul(wM, h)
  +a3 = B.PosQ.mul(wM, pP)
  +b3 = B.PosQ.mul(wM, h)
  +a4 = B.PosQ.mul(wP, pM)
  +b4 = B.PosQ.mul(wP, h)
  hE1 = E.strict_erasure_positive(~L, a1, b1, a2, b2, hEq => hecke_strict_entropy_drop.diff1(C, s, hOrd, hEq))
  hE2 = E.erasedInfo_nonneg(~L, a3, b3, a4, b4)
  hBal = hecke_erasure_exact_balance(~L, C, s)
  +env = {
    Con{T.spinNegentropy(~L, s),
    Con{T.spinNegentropy(~L, applyContraction(C, s)),
    Con{E.erasedInfo(~L, a1, b1, a2, b2),
    Con{E.erasedInfo(~L, a3, b3, a4, b4), Nil{}}}}} : R.QEnv()}
  R.Ring.q_lt_farkas(
    env,
    R.QV{1},
    R.QV{0},
    R.LtHyp{R.QC{B.Q.one()}, B.Q.pos_one(), R.QC{B.Q.zero()}, R.QV{2}, hE1},
    B.Q.zero(),
    B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), R.QC{B.Q.zero()}, R.QV{3}, hE2}, Nil{}},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QAdd{R.QV{1}, R.QAdd{R.QV{2}, R.QV{3}}}, hBal}, Nil{}},
    Nil{},
    {==})

def hecke_no_undo_after_erasure(
  ~L: E.LogSystem,
  +C: SpinContraction,
  +s: T.SpinState,
  +klRecovered: B.Q,
  hOrd: B.Q.pos(T.SpinState.r(s)),
  hDPI: B.Q.le(klRecovered, T.spinNegentropy(~L, applyContraction(C, s)))
) -> B.Not(B.Q.eq(klRecovered, T.spinNegentropy(~L, s))):
  hDrop = hecke_strict_entropy_drop(~L, C, s, hOrd)
  hEq => (
    +p0 = T.spinNegentropy(~L, s)
    +p1 = T.spinNegentropy(~L, applyContraction(C, s))
    hLe = B.Q.le_rw(klRecovered, p0, p1, p1, hEq, B.Q.eq_refl(p1), hDPI)
    B.Q.lt_not_le(p1, p0, hDrop, hLe)
  )

def hecke3Contraction() -> SpinContraction:
  SpinContraction{
    B.PosQ.two_thirds(),
    B.PosQ.third(),
    {==},
    G.qThird(),
    {==},
    B.PosQ.q_nonneg(B.PosQ.third())
  }

def hecke5Contraction() -> SpinContraction:
  SpinContraction{
    B.PosQ.eight_fifteenths(),
    B.PosQ.seven_fifteenths(),
    {==},
    G.qFifteenth(),
    {==},
    B.PosQ.q_nonneg(B.PosQ.fifteenth())
  }

def hecke3_strict_entropy_drop(~L: E.LogSystem, +s: T.SpinState, hOrd: B.Q.pos(T.SpinState.r(s))) -> B.Q.lt(T.spinNegentropy(~L, applyContraction(hecke3Contraction(), s)), T.spinNegentropy(~L, s)):
  hecke_strict_entropy_drop(~L, hecke3Contraction(), s, hOrd)

def hecke5_strict_entropy_drop(~L: E.LogSystem, +s: T.SpinState, hOrd: B.Q.pos(T.SpinState.r(s))) -> B.Q.lt(T.spinNegentropy(~L, applyContraction(hecke5Contraction(), s)), T.spinNegentropy(~L, s)):
  hecke_strict_entropy_drop(~L, hecke5Contraction(), s, hOrd)

def applyContraction_decreases(~L: E.LogSystem, +C: SpinContraction, +s: T.SpinState) -> B.Q.le(T.spinNegentropy(~L, applyContraction(C, s)), T.spinNegentropy(~L, s)):
  +wP = SpinContraction.wPlus(C)
  +wM = SpinContraction.wMinus(C)
  +pP = T.SpinState.pPlus(s)
  +pM = T.SpinState.pMinus(s)
  +h = B.PosQ.half()
  +e1 = E.erasedInfo(~L, B.PosQ.mul(wP, pP), B.PosQ.mul(wP, h), B.PosQ.mul(wM, pM), B.PosQ.mul(wM, h))
  +e2 = E.erasedInfo(~L, B.PosQ.mul(wM, pP), B.PosQ.mul(wM, h), B.PosQ.mul(wP, pM), B.PosQ.mul(wP, h))
  hBal = hecke_erasure_exact_balance(~L, C, s)
  hE1 = E.erasedInfo_nonneg(~L, B.PosQ.mul(wP, pP), B.PosQ.mul(wP, h), B.PosQ.mul(wM, pM), B.PosQ.mul(wM, h))
  hE2 = E.erasedInfo_nonneg(~L, B.PosQ.mul(wM, pP), B.PosQ.mul(wM, h), B.PosQ.mul(wP, pM), B.PosQ.mul(wP, h))
  +env = {Con{T.spinNegentropy(~L, s), Con{T.spinNegentropy(~L, applyContraction(C, s)), Con{e1, Con{e2, Nil{}}}}} : R.QEnv()}
  R.Ring.q_le_farkas(
    env,
    R.QV{1},
    R.QV{0},
    B.Q.zero(),
    B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), R.QC{B.Q.zero()}, R.QV{2}, hE1},
      Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), R.QC{B.Q.zero()}, R.QV{3}, hE2}, Nil{}}},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QAdd{R.QV{1}, R.QAdd{R.QV{2}, R.QV{3}}}, hBal}, Nil{}},
    Nil{},
    {==})

# ----------------------------------------------------------------------------
# 2. Exact Signed Compass Contractions (`-1 < c < 1`)
# ----------------------------------------------------------------------------

# Exact signed spin contraction channel (`-1 < c < 1`, supporting BOTH positive
# eigenvalues like T7 = +3/7 and axis-flipping negative eigenvalues like
# T3 = -1/3 and T5 = -1/15!).
type CompassContraction is Data:
  CompassContraction{
    base: SpinContraction,
    flip: Bool
  }

def CompassContraction.base(cc: CompassContraction) -> SpinContraction:
  CompassContraction{base, _} = cc
  base

def CompassContraction.flip(cc: CompassContraction) -> Bool:
  CompassContraction{_, flip} = cc
  flip

def CompassContraction.c(+cc: CompassContraction) -> B.Q:
  match cc:
    case CompassContraction{+b, True{}}: B.Q.neg(SpinContraction.c(b))
    case CompassContraction{+b, False{}}: SpinContraction.c(b)

def flip_axis(flip: Bool, +u: B.HQ) -> B.HQ:
  match flip:
    case True{}: B.HQ.neg(u)
    case False{}: u

def flip_axis_pure(flip: Bool, +u: B.HQ, hu: B.HQ.is_pure(u)) -> B.HQ.is_pure(flip_axis(flip, u)):
  match flip:
    case True{}: P.hNeg_pure(u, hu)
    case False{}: hu

def flip_axis_unit(flip: Bool, +u: B.HQ, hu: B.HQ.is_unit(u)) -> B.HQ.is_unit(flip_axis(flip, u)):
  match flip:
    case True{}: B.Q.eq_trans(B.HQ.norm_sq(B.HQ.neg(u)), B.HQ.norm_sq(u), B.Q.one(), P.hNormSq_neg(u), hu)
    case False{}: hu

# Exact Bloch vector of a SpinState: `bloch(s) = r • axis`!
def bloch(+s: T.SpinState) -> B.HQ:
  B.HQ.scale(T.SpinState.r(s), T.SpinState.axis(s))

def bloch_is_pure(+s: T.SpinState) -> B.HQ.is_pure(bloch(s)):
  K.pure_scale_is_pure(T.SpinState.r(s), T.SpinState.axis(s), T.SpinState.axis_pure(s))

# Apply a signed CompassContraction to a SpinState:
# keeps exact nonnegative radius `|c| * r` and flips axis `u -> -u` iff `c < 0`!
def applyCompassContraction.go(+flip: Bool, +u: B.HQ, hp: B.HQ.is_pure(u), hu: B.HQ.is_unit(u), +s1: T.SpinState) -> T.SpinState:
  match s1:
    case T.SpinState{_, _, _, +r, hr, +pP, +pM, hpP, hpM}:
      T.SpinState{
        flip_axis(flip, u),
        flip_axis_pure(flip, u, hp),
        flip_axis_unit(flip, u, hu),
        r, hr, pP, pM, hpP, hpM
      }

def applyCompassContraction(+cc: CompassContraction, +s: T.SpinState) -> T.SpinState:
  applyCompassContraction.go(
    CompassContraction.flip(cc),
    T.SpinState.axis(s),
    T.SpinState.axis_pure(s),
    T.SpinState.axis_unit(s),
    applyContraction(CompassContraction.base(cc), s))

# Exact Negentropy Invariance under Axis Flip:
# `spinNegentropy(applyCompassContraction(cc, s)) == spinNegentropy(applyContraction(cc.base, s))`!
def applyCompassContraction_negentropy_eq(~L: E.LogSystem, +cc: CompassContraction, +s: T.SpinState) ->
  B.Q.eq(T.spinNegentropy(~L, applyCompassContraction(cc, s)), T.spinNegentropy(~L, applyContraction(CompassContraction.base(cc), s))):
  B.Q.eq_refl(T.spinNegentropy(~L, applyContraction(CompassContraction.base(cc), s)))

def applyCompassContraction_bloch_eq.neg(+c: B.Q, +r: B.Q, +u: B.HQ) ->
  B.HQ.eq(B.HQ.scale(B.Q.mul(c, r), B.HQ.neg(u)), B.HQ.scale(B.Q.neg(c), B.HQ.scale(r, u))):
  match u:
    case B.HQ{+uw, +ux, +uy, +uz}:
      +env = {Con{c, Con{r, P.h_env1(B.HQ{uw, ux, uy, uz})}} : R.QEnv()}
      +vu = R.HExpr.vars(2, 3, 4, 5)
      P.h_eq_pure(env,
        R.HExpr.scale(R.QMul{R.QV{0}, R.QV{1}}, R.HExpr.neg(vu)),
        R.HExpr.scale(R.QNeg{R.QV{0}}, R.HExpr.scale(R.QV{1}, vu)),
        {==}, {==}, {==}, {==})

# Exact Bloch Vector Action:
# `bloch(applyCompassContraction(cc, s)) == CompassContraction.c(cc) • bloch(s)` TO THE EXACT SIGN!
def applyCompassContraction_bloch_eq(+cc: CompassContraction, +s: T.SpinState) ->
  B.HQ.eq(bloch(applyCompassContraction(cc, s)), B.HQ.scale(CompassContraction.c(cc), bloch(s))):
  match cc:
    case CompassContraction{+b, True{}}:
      applyCompassContraction_bloch_eq.neg(SpinContraction.c(b), T.SpinState.r(s), T.SpinState.axis(s))
    case CompassContraction{+b, False{}}:
      +c = SpinContraction.c(b)
      +r = T.SpinState.r(s)
      +u = T.SpinState.axis(s)
      B.HQ.eq_sym(B.HQ.scale(c, B.HQ.scale(r, u)), B.HQ.scale(B.Q.mul(c, r), u), P.hScale_scale(c, r, u))

# Exact KL Entropy Drop & No-Free-Lunch for EVERY signed CompassContraction!
def compassContraction_decreases(~L: E.LogSystem, +cc: CompassContraction, +s: T.SpinState) ->
  B.Q.le(T.spinNegentropy(~L, applyCompassContraction(cc, s)), T.spinNegentropy(~L, s)):
  applyContraction_decreases(~L, CompassContraction.base(cc), s)

def compassContraction_strict_entropy_drop(~L: E.LogSystem, +cc: CompassContraction, +s: T.SpinState,
  hOrd: B.Q.pos(T.SpinState.r(s))) ->
  B.Q.lt(T.spinNegentropy(~L, applyCompassContraction(cc, s)), T.spinNegentropy(~L, s)):
  hecke_strict_entropy_drop(~L, CompassContraction.base(cc), s, hOrd)

# Composition of ANY two signed CompassContractions is CLOSED (`c(cc1 ∘ cc2) == c(cc1) * c(cc2)`)!
def spinContraction_comp(+c1: SpinContraction, +c2: SpinContraction) -> SpinContraction:
  +wP1 = SpinContraction.wPlus(c1)
  +wM1 = SpinContraction.wMinus(c1)
  +wP2 = SpinContraction.wPlus(c2)
  +wM2 = SpinContraction.wMinus(c2)
  +wP = B.PosQ.add(B.PosQ.mul(wP1, wP2), B.PosQ.mul(wM1, wM2))
  +wM = B.PosQ.add(B.PosQ.mul(wP1, wM2), B.PosQ.mul(wM1, wP2))
  +cc = B.Q.mul(SpinContraction.c(c1), SpinContraction.c(c2))
  +a1 = B.PosQ.mul(wP1, wP2)
  +a2 = B.PosQ.mul(wM1, wM2)
  +b1 = B.PosQ.mul(wP1, wM2)
  +b2 = B.PosQ.mul(wM1, wP2)
  +env = {Con{B.Q.of_posq(wP), Con{B.Q.of_posq(wM), Con{B.Q.of_posq(a1), Con{B.Q.of_posq(a2),
          Con{B.Q.of_posq(b1), Con{B.Q.of_posq(b2), Con{B.Q.of_posq(wP1), Con{B.Q.of_posq(wM1),
          Con{B.Q.of_posq(wP2), Con{B.Q.of_posq(wM2), Con{SpinContraction.c(c1), Con{SpinContraction.c(c2), Nil{}}}}}}}}}}}}} : R.QEnv()}
  +hSum = R.Ring.q_eq_ideal(env, R.QAdd{R.QV{0}, R.QV{1}}, R.QC{B.Q.one()},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QAdd{R.QV{2}, R.QV{3}}, B.PosQ.q_add(a1, a2)},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QAdd{R.QV{4}, R.QV{5}}, B.PosQ.q_add(b1, b2)},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{2}, R.QMul{R.QV{6}, R.QV{8}}, B.PosQ.q_mul(wP1, wP2)},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{3}, R.QMul{R.QV{7}, R.QV{9}}, B.PosQ.q_mul(wM1, wM2)},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{4}, R.QMul{R.QV{6}, R.QV{9}}, B.PosQ.q_mul(wP1, wM2)},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{5}, R.QMul{R.QV{7}, R.QV{8}}, B.PosQ.q_mul(wM1, wP2)},
    Con{R.EqHyp{R.QAdd{R.QV{8}, R.QV{9}}, R.QAdd{R.QV{6}, R.QV{7}}, R.QC{B.Q.one()}, SpinContraction.wSum_one(c1)},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QAdd{R.QV{8}, R.QV{9}}, R.QC{B.Q.one()}, SpinContraction.wSum_one(c2)}, Nil{}}}}}}}}}, {==})
  +hCeq = R.Ring.q_eq_ideal(env, R.QMul{R.QV{10}, R.QV{11}}, R.QSub{R.QV{0}, R.QV{1}},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{0}, R.QAdd{R.QV{2}, R.QV{3}}, B.PosQ.q_add(a1, a2)},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QAdd{R.QV{4}, R.QV{5}}, B.PosQ.q_add(b1, b2)},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{2}, R.QMul{R.QV{6}, R.QV{8}}, B.PosQ.q_mul(wP1, wP2)},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{3}, R.QMul{R.QV{7}, R.QV{9}}, B.PosQ.q_mul(wM1, wM2)},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{4}, R.QMul{R.QV{6}, R.QV{9}}, B.PosQ.q_mul(wP1, wM2)},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{5}, R.QMul{R.QV{7}, R.QV{8}}, B.PosQ.q_mul(wM1, wP2)},
    Con{R.EqHyp{R.QV{11}, R.QV{10}, R.QSub{R.QV{6}, R.QV{7}}, SpinContraction.c_eq(c1)},
    Con{R.EqHyp{R.QSub{R.QV{6}, R.QV{7}}, R.QV{11}, R.QSub{R.QV{8}, R.QV{9}}, SpinContraction.c_eq(c2)}, Nil{}}}}}}}}}, {==})
  +hCnn = B.Q.mul_nonneg(SpinContraction.c(c1), SpinContraction.c(c2),
    SpinContraction.c_nonneg(c1), SpinContraction.c_nonneg(c2))
  SpinContraction{wP, wM, hSum, cc, hCeq, hCnn}

def compassContraction_comp(+cc1: CompassContraction, +cc2: CompassContraction) -> CompassContraction:
  CompassContraction{
    spinContraction_comp(CompassContraction.base(cc1), CompassContraction.base(cc2)),
    Bool.xor(CompassContraction.flip(cc1), CompassContraction.flip(cc2))
  }

def compassContraction_comp_c_eq(+cc1: CompassContraction, +cc2: CompassContraction) ->
  B.Q.eq(CompassContraction.c(compassContraction_comp(cc1, cc2)),
         B.Q.mul(CompassContraction.c(cc1), CompassContraction.c(cc2))):
  match cc1 cc2:
    case CompassContraction{+b1, True{}} CompassContraction{+b2, True{}}:
      R.Ring.q_eq({Con{SpinContraction.c(b1), Con{SpinContraction.c(b2), Nil{}}} : R.QEnv()},
        R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QNeg{R.QV{0}}, R.QNeg{R.QV{1}}}, {==})
    case CompassContraction{+b1, True{}} CompassContraction{+b2, False{}}:
      R.Ring.q_eq({Con{SpinContraction.c(b1), Con{SpinContraction.c(b2), Nil{}}} : R.QEnv()},
        R.QNeg{R.QMul{R.QV{0}, R.QV{1}}}, R.QMul{R.QNeg{R.QV{0}}, R.QV{1}}, {==})
    case CompassContraction{+b1, False{}} CompassContraction{+b2, True{}}:
      R.Ring.q_eq({Con{SpinContraction.c(b1), Con{SpinContraction.c(b2), Nil{}}} : R.QEnv()},
        R.QNeg{R.QMul{R.QV{0}, R.QV{1}}}, R.QMul{R.QV{0}, R.QNeg{R.QV{1}}}, {==})
    case CompassContraction{+b1, False{}} CompassContraction{+b2, False{}}:
      B.Q.eq_refl(B.Q.mul(SpinContraction.c(b1), SpinContraction.c(b2)))

# Build a signed `CompassContraction` from ANY positive rational pair (wP, wM)
# summing to 1 (`wP - wM` can be positive, zero, or negative!):
def mk_compass_contraction.go(+wP: B.PosQ, +wM: B.PosQ,
  hsum: B.Q.eq(B.Q.add(B.Q.of_posq(wP), B.Q.of_posq(wM)), B.Q.one()),
  cmp: B.POr<&2, &2, B.Q.le(B.Q.of_posq(wM), B.Q.of_posq(wP)), B.Q.le(B.Q.of_posq(wP), B.Q.of_posq(wM))>) ->
  CompassContraction:
  match cmp:
    case B.OrL{hle}:
      CompassContraction{
        SpinContraction{wP, wM, hsum, B.Q.sub(B.Q.of_posq(wP), B.Q.of_posq(wM)),
          B.Q.eq_refl(B.Q.sub(B.Q.of_posq(wP), B.Q.of_posq(wM))),
          B.Q.nonneg_sub_of_le(B.Q.of_posq(wM), B.Q.of_posq(wP), hle)},
        False{}}
    case B.OrR{hge}:
      +hsum_sw = B.Q.eq_trans(B.Q.add(B.Q.of_posq(wM), B.Q.of_posq(wP)),
        B.Q.add(B.Q.of_posq(wP), B.Q.of_posq(wM)), B.Q.one(),
        B.Q.add_comm(B.Q.of_posq(wM), B.Q.of_posq(wP)), hsum)
      CompassContraction{
        SpinContraction{wM, wP, hsum_sw, B.Q.sub(B.Q.of_posq(wM), B.Q.of_posq(wP)),
          B.Q.eq_refl(B.Q.sub(B.Q.of_posq(wM), B.Q.of_posq(wP))),
          B.Q.nonneg_sub_of_le(B.Q.of_posq(wP), B.Q.of_posq(wM), hge)},
        True{}}

def q_le_total.go(+a: B.Q, +b: B.Q,
  t: B.POr<&2, &2, B.Q.lt(a, b), B.POr<&2, &2, B.Q.eq(a, b), B.Q.lt(b, a)>>) ->
  B.POr<&2, &2, B.Q.le(a, b), B.Q.le(b, a)>:
  match t:
    case B.OrL{hlt}: B.OrL{B.Q.le_of_lt(a, b, hlt)}
    case B.OrR{B.OrL{heq}}: B.OrL{B.Q.le_of_eq(a, b, heq)}
    case B.OrR{B.OrR{hgt}}: B.OrR{B.Q.le_of_lt(b, a, hgt)}

def q_le_total(+a: B.Q, +b: B.Q) -> B.POr<&2, &2, B.Q.le(a, b), B.Q.le(b, a)>:
  q_le_total.go(a, b, B.Q.tri(a, b))

def mk_compass_contraction(+wP: B.PosQ, +wM: B.PosQ,
  hsum: B.Q.eq(B.Q.add(B.Q.of_posq(wP), B.Q.of_posq(wM)), B.Q.one())) -> CompassContraction:
  mk_compass_contraction.go(wP, wM, hsum, q_le_total(B.Q.of_posq(wM), B.Q.of_posq(wP)))

def mk_compass_contraction_c.go(+wP: B.PosQ, +wM: B.PosQ,
  hsum: B.Q.eq(B.Q.add(B.Q.of_posq(wP), B.Q.of_posq(wM)), B.Q.one()),
  cmp: B.POr<&2, &2, B.Q.le(B.Q.of_posq(wM), B.Q.of_posq(wP)), B.Q.le(B.Q.of_posq(wP), B.Q.of_posq(wM))>) ->
  B.Q.eq(CompassContraction.c(mk_compass_contraction.go(wP, wM, hsum, cmp)),
         B.Q.sub(B.Q.of_posq(wP), B.Q.of_posq(wM))):
  match cmp:
    case B.OrL{_}: B.Q.eq_refl(B.Q.sub(B.Q.of_posq(wP), B.Q.of_posq(wM)))
    case B.OrR{_}:
      R.Ring.q_eq({Con{B.Q.of_posq(wP), Con{B.Q.of_posq(wM), Nil{}}} : R.QEnv()},
        R.QNeg{R.QSub{R.QV{1}, R.QV{0}}}, R.QSub{R.QV{0}, R.QV{1}}, {==})

def mk_compass_contraction_c(+wP: B.PosQ, +wM: B.PosQ,
  hsum: B.Q.eq(B.Q.add(B.Q.of_posq(wP), B.Q.of_posq(wM)), B.Q.one())) ->
  B.Q.eq(CompassContraction.c(mk_compass_contraction(wP, wM, hsum)),
         B.Q.sub(B.Q.of_posq(wP), B.Q.of_posq(wM))):
  mk_compass_contraction_c.go(wP, wM, hsum, q_le_total(B.Q.of_posq(wM), B.Q.of_posq(wP)))

# ----------------------------------------------------------------------------
# 3. Canonical Hurwitz Prime Contractions (T3, T5, T7) & Breaker Family (M + i)
# ----------------------------------------------------------------------------

# Exact Signed Canonical Hurwitz Prime Contractions T3 (-1/3), T5 (-1/15), T7 (+3/7)
# AND Infinite Anti-Boredom Breaker Contraction `compassBreaker(m)` (1 - 4/(3*(m^2+1)))!
def compassT3() -> CompassContraction:
  CompassContraction{hecke3Contraction(), True{}}

def compassT5() -> CompassContraction:
  CompassContraction{hecke5Contraction(), True{}}

def hecke7Contraction() -> SpinContraction:
  SpinContraction{
    B.PosQ{B.Pos.five(), B.Pos.seven()},
    B.PosQ{B.Pos.two(), B.Pos.seven()},
    {==},
    K.qThreeSevenths(),
    {==},
    B.Q.le_of_dec(B.Q.zero(), K.qThreeSevenths(), {==})
  }

def compassT7() -> CompassContraction:
  CompassContraction{hecke7Contraction(), False{}}

# Exact signed Bloch agreement with 4D Hecke operators T3, T5, T7!
def compassT3_matches_hecke3(+s: T.SpinState) ->
  B.HQ.eq(bloch(applyCompassContraction(compassT3(), s)), G.hecke3(bloch(s))):
  +h1 = applyCompassContraction_bloch_eq(compassT3(), s)
  +h2 = G.hecke3_contracts_pure_spin(bloch(s), bloch_is_pure(s))
  B.HQ.eq_trans(bloch(applyCompassContraction(compassT3(), s)), B.HQ.scale(G.qNegThird(), bloch(s)), G.hecke3(bloch(s)),
    B.HQ.eq_trans(bloch(applyCompassContraction(compassT3(), s)), B.HQ.scale(CompassContraction.c(compassT3()), bloch(s)),
      B.HQ.scale(G.qNegThird(), bloch(s)), h1,
      P.hScale_congr(CompassContraction.c(compassT3()), G.qNegThird(), bloch(s), bloch(s), {==}, B.HQ.eq_refl(bloch(s)))),
    B.HQ.eq_sym(G.hecke3(bloch(s)), B.HQ.scale(G.qNegThird(), bloch(s)), h2))

def compassT5_matches_hecke5(+s: T.SpinState) ->
  B.HQ.eq(bloch(applyCompassContraction(compassT5(), s)), G.hecke5(bloch(s))):
  +h1 = applyCompassContraction_bloch_eq(compassT5(), s)
  +h2 = G.hecke5_contracts_pure_spin(bloch(s), bloch_is_pure(s))
  B.HQ.eq_trans(bloch(applyCompassContraction(compassT5(), s)), B.HQ.scale(G.qNegFifteenth(), bloch(s)), G.hecke5(bloch(s)),
    B.HQ.eq_trans(bloch(applyCompassContraction(compassT5(), s)), B.HQ.scale(CompassContraction.c(compassT5()), bloch(s)),
      B.HQ.scale(G.qNegFifteenth(), bloch(s)), h1,
      P.hScale_congr(CompassContraction.c(compassT5()), G.qNegFifteenth(), bloch(s), bloch(s), {==}, B.HQ.eq_refl(bloch(s)))),
    B.HQ.eq_sym(G.hecke5(bloch(s)), B.HQ.scale(G.qNegFifteenth(), bloch(s)), h2))

def compassT7_matches_hecke7(+s: T.SpinState) ->
  B.HQ.eq(bloch(applyCompassContraction(compassT7(), s)), K.hecke7(bloch(s))):
  +h1 = applyCompassContraction_bloch_eq(compassT7(), s)
  +h2 = K.hecke7_contracts_pure_spin(bloch(s), bloch_is_pure(s))
  B.HQ.eq_trans(bloch(applyCompassContraction(compassT7(), s)), B.HQ.scale(K.qThreeSevenths(), bloch(s)), K.hecke7(bloch(s)),
    h1, B.HQ.eq_sym(K.hecke7(bloch(s)), B.HQ.scale(K.qThreeSevenths(), bloch(s)), h2))

# Infinite Anti-Boredom Breaker Contraction for EVERY `m : Nat`!
# `wPlus = (3*m^2 + 1) / (3*(m^2 + 1))`, `wMinus = 2 / (3*(m^2 + 1))`!
# Notice: `wPlus + wMinus = (3*m^2 + 3) / (3*(m^2 + 1)) = 1`
#         `wPlus - wMinus = (3*m^2 - 1) / (3*(m^2 + 1)) = compass_eig(M + i)`!
def breaker_wPlus(+m: Nat) -> B.PosQ:
  B.PosQ{B.Pos.of_nat_succ(N.nat_mul(3n, N.nat_mul(m, m))), B.Pos.mul(B.Pos.three(), B.Pos.of_nat_succ(N.nat_mul(m, m)))}

def breaker_wMinus(+m: Nat) -> B.PosQ:
  B.PosQ{B.Pos.two(), B.Pos.mul(B.Pos.three(), B.Pos.of_nat_succ(N.nat_mul(m, m)))}

def posq_div_eq_mul_inv(+num: B.Pos, +den: B.Pos) ->
  B.Q.eq(B.Q.of_posq(B.PosQ{num, den}), B.Q.mul(B.Q.of_pos(num), B.Q.inv_posq(B.PosQ.of_pos(den)))):
  +hm = B.PosQ.q_mul(B.PosQ.of_pos(num), B.PosQ.inv(B.PosQ.of_pos(den)))
  +hnum = B.Pos.mul_one_r(num)
  +hden = B.Pos.mul_one_l(den)
  +hpos_eq =
    Equal.trans(B.PosQ, B.PosQ{B.Pos.mul(num, B.P1{}), B.Pos.mul(B.P1{}, den)}, B.PosQ{num, B.Pos.mul(B.P1{}, den)}, B.PosQ{num, den},
      Equal.cong(B.Pos, B.PosQ, t => B.PosQ{t, B.Pos.mul(B.P1{}, den)}, B.Pos.mul(num, B.P1{}), num, hnum),
      Equal.cong(B.Pos, B.PosQ, t => B.PosQ{num, t}, B.Pos.mul(B.P1{}, den), den, hden))
  %hpos_eq : B.Q.eq(B.Q.of_posq(_), B.Q.mul(B.Q.of_pos(num), B.Q.inv_posq(B.PosQ.of_pos(den))))
  hm

def breaker_weights_sum_one(+m: Nat) ->
  B.Q.eq(B.Q.add(B.Q.of_posq(breaker_wPlus(m)), B.Q.of_posq(breaker_wMinus(m))), B.Q.one()):
  +mm = N.nat_mul(m, m)
  +p3 = B.PosQ.of_pos(B.Pos.mul(B.Pos.three(), B.Pos.of_nat_succ(mm)))
  +pnum = B.PosQ.of_pos(B.Pos.of_nat_succ(N.nat_mul(3n, mm)))
  +hden_eq = B.Q.eq_trans(B.Q.of_posq(p3), B.Q.mul(B.Q.three(), N.q_of_nat(1n+mm)),
    B.Q.add(B.Q.three(), B.Q.mul(B.Q.three(), N.q_of_nat(mm))),
    B.PosQ.q_mul(S.qThreePos(), B.PosQ.of_pos(B.Pos.of_nat_succ(mm))),
    B.Q.eq_trans(B.Q.mul(B.Q.three(), N.q_of_nat(1n+mm)),
      B.Q.mul(B.Q.three(), B.Q.add(B.Q.one(), N.q_of_nat(mm))),
      B.Q.add(B.Q.three(), B.Q.mul(B.Q.three(), N.q_of_nat(mm))),
      B.Q.mul_congr(B.Q.three(), B.Q.three(), N.q_of_nat(1n+mm), B.Q.add(B.Q.one(), N.q_of_nat(mm)),
        B.Q.eq_refl(B.Q.three()), N.q_of_nat_succ_eq(mm)),
      R.Ring.q_eq({Con{N.q_of_nat(mm), Nil{}} : R.QEnv()},
        R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QC{B.Q.one()}, R.QV{0}}},
        R.QAdd{R.QC{B.Q.three()}, R.QMul{R.QC{B.Q.three()}, R.QV{0}}}, {==})))
  +hnum_eq = B.Q.eq_trans(B.Q.of_posq(pnum), B.Q.add(B.Q.one(), N.q_of_nat(N.nat_mul(3n, mm))),
    B.Q.add(B.Q.one(), B.Q.mul(B.Q.three(), N.q_of_nat(mm))),
    N.q_of_nat_succ_eq(N.nat_mul(3n, mm)),
    B.Q.add_congr(B.Q.one(), B.Q.one(), N.q_of_nat(N.nat_mul(3n, mm)), B.Q.mul(B.Q.three(), N.q_of_nat(mm)),
      B.Q.eq_refl(B.Q.one()), N.q_of_nat_mul(3n, mm)))
  +hwP_eq = B.Q.eq_trans(B.Q.of_posq(breaker_wPlus(m)), B.Q.mul(B.Q.of_posq(pnum), B.Q.inv_posq(p3)),
    B.Q.mul(B.Q.add(B.Q.one(), B.Q.mul(B.Q.three(), N.q_of_nat(mm))), B.Q.inv_posq(p3)),
    posq_div_eq_mul_inv(B.Pos.of_nat_succ(N.nat_mul(3n, mm)), B.Pos.mul(B.Pos.three(), B.Pos.of_nat_succ(mm))),
    B.Q.mul_congr(B.Q.of_posq(pnum), B.Q.add(B.Q.one(), B.Q.mul(B.Q.three(), N.q_of_nat(mm))),
      B.Q.inv_posq(p3), B.Q.inv_posq(p3), hnum_eq, B.Q.eq_refl(B.Q.inv_posq(p3))))
  +hwM_eq = posq_div_eq_mul_inv(B.Pos.two(), B.Pos.mul(B.Pos.three(), B.Pos.of_nat_succ(mm)))
  +i3 = B.Q.inv_posq(p3)
  +hinv = B.Q.mul_inv_posq(p3)
  +env = {Con{B.Q.of_posq(breaker_wPlus(m)), Con{B.Q.of_posq(breaker_wMinus(m)), Con{N.q_of_nat(mm), Con{i3, Con{B.Q.of_posq(p3), Nil{}}}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(env, R.QAdd{R.QV{0}, R.QV{1}}, R.QC{B.Q.one()},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QMul{R.QAdd{R.QC{B.Q.one()}, R.QMul{R.QC{B.Q.three()}, R.QV{2}}}, R.QV{3}}, hwP_eq},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QMul{R.QC{B.Q.two()}, R.QV{3}}, hwM_eq},
    Con{R.EqHyp{R.QNeg{R.QV{3}}, R.QV{4}, R.QAdd{R.QC{B.Q.three()}, R.QMul{R.QC{B.Q.three()}, R.QV{2}}}, hden_eq},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QMul{R.QV{4}, R.QV{3}}, R.QC{B.Q.one()}, hinv}, Nil{}}}}}, {==})

def breaker_diff_eq_compass_eig(+m: Nat) ->
  B.Q.eq(B.Q.sub(B.Q.of_posq(breaker_wPlus(m)), B.Q.of_posq(breaker_wMinus(m))),
         S.compass_eig(K.hurwitz_breaker(m), S.breaker_norm_posq(m))):
  +mm = N.nat_mul(m, m)
  +qm = N.q_of_nat(m)
  +p3 = B.PosQ.of_pos(B.Pos.mul(B.Pos.three(), B.Pos.of_nat_succ(mm)))
  +pnum = B.PosQ.of_pos(B.Pos.of_nat_succ(N.nat_mul(3n, mm)))
  +i3 = B.Q.inv_posq(p3)
  +hsq = B.Q.eq_trans(N.q_of_nat(mm), B.Q.mul(qm, qm), B.Q.sq(qm), N.q_of_nat_mul(m, m), B.Q.eq_refl(B.Q.sq(qm)))
  +hnum_eq = B.Q.eq_trans(B.Q.of_posq(pnum), B.Q.add(B.Q.one(), N.q_of_nat(N.nat_mul(3n, mm))),
    B.Q.add(B.Q.one(), B.Q.mul(B.Q.three(), N.q_of_nat(mm))),
    N.q_of_nat_succ_eq(N.nat_mul(3n, mm)),
    B.Q.add_congr(B.Q.one(), B.Q.one(), N.q_of_nat(N.nat_mul(3n, mm)), B.Q.mul(B.Q.three(), N.q_of_nat(mm)),
      B.Q.eq_refl(B.Q.one()), N.q_of_nat_mul(3n, mm)))
  +hwP_eq = B.Q.eq_trans(B.Q.of_posq(breaker_wPlus(m)), B.Q.mul(B.Q.of_posq(pnum), i3),
    B.Q.mul(B.Q.add(B.Q.one(), B.Q.mul(B.Q.three(), N.q_of_nat(mm))), i3),
    posq_div_eq_mul_inv(B.Pos.of_nat_succ(N.nat_mul(3n, mm)), B.Pos.mul(B.Pos.three(), B.Pos.of_nat_succ(mm))),
    B.Q.mul_congr(B.Q.of_posq(pnum), B.Q.add(B.Q.one(), B.Q.mul(B.Q.three(), N.q_of_nat(mm))),
      i3, i3, hnum_eq, B.Q.eq_refl(i3)))
  +hwM_eq = posq_div_eq_mul_inv(B.Pos.two(), B.Pos.mul(B.Pos.three(), B.Pos.of_nat_succ(mm)))
  %Equal.sym(B.Q, K.nat_to_q(m), qm, S.nat_to_q_eq_q_of_nat(m)) :
    B.Q.eq(B.Q.sub(B.Q.of_posq(breaker_wPlus(m)), B.Q.of_posq(breaker_wMinus(m))),
           S.compass_eig(B.HQ{_, B.Q.one(), B.Q.zero(), B.Q.zero()}, S.breaker_norm_posq(m)))
  +env = {Con{B.Q.of_posq(breaker_wPlus(m)), Con{B.Q.of_posq(breaker_wMinus(m)), Con{N.q_of_nat(mm), Con{qm, Con{i3, Nil{}}}}}} : R.QEnv()}
  +eq_num = {R.QSub{R.QMul{R.QC{S.qFour()}, R.QExpr.sq(R.QV{3})},
                    R.HExpr.norm_sq(R.HExpr{R.QV{3}, R.QC{B.Q.one()}, R.QC{B.Q.zero()}, R.QC{B.Q.zero()}})} : R.QExpr}
  R.Ring.q_eq_ideal(env, R.QSub{R.QV{0}, R.QV{1}}, R.QMul{eq_num, R.QV{4}},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QMul{R.QAdd{R.QC{B.Q.one()}, R.QMul{R.QC{B.Q.three()}, R.QV{2}}}, R.QV{4}}, hwP_eq},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{1}, R.QMul{R.QC{B.Q.two()}, R.QV{4}}, hwM_eq},
    Con{R.EqHyp{R.QMul{R.QC{B.Q.three()}, R.QV{4}}, R.QV{2}, R.QExpr.sq(R.QV{3}), hsq}, Nil{}}}}, {==})

def breaker_succ_eig_nonneg(+k: Nat) ->
  B.Q.nonneg(S.compass_eig(K.hurwitz_breaker(1n+k), S.breaker_norm_posq(1n+k))):
  +qk = N.q_of_nat(k)
  +qw = N.q_of_nat(1n+k)
  +q6 = B.Q.of_pos(B.Pos.six())
  +hsucc = N.q_of_nat_succ_eq(k)
  +hnn_k = N.q_of_nat_nonneg(k)
  +expr = B.Q.add(B.Q.two(), B.Q.add(B.Q.mul(q6, qk), B.Q.mul(B.Q.three(), B.Q.sq(qk))))
  +hexpr_nn = B.Q.add_nonneg(B.Q.two(), B.Q.add(B.Q.mul(q6, qk), B.Q.mul(B.Q.three(), B.Q.sq(qk))),
    B.Q.le_of_dec(B.Q.zero(), B.Q.two(), {==}),
    B.Q.add_nonneg(B.Q.mul(q6, qk), B.Q.mul(B.Q.three(), B.Q.sq(qk)),
      B.Q.mul_nonneg(q6, qk, B.Q.le_of_dec(B.Q.zero(), q6, {==}), hnn_k),
      B.Q.mul_nonneg(B.Q.three(), B.Q.sq(qk), B.Q.le_of_dec(B.Q.zero(), B.Q.three(), {==}), B.Q.sq_nonneg(qk))))
  +env = {Con{qw, Con{qk, Nil{}}} : R.QEnv()}
  +eq_num = {R.QSub{R.QMul{R.QC{S.qFour()}, R.QExpr.sq(R.QV{0})},
                    R.HExpr.norm_sq(R.HExpr{R.QV{0}, R.QC{B.Q.one()}, R.QC{B.Q.zero()}, R.QC{B.Q.zero()}})} : R.QExpr}
  +eexpr = {R.QAdd{R.QC{B.Q.two()}, R.QAdd{R.QMul{R.QC{q6}, R.QV{1}}, R.QMul{R.QC{B.Q.three()}, R.QExpr.sq(R.QV{1})}}} : R.QExpr}
  +heq = R.Ring.q_eq_ideal(env, eq_num, eexpr,
    Con{R.EqHyp{R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{0}, R.QAdd{R.QC{B.Q.one()}, R.QV{1}}}},
      R.QV{0}, R.QAdd{R.QC{B.Q.one()}, R.QV{1}}, hsucc}, Nil{}}, {==})
  +hnum_nn = B.Q.le_rw(B.Q.zero(), B.Q.zero(), expr, S.compass_eig_num(K.hurwitz_breaker(1n+k)),
    B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(S.compass_eig_num(K.hurwitz_breaker(1n+k)), expr, heq), hexpr_nn)
  +p3 = B.PosQ.mul(S.qThreePos(), S.breaker_norm_posq(1n+k))
  B.Q.mul_nonneg(S.compass_eig_num(K.hurwitz_breaker(1n+k)), B.Q.inv_posq(p3),
    hnum_nn, B.PosQ.q_nonneg(B.PosQ.inv(p3)))

def compassBreaker(+m: Nat) -> CompassContraction:
  match m:
    case 0n: compassT3()
    case 1n+k:
      CompassContraction{
        SpinContraction{
          breaker_wPlus(1n+k),
          breaker_wMinus(1n+k),
          breaker_weights_sum_one(1n+k),
          S.compass_eig(K.hurwitz_breaker(1n+k), S.breaker_norm_posq(1n+k)),
          B.Q.eq_sym(
            B.Q.sub(B.Q.of_posq(breaker_wPlus(1n+k)), B.Q.of_posq(breaker_wMinus(1n+k))),
            S.compass_eig(K.hurwitz_breaker(1n+k), S.breaker_norm_posq(1n+k)),
            breaker_diff_eq_compass_eig(1n+k)),
          breaker_succ_eig_nonneg(k)
        },
        False{}
      }

def compassBreaker_c_eq(+m: Nat) ->
  B.Q.eq(CompassContraction.c(compassBreaker(m)),
         S.compass_eig(K.hurwitz_breaker(m), S.breaker_norm_posq(m))):
  match m:
    case 0n: {==}
    case 1n+k: B.Q.eq_refl(S.compass_eig(K.hurwitz_breaker(1n+k), S.breaker_norm_posq(1n+k)))

# ----------------------------------------------------------------------------
# 4. Unified 1-Wire Compass Exchange Category (`compassExchCat`) & FTA Escape
# ----------------------------------------------------------------------------

# Unified 1-Wire Compass Exchange Category `compassExchCat`:
# Every morphism is generated from Identity, SU(2) Spin Rotations, and
# Signed Compass Contractions (T3, T5, T7, ALL anti-boredom breakers M + i,
# and ALL composite chains!).
type CompassMorph is Data:
  CMId{}
  CMRot{u: G.SpinFrame}
  CMShell{cc: CompassContraction}
  CMComp{g: CompassMorph, f: CompassMorph}

def CompassMorph.run(m: CompassMorph, +s: T.SpinState) -> T.SpinState:
  match m:
    case CMId{}: s
    case CMRot{+u}: T.rotateSpinState(G.SpinFrame.g(u), G.SpinFrame.unit(u), s)
    case CMShell{cc}: applyCompassContraction(cc, s)
    case CMComp{g, f}: CompassMorph.run(g, CompassMorph.run(f, s))

def CompassMorph.decreases(~L: E.LogSystem, +m: CompassMorph, +s: T.SpinState) ->
  B.Q.le(T.spinNegentropy(~L, CompassMorph.run(m, s)), T.spinNegentropy(~L, s)):
  match m:
    case CMId{}: B.Q.le_refl(T.spinNegentropy(~L, s))
    case CMRot{_}: B.Q.le_refl(T.spinNegentropy(~L, s))
    case CMShell{cc}: compassContraction_decreases(~L, cc, s)
    case CMComp{g, +f}:
      B.Q.le_trans(
        T.spinNegentropy(~L, CompassMorph.run(g, CompassMorph.run(f, s))),
        T.spinNegentropy(~L, CompassMorph.run(f, s)),
        T.spinNegentropy(~L, s),
        CompassMorph.decreases(~L, g, CompassMorph.run(f, s)),
        CompassMorph.decreases(~L, f, s))

def compassExchCat(~L: E.LogSystem) -> EC.EquiCat:
  EC.EquiCat{
    EC.OneObj,
    _ => T.SpinState,
    _ => s => T.spinNegentropy(~L, s),
    _ => +s => T.spin_negentropy_nonneg(~L, s),
    _ => _ => CompassMorph,
    _ => _ => m => s => CompassMorph.run(m, s),
    _ => CMId{},
    _ => _ => _ => g => f => CMComp{g, f},
    _ => _ => {==},
    _ => _ => _ => _ => _ => _ => {==},
    _ => _ => +m => +s => CompassMorph.decreases(~L, m, s)
  }

# THEOREM 3.1 (EVERY COMPASS SHELL IS IRREVERSIBLE IN `compassExchCat`):
# No signed Compass Shell (including T3, T5, T7, and EVERY anti-boredom breaker M + i)
# can have a left inverse in `compassExchCat`!
def compass_shell_not_iso(~L: E.LogSystem, +cc: CompassContraction, +s: T.SpinState,
  hOrd: B.Q.pos(T.SpinState.r(s))) ->
  B.Not(
    B.PEx<&2, &1,
      EC.EquiCat.Hom(compassExchCat(~L), EC.Star{}, EC.Star{}),
      g => @x: T.SpinState -> {
        EC.EquiCat.apply(compassExchCat(~L), EC.Star{}, EC.Star{}, g,
          EC.EquiCat.apply(compassExchCat(~L), EC.Star{}, EC.Star{}, CMShell{cc}, x)) == x : T.SpinState}>):
  EC.strict_erasure_forbids_inverse(~compassExchCat(~L), EC.Star{}, EC.Star{}, CMShell{cc}, s,
    compassContraction_strict_entropy_drop(~L, cc, s, hOrd))

# THEOREM 3.2 (COMPASS TRAJECTORY CANONICAL UNIQUE PRIME FACTORIZATION & ANTI-BOREDOM ESCAPE):
# A prime-shell trajectory carries a sorted list of prime norms `ps` with composite norm `list_prod(ps)`.
# By `categories/naturals.bend`'s FTA:
#   (a) Every composite norm `n >= 1` constructively factors into a canonical sorted prime-shell sequence;
#   (b) Any two sorted prime-shell trajectories of equal composite norm are IDENTICALLY EQUAL;
#   (c) For ANY finite bag of prime norms `ps`, anti-boredom constructs a fresh strictly contracting
#       irreversible morphism `CMShell{cc}` whose eigenvalue equals `compass_eig(M + i)` and whose
#       norm `M^2 + 1` escapes every prime in `ps`!
def compass_norm_factorizes(+n: Nat, hpos: N.NatLe(1n, n)) -> N.PrimeFactorization<n>:
  N.nat_factorize(n, hpos)

def compass_traj_unique_primes(+ps: List<&2, Nat>, +qs: List<&2, Nat>,
  +hps: N.AllPrimes(ps), +hqs: N.AllPrimes(qs),
  +sps: N.SortedLe(2n, ps), +sqs: N.SortedLe(2n, qs),
  heq: {N.list_prod(ps) == N.list_prod(qs) : Nat}) -> {ps == qs : List<&2, Nat>}:
  N.sorted_prime_factorization_unique(ps, qs, 2n, hps, hqs, sps, sqs, heq)

def mk_anti_boredom_witness(~L: E.LogSystem, +m: Nat, +cc: CompassContraction,
  hc: B.Q.eq(CompassContraction.c(cc), S.compass_eig(K.hurwitz_breaker(m), S.breaker_norm_posq(m))),
  +s: T.SpinState, hOrd: B.Q.pos(T.SpinState.r(s))) ->
  B.PEx<&2, &0,
    CompassContraction,
    w => B.PAnd<&2, &0,
      B.Q.eq(CompassContraction.c(w), S.compass_eig(K.hurwitz_breaker(m), S.breaker_norm_posq(m))),
      B.Not(
        B.PEx<&2, &1,
          EC.EquiCat.Hom(compassExchCat(~L), EC.Star{}, EC.Star{}),
          g => @x: T.SpinState -> {
            EC.EquiCat.apply(compassExchCat(~L), EC.Star{}, EC.Star{}, g,
              EC.EquiCat.apply(compassExchCat(~L), EC.Star{}, EC.Star{}, CMShell{w}, x)) == x : T.SpinState}>)>>:
  B.ExIntro{cc, B.AndIntro{hc, compass_shell_not_iso(~L, cc, s, hOrd)}}

def compass_cat_anti_boredom_new_prime_morph(~L: E.LogSystem, +d2: Nat, +ps: List<&2, Nat>,
  hIn: K.InBag(2n+d2, ps), +s: T.SpinState, hOrd: B.Q.pos(T.SpinState.r(s))) ->
  B.PAnd<&0, &0,
    B.Not(K.Divides(2n+d2, 1n+Nat.mul(K.bag_period(ps), K.bag_period(ps)))),
    B.PEx<&2, &0,
      CompassContraction,
      cc => B.PAnd<&2, &0,
        B.Q.eq(CompassContraction.c(cc), S.compass_eig(K.hurwitz_breaker(K.bag_period(ps)), S.breaker_norm_posq(K.bag_period(ps)))),
        B.Not(
          B.PEx<&2, &1,
            EC.EquiCat.Hom(compassExchCat(~L), EC.Star{}, EC.Star{}),
            g => @x: T.SpinState -> {
              EC.EquiCat.apply(compassExchCat(~L), EC.Star{}, EC.Star{}, g,
                EC.EquiCat.apply(compassExchCat(~L), EC.Star{}, EC.Star{}, CMShell{cc}, x)) == x : T.SpinState}>)>>>:
  B.AndIntro{
    K.hurwitz_anti_boredom_forces_new_prime(d2, ps, hIn),
    mk_anti_boredom_witness(~L, K.bag_period(ps), compassBreaker(K.bag_period(ps)),
      compassBreaker_c_eq(K.bag_period(ps)), s, hOrd)}

# ----------------------------------------------------------------------------
# 5. 2-Wire Monoidal Web (`A ⊗ B`), Interchange Law & Coupled Bilateral Trade
# ----------------------------------------------------------------------------

type TwoSpin is Data:
  TwoSpin{s1: T.SpinState, s2: T.SpinState}

def TwoSpin.s1(p: TwoSpin) -> T.SpinState:
  TwoSpin{s1, _} = p
  s1

def TwoSpin.s2(p: TwoSpin) -> T.SpinState:
  TwoSpin{_, s2} = p
  s2

def twoPhi(~L: E.LogSystem, +p: TwoSpin) -> B.Q:
  B.Q.add(T.spinNegentropy(~L, TwoSpin.s1(p)), T.spinNegentropy(~L, TwoSpin.s2(p)))

type TradeWeight is Data:
  TradeWeight{
    w1: B.PosQ,
    w2: B.PosQ,
    sum_one: B.Q.eq(B.Q.add(B.Q.of_posq(w1), B.Q.of_posq(w2)), B.Q.one())
  }

def TradeWeight.w1(Tw: TradeWeight) -> B.PosQ:
  TradeWeight{w1, _, _} = Tw
  w1

def TradeWeight.w2(Tw: TradeWeight) -> B.PosQ:
  TradeWeight{_, w2, _} = Tw
  w2

def TradeWeight.sum_one(+Tw: TradeWeight) -> B.Q.eq(B.Q.add(B.Q.of_posq(TradeWeight.w1(Tw)), B.Q.of_posq(TradeWeight.w2(Tw))), B.Q.one()):
  match Tw:
    case TradeWeight{_, _, sum_one}:
      sum_one

def mixTwoSpins.pPlus_eq(+Tw: TradeWeight, +a: T.SpinState, +b: T.SpinState) -> B.Q.eq(
  B.Q.of_posq(B.PosQ.add(B.PosQ.mul(TradeWeight.w1(Tw), T.SpinState.pPlus(a)), B.PosQ.mul(TradeWeight.w2(Tw), T.SpinState.pPlus(b)))),
  B.Q.mul(B.Q.half(), B.Q.add(B.Q.one(), B.Q.add(B.Q.mul(B.Q.of_posq(TradeWeight.w1(Tw)), T.SpinState.r(a)), B.Q.mul(B.Q.of_posq(TradeWeight.w2(Tw)), T.SpinState.r(b)))))
):
  match a b:
    case T.SpinState{_, _, _, +ra, _, +apP, _, hapP, _} T.SpinState{_, _, _, +rb, _, +bpP, _, hbpP, _}:
      +w1 = TradeWeight.w1(Tw)
      +w2 = TradeWeight.w2(Tw)
      +t1 = B.PosQ.mul(w1, apP)
      +t2 = B.PosQ.mul(w2, bpP)
      +env = {
        Con{B.Q.of_posq(B.PosQ.add(t1, t2)),
        Con{B.Q.of_posq(t1),
        Con{B.Q.of_posq(t2),
        Con{B.Q.of_posq(w1),
        Con{B.Q.of_posq(w2),
        Con{B.Q.of_posq(apP),
        Con{B.Q.of_posq(bpP),
        Con{ra,
        Con{rb, Nil{}}}}}}}}}} : R.QEnv()}
      R.Ring.q_eq_ideal(
        env,
        R.QV{0},
        R.QMul{R.QC{B.Q.half()}, R.QAdd{R.QC{B.Q.one()}, R.QAdd{R.QMul{R.QV{3}, R.QV{7}}, R.QMul{R.QV{4}, R.QV{8}}}}},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}, B.PosQ.q_add(t1, t2)},
          Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QMul{R.QV{3}, R.QV{5}}, B.PosQ.q_mul(w1, apP)},
            Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{2}, R.QMul{R.QV{4}, R.QV{6}}, B.PosQ.q_mul(w2, bpP)},
              Con{R.EqHyp{R.QV{3}, R.QV{5}, R.QMul{R.QC{B.Q.half()}, R.QAdd{R.QC{B.Q.one()}, R.QV{7}}}, hapP},
                Con{R.EqHyp{R.QV{4}, R.QV{6}, R.QMul{R.QC{B.Q.half()}, R.QAdd{R.QC{B.Q.one()}, R.QV{8}}}, hbpP},
                  Con{R.EqHyp{R.QC{B.Q.half()}, R.QAdd{R.QV{3}, R.QV{4}}, R.QC{B.Q.one()}, TradeWeight.sum_one(Tw)}, Nil{}}}}}}},
        {==})

def mixTwoSpins.pMinus_eq(+Tw: TradeWeight, +a: T.SpinState, +b: T.SpinState) -> B.Q.eq(
  B.Q.of_posq(B.PosQ.add(B.PosQ.mul(TradeWeight.w1(Tw), T.SpinState.pMinus(a)), B.PosQ.mul(TradeWeight.w2(Tw), T.SpinState.pMinus(b)))),
  B.Q.mul(B.Q.half(), B.Q.sub(B.Q.one(), B.Q.add(B.Q.mul(B.Q.of_posq(TradeWeight.w1(Tw)), T.SpinState.r(a)), B.Q.mul(B.Q.of_posq(TradeWeight.w2(Tw)), T.SpinState.r(b)))))
):
  match a b:
    case T.SpinState{_, _, _, +ra, _, _, +apM, _, hapM} T.SpinState{_, _, _, +rb, _, _, +bpM, _, hbpM}:
      +w1 = TradeWeight.w1(Tw)
      +w2 = TradeWeight.w2(Tw)
      +t1 = B.PosQ.mul(w1, apM)
      +t2 = B.PosQ.mul(w2, bpM)
      +env = {
        Con{B.Q.of_posq(B.PosQ.add(t1, t2)),
        Con{B.Q.of_posq(t1),
        Con{B.Q.of_posq(t2),
        Con{B.Q.of_posq(w1),
        Con{B.Q.of_posq(w2),
        Con{B.Q.of_posq(apM),
        Con{B.Q.of_posq(bpM),
        Con{ra,
        Con{rb, Nil{}}}}}}}}}} : R.QEnv()}
      R.Ring.q_eq_ideal(
        env,
        R.QV{0},
        R.QMul{R.QC{B.Q.half()}, R.QSub{R.QC{B.Q.one()}, R.QAdd{R.QMul{R.QV{3}, R.QV{7}}, R.QMul{R.QV{4}, R.QV{8}}}}},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}, B.PosQ.q_add(t1, t2)},
          Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QMul{R.QV{3}, R.QV{5}}, B.PosQ.q_mul(w1, apM)},
            Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{2}, R.QMul{R.QV{4}, R.QV{6}}, B.PosQ.q_mul(w2, bpM)},
              Con{R.EqHyp{R.QV{3}, R.QV{5}, R.QMul{R.QC{B.Q.half()}, R.QSub{R.QC{B.Q.one()}, R.QV{7}}}, hapM},
                Con{R.EqHyp{R.QV{4}, R.QV{6}, R.QMul{R.QC{B.Q.half()}, R.QSub{R.QC{B.Q.one()}, R.QV{8}}}, hbpM},
                  Con{R.EqHyp{R.QC{B.Q.half()}, R.QAdd{R.QV{3}, R.QV{4}}, R.QC{B.Q.one()}, TradeWeight.sum_one(Tw)}, Nil{}}}}}}},
        {==})

def mixTwoSpins(+Tw: TradeWeight, +a: T.SpinState, +b: T.SpinState) -> T.SpinState:
  +w1 = TradeWeight.w1(Tw)
  +w2 = TradeWeight.w2(Tw)
  T.SpinState{
    T.SpinState.axis(a),
    T.SpinState.axis_pure(a),
    T.SpinState.axis_unit(a),
    B.Q.add(B.Q.mul(B.Q.of_posq(w1), T.SpinState.r(a)), B.Q.mul(B.Q.of_posq(w2), T.SpinState.r(b))),
    B.Q.add_nonneg(
      B.Q.mul(B.Q.of_posq(w1), T.SpinState.r(a)),
      B.Q.mul(B.Q.of_posq(w2), T.SpinState.r(b)),
      B.Q.mul_nonneg(B.Q.of_posq(w1), T.SpinState.r(a), B.PosQ.q_nonneg(w1), T.SpinState.r_nonneg(a)),
      B.Q.mul_nonneg(B.Q.of_posq(w2), T.SpinState.r(b), B.PosQ.q_nonneg(w2), T.SpinState.r_nonneg(b))),
    B.PosQ.add(B.PosQ.mul(w1, T.SpinState.pPlus(a)), B.PosQ.mul(w2, T.SpinState.pPlus(b))),
    B.PosQ.add(B.PosQ.mul(w1, T.SpinState.pMinus(a)), B.PosQ.mul(w2, T.SpinState.pMinus(b))),
    mixTwoSpins.pPlus_eq(Tw, a, b),
    mixTwoSpins.pMinus_eq(Tw, a, b)
  }

def tradeFlip(+Tw: TradeWeight) -> TradeWeight:
  +w1 = TradeWeight.w1(Tw)
  +w2 = TradeWeight.w2(Tw)
  TradeWeight{
    w2,
    w1,
    B.Q.eq_trans(
      B.Q.add(B.Q.of_posq(w2), B.Q.of_posq(w1)),
      B.Q.add(B.Q.of_posq(w1), B.Q.of_posq(w2)),
      B.Q.one(),
      B.Q.add_comm(B.Q.of_posq(w2), B.Q.of_posq(w1)),
      TradeWeight.sum_one(Tw))
  }

def runBilateralTrade(+Tw: TradeWeight, +p: TwoSpin) -> TwoSpin:
  TwoSpin{
    mixTwoSpins(Tw, TwoSpin.s1(p), TwoSpin.s2(p)),
    mixTwoSpins(tradeFlip(Tw), TwoSpin.s1(p), TwoSpin.s2(p))
  }

def tradeErased(~L: E.LogSystem, +Tw: TradeWeight, +p: TwoSpin) -> B.Q:
  +w1 = TradeWeight.w1(Tw)
  +w2 = TradeWeight.w2(Tw)
  +s1 = TwoSpin.s1(p)
  +s2 = TwoSpin.s2(p)
  +h = B.PosQ.half()
  B.Q.add(
    B.Q.add(
      E.erasedInfo(~L, B.PosQ.mul(w1, T.SpinState.pPlus(s1)), B.PosQ.mul(w1, h), B.PosQ.mul(w2, T.SpinState.pPlus(s2)), B.PosQ.mul(w2, h)),
      E.erasedInfo(~L, B.PosQ.mul(w1, T.SpinState.pMinus(s1)), B.PosQ.mul(w1, h), B.PosQ.mul(w2, T.SpinState.pMinus(s2)), B.PosQ.mul(w2, h))),
    B.Q.add(
      E.erasedInfo(~L, B.PosQ.mul(w2, T.SpinState.pPlus(s1)), B.PosQ.mul(w2, h), B.PosQ.mul(w1, T.SpinState.pPlus(s2)), B.PosQ.mul(w1, h)),
      E.erasedInfo(~L, B.PosQ.mul(w2, T.SpinState.pMinus(s1)), B.PosQ.mul(w2, h), B.PosQ.mul(w1, T.SpinState.pMinus(s2)), B.PosQ.mul(w1, h))))

def tradeErased_nonneg(~L: E.LogSystem, +Tw: TradeWeight, +p: TwoSpin) -> B.Q.nonneg(tradeErased(~L, Tw, p)):
  +w1 = TradeWeight.w1(Tw)
  +w2 = TradeWeight.w2(Tw)
  +s1 = TwoSpin.s1(p)
  +s2 = TwoSpin.s2(p)
  +h = B.PosQ.half()
  B.Q.add_nonneg(
    B.Q.add(
      E.erasedInfo(~L, B.PosQ.mul(w1, T.SpinState.pPlus(s1)), B.PosQ.mul(w1, h), B.PosQ.mul(w2, T.SpinState.pPlus(s2)), B.PosQ.mul(w2, h)),
      E.erasedInfo(~L, B.PosQ.mul(w1, T.SpinState.pMinus(s1)), B.PosQ.mul(w1, h), B.PosQ.mul(w2, T.SpinState.pMinus(s2)), B.PosQ.mul(w2, h))),
    B.Q.add(
      E.erasedInfo(~L, B.PosQ.mul(w2, T.SpinState.pPlus(s1)), B.PosQ.mul(w2, h), B.PosQ.mul(w1, T.SpinState.pPlus(s2)), B.PosQ.mul(w1, h)),
      E.erasedInfo(~L, B.PosQ.mul(w2, T.SpinState.pMinus(s1)), B.PosQ.mul(w2, h), B.PosQ.mul(w1, T.SpinState.pMinus(s2)), B.PosQ.mul(w1, h))),
    B.Q.add_nonneg(
      E.erasedInfo(~L, B.PosQ.mul(w1, T.SpinState.pPlus(s1)), B.PosQ.mul(w1, h), B.PosQ.mul(w2, T.SpinState.pPlus(s2)), B.PosQ.mul(w2, h)),
      E.erasedInfo(~L, B.PosQ.mul(w1, T.SpinState.pMinus(s1)), B.PosQ.mul(w1, h), B.PosQ.mul(w2, T.SpinState.pMinus(s2)), B.PosQ.mul(w2, h)),
      E.erasedInfo_nonneg(~L, B.PosQ.mul(w1, T.SpinState.pPlus(s1)), B.PosQ.mul(w1, h), B.PosQ.mul(w2, T.SpinState.pPlus(s2)), B.PosQ.mul(w2, h)),
      E.erasedInfo_nonneg(~L, B.PosQ.mul(w1, T.SpinState.pMinus(s1)), B.PosQ.mul(w1, h), B.PosQ.mul(w2, T.SpinState.pMinus(s2)), B.PosQ.mul(w2, h))),
    B.Q.add_nonneg(
      E.erasedInfo(~L, B.PosQ.mul(w2, T.SpinState.pPlus(s1)), B.PosQ.mul(w2, h), B.PosQ.mul(w1, T.SpinState.pPlus(s2)), B.PosQ.mul(w1, h)),
      E.erasedInfo(~L, B.PosQ.mul(w2, T.SpinState.pMinus(s1)), B.PosQ.mul(w2, h), B.PosQ.mul(w1, T.SpinState.pMinus(s2)), B.PosQ.mul(w1, h)),
      E.erasedInfo_nonneg(~L, B.PosQ.mul(w2, T.SpinState.pPlus(s1)), B.PosQ.mul(w2, h), B.PosQ.mul(w1, T.SpinState.pPlus(s2)), B.PosQ.mul(w1, h)),
      E.erasedInfo_nonneg(~L, B.PosQ.mul(w2, T.SpinState.pMinus(s1)), B.PosQ.mul(w2, h), B.PosQ.mul(w1, T.SpinState.pMinus(s2)), B.PosQ.mul(w1, h))))

# 1st Law of Bilateral Exchange: Total spin is conserved (`r'₁ + r'₂ = r₁ + r₂`).
def bilateral_trade_conserves_total_spin(+Tw: TradeWeight, +p: TwoSpin) -> B.Q.eq(
  B.Q.add(T.SpinState.r(TwoSpin.s1(runBilateralTrade(Tw, p))), T.SpinState.r(TwoSpin.s2(runBilateralTrade(Tw, p)))),
  B.Q.add(T.SpinState.r(TwoSpin.s1(p)), T.SpinState.r(TwoSpin.s2(p)))
):
  +w1 = TradeWeight.w1(Tw)
  +w2 = TradeWeight.w2(Tw)
  +r1 = T.SpinState.r(TwoSpin.s1(p))
  +r2 = T.SpinState.r(TwoSpin.s2(p))
  +env = {Con{B.Q.of_posq(w1), Con{B.Q.of_posq(w2), Con{r1, Con{r2, Nil{}}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(
    env,
    R.QAdd{R.QAdd{R.QMul{R.QV{0}, R.QV{2}}, R.QMul{R.QV{1}, R.QV{3}}}, R.QAdd{R.QMul{R.QV{1}, R.QV{2}}, R.QMul{R.QV{0}, R.QV{3}}}},
    R.QAdd{R.QV{2}, R.QV{3}},
    Con{R.EqHyp{R.QAdd{R.QV{2}, R.QV{3}}, R.QAdd{R.QV{0}, R.QV{1}}, R.QC{B.Q.one()}, TradeWeight.sum_one(Tw)}, Nil{}},
    {==})

def trade_klRefEq(~L: E.LogSystem, +Tw: TradeWeight, +p: B.PosQ) -> B.Q.eq(
  E.klTerm(~L, p, B.PosQ.add(B.PosQ.mul(TradeWeight.w1(Tw), B.PosQ.half()), B.PosQ.mul(TradeWeight.w2(Tw), B.PosQ.half()))),
  E.klTerm(~L, p, B.PosQ.half())
):
  +w1 = TradeWeight.w1(Tw)
  +w2 = TradeWeight.w2(Tw)
  +h = B.PosQ.half()
  +a = B.PosQ.mul(w1, h)
  +b = B.PosQ.mul(w2, h)
  +env = {
    Con{B.Q.of_posq(B.PosQ.add(a, b)),
    Con{B.Q.of_posq(a),
    Con{B.Q.of_posq(b),
    Con{B.Q.of_posq(w1),
    Con{B.Q.of_posq(w2),
    Con{B.Q.of_posq(h), Nil{}}}}}}} : R.QEnv()}
  hRefQ = R.Ring.q_eq_ideal(
    env,
    R.QV{0},
    R.QV{5},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}, B.PosQ.q_add(a, b)},
      Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QMul{R.QV{3}, R.QV{5}}, B.PosQ.q_mul(w1, h)},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{2}, R.QMul{R.QV{4}, R.QV{5}}, B.PosQ.q_mul(w2, h)},
          Con{R.EqHyp{R.QV{5}, R.QAdd{R.QV{3}, R.QV{4}}, R.QC{B.Q.one()}, TradeWeight.sum_one(Tw)}, Nil{}}}}},
    {==})
  hRef = B.PosQ.eq_of_q_eq(B.PosQ.add(a, b), h, hRefQ)
  B.Q.mul_congr_r(
    B.Q.of_posq(p),
    E.LogSystem.ln(L, B.PosQ.div(p, B.PosQ.add(a, b))),
    E.LogSystem.ln(L, B.PosQ.div(p, h)),
    E.LogSystem.ln_congr(L, B.PosQ.div(p, B.PosQ.add(a, b)), B.PosQ.div(p, h), posDiv_congr_right(p, B.PosQ.add(a, b), h, hRef)))

def qAdd4_rearrange(+a: B.Q, +b: B.Q, +c: B.Q, +d: B.Q) -> B.Q.eq(B.Q.add(B.Q.add(a, b), B.Q.add(c, d)), B.Q.add(B.Q.add(a, c), B.Q.add(b, d))):
  B.Q.add4(a, b, c, d)

def one_mix_balance(~L: E.LogSystem, +Tw: TradeWeight, +a: T.SpinState, +b: T.SpinState) -> B.Q.eq(
  B.Q.add(B.Q.mul(B.Q.of_posq(TradeWeight.w1(Tw)), T.spinNegentropy(~L, a)), B.Q.mul(B.Q.of_posq(TradeWeight.w2(Tw)), T.spinNegentropy(~L, b))),
  B.Q.add(
    T.spinNegentropy(~L, mixTwoSpins(Tw, a, b)),
    B.Q.add(
      E.erasedInfo(~L, B.PosQ.mul(TradeWeight.w1(Tw), T.SpinState.pPlus(a)), B.PosQ.mul(TradeWeight.w1(Tw), B.PosQ.half()), B.PosQ.mul(TradeWeight.w2(Tw), T.SpinState.pPlus(b)), B.PosQ.mul(TradeWeight.w2(Tw), B.PosQ.half())),
      E.erasedInfo(~L, B.PosQ.mul(TradeWeight.w1(Tw), T.SpinState.pMinus(a)), B.PosQ.mul(TradeWeight.w1(Tw), B.PosQ.half()), B.PosQ.mul(TradeWeight.w2(Tw), T.SpinState.pMinus(b)), B.PosQ.mul(TradeWeight.w2(Tw), B.PosQ.half()))))
):
  +w1 = TradeWeight.w1(Tw)
  +w2 = TradeWeight.w2(Tw)
  +qw1 = B.Q.of_posq(w1)
  +qw2 = B.Q.of_posq(w2)
  +h = B.PosQ.half()
  +apP = T.SpinState.pPlus(a)
  +bpP = T.SpinState.pPlus(b)
  +apM = T.SpinState.pMinus(a)
  +bpM = T.SpinState.pMinus(b)
  +mP = B.PosQ.add(B.PosQ.mul(w1, apP), B.PosQ.mul(w2, bpP))
  +mM = B.PosQ.add(B.PosQ.mul(w1, apM), B.PosQ.mul(w2, bpM))
  +kAP = E.klTerm(~L, apP, h)
  +kBP = E.klTerm(~L, bpP, h)
  +kAM = E.klTerm(~L, apM, h)
  +kBM = E.klTerm(~L, bpM, h)
  +kMP = E.klTerm(~L, mP, h)
  +kMM = E.klTerm(~L, mM, h)
  +eP = E.erasedInfo(~L, B.PosQ.mul(w1, apP), B.PosQ.mul(w1, h), B.PosQ.mul(w2, bpP), B.PosQ.mul(w2, h))
  +eM = E.erasedInfo(~L, B.PosQ.mul(w1, apM), B.PosQ.mul(w1, h), B.PosQ.mul(w2, bpM), B.PosQ.mul(w2, h))
  hSp = B.Q.eq_trans(
    B.Q.add(B.Q.mul(qw1, kAP), B.Q.mul(qw2, kBP)),
    B.Q.add(E.klTerm(~L, B.PosQ.mul(w1, apP), B.PosQ.mul(w1, h)), E.klTerm(~L, B.PosQ.mul(w2, bpP), B.PosQ.mul(w2, h))),
    B.Q.add(kMP, eP),
    B.Q.eq_sym(
      B.Q.add(E.klTerm(~L, B.PosQ.mul(w1, apP), B.PosQ.mul(w1, h)), E.klTerm(~L, B.PosQ.mul(w2, bpP), B.PosQ.mul(w2, h))),
      B.Q.add(B.Q.mul(qw1, kAP), B.Q.mul(qw2, kBP)),
      B.Q.add_congr(
        E.klTerm(~L, B.PosQ.mul(w1, apP), B.PosQ.mul(w1, h)), B.Q.mul(qw1, kAP),
        E.klTerm(~L, B.PosQ.mul(w2, bpP), B.PosQ.mul(w2, h)), B.Q.mul(qw2, kBP),
        E.klTerm_scale(~L, w1, apP, h),
        E.klTerm_scale(~L, w2, bpP, h))),
    B.Q.eq_trans(
      B.Q.add(E.klTerm(~L, B.PosQ.mul(w1, apP), B.PosQ.mul(w1, h)), E.klTerm(~L, B.PosQ.mul(w2, bpP), B.PosQ.mul(w2, h))),
      B.Q.add(E.klTerm(~L, mP, B.PosQ.add(B.PosQ.mul(w1, h), B.PosQ.mul(w2, h))), eP),
      B.Q.add(kMP, eP),
      E.exact_erasure_balance(~L, B.PosQ.mul(w1, apP), B.PosQ.mul(w1, h), B.PosQ.mul(w2, bpP), B.PosQ.mul(w2, h)),
      B.Q.add_congr(E.klTerm(~L, mP, B.PosQ.add(B.PosQ.mul(w1, h), B.PosQ.mul(w2, h))), kMP, eP, eP, trade_klRefEq(~L, Tw, mP), B.Q.eq_refl(eP))))
  hSm = B.Q.eq_trans(
    B.Q.add(B.Q.mul(qw1, kAM), B.Q.mul(qw2, kBM)),
    B.Q.add(E.klTerm(~L, B.PosQ.mul(w1, apM), B.PosQ.mul(w1, h)), E.klTerm(~L, B.PosQ.mul(w2, bpM), B.PosQ.mul(w2, h))),
    B.Q.add(kMM, eM),
    B.Q.eq_sym(
      B.Q.add(E.klTerm(~L, B.PosQ.mul(w1, apM), B.PosQ.mul(w1, h)), E.klTerm(~L, B.PosQ.mul(w2, bpM), B.PosQ.mul(w2, h))),
      B.Q.add(B.Q.mul(qw1, kAM), B.Q.mul(qw2, kBM)),
      B.Q.add_congr(
        E.klTerm(~L, B.PosQ.mul(w1, apM), B.PosQ.mul(w1, h)), B.Q.mul(qw1, kAM),
        E.klTerm(~L, B.PosQ.mul(w2, bpM), B.PosQ.mul(w2, h)), B.Q.mul(qw2, kBM),
        E.klTerm_scale(~L, w1, apM, h),
        E.klTerm_scale(~L, w2, bpM, h))),
    B.Q.eq_trans(
      B.Q.add(E.klTerm(~L, B.PosQ.mul(w1, apM), B.PosQ.mul(w1, h)), E.klTerm(~L, B.PosQ.mul(w2, bpM), B.PosQ.mul(w2, h))),
      B.Q.add(E.klTerm(~L, mM, B.PosQ.add(B.PosQ.mul(w1, h), B.PosQ.mul(w2, h))), eM),
      B.Q.add(kMM, eM),
      E.exact_erasure_balance(~L, B.PosQ.mul(w1, apM), B.PosQ.mul(w1, h), B.PosQ.mul(w2, bpM), B.PosQ.mul(w2, h)),
      B.Q.add_congr(E.klTerm(~L, mM, B.PosQ.add(B.PosQ.mul(w1, h), B.PosQ.mul(w2, h))), kMM, eM, eM, trade_klRefEq(~L, Tw, mM), B.Q.eq_refl(eM))))
  hL = B.Q.eq_trans(
    B.Q.add(B.Q.mul(qw1, T.spinNegentropy(~L, a)), B.Q.mul(qw2, T.spinNegentropy(~L, b))),
    B.Q.add(B.Q.add(B.Q.mul(qw1, kAP), B.Q.mul(qw1, kAM)), B.Q.add(B.Q.mul(qw2, kBP), B.Q.mul(qw2, kBM))),
    B.Q.add(B.Q.add(B.Q.mul(qw1, kAP), B.Q.mul(qw2, kBP)), B.Q.add(B.Q.mul(qw1, kAM), B.Q.mul(qw2, kBM))),
    B.Q.add_congr(
      B.Q.mul(qw1, T.spinNegentropy(~L, a)), B.Q.add(B.Q.mul(qw1, kAP), B.Q.mul(qw1, kAM)),
      B.Q.mul(qw2, T.spinNegentropy(~L, b)), B.Q.add(B.Q.mul(qw2, kBP), B.Q.mul(qw2, kBM)),
      B.Q.eq_trans(B.Q.mul(qw1, T.spinNegentropy(~L, a)), B.Q.mul(qw1, B.Q.add(kAP, kAM)), B.Q.add(B.Q.mul(qw1, kAP), B.Q.mul(qw1, kAM)),
        B.Q.mul_congr_r(qw1, T.spinNegentropy(~L, a), B.Q.add(kAP, kAM), spinNegentropy_unfold(~L, a)),
        B.Q.mul_add(qw1, kAP, kAM)),
      B.Q.eq_trans(B.Q.mul(qw2, T.spinNegentropy(~L, b)), B.Q.mul(qw2, B.Q.add(kBP, kBM)), B.Q.add(B.Q.mul(qw2, kBP), B.Q.mul(qw2, kBM)),
        B.Q.mul_congr_r(qw2, T.spinNegentropy(~L, b), B.Q.add(kBP, kBM), spinNegentropy_unfold(~L, b)),
        B.Q.mul_add(qw2, kBP, kBM))),
    qAdd4_rearrange(B.Q.mul(qw1, kAP), B.Q.mul(qw1, kAM), B.Q.mul(qw2, kBP), B.Q.mul(qw2, kBM)))
  B.Q.eq_trans(
    B.Q.add(B.Q.mul(qw1, T.spinNegentropy(~L, a)), B.Q.mul(qw2, T.spinNegentropy(~L, b))),
    B.Q.add(B.Q.add(B.Q.mul(qw1, kAP), B.Q.mul(qw2, kBP)), B.Q.add(B.Q.mul(qw1, kAM), B.Q.mul(qw2, kBM))),
    B.Q.add(T.spinNegentropy(~L, mixTwoSpins(Tw, a, b)), B.Q.add(eP, eM)),
    hL,
    B.Q.eq_trans(
      B.Q.add(B.Q.add(B.Q.mul(qw1, kAP), B.Q.mul(qw2, kBP)), B.Q.add(B.Q.mul(qw1, kAM), B.Q.mul(qw2, kBM))),
      B.Q.add(B.Q.add(kMP, eP), B.Q.add(kMM, eM)),
      B.Q.add(T.spinNegentropy(~L, mixTwoSpins(Tw, a, b)), B.Q.add(eP, eM)),
      B.Q.add_congr(
        B.Q.add(B.Q.mul(qw1, kAP), B.Q.mul(qw2, kBP)), B.Q.add(kMP, eP),
        B.Q.add(B.Q.mul(qw1, kAM), B.Q.mul(qw2, kBM)), B.Q.add(kMM, eM),
        hSp, hSm),
      B.Q.eq_trans(
        B.Q.add(B.Q.add(kMP, eP), B.Q.add(kMM, eM)),
        B.Q.add(B.Q.add(kMP, kMM), B.Q.add(eP, eM)),
        B.Q.add(T.spinNegentropy(~L, mixTwoSpins(Tw, a, b)), B.Q.add(eP, eM)),
        qAdd4_rearrange(kMP, eP, kMM, eM),
        B.Q.add_congr(
          B.Q.add(kMP, kMM), T.spinNegentropy(~L, mixTwoSpins(Tw, a, b)),
          B.Q.add(eP, eM), B.Q.add(eP, eM),
          B.Q.eq_sym(T.spinNegentropy(~L, mixTwoSpins(Tw, a, b)), B.Q.add(kMP, kMM), spinNegentropy_unfold(~L, mixTwoSpins(Tw, a, b))),
          B.Q.eq_refl(B.Q.add(eP, eM))))))

# 2nd Law of Bilateral Exchange: Exact 2-agent erasure conservation.
def bilateral_trade_erasure_balance(~L: E.LogSystem, +Tw: TradeWeight, +p: TwoSpin) -> B.Q.eq(
  twoPhi(~L, p),
  B.Q.add(twoPhi(~L, runBilateralTrade(Tw, p)), tradeErased(~L, Tw, p))
):
  +s1 = TwoSpin.s1(p)
  +s2 = TwoSpin.s2(p)
  +w1 = TradeWeight.w1(Tw)
  +w2 = TradeWeight.w2(Tw)
  +h = B.PosQ.half()
  +e1 = B.Q.add(
    E.erasedInfo(~L, B.PosQ.mul(w1, T.SpinState.pPlus(s1)), B.PosQ.mul(w1, h), B.PosQ.mul(w2, T.SpinState.pPlus(s2)), B.PosQ.mul(w2, h)),
    E.erasedInfo(~L, B.PosQ.mul(w1, T.SpinState.pMinus(s1)), B.PosQ.mul(w1, h), B.PosQ.mul(w2, T.SpinState.pMinus(s2)), B.PosQ.mul(w2, h)))
  +e2 = B.Q.add(
    E.erasedInfo(~L, B.PosQ.mul(w2, T.SpinState.pPlus(s1)), B.PosQ.mul(w2, h), B.PosQ.mul(w1, T.SpinState.pPlus(s2)), B.PosQ.mul(w1, h)),
    E.erasedInfo(~L, B.PosQ.mul(w2, T.SpinState.pMinus(s1)), B.PosQ.mul(w2, h), B.PosQ.mul(w1, T.SpinState.pMinus(s2)), B.PosQ.mul(w1, h)))
  qLinear4(
    T.spinNegentropy(~L, s1),
    T.spinNegentropy(~L, s2),
    T.spinNegentropy(~L, mixTwoSpins(Tw, s1, s2)),
    T.spinNegentropy(~L, mixTwoSpins(tradeFlip(Tw), s1, s2)),
    e1, e2,
    B.Q.of_posq(w1), B.Q.of_posq(w2),
    TradeWeight.sum_one(Tw),
    one_mix_balance(~L, Tw, s1, s2),
    one_mix_balance(~L, tradeFlip(Tw), s1, s2))

def bilateral_trade_decreases(~L: E.LogSystem, +Tw: TradeWeight, +p: TwoSpin) -> B.Q.le(twoPhi(~L, runBilateralTrade(Tw, p)), twoPhi(~L, p)):
  +p1 = twoPhi(~L, runBilateralTrade(Tw, p))
  +p0 = twoPhi(~L, p)
  +e = tradeErased(~L, Tw, p)
  hBal = bilateral_trade_erasure_balance(~L, Tw, p)
  hE = tradeErased_nonneg(~L, Tw, p)
  B.Q.le_trans(
    p1,
    B.Q.add(p1, B.Q.zero()),
    p0,
    B.Q.le_of_eq(p1, B.Q.add(p1, B.Q.zero()), B.Q.eq_sym(B.Q.add(p1, B.Q.zero()), p1, B.Q.add_zero_r(p1))),
    B.Q.le_trans(
      B.Q.add(p1, B.Q.zero()),
      B.Q.add(p1, e),
      p0,
      B.Q.le_add_le(p1, p1, B.Q.zero(), e, B.Q.le_refl(p1), hE),
      B.Q.le_of_eq(B.Q.add(p1, e), p0, B.Q.eq_sym(p0, B.Q.add(p1, e), hBal))))

# Defunctionalized `is Data` 2-Wire Spin Exchange Morphisms over `CompassMorph`

type TwoSpinMorph is Data:
  TSMId{}
  TSMPar{f: CompassMorph, g: CompassMorph}
  TSMTrade{w: TradeWeight}
  TSMComp{g: TwoSpinMorph, f: TwoSpinMorph}

def TwoSpinMorph.run(m: TwoSpinMorph, +p: TwoSpin) -> TwoSpin:
  match m:
    case TSMId{}:
      p
    case TSMPar{f, g}:
      TwoSpin{CompassMorph.run(f, TwoSpin.s1(p)), CompassMorph.run(g, TwoSpin.s2(p))}
    case TSMTrade{w}:
      runBilateralTrade(w, p)
    case TSMComp{g, f}:
      TwoSpinMorph.run(g, TwoSpinMorph.run(f, p))

def TwoSpinMorph.decreases(~L: E.LogSystem, +m: TwoSpinMorph, +p: TwoSpin) -> B.Q.le(twoPhi(~L, TwoSpinMorph.run(m, p)), twoPhi(~L, p)):
  match m:
    case TSMId{}:
      B.Q.le_refl(twoPhi(~L, p))
    case TSMPar{f, g}:
      B.Q.le_add_le(
        T.spinNegentropy(~L, CompassMorph.run(f, TwoSpin.s1(p))), T.spinNegentropy(~L, TwoSpin.s1(p)),
        T.spinNegentropy(~L, CompassMorph.run(g, TwoSpin.s2(p))), T.spinNegentropy(~L, TwoSpin.s2(p)),
        CompassMorph.decreases(~L, f, TwoSpin.s1(p)),
        CompassMorph.decreases(~L, g, TwoSpin.s2(p)))
    case TSMTrade{w}:
      bilateral_trade_decreases(~L, w, p)
    case TSMComp{g, +f}:
      B.Q.le_trans(
        twoPhi(~L, TwoSpinMorph.run(g, TwoSpinMorph.run(f, p))),
        twoPhi(~L, TwoSpinMorph.run(f, p)),
        twoPhi(~L, p),
        TwoSpinMorph.decreases(~L, g, TwoSpinMorph.run(f, p)),
        TwoSpinMorph.decreases(~L, f, p))

def twoSpinExchCat(~L: E.LogSystem) -> EC.EquiCat:
  EC.EquiCat{
    EC.OneObj,
    _ => TwoSpin,
    _ => p => twoPhi(~L, p),
    _ => +p => B.Q.add_nonneg(
      T.spinNegentropy(~L, TwoSpin.s1(p)), T.spinNegentropy(~L, TwoSpin.s2(p)),
      T.spin_negentropy_nonneg(~L, TwoSpin.s1(p)), T.spin_negentropy_nonneg(~L, TwoSpin.s2(p))),
    _ => _ => TwoSpinMorph,
    _ => _ => m => p => TwoSpinMorph.run(m, p),
    _ => TSMId{},
    _ => _ => _ => g => f => TSMComp{g, f},
    _ => _ => {==},
    _ => _ => _ => _ => _ => _ => {==},
    _ => _ => +m => +p => TwoSpinMorph.decreases(~L, m, p)
  }

def parTensor(f: CompassMorph, g: CompassMorph) -> TwoSpinMorph:
  TSMPar{f, g}

def bilateralTradeMorph(Tw: TradeWeight) -> TwoSpinMorph:
  TSMTrade{Tw}

def interchange_law(
  ~L: E.LogSystem,
  +f1: CompassMorph, +f2: CompassMorph, +g1: CompassMorph, +g2: CompassMorph,
  +p: TwoSpin
) -> {
  TwoSpinMorph.run(
    parTensor(
      EC.EquiCat.comp(compassExchCat(~L), EC.Star{}, EC.Star{}, EC.Star{}, f2, f1),
      EC.EquiCat.comp(compassExchCat(~L), EC.Star{}, EC.Star{}, EC.Star{}, g2, g1)),
    p) ==
  TwoSpinMorph.run(
    EC.EquiCat.comp(twoSpinExchCat(~L), EC.Star{}, EC.Star{}, EC.Star{},
      parTensor(f2, g2), parTensor(f1, g1)),
    p) : TwoSpin
}:
  {==}

def par_erasure_additive(~L: E.LogSystem, +f: CompassMorph, +g: CompassMorph, +p: TwoSpin) -> B.Q.eq(
  EC.catErased(~twoSpinExchCat(~L), EC.Star{}, EC.Star{}, parTensor(f, g), p),
  B.Q.add(
    EC.catErased(~compassExchCat(~L), EC.Star{}, EC.Star{}, f, TwoSpin.s1(p)),
    EC.catErased(~compassExchCat(~L), EC.Star{}, EC.Star{}, g, TwoSpin.s2(p)))
):
  +p1 = T.spinNegentropy(~L, TwoSpin.s1(p))
  +p2 = T.spinNegentropy(~L, TwoSpin.s2(p))
  +fp1 = T.spinNegentropy(~L, CompassMorph.run(f, TwoSpin.s1(p)))
  +gp2 = T.spinNegentropy(~L, CompassMorph.run(g, TwoSpin.s2(p)))
  +env = {Con{p1, Con{p2, Con{fp1, Con{gp2, Nil{}}}}} : R.QEnv()}
  R.Ring.q_eq(
    env,
    R.QSub{R.QAdd{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{2}, R.QV{3}}},
    R.QAdd{R.QSub{R.QV{0}, R.QV{2}}, R.QSub{R.QV{1}, R.QV{3}}},
    {==})

def trade_cross_cancel(
  +w1: B.Q, +w2: B.Q, +p1: B.Q, +p2: B.Q, +r1: B.Q, +r2: B.Q,
  h1: B.Q.eq(p1, B.Q.mul(B.Q.half(), B.Q.add(B.Q.one(), r1))),
  h2: B.Q.eq(p2, B.Q.mul(B.Q.half(), B.Q.add(B.Q.one(), r2))),
  hEq: B.Q.eq(B.Q.mul(B.Q.mul(w1, p1), B.Q.mul(w2, B.Q.half())), B.Q.mul(B.Q.mul(w2, p2), B.Q.mul(w1, B.Q.half())))
) -> B.Q.eq(B.Q.mul(w1, B.Q.mul(w2, B.Q.sub(r1, r2))), B.Q.zero()):
  +env = {Con{w1, Con{w2, Con{p1, Con{p2, Con{r1, Con{r2, Nil{}}}}}}} : R.QEnv()}
  +twoW = {R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{0}, R.QV{1}}} : R.QExpr}
  R.Ring.q_eq_ideal(
    env,
    R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QSub{R.QV{4}, R.QV{5}}}},
    R.QC{B.Q.zero()},
    Con{R.EqHyp{R.QC{B.Q.four()}, R.QMul{R.QMul{R.QV{0}, R.QV{2}}, R.QMul{R.QV{1}, R.QC{B.Q.half()}}}, R.QMul{R.QMul{R.QV{1}, R.QV{3}}, R.QMul{R.QV{0}, R.QC{B.Q.half()}}}, hEq},
      Con{R.EqHyp{R.QNeg{twoW}, R.QV{2}, R.QMul{R.QC{B.Q.half()}, R.QAdd{R.QC{B.Q.one()}, R.QV{4}}}, h1},
        Con{R.EqHyp{twoW, R.QV{3}, R.QMul{R.QC{B.Q.half()}, R.QAdd{R.QC{B.Q.one()}, R.QV{5}}}, h2}, Nil{}}}},
    {==})

def bilateral_trade_strict_erasure.diffCross(
  +Tw: TradeWeight,
  +p: TwoSpin,
  hDiffR: B.Not(B.Q.eq(T.SpinState.r(TwoSpin.s1(p)), T.SpinState.r(TwoSpin.s2(p)))),
  hEq: B.PosQ.eq(
    B.PosQ.mul(B.PosQ.mul(TradeWeight.w1(Tw), T.SpinState.pPlus(TwoSpin.s1(p))), B.PosQ.mul(TradeWeight.w2(Tw), B.PosQ.half())),
    B.PosQ.mul(B.PosQ.mul(TradeWeight.w2(Tw), T.SpinState.pPlus(TwoSpin.s2(p))), B.PosQ.mul(TradeWeight.w1(Tw), B.PosQ.half())))
) -> Empty:
  +w1 = TradeWeight.w1(Tw)
  +w2 = TradeWeight.w2(Tw)
  +s1 = TwoSpin.s1(p)
  +s2 = TwoSpin.s2(p)
  +p1 = T.SpinState.pPlus(s1)
  +p2 = T.SpinState.pPlus(s2)
  +h = B.PosQ.half()
  +lhsP = B.PosQ.mul(B.PosQ.mul(w1, p1), B.PosQ.mul(w2, h))
  +rhsP = B.PosQ.mul(B.PosQ.mul(w2, p2), B.PosQ.mul(w1, h))
  eL = B.Q.eq_trans(
    B.Q.of_posq(lhsP),
    B.Q.mul(B.Q.of_posq(B.PosQ.mul(w1, p1)), B.Q.of_posq(B.PosQ.mul(w2, h))),
    B.Q.mul(B.Q.mul(B.Q.of_posq(w1), B.Q.of_posq(p1)), B.Q.mul(B.Q.of_posq(w2), B.Q.half())),
    B.PosQ.q_mul(B.PosQ.mul(w1, p1), B.PosQ.mul(w2, h)),
    B.Q.mul_congr(
      B.Q.of_posq(B.PosQ.mul(w1, p1)), B.Q.mul(B.Q.of_posq(w1), B.Q.of_posq(p1)),
      B.Q.of_posq(B.PosQ.mul(w2, h)), B.Q.mul(B.Q.of_posq(w2), B.Q.half()),
      B.PosQ.q_mul(w1, p1),
      B.PosQ.q_mul(w2, h)))
  eR = B.Q.eq_trans(
    B.Q.of_posq(rhsP),
    B.Q.mul(B.Q.of_posq(B.PosQ.mul(w2, p2)), B.Q.of_posq(B.PosQ.mul(w1, h))),
    B.Q.mul(B.Q.mul(B.Q.of_posq(w2), B.Q.of_posq(p2)), B.Q.mul(B.Q.of_posq(w1), B.Q.half())),
    B.PosQ.q_mul(B.PosQ.mul(w2, p2), B.PosQ.mul(w1, h)),
    B.Q.mul_congr(
      B.Q.of_posq(B.PosQ.mul(w2, p2)), B.Q.mul(B.Q.of_posq(w2), B.Q.of_posq(p2)),
      B.Q.of_posq(B.PosQ.mul(w1, h)), B.Q.mul(B.Q.of_posq(w1), B.Q.half()),
      B.PosQ.q_mul(w2, p2),
      B.PosQ.q_mul(w1, h)))
  hQ = B.Q.eq_trans(
    B.Q.mul(B.Q.mul(B.Q.of_posq(w1), B.Q.of_posq(p1)), B.Q.mul(B.Q.of_posq(w2), B.Q.half())),
    B.Q.of_posq(lhsP),
    B.Q.mul(B.Q.mul(B.Q.of_posq(w2), B.Q.of_posq(p2)), B.Q.mul(B.Q.of_posq(w1), B.Q.half())),
    B.Q.eq_sym(B.Q.of_posq(lhsP), B.Q.mul(B.Q.mul(B.Q.of_posq(w1), B.Q.of_posq(p1)), B.Q.mul(B.Q.of_posq(w2), B.Q.half())), eL),
    B.Q.eq_trans(B.Q.of_posq(lhsP), B.Q.of_posq(rhsP), B.Q.mul(B.Q.mul(B.Q.of_posq(w2), B.Q.of_posq(p2)), B.Q.mul(B.Q.of_posq(w1), B.Q.half())),
      B.PosQ.q_eq_of_eq(lhsP, rhsP, hEq), eR))
  hM1 = trade_cross_cancel(
    B.Q.of_posq(w1), B.Q.of_posq(w2), B.Q.of_posq(p1), B.Q.of_posq(p2),
    T.SpinState.r(s1), T.SpinState.r(s2),
    T.SpinState.pPlus_eq(s1), T.SpinState.pPlus_eq(s2), hQ)
  hM2 = B.Q.mul_pos_eq_zero(B.Q.of_posq(w1), B.Q.mul(B.Q.of_posq(w2), B.Q.sub(T.SpinState.r(s1), T.SpinState.r(s2))), B.PosQ.q_pos(w1), hM1)
  hSub0 = B.Q.mul_pos_eq_zero(B.Q.of_posq(w2), B.Q.sub(T.SpinState.r(s1), T.SpinState.r(s2)), B.PosQ.q_pos(w2), hM2)
  hDiffR(B.Q.eq_of_sub_zero(T.SpinState.r(s1), T.SpinState.r(s2), hSub0))

def bilateral_trade_strict_erasure(
  ~L: E.LogSystem,
  +Tw: TradeWeight,
  +p: TwoSpin,
  hDiffR: B.Not(B.Q.eq(T.SpinState.r(TwoSpin.s1(p)), T.SpinState.r(TwoSpin.s2(p))))
) -> B.Q.pos(tradeErased(~L, Tw, p)):
  +w1 = TradeWeight.w1(Tw)
  +w2 = TradeWeight.w2(Tw)
  +s1 = TwoSpin.s1(p)
  +s2 = TwoSpin.s2(p)
  +h = B.PosQ.half()
  +e1 = E.erasedInfo(~L, B.PosQ.mul(w1, T.SpinState.pPlus(s1)), B.PosQ.mul(w1, h), B.PosQ.mul(w2, T.SpinState.pPlus(s2)), B.PosQ.mul(w2, h))
  +e2 = E.erasedInfo(~L, B.PosQ.mul(w1, T.SpinState.pMinus(s1)), B.PosQ.mul(w1, h), B.PosQ.mul(w2, T.SpinState.pMinus(s2)), B.PosQ.mul(w2, h))
  +e3 = E.erasedInfo(~L, B.PosQ.mul(w2, T.SpinState.pPlus(s1)), B.PosQ.mul(w2, h), B.PosQ.mul(w1, T.SpinState.pPlus(s2)), B.PosQ.mul(w1, h))
  +e4 = E.erasedInfo(~L, B.PosQ.mul(w2, T.SpinState.pMinus(s1)), B.PosQ.mul(w2, h), B.PosQ.mul(w1, T.SpinState.pMinus(s2)), B.PosQ.mul(w1, h))
  h1 = E.strict_erasure_positive(~L,
    B.PosQ.mul(w1, T.SpinState.pPlus(s1)), B.PosQ.mul(w1, h),
    B.PosQ.mul(w2, T.SpinState.pPlus(s2)), B.PosQ.mul(w2, h),
    hEq => bilateral_trade_strict_erasure.diffCross(Tw, p, hDiffR, hEq))
  h2 = E.erasedInfo_nonneg(~L, B.PosQ.mul(w1, T.SpinState.pMinus(s1)), B.PosQ.mul(w1, h), B.PosQ.mul(w2, T.SpinState.pMinus(s2)), B.PosQ.mul(w2, h))
  h3 = E.erasedInfo_nonneg(~L, B.PosQ.mul(w2, T.SpinState.pPlus(s1)), B.PosQ.mul(w2, h), B.PosQ.mul(w1, T.SpinState.pPlus(s2)), B.PosQ.mul(w1, h))
  h4 = E.erasedInfo_nonneg(~L, B.PosQ.mul(w2, T.SpinState.pMinus(s1)), B.PosQ.mul(w2, h), B.PosQ.mul(w1, T.SpinState.pMinus(s2)), B.PosQ.mul(w1, h))
  B.Q.pos_add_nonneg(B.Q.add(e1, e2), B.Q.add(e3, e4), B.Q.pos_add_nonneg(e1, e2, h1, h2), B.Q.add_nonneg(e3, e4, h3, h4))

def bilateral_trade_strict_drop(
  ~L: E.LogSystem,
  +Tw: TradeWeight,
  +p: TwoSpin,
  hDiffR: B.Not(B.Q.eq(T.SpinState.r(TwoSpin.s1(p)), T.SpinState.r(TwoSpin.s2(p))))
) -> B.Q.lt(twoPhi(~L, runBilateralTrade(Tw, p)), twoPhi(~L, p)):
  hBal = bilateral_trade_erasure_balance(~L, Tw, p)
  hPos = bilateral_trade_strict_erasure(~L, Tw, p, hDiffR)
  +env = {Con{twoPhi(~L, p), Con{twoPhi(~L, runBilateralTrade(Tw, p)), Con{tradeErased(~L, Tw, p), Nil{}}}} : R.QEnv()}
  R.Ring.q_lt_farkas(
    env,
    R.QV{1},
    R.QV{0},
    R.LtHyp{R.QC{B.Q.one()}, B.Q.pos_one(), R.QC{B.Q.zero()}, R.QV{2}, hPos},
    B.Q.zero(),
    B.Q.nonneg_zero(),
    Nil{},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}, hBal}, Nil{}},
    Nil{},
    {==})

def bilateral_trade_zero_erasure_forces_eq.go(
  ~L: E.LogSystem,
  +Tw: TradeWeight,
  +p: TwoSpin,
  hZeroE: B.Q.eq(tradeErased(~L, Tw, p), B.Q.zero()),
  t: B.POr<&2, &2, B.Q.lt(T.SpinState.r(TwoSpin.s1(p)), T.SpinState.r(TwoSpin.s2(p))),
     B.POr<&2, &2, B.Q.eq(T.SpinState.r(TwoSpin.s1(p)), T.SpinState.r(TwoSpin.s2(p))),
                   B.Q.lt(T.SpinState.r(TwoSpin.s2(p)), T.SpinState.r(TwoSpin.s1(p)))>>
) -> B.Q.eq(T.SpinState.r(TwoSpin.s1(p)), T.SpinState.r(TwoSpin.s2(p))):
  match t:
    case B.OrL{hlt}:
      +r1 = T.SpinState.r(TwoSpin.s1(p))
      +r2 = T.SpinState.r(TwoSpin.s2(p))
      hPos = bilateral_trade_strict_erasure(~L, Tw, p, heq => B.Q.lt_not_le(r1, r2, hlt, B.Q.le_of_eq(r2, r1, B.Q.eq_sym(r1, r2, heq))))
      B.Empty.elim(B.Q.eq(r1, r2), B.Q.lt_not_le(B.Q.zero(), tradeErased(~L, Tw, p), hPos, B.Q.le_of_eq(tradeErased(~L, Tw, p), B.Q.zero(), hZeroE)))
    case B.OrR{B.OrL{heq}}:
      heq
    case B.OrR{B.OrR{hgt}}:
      +r1 = T.SpinState.r(TwoSpin.s1(p))
      +r2 = T.SpinState.r(TwoSpin.s2(p))
      hPos = bilateral_trade_strict_erasure(~L, Tw, p, heq => B.Q.lt_not_le(r2, r1, hgt, B.Q.le_of_eq(r1, r2, heq)))
      B.Empty.elim(B.Q.eq(r1, r2), B.Q.lt_not_le(B.Q.zero(), tradeErased(~L, Tw, p), hPos, B.Q.le_of_eq(tradeErased(~L, Tw, p), B.Q.zero(), hZeroE)))

def bilateral_trade_zero_erasure_forces_eq(
  ~L: E.LogSystem,
  +Tw: TradeWeight,
  +p: TwoSpin,
  hZeroE: B.Q.eq(tradeErased(~L, Tw, p), B.Q.zero())
) -> B.Q.eq(T.SpinState.r(TwoSpin.s1(p)), T.SpinState.r(TwoSpin.s2(p))):
  bilateral_trade_zero_erasure_forces_eq.go(~L, Tw, p, hZeroE, B.Q.tri(T.SpinState.r(TwoSpin.s1(p)), T.SpinState.r(TwoSpin.s2(p))))

def testOrderedSpin() -> T.SpinState:
  T.SpinState{
    B.HQ.i(),
    {==},
    {==},
    B.Q.half(),
    B.Q.nonneg_half(),
    B.PosQ.three_quarters(),
    B.PosQ.one_quarter(),
    {==},
    {==}
  }

def heatDeathSpin() -> T.SpinState:
  T.SpinState{
    B.HQ.i(),
    {==},
    {==},
    B.Q.zero(),
    B.Q.nonneg_zero(),
    B.PosQ.half(),
    B.PosQ.half(),
    {==},
    {==}
  }

def bilateral_trade_not_iso.at(
  ~L: E.LogSystem,
  +Tw: TradeWeight,
  +p: TwoSpin,
  hDiff: B.Not(B.Q.eq(T.SpinState.r(TwoSpin.s1(p)), T.SpinState.r(TwoSpin.s2(p))))
) -> B.Not(
  B.PEx<&2, &1,
    EC.EquiCat.Hom(twoSpinExchCat(~L), EC.Star{}, EC.Star{}),
    g => @x: TwoSpin -> {
      EC.EquiCat.apply(twoSpinExchCat(~L), EC.Star{}, EC.Star{}, g,
        EC.EquiCat.apply(twoSpinExchCat(~L), EC.Star{}, EC.Star{}, bilateralTradeMorph(Tw), x)) == x : TwoSpin}>
):
  EC.strict_erasure_forbids_inverse(
    ~twoSpinExchCat(~L), EC.Star{}, EC.Star{},
    bilateralTradeMorph(Tw), p,
    bilateral_trade_strict_drop(~L, Tw, p, hDiff))

def bilateral_trade_not_iso(~L: E.LogSystem, +Tw: TradeWeight) -> B.Not(
  B.PEx<&2, &1,
    EC.EquiCat.Hom(twoSpinExchCat(~L), EC.Star{}, EC.Star{}),
    g => @x: TwoSpin -> {
      EC.EquiCat.apply(twoSpinExchCat(~L), EC.Star{}, EC.Star{}, g,
        EC.EquiCat.apply(twoSpinExchCat(~L), EC.Star{}, EC.Star{}, bilateralTradeMorph(Tw), x)) == x : TwoSpin}>
):
  +pTest = {TwoSpin{testOrderedSpin(), heatDeathSpin()} : TwoSpin}
  bilateral_trade_not_iso.at(
    ~L, Tw, pTest,
    heq => B.Q.lt_not_le(B.Q.zero(), B.Q.half(), B.Q.pos_half(), B.Q.le_of_eq(B.Q.half(), B.Q.zero(), heq)))

def marginalize_wire1_le(~L: E.LogSystem, +p: TwoSpin) -> B.Q.le(T.spinNegentropy(~L, TwoSpin.s1(p)), twoPhi(~L, p)):
  +p1 = T.spinNegentropy(~L, TwoSpin.s1(p))
  +p2 = T.spinNegentropy(~L, TwoSpin.s2(p))
  B.Q.le_trans(
    p1,
    B.Q.add(p1, B.Q.zero()),
    B.Q.add(p1, p2),
    B.Q.le_of_eq(p1, B.Q.add(p1, B.Q.zero()), B.Q.eq_sym(B.Q.add(p1, B.Q.zero()), p1, B.Q.add_zero_r(p1))),
    B.Q.le_add_le(p1, p1, B.Q.zero(), p2, B.Q.le_refl(p1), T.spin_negentropy_nonneg(~L, TwoSpin.s2(p))))

# ----------------------------------------------------------------------------
# 6. Multi-Place Adelic Spin Wallets (`PlaceSpin`) & Global Log-Sobolev
# ----------------------------------------------------------------------------

type PlaceSpin is Data:
  PlaceSpin{state: T.SpinState, gamma: B.Q}

def PlaceSpin.state(ps: PlaceSpin) -> T.SpinState:
  PlaceSpin{state, _} = ps
  state

def PlaceSpin.gamma(ps: PlaceSpin) -> B.Q:
  PlaceSpin{_, gamma} = ps
  gamma

def adelicNegentropy(~L: E.LogSystem, ws: List<&2, PlaceSpin>) -> B.Q:
  match ws:
    case Nil{}:
      B.Q.zero()
    case Con{PlaceSpin{state, _}, rest}:
      B.Q.add(T.spinNegentropy(~L, state), adelicNegentropy(~L, rest))

def adelicRadiusSqSum(ws: List<&2, PlaceSpin>) -> B.Q:
  match ws:
    case Nil{}:
      B.Q.zero()
    case Con{PlaceSpin{state, _}, rest}:
      B.Q.add(B.Q.sq(T.SpinState.r(state)), adelicRadiusSqSum(rest))

def adelicDissipation(~L: E.LogSystem, ws: List<&2, PlaceSpin>) -> B.Q:
  match ws:
    case Nil{}:
      B.Q.zero()
    case Con{PlaceSpin{+state, gamma}, rest}:
      B.Q.add(
        B.Q.neg(P.DualQ.d(T.dualSpinNegentropy(~L, state, B.Q.neg(B.Q.mul(gamma, T.SpinState.r(state)))))),
        adelicDissipation(~L, rest))

def AllPlacesHeatDeath(ws: List<&2, PlaceSpin>) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{PlaceSpin{state, _}, rest}:
      B.PAnd<&2, &2, B.Q.eq(T.SpinState.r(state), B.Q.zero()), AllPlacesHeatDeath(rest)>

def AllGammaGe(+gMin: B.Q, ws: List<&2, PlaceSpin>) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{PlaceSpin{_, gamma}, rest}:
      B.PAnd<&2, &2, B.Q.le(gMin, gamma), AllGammaGe(gMin, rest)>

def adelic_wallet_negentropy_nonneg(~L: E.LogSystem, +ws: List<&2, PlaceSpin>) -> B.Q.nonneg(adelicNegentropy(~L, ws)):
  match ws:
    case Nil{}:
      B.Q.nonneg_zero()
    case Con{PlaceSpin{state, _}, rest}:
      B.Q.add_nonneg(
        T.spinNegentropy(~L, state), adelicNegentropy(~L, rest),
        T.spin_negentropy_nonneg(~L, state), adelic_wallet_negentropy_nonneg(~L, rest))

def adelic_wallet_zero_forces_global_heat_death(
  ~L: E.LogSystem,
  +ws: List<&2, PlaceSpin>,
  +hZ: B.Q.eq(adelicNegentropy(~L, ws), B.Q.zero())
) -> AllPlacesHeatDeath(ws):
  match ws hZ:
    case Nil{} _:
      Unit{}
    case Con{PlaceSpin{+state, _}, +rest} hZ:
      +hH = T.spin_negentropy_nonneg(~L, state)
      +hT = adelic_wallet_negentropy_nonneg(~L, rest)
      B.AndIntro{
        T.spin_zero_negentropy_forces_heat_death(~L, state,
          B.Q.add_nonneg_eq_zero_left(T.spinNegentropy(~L, state), adelicNegentropy(~L, rest), hH, hT, hZ)),
        adelic_wallet_zero_forces_global_heat_death(~L, rest,
          B.Q.add_nonneg_eq_zero_right(T.spinNegentropy(~L, state), adelicNegentropy(~L, rest), hH, hT, hZ))}

def qLogSobStep(
  +gMin: B.Q, +g: B.Q, +x: B.Q, +rSq: B.Q, +d: B.Q, +a: B.Q, +b: B.Q, +c: B.Q,
  hG0: B.Q.nonneg(gMin),
  +hGe: B.Q.le(gMin, g),
  hX: B.Q.nonneg(x),
  hR: B.Q.nonneg(rSq),
  hHead: B.Q.le(B.Q.add(B.Q.mul(g, x), B.Q.mul(g, B.Q.mul(B.Q.half(), rSq))), d),
  hTail: B.Q.le(B.Q.add(B.Q.mul(gMin, a), B.Q.mul(gMin, B.Q.mul(B.Q.half(), b))), c)
) -> B.Q.le(
  B.Q.add(B.Q.mul(gMin, B.Q.add(x, a)), B.Q.mul(gMin, B.Q.mul(B.Q.half(), B.Q.add(rSq, b)))),
  B.Q.add(d, c)
):
  +env = {Con{gMin, Con{g, Con{x, Con{rSq, Con{d, Con{a, Con{b, Con{c, Nil{}}}}}}}}} : R.QEnv()}
  R.Ring.q_le_farkas(
    env,
    R.QAdd{R.QMul{R.QV{0}, R.QAdd{R.QV{2}, R.QV{5}}}, R.QMul{R.QV{0}, R.QMul{R.QC{B.Q.half()}, R.QAdd{R.QV{3}, R.QV{6}}}}},
    R.QAdd{R.QV{4}, R.QV{7}},
    B.Q.zero(),
    B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), R.QAdd{R.QMul{R.QV{1}, R.QV{2}}, R.QMul{R.QV{1}, R.QMul{R.QC{B.Q.half()}, R.QV{3}}}}, R.QV{4}, hHead},
      Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), R.QAdd{R.QMul{R.QV{0}, R.QV{5}}, R.QMul{R.QV{0}, R.QMul{R.QC{B.Q.half()}, R.QV{6}}}}, R.QV{7}, hTail},
        Con{R.LeHyp{R.QV{2}, hX, R.QV{0}, R.QV{1}, hGe},
          Con{R.LeHyp{R.QMul{R.QC{B.Q.half()}, R.QV{3}}, B.Q.mul_nonneg(B.Q.half(), rSq, B.Q.nonneg_half(), hR), R.QV{0}, R.QV{1}, hGe}, Nil{}}}}},
    Nil{},
    Nil{},
    {==})

def adelic_wallet_global_log_sobolev(
  ~L: E.LogSystem,
  +gMin: B.Q,
  +hG0: B.Q.nonneg(gMin),
  +ws: List<&2, PlaceSpin>,
  +hGamma: AllGammaGe(gMin, ws)
) -> B.Q.le(
  B.Q.add(B.Q.mul(gMin, adelicNegentropy(~L, ws)), B.Q.mul(gMin, B.Q.mul(B.Q.half(), adelicRadiusSqSum(ws)))),
  adelicDissipation(~L, ws)
):
  match ws hGamma:
    case Nil{} _:
      +env = {Con{gMin, Nil{}} : R.QEnv()}
      R.Ring.q_le_farkas(
        env,
        R.QAdd{R.QMul{R.QV{0}, R.QC{B.Q.zero()}}, R.QMul{R.QV{0}, R.QMul{R.QC{B.Q.half()}, R.QC{B.Q.zero()}}}},
        R.QC{B.Q.zero()},
        B.Q.zero(),
        B.Q.nonneg_zero(),
        Nil{},
        Nil{},
        Nil{},
        {==})
    case Con{PlaceSpin{+state, +gamma}, +rest} B.AndIntro{+hGe, hRest}:
      qLogSobStep(
        gMin, gamma,
        T.spinNegentropy(~L, state), B.Q.sq(T.SpinState.r(state)),
        B.Q.neg(P.DualQ.d(T.dualSpinNegentropy(~L, state, B.Q.neg(B.Q.mul(gamma, T.SpinState.r(state)))))),
        adelicNegentropy(~L, rest), adelicRadiusSqSum(rest), adelicDissipation(~L, rest),
        hG0, hGe,
        T.spin_negentropy_nonneg(~L, state), B.Q.sq_nonneg(T.SpinState.r(state)),
        T.continuous_spin_log_sobolev(~L, state, gamma, B.Q.le_trans(B.Q.zero(), gMin, gamma, hG0, hGe)),
        adelic_wallet_global_log_sobolev(~L, gMin, hG0, rest, hRest))
