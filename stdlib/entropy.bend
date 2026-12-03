import Base
import ../kernel/rationals.bend as B
import ../kernel/polynomials.bend as R

# ============================================================================
# Theory of N (`ToN`) — Kernel Pillar: Entropy, Calculus & Erasure
# (`stdlib/entropy.bend`)
#
# 100% pure, constructive, total Bend 2 port of `ToN/Kernel/Entropy.lean`:
#   1. Constructive Squeeze-to-0 (`BracketLimit`) & `EquiCalculus` ⇒ `LogSystem`.
#   2. Proof by Entropy & Erasure: Gibbs (`D_KL ≥ 0`), Equality-by-Entropy
#      (`D_KL = 0 ⇒ =`), Exact Erasure Conservation (`KL_fine = KL_coarse + Erased`),
#      Data Processing, Strict Arrow of Time (`no_undo_after_erasure`),
#      Jaynes Boltzmann Optimality & Uniqueness.
#   3. Strong Data Processing (`EntropyFlowSystem`, `sdpi_exponential_decay`).
#   4. Adelic Log-Norm Product Balance (`sumLnPos`, Hurwitz primes 3 & 5).
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Small `PosQ` Helpers
# ----------------------------------------------------------------------------

def qMul_qInvPos_cancel(+p: B.PosQ) -> B.Q.eq(B.Q.mul(B.Q.of_posq(p), B.Q.inv_posq(p)), B.Q.one()):
  B.Q.eq_trans(
    B.Q.mul(B.Q.of_posq(p), B.Q.inv_posq(p)),
    B.Q.of_posq(B.PosQ.mul(p, B.PosQ.inv(p))),
    B.Q.one(),
    B.Q.eq_sym(B.Q.of_posq(B.PosQ.mul(p, B.PosQ.inv(p))), B.Q.mul(B.Q.of_posq(p), B.Q.inv_posq(p)), B.PosQ.q_mul(p, B.PosQ.inv(p))),
    B.PosQ.q_eq_of_eq(B.PosQ.mul(p, B.PosQ.inv(p)), B.PosQ.one(), B.PosQ.inv_cancel(p)))

def qInvPos_inv_eq(+u: B.PosQ) -> B.Q.eq(B.Q.inv_posq(B.PosQ.inv(u)), B.Q.of_posq(u)):
  match u:
    case B.PosQ{n, d}:
      B.Q.eq_refl(B.Q.of_posq(B.PosQ{n, d}))

# ----------------------------------------------------------------------------
# 1. Squeeze-to-0 (`BracketLimit`) & Calculus (`EquiCalculus` ⇒ `LogSystem`)
# ----------------------------------------------------------------------------

type BracketLimit is Type:
  BracketLimit{
    lo: Nat -> B.Q,
    hi: Nat -> B.Q,
    bracket_le: @k: Nat -> B.Q.le(lo(k), hi(k)),
    squeeze: @eps: B.PosQ -> B.PEx<&2, &2, Nat, k => B.Q.lt(B.Q.sub(hi(k), lo(k)), B.Q.of_posq(eps))>
  }

def BracketLimit.lo(b: BracketLimit, k: Nat) -> B.Q:
  BracketLimit{lo, _, _, _} = b
  lo(k)

def BracketLimit.hi(b: BracketLimit, k: Nat) -> B.Q:
  BracketLimit{_, hi, _, _} = b
  hi(k)

def BracketLimit.bracket_le(b: BracketLimit, +k: Nat) -> B.Q.le(BracketLimit.lo(b, k), BracketLimit.hi(b, k)):
  BracketLimit{_, _, bracket_le, _} = b
  bracket_le(k)

def BracketLimit.squeeze(b: BracketLimit, +eps: B.PosQ) -> B.PEx<&2, &2, Nat, k => B.Q.lt(B.Q.sub(BracketLimit.hi(b, k), BracketLimit.lo(b, k)), B.Q.of_posq(eps))>:
  BracketLimit{_, _, _, squeeze} = b
  squeeze(eps)

def bracket_limit_no_lt.refute(
  ~BL: BracketLimit,
  +a: B.Q,
  +b: B.Q,
  +eps: B.PosQ,
  +k: Nat,
  hEps: B.Q.eq(B.Q.of_posq(eps), B.Q.sub(b, a)),
  hk: B.Q.lt(B.Q.sub(BracketLimit.hi(BL, k), BracketLimit.lo(BL, k)), B.Q.of_posq(eps)),
  haK: B.PAnd<&2, &2, B.Q.le(BracketLimit.lo(BL, k), a), B.Q.le(a, BracketLimit.hi(BL, k))>,
  hbK: B.PAnd<&2, &2, B.Q.le(BracketLimit.lo(BL, k), b), B.Q.le(b, BracketLimit.hi(BL, k))>
) -> Empty:
  B.AndIntro{haLo, _} = haK
  B.AndIntro{_, hbHi} = hbK
  +env = {Con{a, Con{b, Con{BracketLimit.lo(BL, k), Con{BracketLimit.hi(BL, k), Con{B.Q.of_posq(eps), Nil{}}}}}} : R.QEnv()}
  R.Ring.q_refute(
    env,
    R.LtHyp{R.QC{B.Q.one()}, B.Q.pos_one(), R.QSub{R.QV{3}, R.QV{2}}, R.QV{4}, hk},
    B.Q.zero(),
    B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), R.QV{2}, R.QV{0}, haLo},
      Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), R.QV{1}, R.QV{3}, hbHi}, Nil{}}},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{4}, R.QSub{R.QV{1}, R.QV{0}}, hEps}, Nil{}},
    Nil{},
    {==})

def bracket_limit_no_lt.unp_k(
  ~BL: BracketLimit,
  +a: B.Q,
  +b: B.Q,
  ha: @k: Nat -> B.PAnd<&2, &2, B.Q.le(BracketLimit.lo(BL, k), a), B.Q.le(a, BracketLimit.hi(BL, k))>,
  hb: @k: Nat -> B.PAnd<&2, &2, B.Q.le(BracketLimit.lo(BL, k), b), B.Q.le(b, BracketLimit.hi(BL, k))>,
  +eps: B.PosQ,
  hEps: B.Q.eq(B.Q.of_posq(eps), B.Q.sub(b, a)),
  wk: B.PEx<&2, &2, Nat, k => B.Q.lt(B.Q.sub(BracketLimit.hi(BL, k), BracketLimit.lo(BL, k)), B.Q.of_posq(eps))>
) -> Empty:
  B.ExIntro{+k, hk} = wk
  bracket_limit_no_lt.refute(~BL, a, b, eps, k, hEps, hk, ha(k), hb(k))

def bracket_limit_no_lt.unp_eps(
  ~BL: BracketLimit,
  +a: B.Q,
  +b: B.Q,
  ha: @k: Nat -> B.PAnd<&2, &2, B.Q.le(BracketLimit.lo(BL, k), a), B.Q.le(a, BracketLimit.hi(BL, k))>,
  hb: @k: Nat -> B.PAnd<&2, &2, B.Q.le(BracketLimit.lo(BL, k), b), B.Q.le(b, BracketLimit.hi(BL, k))>,
  weps: B.PEx<&2, &2, B.PosQ, eps => B.Q.eq(B.Q.of_posq(eps), B.Q.sub(b, a))>
) -> Empty:
  B.ExIntro{+eps, hEps} = weps
  bracket_limit_no_lt.unp_k(~BL, a, b, ha, hb, eps, hEps, BracketLimit.squeeze(BL, eps))

def bracket_limit_no_lt(
  ~BL: BracketLimit,
  +a: B.Q,
  +b: B.Q,
  ha: @k: Nat -> B.PAnd<&2, &2, B.Q.le(BracketLimit.lo(BL, k), a), B.Q.le(a, BracketLimit.hi(BL, k))>,
  hb: @k: Nat -> B.PAnd<&2, &2, B.Q.le(BracketLimit.lo(BL, k), b), B.Q.le(b, BracketLimit.hi(BL, k))>,
  hlt: B.Q.lt(a, b)
) -> Empty:
  bracket_limit_no_lt.unp_eps(~BL, a, b, ha, hb, B.Q.pos_of_qpos(B.Q.sub(b, a), B.Q.pos_sub_of_lt(a, b, hlt)))

def bracket_limit_unique.go(
  ~BL: BracketLimit,
  +x: B.Q,
  +y: B.Q,
  hx: @k: Nat -> B.PAnd<&2, &2, B.Q.le(BracketLimit.lo(BL, k), x), B.Q.le(x, BracketLimit.hi(BL, k))>,
  hy: @k: Nat -> B.PAnd<&2, &2, B.Q.le(BracketLimit.lo(BL, k), y), B.Q.le(y, BracketLimit.hi(BL, k))>,
  t: B.POr<&2, &2, B.Q.lt(x, y), B.POr<&2, &2, B.Q.eq(x, y), B.Q.lt(y, x)>>
) -> B.Q.eq(x, y):
  match t:
    case B.OrL{hlt}:
      B.Empty.elim(B.Q.eq(x, y), bracket_limit_no_lt(~BL, x, y, hx, hy, hlt))
    case B.OrR{B.OrL{heq}}:
      heq
    case B.OrR{B.OrR{hgt}}:
      B.Empty.elim(B.Q.eq(x, y), bracket_limit_no_lt(~BL, y, x, hy, hx, hgt))

# Uniqueness of any rational trapped inside a `BracketLimit` (Squeeze-to-0 proves Equality).
def bracket_limit_unique(
  ~BL: BracketLimit,
  +x: B.Q,
  +y: B.Q,
  hx: @k: Nat -> B.PAnd<&2, &2, B.Q.le(BracketLimit.lo(BL, k), x), B.Q.le(x, BracketLimit.hi(BL, k))>,
  hy: @k: Nat -> B.PAnd<&2, &2, B.Q.le(BracketLimit.lo(BL, k), y), B.Q.le(y, BracketLimit.hi(BL, k))>
) -> B.Q.eq(x, y):
  bracket_limit_unique.go(~BL, x, y, hx, hy, B.Q.tri(x, y))

# Pure logarithm interface deduced from `EquiCalculus` (`ln u ≤ u - 1` with equality iff `u = 1`).
type LogSystem is Type:
  LogSystem{
    ln: B.PosQ -> B.Q,
    ln_congr: @x: B.PosQ -> @y: B.PosQ -> B.PosQ.eq(x, y) -> B.Q.eq(ln(x), ln(y)),
    ln_one: B.Q.eq(ln(B.PosQ.one()), B.Q.zero()),
    ln_mul: @x: B.PosQ -> @y: B.PosQ -> B.Q.eq(ln(B.PosQ.mul(x, y)), B.Q.add(ln(x), ln(y))),
    ln_inv: @x: B.PosQ -> B.Q.eq(ln(B.PosQ.inv(x)), B.Q.neg(ln(x))),
    ln_le_sub_one: @u: B.PosQ -> B.Q.le(ln(u), B.Q.sub(B.Q.of_posq(u), B.Q.one())),
    ln_eq_sub_one_imp_one: @u: B.PosQ -> B.Q.eq(ln(u), B.Q.sub(B.Q.of_posq(u), B.Q.one())) -> B.PosQ.eq(u, B.PosQ.one())
  }

def LogSystem.ln(l: LogSystem, x: B.PosQ) -> B.Q:
  LogSystem{ln, _, _, _, _, _, _} = l
  ln(x)

def LogSystem.ln_congr(l: LogSystem, +x: B.PosQ, +y: B.PosQ, h: B.PosQ.eq(x, y)) -> B.Q.eq(LogSystem.ln(l, x), LogSystem.ln(l, y)):
  LogSystem{_, ln_congr, _, _, _, _, _} = l
  ln_congr(x, y, h)

def LogSystem.ln_one(l: LogSystem) -> B.Q.eq(LogSystem.ln(l, B.PosQ.one()), B.Q.zero()):
  LogSystem{_, _, ln_one, _, _, _, _} = l
  ln_one

def LogSystem.ln_mul(l: LogSystem, +x: B.PosQ, +y: B.PosQ) -> B.Q.eq(LogSystem.ln(l, B.PosQ.mul(x, y)), B.Q.add(LogSystem.ln(l, x), LogSystem.ln(l, y))):
  LogSystem{_, _, _, ln_mul, _, _, _} = l
  ln_mul(x, y)

def LogSystem.ln_inv(l: LogSystem, +x: B.PosQ) -> B.Q.eq(LogSystem.ln(l, B.PosQ.inv(x)), B.Q.neg(LogSystem.ln(l, x))):
  LogSystem{_, _, _, _, ln_inv, _, _} = l
  ln_inv(x)

def LogSystem.ln_le_sub_one(l: LogSystem, +u: B.PosQ) -> B.Q.le(LogSystem.ln(l, u), B.Q.sub(B.Q.of_posq(u), B.Q.one())):
  LogSystem{_, _, _, _, _, ln_le_sub_one, _} = l
  ln_le_sub_one(u)

def LogSystem.ln_eq_sub_one_imp_one(l: LogSystem, +u: B.PosQ, h: B.Q.eq(LogSystem.ln(l, u), B.Q.sub(B.Q.of_posq(u), B.Q.one()))) -> B.PosQ.eq(u, B.PosQ.one()):
  LogSystem{_, _, _, _, _, _, ln_eq_sub_one_imp_one} = l
  ln_eq_sub_one_imp_one(u, h)

type EquiCalculus is Type:
  EquiCalculus{
    intInv: B.PosQ -> B.Q,
    intInv_congr: @x: B.PosQ -> @y: B.PosQ -> B.PosQ.eq(x, y) -> B.Q.eq(intInv(x), intInv(y)),
    intInv_one: B.Q.eq(intInv(B.PosQ.one()), B.Q.zero()),
    intInv_mul: @x: B.PosQ -> @y: B.PosQ -> B.Q.eq(intInv(B.PosQ.mul(x, y)), B.Q.add(intInv(x), intInv(y))),
    intInv_inv: @x: B.PosQ -> B.Q.eq(intInv(B.PosQ.inv(x)), B.Q.neg(intInv(x))),
    intInv_lt_sub_one: @u: B.PosQ -> B.Q.lt(B.Q.one(), B.Q.of_posq(u)) -> B.Q.lt(intInv(u), B.Q.sub(B.Q.of_posq(u), B.Q.one())),
    intInv_gt_one_sub_inv: @u: B.PosQ -> B.Q.lt(B.Q.one(), B.Q.of_posq(u)) -> B.Q.lt(B.Q.sub(B.Q.one(), B.Q.inv_posq(u)), intInv(u))
  }

def EquiCalculus.intInv(c: EquiCalculus, x: B.PosQ) -> B.Q:
  EquiCalculus{intInv, _, _, _, _, _, _} = c
  intInv(x)

def EquiCalculus.intInv_congr(c: EquiCalculus, +x: B.PosQ, +y: B.PosQ, h: B.PosQ.eq(x, y)) -> B.Q.eq(EquiCalculus.intInv(c, x), EquiCalculus.intInv(c, y)):
  EquiCalculus{_, intInv_congr, _, _, _, _, _} = c
  intInv_congr(x, y, h)

def EquiCalculus.intInv_one(c: EquiCalculus) -> B.Q.eq(EquiCalculus.intInv(c, B.PosQ.one()), B.Q.zero()):
  EquiCalculus{_, _, intInv_one, _, _, _, _} = c
  intInv_one

def EquiCalculus.intInv_mul(c: EquiCalculus, +x: B.PosQ, +y: B.PosQ) -> B.Q.eq(EquiCalculus.intInv(c, B.PosQ.mul(x, y)), B.Q.add(EquiCalculus.intInv(c, x), EquiCalculus.intInv(c, y))):
  EquiCalculus{_, _, _, intInv_mul, _, _, _} = c
  intInv_mul(x, y)

def EquiCalculus.intInv_inv(c: EquiCalculus, +x: B.PosQ) -> B.Q.eq(EquiCalculus.intInv(c, B.PosQ.inv(x)), B.Q.neg(EquiCalculus.intInv(c, x))):
  EquiCalculus{_, _, _, _, intInv_inv, _, _} = c
  intInv_inv(x)

def EquiCalculus.intInv_lt_sub_one(c: EquiCalculus, +u: B.PosQ, h: B.Q.lt(B.Q.one(), B.Q.of_posq(u))) -> B.Q.lt(EquiCalculus.intInv(c, u), B.Q.sub(B.Q.of_posq(u), B.Q.one())):
  EquiCalculus{_, _, _, _, _, intInv_lt_sub_one, _} = c
  intInv_lt_sub_one(u, h)

def EquiCalculus.intInv_gt_one_sub_inv(c: EquiCalculus, +u: B.PosQ, h: B.Q.lt(B.Q.one(), B.Q.of_posq(u))) -> B.Q.lt(B.Q.sub(B.Q.one(), B.Q.inv_posq(u)), EquiCalculus.intInv(c, u)):
  EquiCalculus{_, _, _, _, _, _, intInv_gt_one_sub_inv} = c
  intInv_gt_one_sub_inv(u, h)

def calculus_strict_ne.go(
  ~C: EquiCalculus,
  +u: B.PosQ,
  hNe: B.Not(B.PosQ.eq(u, B.PosQ.one())),
  t: B.POr<&2, &2, B.Q.lt(B.Q.one(), B.Q.of_posq(u)), B.POr<&2, &2, B.Q.eq(B.Q.one(), B.Q.of_posq(u)), B.Q.lt(B.Q.of_posq(u), B.Q.one())>>
) -> B.Q.lt(EquiCalculus.intInv(C, u), B.Q.sub(B.Q.of_posq(u), B.Q.one())):
  match t:
    case B.OrL{hGt}:
      EquiCalculus.intInv_lt_sub_one(C, u, hGt)
    case B.OrR{B.OrL{hEq}}:
      hU1 = B.PosQ.eq_of_q_eq(u, B.PosQ.one(), B.Q.eq_sym(B.Q.one(), B.Q.of_posq(u), hEq))
      B.Empty.elim(B.Q.lt(EquiCalculus.intInv(C, u), B.Q.sub(B.Q.of_posq(u), B.Q.one())), hNe(hU1))
    case B.OrR{B.OrR{hLt}}:
      +env1 = {Con{B.Q.of_posq(u), Con{B.Q.inv_posq(u), Nil{}}} : R.QEnv()}
      hInvGt = R.Ring.q_lt_farkas(
        env1,
        R.QC{B.Q.one()},
        R.QV{1},
        R.LtHyp{R.QV{1}, B.PosQ.q_pos(B.PosQ.inv(u)), R.QV{0}, R.QC{B.Q.one()}, hLt},
        B.Q.zero(),
        B.Q.nonneg_zero(),
        Nil{},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QMul{R.QV{0}, R.QV{1}}, R.QC{B.Q.one()}, qMul_qInvPos_cancel(u)}, Nil{}},
        Nil{},
        {==})
      hGtInv = EquiCalculus.intInv_gt_one_sub_inv(C, B.PosQ.inv(u), hInvGt)
      hInv = EquiCalculus.intInv_inv(C, u)
      hInvInv = qInvPos_inv_eq(u)
      +env2 = {Con{B.Q.of_posq(u), Con{B.Q.inv_posq(B.PosQ.inv(u)), Con{EquiCalculus.intInv(C, u), Con{EquiCalculus.intInv(C, B.PosQ.inv(u)), Nil{}}}}} : R.QEnv()}
      R.Ring.q_lt_farkas(
        env2,
        R.QV{2},
        R.QSub{R.QV{0}, R.QC{B.Q.one()}},
        R.LtHyp{R.QC{B.Q.one()}, B.Q.pos_one(), R.QSub{R.QC{B.Q.one()}, R.QV{1}}, R.QV{3}, hGtInv},
        B.Q.zero(),
        B.Q.nonneg_zero(),
        Nil{},
        Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{1}, R.QV{0}, hInvInv},
          Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{3}, R.QNeg{R.QV{2}}, hInv}, Nil{}}},
        Nil{},
        {==})

def calculus_strict_ne(
  ~C: EquiCalculus,
  +u: B.PosQ,
  hNe: B.Not(B.PosQ.eq(u, B.PosQ.one()))
) -> B.Q.lt(EquiCalculus.intInv(C, u), B.Q.sub(B.Q.of_posq(u), B.Q.one())):
  calculus_strict_ne.go(~C, u, hNe, B.Q.tri(B.Q.one(), B.Q.of_posq(u)))

def logSystem_of_calculus.le_sub_one.go(
  ~C: EquiCalculus,
  +u: B.PosQ,
  t: B.POr<&2, &2, B.Q.lt(B.Q.one(), B.Q.of_posq(u)), B.POr<&2, &2, B.Q.eq(B.Q.one(), B.Q.of_posq(u)), B.Q.lt(B.Q.of_posq(u), B.Q.one())>>
) -> B.Q.le(EquiCalculus.intInv(C, u), B.Q.sub(B.Q.of_posq(u), B.Q.one())):
  match t:
    case B.OrL{hGt}:
      B.Q.le_of_lt(EquiCalculus.intInv(C, u), B.Q.sub(B.Q.of_posq(u), B.Q.one()), EquiCalculus.intInv_lt_sub_one(C, u, hGt))
    case B.OrR{B.OrL{+hEq}}:
      hU1 = B.PosQ.eq_of_q_eq(u, B.PosQ.one(), B.Q.eq_sym(B.Q.one(), B.Q.of_posq(u), hEq))
      hC = EquiCalculus.intInv_congr(C, u, B.PosQ.one(), hU1)
      h1 = EquiCalculus.intInv_one(C)
      +env = {Con{B.Q.of_posq(u), Con{EquiCalculus.intInv(C, u), Con{EquiCalculus.intInv(C, B.PosQ.one()), Nil{}}}} : R.QEnv()}
      hEqSub = R.Ring.q_eq_ideal(
        env,
        R.QV{1},
        R.QSub{R.QV{0}, R.QC{B.Q.one()}},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QV{2}, hC},
          Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{2}, R.QC{B.Q.zero()}, h1},
            Con{R.EqHyp{R.QC{B.Q.one()}, R.QC{B.Q.one()}, R.QV{0}, hEq}, Nil{}}}},
        {==})
      B.Q.le_of_eq(EquiCalculus.intInv(C, u), B.Q.sub(B.Q.of_posq(u), B.Q.one()), hEqSub)
    case B.OrR{B.OrR{hLt}}:
      B.Q.le_of_lt(
        EquiCalculus.intInv(C, u),
        B.Q.sub(B.Q.of_posq(u), B.Q.one()),
        calculus_strict_ne(~C, u, hU1 => B.Q.lt_not_le(
          B.Q.of_posq(u), B.Q.one(), hLt,
          B.Q.le_of_eq(B.Q.one(), B.Q.of_posq(u), B.Q.eq_sym(B.Q.of_posq(u), B.Q.one(), B.PosQ.q_eq_of_eq(u, B.PosQ.one(), hU1))))))

def logSystem_of_calculus.le_sub_one(~C: EquiCalculus, +u: B.PosQ) -> B.Q.le(EquiCalculus.intInv(C, u), B.Q.sub(B.Q.of_posq(u), B.Q.one())):
  logSystem_of_calculus.le_sub_one.go(~C, u, B.Q.tri(B.Q.one(), B.Q.of_posq(u)))

def logSystem_of_calculus.eq_sub_one_imp_one.go(
  ~C: EquiCalculus,
  +u: B.PosQ,
  hEq: B.Q.eq(EquiCalculus.intInv(C, u), B.Q.sub(B.Q.of_posq(u), B.Q.one())),
  t: B.POr<&2, &2, B.Q.lt(B.Q.one(), B.Q.of_posq(u)), B.POr<&2, &2, B.Q.eq(B.Q.one(), B.Q.of_posq(u)), B.Q.lt(B.Q.of_posq(u), B.Q.one())>>
) -> B.PosQ.eq(u, B.PosQ.one()):
  match t:
    case B.OrL{hGt}:
      hLt = EquiCalculus.intInv_lt_sub_one(C, u, hGt)
      B.Empty.elim(B.PosQ.eq(u, B.PosQ.one()), B.Q.lt_not_le(
        EquiCalculus.intInv(C, u), B.Q.sub(B.Q.of_posq(u), B.Q.one()), hLt,
        B.Q.le_of_eq(B.Q.sub(B.Q.of_posq(u), B.Q.one()), EquiCalculus.intInv(C, u),
          B.Q.eq_sym(EquiCalculus.intInv(C, u), B.Q.sub(B.Q.of_posq(u), B.Q.one()), hEq))))
    case B.OrR{B.OrL{hU1}}:
      B.PosQ.eq_of_q_eq(u, B.PosQ.one(), B.Q.eq_sym(B.Q.one(), B.Q.of_posq(u), hU1))
    case B.OrR{B.OrR{hLt}}:
      hStrict = calculus_strict_ne(~C, u, hU1 => B.Q.lt_not_le(
        B.Q.of_posq(u), B.Q.one(), hLt,
        B.Q.le_of_eq(B.Q.one(), B.Q.of_posq(u), B.Q.eq_sym(B.Q.of_posq(u), B.Q.one(), B.PosQ.q_eq_of_eq(u, B.PosQ.one(), hU1)))))
      B.Empty.elim(B.PosQ.eq(u, B.PosQ.one()), B.Q.lt_not_le(
        EquiCalculus.intInv(C, u), B.Q.sub(B.Q.of_posq(u), B.Q.one()), hStrict,
        B.Q.le_of_eq(B.Q.sub(B.Q.of_posq(u), B.Q.one()), EquiCalculus.intInv(C, u),
          B.Q.eq_sym(EquiCalculus.intInv(C, u), B.Q.sub(B.Q.of_posq(u), B.Q.one()), hEq))))

def logSystem_of_calculus.eq_sub_one_imp_one(
  ~C: EquiCalculus,
  +u: B.PosQ,
  hEq: B.Q.eq(EquiCalculus.intInv(C, u), B.Q.sub(B.Q.of_posq(u), B.Q.one()))
) -> B.PosQ.eq(u, B.PosQ.one()):
  logSystem_of_calculus.eq_sub_one_imp_one.go(~C, u, hEq, B.Q.tri(B.Q.one(), B.Q.of_posq(u)))

def logSystem_of_calculus(~C: EquiCalculus) -> LogSystem:
  LogSystem{
    u => EquiCalculus.intInv(C, u),
    x => y => h => EquiCalculus.intInv_congr(C, x, y, h),
    EquiCalculus.intInv_one(C),
    x => y => EquiCalculus.intInv_mul(C, x, y),
    x => EquiCalculus.intInv_inv(C, x),
    u => logSystem_of_calculus.le_sub_one(~C, u),
    u => h => logSystem_of_calculus.eq_sub_one_imp_one(~C, u, h)
  }

def ln_div(~L: LogSystem, +a: B.PosQ, +b: B.PosQ) -> B.Q.eq(LogSystem.ln(L, B.PosQ.div(a, b)), B.Q.sub(LogSystem.ln(L, a), LogSystem.ln(L, b))):
  B.Q.eq_trans(
    LogSystem.ln(L, B.PosQ.div(a, b)),
    B.Q.add(LogSystem.ln(L, a), LogSystem.ln(L, B.PosQ.inv(b))),
    B.Q.sub(LogSystem.ln(L, a), LogSystem.ln(L, b)),
    LogSystem.ln_mul(L, a, B.PosQ.inv(b)),
    B.Q.add_congr(LogSystem.ln(L, a), LogSystem.ln(L, a), LogSystem.ln(L, B.PosQ.inv(b)), B.Q.neg(LogSystem.ln(L, b)),
      B.Q.eq_refl(LogSystem.ln(L, a)), LogSystem.ln_inv(L, b)))

def ln_div_flip(~L: LogSystem, +a: B.PosQ, +b: B.PosQ) -> B.Q.eq(LogSystem.ln(L, B.PosQ.div(a, b)), B.Q.neg(LogSystem.ln(L, B.PosQ.div(b, a)))):
  eInv = B.PosQ.eq_sym(B.PosQ.inv(B.PosQ.div(b, a)), B.PosQ.div(a, b), B.PosQ.inv_div(b, a))
  B.Q.eq_trans(
    LogSystem.ln(L, B.PosQ.div(a, b)),
    LogSystem.ln(L, B.PosQ.inv(B.PosQ.div(b, a))),
    B.Q.neg(LogSystem.ln(L, B.PosQ.div(b, a))),
    LogSystem.ln_congr(L, B.PosQ.div(a, b), B.PosQ.inv(B.PosQ.div(b, a)), eInv),
    LogSystem.ln_inv(L, B.PosQ.div(b, a)))

# ----------------------------------------------------------------------------
# 2. Proof by Entropy & Erasure (Gibbs, Equality, DPI, Jaynes, SDPI)
# ----------------------------------------------------------------------------

type PairWeight is Data:
  PairWeight{p: B.PosQ, q: B.PosQ}

def PairWeight.p(w: PairWeight) -> B.PosQ:
  PairWeight{p, _} = w
  p

def PairWeight.q(w: PairWeight) -> B.PosQ:
  PairWeight{_, q} = w
  q

def sumP(ws: List<&2, PairWeight>) -> B.Q:
  match ws:
    case Nil{}:
      B.Q.zero()
    case Con{PairWeight{p, _}, rest}:
      B.Q.add(B.Q.of_posq(p), sumP(rest))

def sumQ(ws: List<&2, PairWeight>) -> B.Q:
  match ws:
    case Nil{}:
      B.Q.zero()
    case Con{PairWeight{_, q}, rest}:
      B.Q.add(B.Q.of_posq(q), sumQ(rest))

def klTerm(~L: LogSystem, +p: B.PosQ, +q: B.PosQ) -> B.Q:
  B.Q.mul(B.Q.of_posq(p), LogSystem.ln(L, B.PosQ.div(p, q)))

def klGap(~L: LogSystem, +p: B.PosQ, +q: B.PosQ) -> B.Q:
  B.Q.sub(klTerm(~L, p, q), B.Q.sub(B.Q.of_posq(p), B.Q.of_posq(q)))

def klDiv(~L: LogSystem, ws: List<&2, PairWeight>) -> B.Q:
  match ws:
    case Nil{}:
      B.Q.zero()
    case Con{PairWeight{p, q}, rest}:
      B.Q.add(klTerm(~L, p, q), klDiv(~L, rest))

def totalGap(~L: LogSystem, ws: List<&2, PairWeight>) -> B.Q:
  match ws:
    case Nil{}:
      B.Q.zero()
    case Con{PairWeight{p, q}, rest}:
      B.Q.add(klGap(~L, p, q), totalGap(~L, rest))

def AllSlotsEqual(ws: List<&2, PairWeight>) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{PairWeight{p, q}, rest}:
      B.PAnd<&2, &2, B.PosQ.eq(p, q), AllSlotsEqual(rest)>

def klGap_nonneg(~L: LogSystem, +p: B.PosQ, +q: B.PosQ) -> B.Q.nonneg(klGap(~L, p, q)):
  hLn = LogSystem.ln_le_sub_one(L, B.PosQ.div(q, p))
  hFlip = ln_div_flip(~L, p, q)
  hCanc = B.PosQ.q_div_cancel(p, q)
  +env = {Con{B.Q.of_posq(p), Con{B.Q.of_posq(q), Con{B.Q.of_posq(B.PosQ.div(q, p)), Con{LogSystem.ln(L, B.PosQ.div(p, q)), Con{LogSystem.ln(L, B.PosQ.div(q, p)), Nil{}}}}}} : R.QEnv()}
  R.Ring.q_le_farkas(
    env,
    R.QC{B.Q.zero()},
    R.QSub{R.QMul{R.QV{0}, R.QV{3}}, R.QSub{R.QV{0}, R.QV{1}}},
    B.Q.zero(),
    B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QV{0}, B.PosQ.q_nonneg(p), R.QV{4}, R.QSub{R.QV{2}, R.QC{B.Q.one()}}, hLn}, Nil{}},
    Con{R.EqHyp{R.QV{0}, R.QV{3}, R.QNeg{R.QV{4}}, hFlip},
      Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QMul{R.QV{0}, R.QV{2}}, R.QV{1}, hCanc}, Nil{}}},
    Nil{},
    {==})

def klGap_eq_zero_imp_eq(~L: LogSystem, +p: B.PosQ, +q: B.PosQ, hZ: B.Q.eq(klGap(~L, p, q), B.Q.zero())) -> B.PosQ.eq(p, q):
  hFlip = ln_div_flip(~L, p, q)
  hCanc = B.PosQ.q_div_cancel(p, q)
  +env = {Con{B.Q.of_posq(p), Con{B.Q.of_posq(q), Con{B.Q.of_posq(B.PosQ.div(q, p)), Con{LogSystem.ln(L, B.PosQ.div(p, q)), Con{LogSystem.ln(L, B.PosQ.div(q, p)), Nil{}}}}}} : R.QEnv()}
  hMulZ = R.Ring.q_eq_ideal(
    env,
    R.QMul{R.QV{0}, R.QSub{R.QV{4}, R.QSub{R.QV{2}, R.QC{B.Q.one()}}}},
    R.QC{B.Q.zero()},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QSub{R.QMul{R.QV{0}, R.QV{3}}, R.QSub{R.QV{0}, R.QV{1}}}, R.QC{B.Q.zero()}, hZ},
      Con{R.EqHyp{R.QV{0}, R.QV{3}, R.QNeg{R.QV{4}}, hFlip},
        Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QMul{R.QV{0}, R.QV{2}}, R.QV{1}, hCanc}, Nil{}}}},
    {==})
  hDiffZ = B.Q.mul_pos_eq_zero(
    B.Q.of_posq(p),
    B.Q.sub(LogSystem.ln(L, B.PosQ.div(q, p)), B.Q.sub(B.Q.of_posq(B.PosQ.div(q, p)), B.Q.one())),
    B.PosQ.q_pos(p),
    hMulZ)
  hLnU = B.Q.eq_of_sub_zero(
    LogSystem.ln(L, B.PosQ.div(q, p)),
    B.Q.sub(B.Q.of_posq(B.PosQ.div(q, p)), B.Q.one()),
    hDiffZ)
  hDiv1 = LogSystem.ln_eq_sub_one_imp_one(L, B.PosQ.div(q, p), hLnU)
  B.PosQ.eq_sym(q, p, B.PosQ.eq_of_div_eq_one(q, p, hDiv1))

def totalGap_eq_kl_sub_diff(~L: LogSystem, +ws: List<&2, PairWeight>) -> B.Q.eq(totalGap(~L, ws), B.Q.sub(klDiv(~L, ws), B.Q.sub(sumP(ws), sumQ(ws)))):
  match ws:
    case Nil{}:
      R.Ring.q_eq(Nil{}, R.QC{B.Q.zero()}, R.QSub{R.QC{B.Q.zero()}, R.QSub{R.QC{B.Q.zero()}, R.QC{B.Q.zero()}}}, {==})
    case Con{PairWeight{p, q}, rest}:
      ih = totalGap_eq_kl_sub_diff(~L, rest)
      +env = {Con{B.Q.of_posq(p), Con{B.Q.of_posq(q), Con{klTerm(~L, p, q), Con{totalGap(~L, rest), Con{klDiv(~L, rest), Con{sumP(rest), Con{sumQ(rest), Nil{}}}}}}}} : R.QEnv()}
      R.Ring.q_eq_ideal(
        env,
        R.QAdd{R.QSub{R.QV{2}, R.QSub{R.QV{0}, R.QV{1}}}, R.QV{3}},
        R.QSub{R.QAdd{R.QV{2}, R.QV{4}}, R.QSub{R.QAdd{R.QV{0}, R.QV{5}}, R.QAdd{R.QV{1}, R.QV{6}}}},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{3}, R.QSub{R.QV{4}, R.QSub{R.QV{5}, R.QV{6}}}, ih}, Nil{}},
        {==})

def totalGap_nonneg(~L: LogSystem, +ws: List<&2, PairWeight>) -> B.Q.nonneg(totalGap(~L, ws)):
  match ws:
    case Nil{}:
      B.Q.nonneg_zero()
    case Con{PairWeight{p, q}, rest}:
      B.Q.add_nonneg(klGap(~L, p, q), totalGap(~L, rest), klGap_nonneg(~L, p, q), totalGap_nonneg(~L, rest))

def gibbs_kl_nonneg(~L: LogSystem, +ws: List<&2, PairWeight>, hNorm: B.Q.eq(sumP(ws), sumQ(ws))) -> B.Q.nonneg(klDiv(~L, ws)):
  hId = totalGap_eq_kl_sub_diff(~L, ws)
  hNN = totalGap_nonneg(~L, ws)
  +env = {Con{totalGap(~L, ws), Con{klDiv(~L, ws), Con{sumP(ws), Con{sumQ(ws), Nil{}}}}} : R.QEnv()}
  R.Ring.q_le_farkas(
    env,
    R.QC{B.Q.zero()},
    R.QV{1},
    B.Q.zero(),
    B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), R.QC{B.Q.zero()}, R.QV{0}, hNN}, Nil{}},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{0}, R.QSub{R.QV{1}, R.QSub{R.QV{2}, R.QV{3}}}, hId},
      Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{2}, R.QV{3}, hNorm}, Nil{}}},
    Nil{},
    {==})

def totalGap_zero_imp_all_eq(~L: LogSystem, +ws: List<&2, PairWeight>, +hZ: B.Q.eq(totalGap(~L, ws), B.Q.zero())) -> AllSlotsEqual(ws):
  match ws hZ:
    case Nil{} _:
      Unit{}
    case Con{PairWeight{p, q}, rest} hZ:
      +h1 = klGap_nonneg(~L, p, q)
      +h2 = totalGap_nonneg(~L, rest)
      B.AndIntro{
        klGap_eq_zero_imp_eq(~L, p, q, B.Q.add_nonneg_eq_zero_left(klGap(~L, p, q), totalGap(~L, rest), h1, h2, hZ)),
        totalGap_zero_imp_all_eq(~L, rest, B.Q.add_nonneg_eq_zero_right(klGap(~L, p, q), totalGap(~L, rest), h1, h2, hZ))}

def proof_of_equality_by_entropy(
  ~L: LogSystem,
  +ws: List<&2, PairWeight>,
  hNorm: B.Q.eq(sumP(ws), sumQ(ws)),
  hZeroKL: B.Q.eq(klDiv(~L, ws), B.Q.zero())
) -> AllSlotsEqual(ws):
  hId = totalGap_eq_kl_sub_diff(~L, ws)
  +env = {Con{totalGap(~L, ws), Con{klDiv(~L, ws), Con{sumP(ws), Con{sumQ(ws), Nil{}}}}} : R.QEnv()}
  hTGZ = R.Ring.q_eq_ideal(
    env,
    R.QV{0},
    R.QC{B.Q.zero()},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QSub{R.QV{1}, R.QSub{R.QV{2}, R.QV{3}}}, hId},
      Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QC{B.Q.zero()}, hZeroKL},
        Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{2}, R.QV{3}, hNorm}, Nil{}}}},
    {==})
  totalGap_zero_imp_all_eq(~L, ws, hTGZ)

def erasedInfo(~L: LogSystem, +p1: B.PosQ, +q1: B.PosQ, +p2: B.PosQ, +q2: B.PosQ) -> B.Q:
  +pp = B.PosQ.add(p1, p2)
  +qq = B.PosQ.add(q1, q2)
  B.Q.mul(B.Q.of_posq(pp), B.Q.add(klTerm(~L, B.PosQ.div(p1, pp), B.PosQ.div(q1, qq)), klTerm(~L, B.PosQ.div(p2, pp), B.PosQ.div(q2, qq))))

def klTerm_scale(~L: LogSystem, +w: B.PosQ, +p: B.PosQ, +q: B.PosQ) -> B.Q.eq(klTerm(~L, B.PosQ.mul(w, p), B.PosQ.mul(w, q)), B.Q.mul(B.Q.of_posq(w), klTerm(~L, p, q))):
  hLn = LogSystem.ln_congr(L, B.PosQ.div(B.PosQ.mul(w, p), B.PosQ.mul(w, q)), B.PosQ.div(p, q), B.PosQ.div_cancel_left(w, p, q))
  hMul = B.PosQ.q_mul(w, p)
  +env = {Con{B.Q.of_posq(B.PosQ.mul(w, p)), Con{B.Q.of_posq(w), Con{B.Q.of_posq(p), Con{LogSystem.ln(L, B.PosQ.div(B.PosQ.mul(w, p), B.PosQ.mul(w, q))), Con{LogSystem.ln(L, B.PosQ.div(p, q)), Nil{}}}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(
    env,
    R.QMul{R.QV{0}, R.QV{3}},
    R.QMul{R.QV{1}, R.QMul{R.QV{2}, R.QV{4}}},
    Con{R.EqHyp{R.QV{3}, R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}, hMul},
      Con{R.EqHyp{R.QMul{R.QV{1}, R.QV{2}}, R.QV{3}, R.QV{4}, hLn}, Nil{}}},
    {==})

def chain_rule_single_slot(
  ~L: LogSystem,
  +p: B.PosQ,
  +q: B.PosQ,
  +pp: B.PosQ,
  +qq: B.PosQ
) -> B.Q.eq(B.Q.mul(B.Q.of_posq(pp), klTerm(~L, B.PosQ.div(p, pp), B.PosQ.div(q, qq))), B.Q.sub(klTerm(~L, p, q), B.Q.mul(B.Q.of_posq(p), LogSystem.ln(L, B.PosQ.div(pp, qq))))):
  h1 = ln_div(~L, B.PosQ.div(p, pp), B.PosQ.div(q, qq))
  h2 = ln_div(~L, p, pp)
  h3 = ln_div(~L, q, qq)
  h4 = ln_div(~L, p, q)
  h5 = ln_div(~L, pp, qq)
  hCanc = B.PosQ.q_div_cancel(pp, p)
  +env = {Con{B.Q.of_posq(pp),
    Con{B.Q.of_posq(p),
    Con{B.Q.of_posq(B.PosQ.div(p, pp)),
    Con{LogSystem.ln(L, B.PosQ.div(B.PosQ.div(p, pp), B.PosQ.div(q, qq))),
    Con{LogSystem.ln(L, B.PosQ.div(p, pp)),
    Con{LogSystem.ln(L, B.PosQ.div(q, qq)),
    Con{LogSystem.ln(L, B.PosQ.div(p, q)),
    Con{LogSystem.ln(L, B.PosQ.div(pp, qq)),
    Con{LogSystem.ln(L, p),
    Con{LogSystem.ln(L, q),
    Con{LogSystem.ln(L, pp),
    Con{LogSystem.ln(L, qq), Nil{}}}}}}}}}}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(
    env,
    R.QMul{R.QV{0}, R.QMul{R.QV{2}, R.QV{3}}},
    R.QSub{R.QMul{R.QV{1}, R.QV{6}}, R.QMul{R.QV{1}, R.QV{7}}},
    Con{R.EqHyp{R.QV{3}, R.QMul{R.QV{0}, R.QV{2}}, R.QV{1}, hCanc},
      Con{R.EqHyp{R.QV{1}, R.QV{3}, R.QSub{R.QV{4}, R.QV{5}}, h1},
        Con{R.EqHyp{R.QV{1}, R.QV{4}, R.QSub{R.QV{8}, R.QV{10}}, h2},
          Con{R.EqHyp{R.QNeg{R.QV{1}}, R.QV{5}, R.QSub{R.QV{9}, R.QV{11}}, h3},
            Con{R.EqHyp{R.QNeg{R.QV{1}}, R.QV{6}, R.QSub{R.QV{8}, R.QV{9}}, h4},
              Con{R.EqHyp{R.QV{1}, R.QV{7}, R.QSub{R.QV{10}, R.QV{11}}, h5}, Nil{}}}}}}},
    {==})

def exact_erasure_balance(
  ~L: LogSystem,
  +p1: B.PosQ,
  +q1: B.PosQ,
  +p2: B.PosQ,
  +q2: B.PosQ
) -> B.Q.eq(B.Q.add(klTerm(~L, p1, q1), klTerm(~L, p2, q2)), B.Q.add(klTerm(~L, B.PosQ.add(p1, p2), B.PosQ.add(q1, q2)), erasedInfo(~L, p1, q1, p2, q2))):
  +pp = B.PosQ.add(p1, p2)
  +qq = B.PosQ.add(q1, q2)
  h1 = chain_rule_single_slot(~L, p1, q1, pp, qq)
  h2 = chain_rule_single_slot(~L, p2, q2, pp, qq)
  hAdd = B.PosQ.q_add(p1, p2)
  +env = {Con{B.Q.of_posq(p1),
    Con{B.Q.of_posq(p2),
    Con{B.Q.of_posq(pp),
    Con{klTerm(~L, p1, q1),
    Con{klTerm(~L, p2, q2),
    Con{klTerm(~L, B.PosQ.div(p1, pp), B.PosQ.div(q1, qq)),
    Con{klTerm(~L, B.PosQ.div(p2, pp), B.PosQ.div(q2, qq)),
    Con{LogSystem.ln(L, B.PosQ.div(pp, qq)), Nil{}}}}}}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(
    env,
    R.QAdd{R.QV{3}, R.QV{4}},
    R.QAdd{R.QMul{R.QV{2}, R.QV{7}}, R.QMul{R.QV{2}, R.QAdd{R.QV{5}, R.QV{6}}}},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QMul{R.QV{2}, R.QV{5}}, R.QSub{R.QV{3}, R.QMul{R.QV{0}, R.QV{7}}}, h1},
      Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QMul{R.QV{2}, R.QV{6}}, R.QSub{R.QV{4}, R.QMul{R.QV{1}, R.QV{7}}}, h2},
        Con{R.EqHyp{R.QNeg{R.QV{7}}, R.QV{2}, R.QAdd{R.QV{0}, R.QV{1}}, hAdd}, Nil{}}}},
    {==})

def sumDivOne(+a: B.PosQ, +b: B.PosQ) -> B.Q.eq(B.Q.add(B.Q.of_posq(B.PosQ.div(a, B.PosQ.add(a, b))), B.Q.add(B.Q.of_posq(B.PosQ.div(b, B.PosQ.add(a, b))), B.Q.zero())), B.Q.one()):
  +ab = B.PosQ.add(a, b)
  hA = B.PosQ.q_mul(a, B.PosQ.inv(ab))
  hB = B.PosQ.q_mul(b, B.PosQ.inv(ab))
  hAdd = B.PosQ.q_add(a, b)
  hCanc = qMul_qInvPos_cancel(ab)
  +env = {Con{B.Q.of_posq(a), Con{B.Q.of_posq(b), Con{B.Q.of_posq(ab), Con{B.Q.inv_posq(ab), Con{B.Q.of_posq(B.PosQ.div(a, ab)), Con{B.Q.of_posq(B.PosQ.div(b, ab)), Nil{}}}}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(
    env,
    R.QAdd{R.QV{4}, R.QAdd{R.QV{5}, R.QC{B.Q.zero()}}},
    R.QC{B.Q.one()},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{4}, R.QMul{R.QV{0}, R.QV{3}}, hA},
      Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{5}, R.QMul{R.QV{1}, R.QV{3}}, hB},
        Con{R.EqHyp{R.QNeg{R.QV{3}}, R.QV{2}, R.QAdd{R.QV{0}, R.QV{1}}, hAdd},
          Con{R.EqHyp{R.QC{B.Q.one()}, R.QMul{R.QV{2}, R.QV{3}}, R.QC{B.Q.one()}, hCanc}, Nil{}}}}},
    {==})

def erasedInfo_nonneg(~L: LogSystem, +p1: B.PosQ, +q1: B.PosQ, +p2: B.PosQ, +q2: B.PosQ) -> B.Q.nonneg(erasedInfo(~L, p1, q1, p2, q2)):
  +pp = B.PosQ.add(p1, p2)
  +qq = B.PosQ.add(q1, q2)
  +ws = {Con{PairWeight{B.PosQ.div(p1, pp), B.PosQ.div(q1, qq)}, Con{PairWeight{B.PosQ.div(p2, pp), B.PosQ.div(q2, qq)}, Nil{}}} : List<&2, PairWeight>}
  hNorm = B.Q.eq_trans(sumP(ws), B.Q.one(), sumQ(ws), sumDivOne(p1, p2), B.Q.eq_sym(sumQ(ws), B.Q.one(), sumDivOne(q1, q2)))
  hKL = gibbs_kl_nonneg(~L, ws, hNorm)
  +env = {Con{B.Q.of_posq(pp), Con{klTerm(~L, B.PosQ.div(p1, pp), B.PosQ.div(q1, qq)), Con{klTerm(~L, B.PosQ.div(p2, pp), B.PosQ.div(q2, qq)), Nil{}}}} : R.QEnv()}
  R.Ring.q_le_farkas(
    env,
    R.QC{B.Q.zero()},
    R.QMul{R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}},
    B.Q.zero(),
    B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QV{0}, B.PosQ.q_nonneg(pp), R.QC{B.Q.zero()}, R.QAdd{R.QV{1}, R.QAdd{R.QV{2}, R.QC{B.Q.zero()}}}, hKL}, Nil{}},
    Nil{},
    Nil{},
    {==})

def data_processing_merge_le(
  ~L: LogSystem,
  +p1: B.PosQ,
  +q1: B.PosQ,
  +p2: B.PosQ,
  +q2: B.PosQ
) -> B.Q.le(klTerm(~L, B.PosQ.add(p1, p2), B.PosQ.add(q1, q2)), B.Q.add(klTerm(~L, p1, q1), klTerm(~L, p2, q2))):
  hEr = erasedInfo_nonneg(~L, p1, q1, p2, q2)
  hBal = exact_erasure_balance(~L, p1, q1, p2, q2)
  +env = {Con{klTerm(~L, p1, q1), Con{klTerm(~L, p2, q2), Con{klTerm(~L, B.PosQ.add(p1, p2), B.PosQ.add(q1, q2)), Con{erasedInfo(~L, p1, q1, p2, q2), Nil{}}}}} : R.QEnv()}
  R.Ring.q_le_farkas(
    env,
    R.QV{2},
    R.QAdd{R.QV{0}, R.QV{1}},
    B.Q.zero(),
    B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), R.QC{B.Q.zero()}, R.QV{3}, hEr}, Nil{}},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QAdd{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{2}, R.QV{3}}, hBal}, Nil{}},
    Nil{},
    {==})

def strict_erasure_positive.cross(
  +p1: B.PosQ,
  +q1: B.PosQ,
  +p2: B.PosQ,
  +q2: B.PosQ,
  h1: B.PosQ.eq(B.PosQ.div(p1, B.PosQ.add(p1, p2)), B.PosQ.div(q1, B.PosQ.add(q1, q2))),
  h2: B.PosQ.eq(B.PosQ.div(p2, B.PosQ.add(p1, p2)), B.PosQ.div(q2, B.PosQ.add(q1, q2)))
) -> B.PosQ.eq(B.PosQ.mul(p1, q2), B.PosQ.mul(p2, q1)):
  +pp = B.PosQ.add(p1, p2)
  +qq = B.PosQ.add(q1, q2)
  hq1 = B.PosQ.q_eq_of_eq(B.PosQ.div(p1, pp), B.PosQ.div(q1, qq), h1)
  hq2 = B.PosQ.q_eq_of_eq(B.PosQ.div(p2, pp), B.PosQ.div(q2, qq), h2)
  m_p1P = B.PosQ.q_mul(p1, B.PosQ.inv(pp))
  m_q1Q = B.PosQ.q_mul(q1, B.PosQ.inv(qq))
  m_p2P = B.PosQ.q_mul(p2, B.PosQ.inv(pp))
  m_q2Q = B.PosQ.q_mul(q2, B.PosQ.inv(qq))
  m_p1q2 = B.PosQ.q_mul(p1, q2)
  m_p2q1 = B.PosQ.q_mul(p2, q1)
  +env = {Con{B.Q.of_posq(p1),
    Con{B.Q.of_posq(q1),
    Con{B.Q.of_posq(p2),
    Con{B.Q.of_posq(q2),
    Con{B.Q.inv_posq(pp),
    Con{B.Q.inv_posq(qq),
    Con{B.Q.of_posq(B.PosQ.div(p1, pp)),
    Con{B.Q.of_posq(B.PosQ.div(q1, qq)),
    Con{B.Q.of_posq(B.PosQ.div(p2, pp)),
    Con{B.Q.of_posq(B.PosQ.div(q2, qq)),
    Con{B.Q.of_posq(B.PosQ.mul(p1, q2)),
    Con{B.Q.of_posq(B.PosQ.mul(p2, q1)), Nil{}}}}}}}}}}}}} : R.QEnv()}
  hM = R.Ring.q_eq_ideal(
    env,
    R.QMul{R.QMul{R.QV{4}, R.QV{5}}, R.QSub{R.QV{10}, R.QV{11}}},
    R.QC{B.Q.zero()},
    Con{R.EqHyp{R.QMul{R.QV{4}, R.QV{5}}, R.QV{10}, R.QMul{R.QV{0}, R.QV{3}}, m_p1q2},
      Con{R.EqHyp{R.QNeg{R.QMul{R.QV{4}, R.QV{5}}}, R.QV{11}, R.QMul{R.QV{2}, R.QV{1}}, m_p2q1},
        Con{R.EqHyp{R.QNeg{R.QV{9}}, R.QV{6}, R.QMul{R.QV{0}, R.QV{4}}, m_p1P},
          Con{R.EqHyp{R.QNeg{R.QMul{R.QV{0}, R.QV{4}}}, R.QV{9}, R.QMul{R.QV{3}, R.QV{5}}, m_q2Q},
            Con{R.EqHyp{R.QV{8}, R.QV{7}, R.QMul{R.QV{1}, R.QV{5}}, m_q1Q},
              Con{R.EqHyp{R.QMul{R.QV{1}, R.QV{5}}, R.QV{8}, R.QMul{R.QV{2}, R.QV{4}}, m_p2P},
                Con{R.EqHyp{R.QV{9}, R.QV{6}, R.QV{7}, hq1},
                  Con{R.EqHyp{R.QNeg{R.QV{7}}, R.QV{8}, R.QV{9}, hq2}, Nil{}}}}}}}}},
    {==})
  hPosProd = B.Q.pos_mul_pos(B.Q.inv_posq(pp), B.Q.inv_posq(qq), B.PosQ.q_pos(B.PosQ.inv(pp)), B.PosQ.q_pos(B.PosQ.inv(qq)))
  hDiffZ = B.Q.mul_pos_eq_zero(
    B.Q.mul(B.Q.inv_posq(pp), B.Q.inv_posq(qq)),
    B.Q.sub(B.Q.of_posq(B.PosQ.mul(p1, q2)), B.Q.of_posq(B.PosQ.mul(p2, q1))),
    hPosProd,
    hM)
  B.PosQ.eq_of_q_eq(
    B.PosQ.mul(p1, q2),
    B.PosQ.mul(p2, q1),
    B.Q.eq_of_sub_zero(B.Q.of_posq(B.PosQ.mul(p1, q2)), B.Q.of_posq(B.PosQ.mul(p2, q1)), hDiffZ))

def strict_erasure_positive.cross_all(
  +p1: B.PosQ,
  +q1: B.PosQ,
  +p2: B.PosQ,
  +q2: B.PosQ,
  hAll: AllSlotsEqual(Con{PairWeight{B.PosQ.div(p1, B.PosQ.add(p1, p2)), B.PosQ.div(q1, B.PosQ.add(q1, q2))}, Con{PairWeight{B.PosQ.div(p2, B.PosQ.add(p1, p2)), B.PosQ.div(q2, B.PosQ.add(q1, q2))}, Nil{}}})
) -> B.PosQ.eq(B.PosQ.mul(p1, q2), B.PosQ.mul(p2, q1)):
  match hAll:
    case B.AndIntro{h1, B.AndIntro{h2, _}}:
      strict_erasure_positive.cross(p1, q1, p2, q2, h1, h2)

def strict_erasure_positive.ne_zero(
  ~L: LogSystem,
  +p1: B.PosQ,
  +q1: B.PosQ,
  +p2: B.PosQ,
  +q2: B.PosQ,
  hDiffRatio: B.Not(B.PosQ.eq(B.PosQ.mul(p1, q2), B.PosQ.mul(p2, q1))),
  hZ0: B.Q.eq(B.Q.zero(), erasedInfo(~L, p1, q1, p2, q2))
) -> Empty:
  +pp = B.PosQ.add(p1, p2)
  +qq = B.PosQ.add(q1, q2)
  +k1 = klTerm(~L, B.PosQ.div(p1, pp), B.PosQ.div(q1, qq))
  +k2 = klTerm(~L, B.PosQ.div(p2, pp), B.PosQ.div(q2, qq))
  hSum0 = B.Q.mul_pos_eq_zero(B.Q.of_posq(pp), B.Q.add(k1, k2), B.PosQ.q_pos(pp), B.Q.eq_sym(B.Q.zero(), erasedInfo(~L, p1, q1, p2, q2), hZ0))
  +ws = {Con{PairWeight{B.PosQ.div(p1, pp), B.PosQ.div(q1, qq)}, Con{PairWeight{B.PosQ.div(p2, pp), B.PosQ.div(q2, qq)}, Nil{}}} : List<&2, PairWeight>}
  +env = {Con{k1, Con{k2, Nil{}}} : R.QEnv()}
  hKL0 = R.Ring.q_eq_ideal(
    env,
    R.QAdd{R.QV{0}, R.QAdd{R.QV{1}, R.QC{B.Q.zero()}}},
    R.QC{B.Q.zero()},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QAdd{R.QV{0}, R.QV{1}}, R.QC{B.Q.zero()}, hSum0}, Nil{}},
    {==})
  hNorm = B.Q.eq_trans(sumP(ws), B.Q.one(), sumQ(ws), sumDivOne(p1, p2), B.Q.eq_sym(sumQ(ws), B.Q.one(), sumDivOne(q1, q2)))
  hDiffRatio(strict_erasure_positive.cross_all(p1, q1, p2, q2, proof_of_equality_by_entropy(~L, ws, hNorm, hKL0)))

def strict_erasure_positive(
  ~L: LogSystem,
  +p1: B.PosQ,
  +q1: B.PosQ,
  +p2: B.PosQ,
  +q2: B.PosQ,
  hDiffRatio: B.Not(B.PosQ.eq(B.PosQ.mul(p1, q2), B.PosQ.mul(p2, q1)))
) -> B.Q.pos(erasedInfo(~L, p1, q1, p2, q2)):
  B.Q.lt_of_le_ne(
    B.Q.zero(),
    erasedInfo(~L, p1, q1, p2, q2),
    erasedInfo_nonneg(~L, p1, q1, p2, q2),
    hZ0 => strict_erasure_positive.ne_zero(~L, p1, q1, p2, q2, hDiffRatio, hZ0))

def strict_erasure_drop(
  ~L: LogSystem,
  +p1: B.PosQ,
  +q1: B.PosQ,
  +p2: B.PosQ,
  +q2: B.PosQ,
  hDiffRatio: B.Not(B.PosQ.eq(B.PosQ.mul(p1, q2), B.PosQ.mul(p2, q1)))
) -> B.Q.lt(klTerm(~L, B.PosQ.add(p1, p2), B.PosQ.add(q1, q2)), B.Q.add(klTerm(~L, p1, q1), klTerm(~L, p2, q2))):
  hPos = strict_erasure_positive(~L, p1, q1, p2, q2, hDiffRatio)
  hBal = exact_erasure_balance(~L, p1, q1, p2, q2)
  +env = {Con{klTerm(~L, p1, q1), Con{klTerm(~L, p2, q2), Con{klTerm(~L, B.PosQ.add(p1, p2), B.PosQ.add(q1, q2)), Con{erasedInfo(~L, p1, q1, p2, q2), Nil{}}}}} : R.QEnv()}
  R.Ring.q_lt_farkas(
    env,
    R.QV{2},
    R.QAdd{R.QV{0}, R.QV{1}},
    R.LtHyp{R.QC{B.Q.one()}, B.Q.pos_one(), R.QC{B.Q.zero()}, R.QV{3}, hPos},
    B.Q.zero(),
    B.Q.nonneg_zero(),
    Nil{},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QAdd{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{2}, R.QV{3}}, hBal}, Nil{}},
    Nil{},
    {==})

def no_undo_after_erasure(
  ~L: LogSystem,
  +p1: B.PosQ,
  +q1: B.PosQ,
  +p2: B.PosQ,
  +q2: B.PosQ,
  +klRecovered: B.Q,
  hDiffRatio: B.Not(B.PosQ.eq(B.PosQ.mul(p1, q2), B.PosQ.mul(p2, q1))),
  hDPI: B.Q.le(klRecovered, klTerm(~L, B.PosQ.add(p1, p2), B.PosQ.add(q1, q2)))
) -> B.Not(B.Q.eq(klRecovered, B.Q.add(klTerm(~L, p1, q1), klTerm(~L, p2, q2)))):
  hDrop = strict_erasure_drop(~L, p1, q1, p2, q2, hDiffRatio)
  hEq => (
    +env = {Con{klRecovered, Con{klTerm(~L, B.PosQ.add(p1, p2), B.PosQ.add(q1, q2)), Con{B.Q.add(klTerm(~L, p1, q1), klTerm(~L, p2, q2)), Nil{}}}} : R.QEnv()}
    R.Ring.q_refute(
      env,
      R.LtHyp{R.QC{B.Q.one()}, B.Q.pos_one(), R.QV{1}, R.QV{2}, hDrop},
      B.Q.zero(),
      B.Q.nonneg_zero(),
      Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), R.QV{0}, R.QV{1}, hDPI}, Nil{}},
      Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QV{2}, hEq}, Nil{}},
      Nil{},
      {==})
  )

# Jaynes Boltzmann Optimality & Uniqueness

type EnergySlot is Data:
  EnergySlot{p: B.PosQ, boltz: B.PosQ, betaE: B.Q}

def EnergySlot.p(s: EnergySlot) -> B.PosQ:
  EnergySlot{p, _, _} = s
  p

def EnergySlot.boltz(s: EnergySlot) -> B.PosQ:
  EnergySlot{_, boltz, _} = s
  boltz

def EnergySlot.betaE(s: EnergySlot) -> B.Q:
  EnergySlot{_, _, betaE} = s
  betaE

def AllBoltzmann(~L: LogSystem, +negLnZ: B.Q, es: List<&2, EnergySlot>) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{EnergySlot{_, boltz, betaE}, rest}:
      B.PAnd<&2, &2, B.Q.eq(B.Q.add(betaE, LogSystem.ln(L, boltz)), negLnZ), AllBoltzmann(~L, negLnZ, rest)>

def toPairWeights(es: List<&2, EnergySlot>) -> List<&2, PairWeight>:
  match es:
    case Nil{}:
      Nil{}
    case Con{EnergySlot{p, boltz, _}, rest}:
      Con{PairWeight{p, boltz}, toPairWeights(rest)}

def betaFreeEnergy(~L: LogSystem, es: List<&2, EnergySlot>) -> B.Q:
  match es:
    case Nil{}:
      B.Q.zero()
    case Con{EnergySlot{+p, _, betaE}, rest}:
      B.Q.add(B.Q.mul(B.Q.of_posq(p), B.Q.add(betaE, LogSystem.ln(L, p))), betaFreeEnergy(~L, rest))

def jaynes_free_energy_identity(
  ~L: LogSystem,
  +negLnZ: B.Q,
  +es: List<&2, EnergySlot>,
  hBoltz: AllBoltzmann(~L, negLnZ, es)
) -> B.Q.eq(betaFreeEnergy(~L, es), B.Q.add(klDiv(~L, toPairWeights(es)), B.Q.mul(sumP(toPairWeights(es)), negLnZ))):
  match es hBoltz:
    case Nil{} _:
      +env = {Con{negLnZ, Nil{}} : R.QEnv()}
      R.Ring.q_eq(env, R.QC{B.Q.zero()}, R.QAdd{R.QC{B.Q.zero()}, R.QMul{R.QC{B.Q.zero()}, R.QV{0}}}, {==})
    case Con{EnergySlot{p, boltz, betaE}, rest} B.AndIntro{hS, hRest}:
      ih = jaynes_free_energy_identity(~L, negLnZ, rest, hRest)
      hDiv = ln_div(~L, p, boltz)
      +env = {Con{B.Q.of_posq(p),
        Con{betaE,
        Con{LogSystem.ln(L, p),
        Con{LogSystem.ln(L, boltz),
        Con{LogSystem.ln(L, B.PosQ.div(p, boltz)),
        Con{negLnZ,
        Con{betaFreeEnergy(~L, rest),
        Con{klDiv(~L, toPairWeights(rest)),
        Con{sumP(toPairWeights(rest)), Nil{}}}}}}}}}} : R.QEnv()}
      R.Ring.q_eq_ideal(
        env,
        R.QAdd{R.QMul{R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}}, R.QV{6}},
        R.QAdd{R.QAdd{R.QMul{R.QV{0}, R.QV{4}}, R.QV{7}}, R.QMul{R.QAdd{R.QV{0}, R.QV{8}}, R.QV{5}}},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{6}, R.QAdd{R.QV{7}, R.QMul{R.QV{8}, R.QV{5}}}, ih},
          Con{R.EqHyp{R.QV{0}, R.QAdd{R.QV{1}, R.QV{3}}, R.QV{5}, hS},
            Con{R.EqHyp{R.QNeg{R.QV{0}}, R.QV{4}, R.QSub{R.QV{2}, R.QV{3}}, hDiv}, Nil{}}}},
        {==})

def jaynes_boltzmann_optimal(
  ~L: LogSystem,
  +negLnZ: B.Q,
  +es: List<&2, EnergySlot>,
  hBoltz: AllBoltzmann(~L, negLnZ, es),
  +hSumP1: B.Q.eq(sumP(toPairWeights(es)), B.Q.one()),
  hSumB1: B.Q.eq(sumQ(toPairWeights(es)), B.Q.one())
) -> B.Q.le(negLnZ, betaFreeEnergy(~L, es)):
  hId = jaynes_free_energy_identity(~L, negLnZ, es, hBoltz)
  hNorm = B.Q.eq_trans(sumP(toPairWeights(es)), B.Q.one(), sumQ(toPairWeights(es)), hSumP1, B.Q.eq_sym(sumQ(toPairWeights(es)), B.Q.one(), hSumB1))
  hKL = gibbs_kl_nonneg(~L, toPairWeights(es), hNorm)
  +env = {Con{negLnZ, Con{betaFreeEnergy(~L, es), Con{klDiv(~L, toPairWeights(es)), Con{sumP(toPairWeights(es)), Nil{}}}}} : R.QEnv()}
  R.Ring.q_le_farkas(
    env,
    R.QV{0},
    R.QV{1},
    B.Q.zero(),
    B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), R.QC{B.Q.zero()}, R.QV{2}, hKL}, Nil{}},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QAdd{R.QV{2}, R.QMul{R.QV{3}, R.QV{0}}}, hId},
      Con{R.EqHyp{R.QV{0}, R.QV{3}, R.QC{B.Q.one()}, hSumP1}, Nil{}}},
    Nil{},
    {==})

def jaynes_boltzmann_unique(
  ~L: LogSystem,
  +negLnZ: B.Q,
  +es: List<&2, EnergySlot>,
  hBoltz: AllBoltzmann(~L, negLnZ, es),
  +hSumP1: B.Q.eq(sumP(toPairWeights(es)), B.Q.one()),
  hSumB1: B.Q.eq(sumQ(toPairWeights(es)), B.Q.one()),
  hMin: B.Q.eq(betaFreeEnergy(~L, es), negLnZ)
) -> AllSlotsEqual(toPairWeights(es)):
  hId = jaynes_free_energy_identity(~L, negLnZ, es, hBoltz)
  hNorm = B.Q.eq_trans(sumP(toPairWeights(es)), B.Q.one(), sumQ(toPairWeights(es)), hSumP1, B.Q.eq_sym(sumQ(toPairWeights(es)), B.Q.one(), hSumB1))
  +env = {Con{negLnZ, Con{betaFreeEnergy(~L, es), Con{klDiv(~L, toPairWeights(es)), Con{sumP(toPairWeights(es)), Nil{}}}}} : R.QEnv()}
  hZeroKL = R.Ring.q_eq_ideal(
    env,
    R.QV{2},
    R.QC{B.Q.zero()},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{1}, R.QAdd{R.QV{2}, R.QMul{R.QV{3}, R.QV{0}}}, hId},
      Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QV{0}, hMin},
        Con{R.EqHyp{R.QNeg{R.QV{0}}, R.QV{3}, R.QC{B.Q.one()}, hSumP1}, Nil{}}}},
    {==})
  proof_of_equality_by_entropy(~L, toPairWeights(es), hNorm, hZeroKL)

# Strong Data Processing (SDPI) Exponential Contraction

type EntropyFlowSystem is Type:
  EntropyFlowSystem{
    Dist: Data,
    step: Dist -> Dist,
    klToEq: Dist -> B.Q,
    kl_nonneg: @p: Dist -> B.Q.nonneg(klToEq(p)),
    eta: B.PosQ,
    erasure_rate: @p: Dist -> B.Q.le(klToEq(step(p)), B.Q.mul(B.Q.of_posq(eta), klToEq(p)))
  }

def EntropyFlowSystem.Dist(s: EntropyFlowSystem) -> Data:
  EntropyFlowSystem{Dist, _, _, _, _, _} = s
  Dist

def EntropyFlowSystem.step(s: EntropyFlowSystem, p: EntropyFlowSystem.Dist(s)) -> EntropyFlowSystem.Dist(s):
  EntropyFlowSystem{_, step, _, _, _, _} = s
  step(p)

def EntropyFlowSystem.klToEq(s: EntropyFlowSystem, p: EntropyFlowSystem.Dist(s)) -> B.Q:
  EntropyFlowSystem{_, _, klToEq, _, _, _} = s
  klToEq(p)

def EntropyFlowSystem.kl_nonneg(s: EntropyFlowSystem, +p: EntropyFlowSystem.Dist(s)) -> B.Q.nonneg(EntropyFlowSystem.klToEq(s, p)):
  EntropyFlowSystem{_, _, _, kl_nonneg, _, _} = s
  kl_nonneg(p)

def EntropyFlowSystem.eta(s: EntropyFlowSystem) -> B.PosQ:
  EntropyFlowSystem{_, _, _, _, eta, _} = s
  eta

def EntropyFlowSystem.erasure_rate(s: EntropyFlowSystem, +p: EntropyFlowSystem.Dist(s)) -> B.Q.le(EntropyFlowSystem.klToEq(s, EntropyFlowSystem.step(s, p)), B.Q.mul(B.Q.of_posq(EntropyFlowSystem.eta(s)), EntropyFlowSystem.klToEq(s, p))):
  EntropyFlowSystem{_, _, _, _, _, erasure_rate} = s
  erasure_rate(p)

def iterFlow(~S: EntropyFlowSystem, k: Nat, p: EntropyFlowSystem.Dist(S)) -> EntropyFlowSystem.Dist(S):
  match k:
    case 0n:
      p
    case 1n+m:
      EntropyFlowSystem.step(S, iterFlow(~S, m, p))

def sdpi_exponential_decay(
  ~S: EntropyFlowSystem,
  +p: EntropyFlowSystem.Dist(S),
  +k: Nat
) -> B.Q.le(EntropyFlowSystem.klToEq(S, iterFlow(~S, k, p)), B.Q.mul(B.Q.of_posq(B.PosQ.pow(EntropyFlowSystem.eta(S), k)), EntropyFlowSystem.klToEq(S, p))):
  match k:
    case 0n:
      +kl0 = EntropyFlowSystem.klToEq(S, p)
      B.Q.le_of_eq(kl0, B.Q.mul(B.Q.one(), kl0), B.Q.eq_sym(B.Q.mul(B.Q.one(), kl0), kl0, B.Q.mul_one_l(kl0)))
    case 1n+m:
      hRate = EntropyFlowSystem.erasure_rate(S, iterFlow(~S, m, p))
      ih = sdpi_exponential_decay(~S, p, m)
      hPowMul = B.PosQ.q_mul(B.PosQ.pow(EntropyFlowSystem.eta(S), m), EntropyFlowSystem.eta(S))
      +env = {Con{EntropyFlowSystem.klToEq(S, iterFlow(~S, 1n+m, p)),
        Con{EntropyFlowSystem.klToEq(S, iterFlow(~S, m, p)),
        Con{EntropyFlowSystem.klToEq(S, p),
        Con{B.Q.of_posq(EntropyFlowSystem.eta(S)),
        Con{B.Q.of_posq(B.PosQ.pow(EntropyFlowSystem.eta(S), m)),
        Con{B.Q.of_posq(B.PosQ.pow(EntropyFlowSystem.eta(S), 1n+m)), Nil{}}}}}}} : R.QEnv()}
      R.Ring.q_le_farkas(
        env,
        R.QV{0},
        R.QMul{R.QV{5}, R.QV{2}},
        B.Q.zero(),
        B.Q.nonneg_zero(),
        Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), R.QV{0}, R.QMul{R.QV{3}, R.QV{1}}, hRate},
          Con{R.LeHyp{R.QV{3}, B.PosQ.q_nonneg(EntropyFlowSystem.eta(S)), R.QV{1}, R.QMul{R.QV{4}, R.QV{2}}, ih}, Nil{}}},
        Con{R.EqHyp{R.QV{2}, R.QV{5}, R.QMul{R.QV{4}, R.QV{3}}, hPowMul}, Nil{}},
        Nil{},
        {==})

# ----------------------------------------------------------------------------
# 3. Adelic Log-Norm Product Balance (`sumLnPos`)
# ----------------------------------------------------------------------------

def sumLnPos(~L: LogSystem, xs: List<&2, B.PosQ>) -> B.Q:
  match xs:
    case Nil{}:
      B.Q.zero()
    case Con{x, rest}:
      B.Q.add(LogSystem.ln(L, x), sumLnPos(~L, rest))

def sumLnPos_eq_ln_prod(~L: LogSystem, +xs: List<&2, B.PosQ>) -> B.Q.eq(sumLnPos(~L, xs), LogSystem.ln(L, B.PosQ.prod(xs))):
  match xs:
    case Nil{}:
      B.Q.eq_sym(LogSystem.ln(L, B.PosQ.one()), B.Q.zero(), LogSystem.ln_one(L))
    case Con{x, rest}:
      ih = sumLnPos_eq_ln_prod(~L, rest)
      hMul = LogSystem.ln_mul(L, x, B.PosQ.prod(rest))
      B.Q.eq_trans(
        B.Q.add(LogSystem.ln(L, x), sumLnPos(~L, rest)),
        B.Q.add(LogSystem.ln(L, x), LogSystem.ln(L, B.PosQ.prod(rest))),
        LogSystem.ln(L, B.PosQ.mul(x, B.PosQ.prod(rest))),
        B.Q.add_congr(LogSystem.ln(L, x), LogSystem.ln(L, x), sumLnPos(~L, rest), LogSystem.ln(L, B.PosQ.prod(rest)),
          B.Q.eq_refl(LogSystem.ln(L, x)), ih),
        B.Q.eq_sym(LogSystem.ln(L, B.PosQ.mul(x, B.PosQ.prod(rest))), B.Q.add(LogSystem.ln(L, x), LogSystem.ln(L, B.PosQ.prod(rest))), hMul))

def adelic_log_norm_product_zero(
  ~L: LogSystem,
  +places: List<&2, B.PosQ>,
  hProdOne: B.PosQ.eq(B.PosQ.prod(places), B.PosQ.one())
) -> B.Q.eq(sumLnPos(~L, places), B.Q.zero()):
  B.Q.eq_trans(
    sumLnPos(~L, places),
    LogSystem.ln(L, B.PosQ.prod(places)),
    B.Q.zero(),
    sumLnPos_eq_ln_prod(~L, places),
    B.Q.eq_trans(
      LogSystem.ln(L, B.PosQ.prod(places)),
      LogSystem.ln(L, B.PosQ.one()),
      B.Q.zero(),
      LogSystem.ln_congr(L, B.PosQ.prod(places), B.PosQ.one(), hProdOne),
      LogSystem.ln_one(L)))

def hurwitz_prime3_adelic_balance(~L: LogSystem) -> B.Q.eq(sumLnPos(~L, Con{B.PosQ.three(), Con{B.PosQ.third(), Nil{}}}), B.Q.zero()):
  adelic_log_norm_product_zero(~L, Con{B.PosQ.three(), Con{B.PosQ.third(), Nil{}}}, {==})

def hurwitz_prime5_adelic_balance(~L: LogSystem) -> B.Q.eq(sumLnPos(~L, Con{B.PosQ.five(), Con{B.PosQ.fifth(), Nil{}}}), B.Q.zero()):
  adelic_log_norm_product_zero(~L, Con{B.PosQ.five(), Con{B.PosQ.fifth(), Nil{}}}, {==})
