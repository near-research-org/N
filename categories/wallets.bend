import Base
import ./rationals.bend as B
import ./polynomials.bend as R

# ============================================================================
# Theory of N — Parallel Pillar: Universal Heights & Wallets (`categories/wallets.bend`)
#
# Zero axioms, zero `?TODO`, zero `@unsafe`, mandatory termination.
# Complete migration of `ToN/Kernel/Wallet.lean`:
#   1. `prodPosQ_mul` (multiplicativity of finite `PosQ` products)
#   2. `WalletSystem` + accessors (`Coin`, `Place`, `oneC`, `mulC`, `archNorm`,
#      `localNorm`, `arch_one`, `local_one`, `arch_mul`, `local_mul`, `support`,
#      `product_formula`)
#   3. Concrete Adelic Factor Entries (`FactorEntry`, `powPosQ`, `entryArch`,
#      `entryPadic`, `entry_product_formula`, `factoredArch`,
#      `factoredPadicProd`, `factored_product_formula`)
#   4. Universal Height Calculus (`LocalBounds`, `LocalDom`, `HeightLe`,
#      `unitFamily`, `mulFamily`, `powCoin`, `powFamily`, `heightLe_mono`,
#      `heightLe_mono_fn`, `heightLe_one`, `wallet_local_mul4`, `heightLe_mul`,
#      `heightLe_pow`, `heightLe_intro`, `heightLe_mono_eq`,
#      `heightLe_mono_eq_fn`, `heightLe_nonneg`)
# ============================================================================

# ----------------------------------------------------------------------------
# 1. `PosQ` Algebraic Helpers & `prodPosQ_mul`
# ----------------------------------------------------------------------------

def PosQ.mul_id_cong(
  -a: B.PosQ,
  -a2: B.PosQ,
  -b: B.PosQ,
  -b2: B.PosQ,
  ha: {a == a2 : B.PosQ},
  hb: {b == b2 : B.PosQ}
) -> {B.PosQ.mul(a, b) == B.PosQ.mul(a2, b2) : B.PosQ}:
  %ha : {B.PosQ.mul(a, b) == B.PosQ.mul(_, b2) : B.PosQ}
  %hb : {B.PosQ.mul(a, b) == B.PosQ.mul(a, _) : B.PosQ}
  {==}

def PosQ.mul_congr(
  +a: B.PosQ,
  +a2: B.PosQ,
  +b: B.PosQ,
  +b2: B.PosQ,
  +ha: B.PosQ.eq(a, a2),
  +hb: B.PosQ.eq(b, b2)
) -> B.PosQ.eq(B.PosQ.mul(a, b), B.PosQ.mul(a2, b2)):
  B.PosQ.le_antisymm(
    B.PosQ.mul(a, b),
    B.PosQ.mul(a2, b2),
    B.PosQ.le_mul_le(a, a2, b, b2, B.PosQ.le_of_eq(a, a2, ha), B.PosQ.le_of_eq(b, b2, hb)),
    B.PosQ.le_mul_le(a2, a, b2, b, B.PosQ.le_of_eq(a2, a, B.PosQ.eq_sym(a, a2, ha)), B.PosQ.le_of_eq(b2, b, B.PosQ.eq_sym(b, b2, hb))))

def PosQ.le_rw(
  +a: B.PosQ,
  +a2: B.PosQ,
  +b: B.PosQ,
  +b2: B.PosQ,
  ha: B.PosQ.eq(a, a2),
  hb: B.PosQ.eq(b, b2),
  h: B.PosQ.le(a, b)
) -> B.PosQ.le(a2, b2):
  B.PosQ.le_trans(
    a2,
    a,
    b2,
    B.PosQ.le_of_eq(a2, a, B.PosQ.eq_sym(a, a2, ha)),
    B.PosQ.le_trans(a, b, b2, h, B.PosQ.le_of_eq(b, b2, hb)))

def PosQ.pow_one(+n: Nat) -> B.PosQ.eq(B.PosQ.pow(B.PosQ.one(), n), B.PosQ.one()):
  match n:
    case 0n:
      {==}
    case 1n+k:
      B.PosQ.eq_trans(
        B.PosQ.mul(B.PosQ.pow(B.PosQ.one(), k), B.PosQ.one()),
        B.PosQ.pow(B.PosQ.one(), k),
        B.PosQ.one(),
        B.PosQ.mul_one_r(B.PosQ.pow(B.PosQ.one(), k)),
        PosQ.pow_one(k))

def PosQ.pow_mul(+a: B.PosQ, +b: B.PosQ, +n: Nat) -> B.PosQ.eq(B.PosQ.pow(B.PosQ.mul(a, b), n), B.PosQ.mul(B.PosQ.pow(a, n), B.PosQ.pow(b, n))):
  match n:
    case 0n:
      {==}
    case 1n+k:
      +ab = B.PosQ.mul(a, b)
      +ak = B.PosQ.pow(a, k)
      +bk = B.PosQ.pow(b, k)
      s1 = PosQ.mul_congr(B.PosQ.pow(ab, k), B.PosQ.mul(ak, bk), ab, ab, PosQ.pow_mul(a, b, k), B.PosQ.eq_refl(ab))
      s2 = B.PosQ.mul4(ak, bk, a, b)
      B.PosQ.eq_trans(
        B.PosQ.mul(B.PosQ.pow(ab, k), ab),
        B.PosQ.mul(B.PosQ.mul(ak, bk), ab),
        B.PosQ.mul(B.PosQ.mul(ak, a), B.PosQ.mul(bk, b)),
        s1,
        s2)

def PosQ.le_pow(+a: B.PosQ, +b: B.PosQ, +h: B.PosQ.le(a, b), +n: Nat) -> B.PosQ.le(B.PosQ.pow(a, n), B.PosQ.pow(b, n)):
  match n:
    case 0n:
      B.PosQ.le_refl(B.PosQ.one())
    case 1n+k:
      B.PosQ.le_mul_le(B.PosQ.pow(a, k), B.PosQ.pow(b, k), a, b, PosQ.le_pow(a, b, h, k), h)

def PosQ.mulFn(~A: Data, ~f: A -> B.PosQ, ~g: A -> B.PosQ, +x: A) -> B.PosQ:
  B.PosQ.mul(f(x), g(x))

def prodPosQ_mul(
  ~A: Data,
  ~f: A -> B.PosQ,
  ~g: A -> B.PosQ,
  +l: List<&2, A>
) -> B.PosQ.eq(
  B.PosQ.prod(B.PosQ.map(~A, ~(x => PosQ.mulFn(~A, ~f, ~g, x)), l)),
  B.PosQ.mul(B.PosQ.prod(B.PosQ.map(~A, ~f, l)), B.PosQ.prod(B.PosQ.map(~A, ~g, l)))
):
  match l:
    case Nil{}:
      {==}
    case Con{x, xs}:
      +fx = f(x)
      +gx = g(x)
      +fg = B.PosQ.mul(fx, gx)
      +pf = B.PosQ.prod(B.PosQ.map(~A, ~f, xs))
      +pg = B.PosQ.prod(B.PosQ.map(~A, ~g, xs))
      +pfg = B.PosQ.prod(B.PosQ.map(~A, ~(t => PosQ.mulFn(~A, ~f, ~g, t)), xs))
      s1 = PosQ.mul_congr(fg, fg, pfg, B.PosQ.mul(pf, pg), B.PosQ.eq_refl(fg), prodPosQ_mul(~A, ~f, ~g, xs))
      s2 = B.PosQ.mul4(fx, gx, pf, pg)
      B.PosQ.eq_trans(B.PosQ.mul(fg, pfg), B.PosQ.mul(fg, B.PosQ.mul(pf, pg)), B.PosQ.mul(B.PosQ.mul(fx, pf), B.PosQ.mul(gx, pg)), s1, s2)

# ----------------------------------------------------------------------------
# 2. Abstract Adelic Wallet System (`WalletSystem`) & Accessors
# ----------------------------------------------------------------------------

type WalletSystem is Type:
  WalletSystem{
    Coin: Data,
    Place: Data,
    oneC: Coin,
    mulC: Coin -> Coin -> Coin,
    archNorm: Coin -> B.PosQ,
    localNorm: Place -> Coin -> B.PosQ,
    arch_one: B.PosQ.eq(archNorm(oneC), B.PosQ.one()),
    local_one: @p: Place -> B.PosQ.eq(localNorm(p, oneC), B.PosQ.one()),
    arch_mul: @x: Coin -> @y: Coin -> B.PosQ.eq(archNorm(mulC(x, y)), B.PosQ.mul(archNorm(x), archNorm(y))),
    local_mul: @p: Place -> @x: Coin -> @y: Coin -> B.PosQ.eq(localNorm(p, mulC(x, y)), B.PosQ.mul(localNorm(p, x), localNorm(p, y))),
    support: Coin -> List<&2, Place>,
    product_formula: @g: Coin ->
      B.PosQ.eq(
        B.PosQ.mul(archNorm(g), B.PosQ.prod(B.PosQ.map(~Place, ~(p => localNorm(p, g)), support(g)))),
        B.PosQ.one())
  }

def WalletSystem.Coin(W: WalletSystem) -> Data:
  match W:
    case WalletSystem{Coin, _, _, _, _, _, _, _, _, _, _, _}:
      Coin

def WalletSystem.Place(W: WalletSystem) -> Data:
  match W:
    case WalletSystem{_, Place, _, _, _, _, _, _, _, _, _, _}:
      Place

def WalletSystem.oneC(W: WalletSystem) -> WalletSystem.Coin(W):
  match W:
    case WalletSystem{_, _, oneC, _, _, _, _, _, _, _, _, _}:
      oneC

def WalletSystem.mulC(W: WalletSystem, x: WalletSystem.Coin(W), y: WalletSystem.Coin(W)) -> WalletSystem.Coin(W):
  match W:
    case WalletSystem{_, _, _, mulC, _, _, _, _, _, _, _, _}:
      mulC(x, y)

def WalletSystem.archNorm(W: WalletSystem, x: WalletSystem.Coin(W)) -> B.PosQ:
  match W:
    case WalletSystem{_, _, _, _, archNorm, _, _, _, _, _, _, _}:
      archNorm(x)

def WalletSystem.localNorm(W: WalletSystem, p: WalletSystem.Place(W), x: WalletSystem.Coin(W)) -> B.PosQ:
  match W:
    case WalletSystem{_, _, _, _, _, localNorm, _, _, _, _, _, _}:
      localNorm(p, x)

def WalletSystem.arch_one(W: WalletSystem) -> B.PosQ.eq(WalletSystem.archNorm(W, WalletSystem.oneC(W)), B.PosQ.one()):
  match W:
    case WalletSystem{_, _, _, _, _, _, arch_one, _, _, _, _, _}:
      arch_one

def WalletSystem.local_one(W: WalletSystem, +p: WalletSystem.Place(W)) -> B.PosQ.eq(WalletSystem.localNorm(W, p, WalletSystem.oneC(W)), B.PosQ.one()):
  match W:
    case WalletSystem{_, _, _, _, _, _, _, local_one, _, _, _, _}:
      local_one(p)

def WalletSystem.arch_mul(W: WalletSystem, +x: WalletSystem.Coin(W), +y: WalletSystem.Coin(W)) -> B.PosQ.eq(WalletSystem.archNorm(W, WalletSystem.mulC(W, x, y)), B.PosQ.mul(WalletSystem.archNorm(W, x), WalletSystem.archNorm(W, y))):
  match W:
    case WalletSystem{_, _, _, _, _, _, _, _, arch_mul, _, _, _}:
      arch_mul(x, y)

def WalletSystem.local_mul(W: WalletSystem, +p: WalletSystem.Place(W), +x: WalletSystem.Coin(W), +y: WalletSystem.Coin(W)) -> B.PosQ.eq(WalletSystem.localNorm(W, p, WalletSystem.mulC(W, x, y)), B.PosQ.mul(WalletSystem.localNorm(W, p, x), WalletSystem.localNorm(W, p, y))):
  match W:
    case WalletSystem{_, _, _, _, _, _, _, _, _, local_mul, _, _}:
      local_mul(p, x, y)

def WalletSystem.support(W: WalletSystem, g: WalletSystem.Coin(W)) -> List<&2, WalletSystem.Place(W)>:
  match W:
    case WalletSystem{_, _, _, _, _, _, _, _, _, _, support, _}:
      support(g)

def WalletSystem.product_formula(
  W: WalletSystem,
  +g: WalletSystem.Coin(W)
) -> B.PosQ.eq(
  B.PosQ.mul(
    WalletSystem.archNorm(W, g),
    B.PosQ.prod(B.PosQ.map(~WalletSystem.Place(W), ~(p => WalletSystem.localNorm(W, p, g)), WalletSystem.support(W, g)))),
  B.PosQ.one()
):
  match W:
    case WalletSystem{_, _, _, _, _, _, _, _, _, _, _, product_formula}:
      product_formula(g)

def prodLocal(~W: WalletSystem, +g: WalletSystem.Coin(W), L: List<&2, WalletSystem.Place(W)>) -> B.PosQ:
  match L:
    case Nil{}:
      B.PosQ.one()
    case Con{p, ps}:
      B.PosQ.mul(WalletSystem.localNorm(W, p, g), prodLocal(~W, g, ps))

def prodLocal_eq(
  ~W: WalletSystem,
  +g: WalletSystem.Coin(W),
  +L: List<&2, WalletSystem.Place(W)>
) -> {prodLocal(~W, g, L) == B.PosQ.prod(B.PosQ.map(~WalletSystem.Place(W), ~(p => WalletSystem.localNorm(W, p, g)), L)) : B.PosQ}:
  match L:
    case Nil{}:
      {==}
    case Con{p, ps}:
      %prodLocal_eq(~W, g, ps) : {B.PosQ.mul(WalletSystem.localNorm(W, p, g), prodLocal(~W, g, ps)) == B.PosQ.mul(WalletSystem.localNorm(W, p, g), _) : B.PosQ}
      {==}

def WalletSystem.mulC_cong(
  -W: WalletSystem,
  -a: WalletSystem.Coin(W),
  -a2: WalletSystem.Coin(W),
  -b: WalletSystem.Coin(W),
  -b2: WalletSystem.Coin(W),
  ha: {a == a2 : WalletSystem.Coin(W)},
  hb: {b == b2 : WalletSystem.Coin(W)}
) -> {WalletSystem.mulC(W, a, b) == WalletSystem.mulC(W, a2, b2) : WalletSystem.Coin(W)}:
  %ha : {WalletSystem.mulC(W, a, b) == WalletSystem.mulC(W, _, b2) : WalletSystem.Coin(W)}
  %hb : {WalletSystem.mulC(W, a, b) == WalletSystem.mulC(W, a, _) : WalletSystem.Coin(W)}
  {==}

# ----------------------------------------------------------------------------
# 3. Prime-Factored Adelic Entries & Product Formula (`FactorEntry`)
# ----------------------------------------------------------------------------

type FactorEntry is Data:
  FactorEntry{baseM1: Nat, posExp: Nat, negExp: Nat}

def FactorEntry.baseM1(fe: FactorEntry) -> Nat:
  match fe:
    case FactorEntry{baseM1, _, _}:
      baseM1

def FactorEntry.posExp(fe: FactorEntry) -> Nat:
  match fe:
    case FactorEntry{_, posExp, _}:
      posExp

def FactorEntry.negExp(fe: FactorEntry) -> Nat:
  match fe:
    case FactorEntry{_, _, negExp}:
      negExp

def powPosQ(baseM1: Nat, e: Nat) -> B.PosQ:
  B.PosQ.pow(B.PosQ.of_pos(B.Pos.of_nat_succ(baseM1)), e)

def entryArch(+fe: FactorEntry) -> B.PosQ:
  match fe:
    case FactorEntry{baseM1, posExp, negExp}:
      B.PosQ.mul(powPosQ(baseM1, posExp), B.PosQ.inv(powPosQ(baseM1, negExp)))

def entryPadic(+fe: FactorEntry) -> B.PosQ:
  match fe:
    case FactorEntry{baseM1, posExp, negExp}:
      B.PosQ.mul(powPosQ(baseM1, negExp), B.PosQ.inv(powPosQ(baseM1, posExp)))

def entry_product_formula(+fe: FactorEntry) -> B.PosQ.eq(B.PosQ.mul(entryArch(fe), entryPadic(fe)), B.PosQ.one()):
  match fe:
    case FactorEntry{baseM1, posExp, negExp}:
      +a = powPosQ(baseM1, posExp)
      +b = powPosQ(baseM1, negExp)
      +ia = B.PosQ.inv(a)
      +ib = B.PosQ.inv(b)
      s1 = PosQ.mul_congr(B.PosQ.mul(a, ib), B.PosQ.mul(a, ib), B.PosQ.mul(b, ia), B.PosQ.mul(ia, b), B.PosQ.eq_refl(B.PosQ.mul(a, ib)), B.PosQ.mul_comm(b, ia))
      s2 = B.PosQ.mul4(a, ib, ia, b)
      sA = B.PosQ.inv_cancel(a)
      sB = B.PosQ.eq_trans(B.PosQ.mul(ib, b), B.PosQ.mul(b, ib), B.PosQ.one(), B.PosQ.mul_comm(ib, b), B.PosQ.inv_cancel(b))
      s3 = PosQ.mul_congr(B.PosQ.mul(a, ia), B.PosQ.one(), B.PosQ.mul(ib, b), B.PosQ.one(), sA, sB)
      B.PosQ.eq_trans(
        B.PosQ.mul(B.PosQ.mul(a, ib), B.PosQ.mul(b, ia)),
        B.PosQ.mul(B.PosQ.mul(a, ib), B.PosQ.mul(ia, b)),
        B.PosQ.one(),
        s1,
        B.PosQ.eq_trans(
          B.PosQ.mul(B.PosQ.mul(a, ib), B.PosQ.mul(ia, b)),
          B.PosQ.mul(B.PosQ.mul(a, ia), B.PosQ.mul(ib, b)),
          B.PosQ.one(),
          s2,
          s3))

def factoredArch(fs: List<&2, FactorEntry>) -> B.PosQ:
  match fs:
    case Nil{}:
      B.PosQ.one()
    case Con{fe, rest}:
      B.PosQ.mul(entryArch(fe), factoredArch(rest))

def factoredPadicProd(fs: List<&2, FactorEntry>) -> B.PosQ:
  match fs:
    case Nil{}:
      B.PosQ.one()
    case Con{fe, rest}:
      B.PosQ.mul(entryPadic(fe), factoredPadicProd(rest))

def factored_product_formula(+fs: List<&2, FactorEntry>) -> B.PosQ.eq(B.PosQ.mul(factoredArch(fs), factoredPadicProd(fs)), B.PosQ.one()):
  match fs:
    case Nil{}:
      {==}
    case Con{fe, rest}:
      +ea = entryArch(fe)
      +ep = entryPadic(fe)
      +fa = factoredArch(rest)
      +fp = factoredPadicProd(rest)
      s1 = B.PosQ.mul4(ea, fa, ep, fp)
      s2 = PosQ.mul_congr(B.PosQ.mul(ea, ep), B.PosQ.one(), B.PosQ.mul(fa, fp), B.PosQ.one(), entry_product_formula(fe), factored_product_formula(rest))
      B.PosQ.eq_trans(B.PosQ.mul(B.PosQ.mul(ea, fa), B.PosQ.mul(ep, fp)), B.PosQ.mul(B.PosQ.mul(ea, ep), B.PosQ.mul(fa, fp)), B.PosQ.one(), s1, s2)

# ----------------------------------------------------------------------------
# 4. Universal Height Calculus (`HeightLe`, `unitFamily`, `mulFamily`, `powFamily`)
# ----------------------------------------------------------------------------

def unitFamily(~W: WalletSystem) -> WalletSystem.Place(W) -> WalletSystem.Coin(W):
  _ => WalletSystem.oneC(W)

def mulFamily(
  ~W: WalletSystem,
  y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  y2: WalletSystem.Place(W) -> WalletSystem.Coin(W)
) -> WalletSystem.Place(W) -> WalletSystem.Coin(W):
  +p => WalletSystem.mulC(W, y(p), y2(p))

def powCoin(~W: WalletSystem, +c: WalletSystem.Coin(W), n: Nat) -> WalletSystem.Coin(W):
  match n:
    case 0n:
      WalletSystem.oneC(W)
    case 1n+k:
      WalletSystem.mulC(W, powCoin(~W, c, k), c)

def powFamily(
  ~W: WalletSystem,
  y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  n: Nat
) -> WalletSystem.Place(W) -> WalletSystem.Coin(W):
  p => powCoin(~W, y(p), n)

def wallet_local_mul4(
  ~W: WalletSystem,
  +H: WalletSystem.Coin(W),
  +K: WalletSystem.Coin(W),
  +a: WalletSystem.Coin(W),
  +b: WalletSystem.Coin(W),
  +p: WalletSystem.Place(W)
) -> B.PosQ.eq(
  WalletSystem.localNorm(W, p, WalletSystem.mulC(W, WalletSystem.mulC(W, H, K), WalletSystem.mulC(W, a, b))),
  B.PosQ.mul(WalletSystem.localNorm(W, p, WalletSystem.mulC(W, H, a)), WalletSystem.localNorm(W, p, WalletSystem.mulC(W, K, b)))
):
  +nH = WalletSystem.localNorm(W, p, H)
  +nK = WalletSystem.localNorm(W, p, K)
  +na = WalletSystem.localNorm(W, p, a)
  +nb = WalletSystem.localNorm(W, p, b)
  +nHK = WalletSystem.localNorm(W, p, WalletSystem.mulC(W, H, K))
  +nab = WalletSystem.localNorm(W, p, WalletSystem.mulC(W, a, b))
  +nHa = WalletSystem.localNorm(W, p, WalletSystem.mulC(W, H, a))
  +nKb = WalletSystem.localNorm(W, p, WalletSystem.mulC(W, K, b))
  e1 = WalletSystem.local_mul(W, p, WalletSystem.mulC(W, H, K), WalletSystem.mulC(W, a, b))
  e2 = PosQ.mul_congr(nHK, B.PosQ.mul(nH, nK), nab, B.PosQ.mul(na, nb), WalletSystem.local_mul(W, p, H, K), WalletSystem.local_mul(W, p, a, b))
  e3 = B.PosQ.mul4(nH, nK, na, nb)
  e4 = PosQ.mul_congr(
    B.PosQ.mul(nH, na), nHa,
    B.PosQ.mul(nK, nb), nKb,
    B.PosQ.eq_sym(nHa, B.PosQ.mul(nH, na), WalletSystem.local_mul(W, p, H, a)),
    B.PosQ.eq_sym(nKb, B.PosQ.mul(nK, nb), WalletSystem.local_mul(W, p, K, b)))
  B.PosQ.eq_trans(
    WalletSystem.localNorm(W, p, WalletSystem.mulC(W, WalletSystem.mulC(W, H, K), WalletSystem.mulC(W, a, b))),
    B.PosQ.mul(nHK, nab),
    B.PosQ.mul(nHa, nKb),
    e1,
    B.PosQ.eq_trans(
      B.PosQ.mul(nHK, nab),
      B.PosQ.mul(B.PosQ.mul(nH, nK), B.PosQ.mul(na, nb)),
      B.PosQ.mul(nHa, nKb),
      e2,
      B.PosQ.eq_trans(
        B.PosQ.mul(B.PosQ.mul(nH, nK), B.PosQ.mul(na, nb)),
        B.PosQ.mul(B.PosQ.mul(nH, na), B.PosQ.mul(nK, nb)),
        B.PosQ.mul(nHa, nKb),
        e3,
        e4)))

# List-indexed `Data` witness of pointwise local bounds `|H · y(p)|_p ≤ E(p)` over `L`

type LBNil is Data:
  LBNil{}

type LBCons<-W: WalletSystem, -H: WalletSystem.Coin(W), -y: WalletSystem.Place(W) -> WalletSystem.Coin(W), -E: WalletSystem.Place(W) -> B.PosQ, -p: WalletSystem.Place(W), -ps: List<&2, WalletSystem.Place(W)>> is Data:
  LBCons{
    yp: WalletSystem.Coin(W),
    eqY: {yp == y(p) : WalletSystem.Coin(W)},
    ep: B.PosQ,
    eqE: {ep == E(p) : B.PosQ},
    hLe: B.PosQ.le(WalletSystem.localNorm(W, p, WalletSystem.mulC(W, H, yp)), ep),
    rest: LocalBounds(W, H, y, E, ps)
  }

def LocalBounds(
  -W: WalletSystem,
  -H: WalletSystem.Coin(W),
  -y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -E: WalletSystem.Place(W) -> B.PosQ,
  L: List<&2, WalletSystem.Place(W)>
) -> Data:
  match L:
    case Nil{}:
      LBNil
    case Con{p, ps}:
      LBCons<W, H, y, E, p, ps>

def LocalBounds.prod(
  -W: WalletSystem,
  -H: WalletSystem.Coin(W),
  -y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -E: WalletSystem.Place(W) -> B.PosQ,
  L: List<&2, WalletSystem.Place(W)>,
  lb: LocalBounds(W, H, y, E, L)
) -> B.PosQ:
  match L:
    case Nil{}:
      match lb:
        case LBNil{}:
          B.PosQ.one()
    case Con{p, ps}:
      match lb:
        case LBCons{_, _, ep, _, _, rest}:
          B.PosQ.mul(ep, LocalBounds.prod(W, H, y, E, ps, rest))

def LocalBounds.prod_eq_map(
  -W: WalletSystem,
  -H: WalletSystem.Coin(W),
  -y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -E: WalletSystem.Place(W) -> B.PosQ,
  +L: List<&2, WalletSystem.Place(W)>,
  +lb: LocalBounds(W, H, y, E, L)
) -> {LocalBounds.prod(W, H, y, E, L, lb) == B.PosQ.prod(B.PosQ.map(~WalletSystem.Place(W), ~E, L)) : B.PosQ}:
  match L:
    case Nil{}:
      match lb:
        case LBNil{}:
          {==}
    case Con{p, ps}:
      match lb:
        case LBCons{_, _, ep, eqE, _, rest}:
          %eqE : {B.PosQ.mul(ep, LocalBounds.prod(W, H, y, E, ps, rest)) == B.PosQ.mul(_, B.PosQ.prod(B.PosQ.map(~WalletSystem.Place(W), ~E, ps))) : B.PosQ}
          %LocalBounds.prod_eq_map(W, H, y, E, ps, rest) : {B.PosQ.mul(ep, LocalBounds.prod(W, H, y, E, ps, rest)) == B.PosQ.mul(ep, _) : B.PosQ}
          {==}

# List-indexed `Data` witness of pointwise dominance `|y2(p)|_p ≤ |y(p)|_p` over `L`

type LDNil is Data:
  LDNil{}

type LDCons<-W: WalletSystem, -y: WalletSystem.Place(W) -> WalletSystem.Coin(W), -y2: WalletSystem.Place(W) -> WalletSystem.Coin(W), -p: WalletSystem.Place(W), -ps: List<&2, WalletSystem.Place(W)>> is Data:
  LDCons{
    yp: WalletSystem.Coin(W),
    eqY: {yp == y(p) : WalletSystem.Coin(W)},
    y2p: WalletSystem.Coin(W),
    eqY2: {y2p == y2(p) : WalletSystem.Coin(W)},
    hDom: B.PosQ.le(WalletSystem.localNorm(W, p, y2p), WalletSystem.localNorm(W, p, yp)),
    rest: LocalDom(W, y, y2, ps)
  }

def LocalDom(
  -W: WalletSystem,
  -y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -y2: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  L: List<&2, WalletSystem.Place(W)>
) -> Data:
  match L:
    case Nil{}:
      LDNil
    case Con{p, ps}:
      LDCons<W, y, y2, p, ps>

def localDom_of_fn(
  ~W: WalletSystem,
  ~y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  ~y2: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  ~hy: @p: WalletSystem.Place(W) -> B.PosQ.le(WalletSystem.localNorm(W, p, y2(p)), WalletSystem.localNorm(W, p, y(p))),
  +L: List<&2, WalletSystem.Place(W)>
) -> LocalDom(W, y, y2, L):
  match L:
    case Nil{}:
      LDNil{}
    case Con{p, ps}:
      LDCons{y(p), {==}, y2(p), {==}, hy(p), localDom_of_fn(~W, ~y, ~y2, ~hy, ps)}

# HeightLe: universal adelic height bound witness

type HeightLe<-W: WalletSystem, -C: B.PosQ, -y: WalletSystem.Place(W) -> WalletSystem.Coin(W)> is Type:
  MkHeightLe{
    H: WalletSystem.Coin(W),
    A: B.PosQ,
    E: WalletSystem.Place(W) -> B.PosQ,
    hA: B.PosQ.le(WalletSystem.archNorm(W, H), A),
    hL: @L: List<&2, WalletSystem.Place(W)> ->
          B.PEx<&2, &2, LocalBounds(W, H, y, E, L), lb =>
            B.PosQ.le(B.PosQ.mul(A, LocalBounds.prod(W, H, y, E, L, lb)), C)>
  }

# ----------------------------------------------------------------------------
# 5. Height Calculus Theorems (`heightLe_mono`, `heightLe_one`, `heightLe_mul`,
#    `heightLe_pow`, `heightLe_intro`, `heightLe_mono_eq`, `heightLe_nonneg`)
# ----------------------------------------------------------------------------

# --- `heightLe_mono` ---

def LocalBounds.mono_step(
  ~W: WalletSystem,
  +H: WalletSystem.Coin(W),
  +p: WalletSystem.Place(W),
  +yp: WalletSystem.Coin(W),
  +y2p: WalletSystem.Coin(W),
  +ep: B.PosQ,
  hDom: B.PosQ.le(WalletSystem.localNorm(W, p, y2p), WalletSystem.localNorm(W, p, yp)),
  hLe: B.PosQ.le(WalletSystem.localNorm(W, p, WalletSystem.mulC(W, H, yp)), ep)
) -> B.PosQ.le(WalletSystem.localNorm(W, p, WalletSystem.mulC(W, H, y2p)), ep):
  +nH = WalletSystem.localNorm(W, p, H)
  +ny = WalletSystem.localNorm(W, p, yp)
  +ny2 = WalletSystem.localNorm(W, p, y2p)
  +nHy = WalletSystem.localNorm(W, p, WalletSystem.mulC(W, H, yp))
  +nHy2 = WalletSystem.localNorm(W, p, WalletSystem.mulC(W, H, y2p))
  s1 = B.PosQ.le_of_eq(nHy2, B.PosQ.mul(nH, ny2), WalletSystem.local_mul(W, p, H, y2p))
  s2 = B.PosQ.le_mul_le(nH, nH, ny2, ny, B.PosQ.le_refl(nH), hDom)
  s3 = B.PosQ.le_of_eq(B.PosQ.mul(nH, ny), nHy, B.PosQ.eq_sym(nHy, B.PosQ.mul(nH, ny), WalletSystem.local_mul(W, p, H, yp)))
  B.PosQ.le_trans(nHy2, B.PosQ.mul(nH, ny2), ep, s1,
    B.PosQ.le_trans(B.PosQ.mul(nH, ny2), B.PosQ.mul(nH, ny), ep, s2,
      B.PosQ.le_trans(B.PosQ.mul(nH, ny), nHy, ep, s3, hLe)))

def LocalBounds.mono(
  ~W: WalletSystem,
  +H: WalletSystem.Coin(W),
  -y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -y2: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -E: WalletSystem.Place(W) -> B.PosQ,
  +L: List<&2, WalletSystem.Place(W)>,
  +lb: LocalBounds(W, H, y, E, L),
  +ld: LocalDom(W, y, y2, L)
) -> LocalBounds(W, H, y2, E, L):
  match L:
    case Nil{}:
      match lb ld:
        case LBNil{} LDNil{}:
          LBNil{}
    case Con{p, ps}:
      match lb ld:
        case LBCons{yp1, eqY1, ep, eqE, hLe, rest1} LDCons{yp2, eqY2, y2p, eqY2p, hDom, rest2}:
          eY = Equal.trans(WalletSystem.Coin(W), yp2, y(p), yp1, eqY2, Equal.sym(WalletSystem.Coin(W), yp1, y(p), eqY1))
          hDom1 = B.Eq.subst(
            WalletSystem.Coin(W),
            c => B.PosQ.le(WalletSystem.localNorm(W, p, y2p), WalletSystem.localNorm(W, p, c)),
            yp2,
            yp1,
            eY,
            hDom)
          LBCons{
            y2p,
            eqY2p,
            ep,
            eqE,
            LocalBounds.mono_step(~W, H, p, yp1, y2p, ep, hDom1, hLe),
            LocalBounds.mono(~W, H, y, y2, E, ps, rest1, rest2)}

def LocalBounds.prod_mono(
  ~W: WalletSystem,
  +H: WalletSystem.Coin(W),
  -y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -y2: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -E: WalletSystem.Place(W) -> B.PosQ,
  +L: List<&2, WalletSystem.Place(W)>,
  +lb: LocalBounds(W, H, y, E, L),
  +ld: LocalDom(W, y, y2, L)
) -> {LocalBounds.prod(W, H, y2, E, L, LocalBounds.mono(~W, H, y, y2, E, L, lb, ld)) == LocalBounds.prod(W, H, y, E, L, lb) : B.PosQ}:
  match L:
    case Nil{}:
      match lb ld:
        case LBNil{} LDNil{}:
          {==}
    case Con{p, ps}:
      match lb ld:
        case LBCons{yp1, eqY1, ep, eqE, hLe, rest1} LDCons{yp2, eqY2, y2p, eqY2p, hDom, rest2}:
          ih = LocalBounds.prod_mono(~W, H, y, y2, E, ps, rest1, rest2)
          Equal.cong(
            B.PosQ,
            B.PosQ,
            t => B.PosQ.mul(ep, t),
            LocalBounds.prod(W, H, y2, E, ps, LocalBounds.mono(~W, H, y, y2, E, ps, rest1, rest2)),
            LocalBounds.prod(W, H, y, E, ps, rest1),
            ih)

def heightLe_mono.step(
  ~W: WalletSystem,
  +H: WalletSystem.Coin(W),
  +A: B.PosQ,
  +C: B.PosQ,
  +C2: B.PosQ,
  -y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -y2: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -E: WalletSystem.Place(W) -> B.PosQ,
  hC: B.PosQ.le(C, C2),
  +L: List<&2, WalletSystem.Place(W)>,
  ex: B.PEx<&2, &2, LocalBounds(W, H, y, E, L), lb => B.PosQ.le(B.PosQ.mul(A, LocalBounds.prod(W, H, y, E, L, lb)), C)>,
  +ld: LocalDom(W, y, y2, L)
) -> B.PEx<&2, &2, LocalBounds(W, H, y2, E, L), lb => B.PosQ.le(B.PosQ.mul(A, LocalBounds.prod(W, H, y2, E, L, lb)), C2)>:
  match ex:
    case B.ExIntro{+lb, hB}:
      +lb2 = LocalBounds.mono(~W, H, y, y2, E, L, lb, ld)
      eProd = LocalBounds.prod_mono(~W, H, y, y2, E, L, lb, ld)
      hB1 = B.Eq.subst(
        B.PosQ,
        t => B.PosQ.le(B.PosQ.mul(A, t), C),
        LocalBounds.prod(W, H, y, E, L, lb),
        LocalBounds.prod(W, H, y2, E, L, lb2),
        Equal.sym(B.PosQ, LocalBounds.prod(W, H, y2, E, L, lb2), LocalBounds.prod(W, H, y, E, L, lb), eProd),
        hB)
      B.ExIntro{lb2, B.PosQ.le_trans(B.PosQ.mul(A, LocalBounds.prod(W, H, y2, E, L, lb2)), C, C2, hB1, hC)}

def heightLe_mono(
  ~W: WalletSystem,
  +C: B.PosQ,
  +C2: B.PosQ,
  -y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -y2: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  h: HeightLe<W, C, y>,
  hC: B.PosQ.le(C, C2),
  hy: @L: List<&2, WalletSystem.Place(W)> -> LocalDom(W, y, y2, L)
) -> HeightLe<W, C2, y2>:
  match h:
    case MkHeightLe{+H, +A, E, hA, hL}:
      MkHeightLe{
        H,
        A,
        E,
        hA,
        +L => heightLe_mono.step(~W, H, A, C, C2, y, y2, E, hC, L, hL(L), hy(L))
      }

def heightLe_mono_fn(
  ~W: WalletSystem,
  ~y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  ~y2: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  ~hy: @p: WalletSystem.Place(W) -> B.PosQ.le(WalletSystem.localNorm(W, p, y2(p)), WalletSystem.localNorm(W, p, y(p))),
  +C: B.PosQ,
  +C2: B.PosQ,
  h: HeightLe<W, C, y>,
  hC: B.PosQ.le(C, C2)
) -> HeightLe<W, C2, y2>:
  heightLe_mono(~W, C, C2, y, y2, h, hC, +L => localDom_of_fn(~W, ~y, ~y2, ~hy, L))

def heightLe_mono_eq(
  ~W: WalletSystem,
  +C: B.PosQ,
  -y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -y2: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  h: HeightLe<W, C, y>,
  hy: @L: List<&2, WalletSystem.Place(W)> -> LocalDom(W, y, y2, L)
) -> HeightLe<W, C, y2>:
  heightLe_mono(~W, C, C, y, y2, h, B.PosQ.le_refl(C), hy)

def heightLe_mono_eq_fn(
  ~W: WalletSystem,
  ~y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  ~y2: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  ~hy: @p: WalletSystem.Place(W) -> B.PosQ.le(WalletSystem.localNorm(W, p, y2(p)), WalletSystem.localNorm(W, p, y(p))),
  +C: B.PosQ,
  h: HeightLe<W, C, y>
) -> HeightLe<W, C, y2>:
  heightLe_mono_fn(~W, ~y, ~y2, ~hy, C, C, h, B.PosQ.le_refl(C))

# --- `heightLe_one` ---

def wallet_local_one_mul_one(~W: WalletSystem, +p: WalletSystem.Place(W)) -> B.PosQ.le(WalletSystem.localNorm(W, p, WalletSystem.mulC(W, WalletSystem.oneC(W), WalletSystem.oneC(W))), B.PosQ.one()):
  +o = WalletSystem.oneC(W)
  +no = WalletSystem.localNorm(W, p, o)
  +noo = WalletSystem.localNorm(W, p, WalletSystem.mulC(W, o, o))
  e1 = WalletSystem.local_mul(W, p, o, o)
  +lo = WalletSystem.local_one(W, p)
  e2 = PosQ.mul_congr(no, B.PosQ.one(), no, B.PosQ.one(), lo, lo)
  B.PosQ.le_of_eq(noo, B.PosQ.one(), B.PosQ.eq_trans(noo, B.PosQ.mul(no, no), B.PosQ.one(), e1, e2))

def LocalBounds.ones(~W: WalletSystem, +L: List<&2, WalletSystem.Place(W)>) -> LocalBounds(W, WalletSystem.oneC(W), unitFamily(~W), _ => B.PosQ.one(), L):
  match L:
    case Nil{}:
      LBNil{}
    case Con{p, ps}:
      LBCons{
        WalletSystem.oneC(W),
        {==},
        B.PosQ.one(),
        {==},
        wallet_local_one_mul_one(~W, p),
        LocalBounds.ones(~W, ps)}

def LocalBounds.ones_prod_le(~W: WalletSystem, +L: List<&2, WalletSystem.Place(W)>) -> B.PosQ.le(LocalBounds.prod(W, WalletSystem.oneC(W), unitFamily(~W), _ => B.PosQ.one(), L, LocalBounds.ones(~W, L)), B.PosQ.one()):
  match L:
    case Nil{}:
      B.PosQ.le_refl(B.PosQ.one())
    case Con{p, ps}:
      ih = LocalBounds.ones_prod_le(~W, ps)
      B.PosQ.le_trans(
        B.PosQ.mul(B.PosQ.one(), LocalBounds.prod(W, WalletSystem.oneC(W), unitFamily(~W), _ => B.PosQ.one(), ps, LocalBounds.ones(~W, ps))),
        B.PosQ.mul(B.PosQ.one(), B.PosQ.one()),
        B.PosQ.one(),
        B.PosQ.le_mul_le(
          B.PosQ.one(), B.PosQ.one(),
          LocalBounds.prod(W, WalletSystem.oneC(W), unitFamily(~W), _ => B.PosQ.one(), ps, LocalBounds.ones(~W, ps)),
          B.PosQ.one(),
          B.PosQ.le_refl(B.PosQ.one()),
          ih),
        B.PosQ.le_of_eq(B.PosQ.mul(B.PosQ.one(), B.PosQ.one()), B.PosQ.one(), B.PosQ.mul_one_l(B.PosQ.one())))

def heightLe_one(~W: WalletSystem) -> HeightLe<W, B.PosQ.one(), unitFamily(~W)>:
  MkHeightLe{
    WalletSystem.oneC(W),
    B.PosQ.one(),
    _ => B.PosQ.one(),
    B.PosQ.le_of_eq(WalletSystem.archNorm(W, WalletSystem.oneC(W)), B.PosQ.one(), WalletSystem.arch_one(W)),
    +L => (
      +lb = LocalBounds.ones(~W, L)
      +P = LocalBounds.prod(W, WalletSystem.oneC(W), unitFamily(~W), _ => B.PosQ.one(), L, lb)
      hB = B.PosQ.le_trans(
        B.PosQ.mul(B.PosQ.one(), P),
        B.PosQ.mul(B.PosQ.one(), B.PosQ.one()),
        B.PosQ.one(),
        B.PosQ.le_mul_le(B.PosQ.one(), B.PosQ.one(), P, B.PosQ.one(), B.PosQ.le_refl(B.PosQ.one()), LocalBounds.ones_prod_le(~W, L)),
        B.PosQ.le_of_eq(B.PosQ.mul(B.PosQ.one(), B.PosQ.one()), B.PosQ.one(), B.PosQ.mul_one_l(B.PosQ.one())))
      B.ExIntro{lb, hB}
    )
  }

# --- `heightLe_mul` ---

def LocalBounds.zip_mul(
  ~W: WalletSystem,
  +H: WalletSystem.Coin(W),
  +K: WalletSystem.Coin(W),
  -y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -y2: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -E: WalletSystem.Place(W) -> B.PosQ,
  -F: WalletSystem.Place(W) -> B.PosQ,
  +L: List<&2, WalletSystem.Place(W)>,
  +lb1: LocalBounds(W, H, y, E, L),
  +lb2: LocalBounds(W, K, y2, F, L)
) -> LocalBounds(W, WalletSystem.mulC(W, H, K), mulFamily(~W, y, y2), +p => B.PosQ.mul(E(p), F(p)), L):
  match L:
    case Nil{}:
      match lb1 lb2:
        case LBNil{} LBNil{}:
          LBNil{}
    case Con{p, ps}:
      match lb1 lb2:
        case LBCons{yp1, eqY1, ep1, eqE1, hLe1, rest1} LBCons{yp2, eqY2, ep2, eqE2, hLe2, rest2}:
          hLe12 = B.PosQ.le_trans(
            WalletSystem.localNorm(W, p, WalletSystem.mulC(W, WalletSystem.mulC(W, H, K), WalletSystem.mulC(W, yp1, yp2))),
            B.PosQ.mul(WalletSystem.localNorm(W, p, WalletSystem.mulC(W, H, yp1)), WalletSystem.localNorm(W, p, WalletSystem.mulC(W, K, yp2))),
            B.PosQ.mul(ep1, ep2),
            B.PosQ.le_of_eq(
              WalletSystem.localNorm(W, p, WalletSystem.mulC(W, WalletSystem.mulC(W, H, K), WalletSystem.mulC(W, yp1, yp2))),
              B.PosQ.mul(WalletSystem.localNorm(W, p, WalletSystem.mulC(W, H, yp1)), WalletSystem.localNorm(W, p, WalletSystem.mulC(W, K, yp2))),
              wallet_local_mul4(~W, H, K, yp1, yp2, p)),
            B.PosQ.le_mul_le(
              WalletSystem.localNorm(W, p, WalletSystem.mulC(W, H, yp1)), ep1,
              WalletSystem.localNorm(W, p, WalletSystem.mulC(W, K, yp2)), ep2,
              hLe1, hLe2))
          LBCons{
            WalletSystem.mulC(W, yp1, yp2),
            WalletSystem.mulC_cong(W, yp1, y(p), yp2, y2(p), eqY1, eqY2),
            B.PosQ.mul(ep1, ep2),
            PosQ.mul_id_cong(ep1, E(p), ep2, F(p), eqE1, eqE2),
            hLe12,
            LocalBounds.zip_mul(~W, H, K, y, y2, E, F, ps, rest1, rest2)}

def LocalBounds.prod_zip_mul(
  ~W: WalletSystem,
  +H: WalletSystem.Coin(W),
  +K: WalletSystem.Coin(W),
  -y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -y2: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -E: WalletSystem.Place(W) -> B.PosQ,
  -F: WalletSystem.Place(W) -> B.PosQ,
  +L: List<&2, WalletSystem.Place(W)>,
  +lb1: LocalBounds(W, H, y, E, L),
  +lb2: LocalBounds(W, K, y2, F, L)
) -> B.PosQ.eq(
  LocalBounds.prod(W, WalletSystem.mulC(W, H, K), mulFamily(~W, y, y2), +p => B.PosQ.mul(E(p), F(p)), L, LocalBounds.zip_mul(~W, H, K, y, y2, E, F, L, lb1, lb2)),
  B.PosQ.mul(LocalBounds.prod(W, H, y, E, L, lb1), LocalBounds.prod(W, K, y2, F, L, lb2))
):
  match L:
    case Nil{}:
      match lb1 lb2:
        case LBNil{} LBNil{}:
          {==}
    case Con{p, ps}:
      match lb1 lb2:
        case LBCons{yp1, eqY1, ep1, eqE1, hLe1, rest1} LBCons{yp2, eqY2, ep2, eqE2, hLe2, rest2}:
          +p12 = LocalBounds.prod(W, WalletSystem.mulC(W, H, K), mulFamily(~W, y, y2), +q => B.PosQ.mul(E(q), F(q)), ps, LocalBounds.zip_mul(~W, H, K, y, y2, E, F, ps, rest1, rest2))
          +p1 = LocalBounds.prod(W, H, y, E, ps, rest1)
          +p2 = LocalBounds.prod(W, K, y2, F, ps, rest2)
          +e12 = B.PosQ.mul(ep1, ep2)
          ih = LocalBounds.prod_zip_mul(~W, H, K, y, y2, E, F, ps, rest1, rest2)
          s1 = PosQ.mul_congr(e12, e12, p12, B.PosQ.mul(p1, p2), B.PosQ.eq_refl(e12), ih)
          s2 = B.PosQ.mul4(ep1, ep2, p1, p2)
          B.PosQ.eq_trans(B.PosQ.mul(e12, p12), B.PosQ.mul(e12, B.PosQ.mul(p1, p2)), B.PosQ.mul(B.PosQ.mul(ep1, p1), B.PosQ.mul(ep2, p2)), s1, s2)

def heightLe_mul.step(
  ~W: WalletSystem,
  +H: WalletSystem.Coin(W),
  +K: WalletSystem.Coin(W),
  +A: B.PosQ,
  +B: B.PosQ,
  +C: B.PosQ,
  +C2: B.PosQ,
  -y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -y2: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -E: WalletSystem.Place(W) -> B.PosQ,
  -F: WalletSystem.Place(W) -> B.PosQ,
  +L: List<&2, WalletSystem.Place(W)>,
  ex1: B.PEx<&2, &2, LocalBounds(W, H, y, E, L), lb => B.PosQ.le(B.PosQ.mul(A, LocalBounds.prod(W, H, y, E, L, lb)), C)>,
  ex2: B.PEx<&2, &2, LocalBounds(W, K, y2, F, L), lb => B.PosQ.le(B.PosQ.mul(B, LocalBounds.prod(W, K, y2, F, L, lb)), C2)>
) -> B.PEx<&2, &2, LocalBounds(W, WalletSystem.mulC(W, H, K), mulFamily(~W, y, y2), +p => B.PosQ.mul(E(p), F(p)), L), lb => B.PosQ.le(B.PosQ.mul(B.PosQ.mul(A, B), LocalBounds.prod(W, WalletSystem.mulC(W, H, K), mulFamily(~W, y, y2), +p => B.PosQ.mul(E(p), F(p)), L, lb)), B.PosQ.mul(C, C2))>:
  match ex1 ex2:
    case B.ExIntro{+lb1, hB1} B.ExIntro{+lb2, hB2}:
      +lb12 = LocalBounds.zip_mul(~W, H, K, y, y2, E, F, L, lb1, lb2)
      +P1 = LocalBounds.prod(W, H, y, E, L, lb1)
      +P2 = LocalBounds.prod(W, K, y2, F, L, lb2)
      +P12 = LocalBounds.prod(W, WalletSystem.mulC(W, H, K), mulFamily(~W, y, y2), +p => B.PosQ.mul(E(p), F(p)), L, lb12)
      +AB = B.PosQ.mul(A, B)
      hP = LocalBounds.prod_zip_mul(~W, H, K, y, y2, E, F, L, lb1, lb2)
      hRe = B.PosQ.mul4(A, B, P1, P2)
      s1 = B.PosQ.le_mul_le(AB, AB, P12, B.PosQ.mul(P1, P2), B.PosQ.le_refl(AB), B.PosQ.le_of_eq(P12, B.PosQ.mul(P1, P2), hP))
      s2 = B.PosQ.le_of_eq(B.PosQ.mul(AB, B.PosQ.mul(P1, P2)), B.PosQ.mul(B.PosQ.mul(A, P1), B.PosQ.mul(B, P2)), hRe)
      s3 = B.PosQ.le_mul_le(B.PosQ.mul(A, P1), C, B.PosQ.mul(B, P2), C2, hB1, hB2)
      B.ExIntro{
        lb12,
        B.PosQ.le_trans(B.PosQ.mul(AB, P12), B.PosQ.mul(AB, B.PosQ.mul(P1, P2)), B.PosQ.mul(C, C2), s1,
          B.PosQ.le_trans(B.PosQ.mul(AB, B.PosQ.mul(P1, P2)), B.PosQ.mul(B.PosQ.mul(A, P1), B.PosQ.mul(B, P2)), B.PosQ.mul(C, C2), s2, s3))}

def heightLe_mul(
  ~W: WalletSystem,
  +C: B.PosQ,
  +C2: B.PosQ,
  -y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -y2: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  h1: HeightLe<W, C, y>,
  h2: HeightLe<W, C2, y2>
) -> HeightLe<W, B.PosQ.mul(C, C2), mulFamily(~W, y, y2)>:
  match h1 h2:
    case MkHeightLe{+H, +A, E, hA1, hL1} MkHeightLe{+K, +B, F, hA2, hL2}:
      hA12 = B.PosQ.le_trans(
        WalletSystem.archNorm(W, WalletSystem.mulC(W, H, K)),
        B.PosQ.mul(WalletSystem.archNorm(W, H), WalletSystem.archNorm(W, K)),
        B.PosQ.mul(A, B),
        B.PosQ.le_of_eq(WalletSystem.archNorm(W, WalletSystem.mulC(W, H, K)), B.PosQ.mul(WalletSystem.archNorm(W, H), WalletSystem.archNorm(W, K)), WalletSystem.arch_mul(W, H, K)),
        B.PosQ.le_mul_le(WalletSystem.archNorm(W, H), A, WalletSystem.archNorm(W, K), B, hA1, hA2))
      MkHeightLe{
        WalletSystem.mulC(W, H, K),
        B.PosQ.mul(A, B),
        +p => B.PosQ.mul(E(p), F(p)),
        hA12,
        +L => heightLe_mul.step(~W, H, K, A, B, C, C2, y, y2, E, F, L, hL1(L), hL2(L))
      }

# --- `heightLe_pow` ---

def wallet_arch_pow_le(
  ~W: WalletSystem,
  +H: WalletSystem.Coin(W),
  +A: B.PosQ,
  +hA: B.PosQ.le(WalletSystem.archNorm(W, H), A),
  +n: Nat
) -> B.PosQ.le(WalletSystem.archNorm(W, powCoin(~W, H, n)), B.PosQ.pow(A, n)):
  match n:
    case 0n:
      B.PosQ.le_of_eq(WalletSystem.archNorm(W, WalletSystem.oneC(W)), B.PosQ.one(), WalletSystem.arch_one(W))
    case 1n+k:
      +Hk = powCoin(~W, H, k)
      B.PosQ.le_trans(
        WalletSystem.archNorm(W, WalletSystem.mulC(W, Hk, H)),
        B.PosQ.mul(WalletSystem.archNorm(W, Hk), WalletSystem.archNorm(W, H)),
        B.PosQ.mul(B.PosQ.pow(A, k), A),
        B.PosQ.le_of_eq(WalletSystem.archNorm(W, WalletSystem.mulC(W, Hk, H)), B.PosQ.mul(WalletSystem.archNorm(W, Hk), WalletSystem.archNorm(W, H)), WalletSystem.arch_mul(W, Hk, H)),
        B.PosQ.le_mul_le(WalletSystem.archNorm(W, Hk), B.PosQ.pow(A, k), WalletSystem.archNorm(W, H), A, wallet_arch_pow_le(~W, H, A, hA, k), hA))

def wallet_local_pow_le(
  ~W: WalletSystem,
  +H: WalletSystem.Coin(W),
  +yp: WalletSystem.Coin(W),
  +ep: B.PosQ,
  +p: WalletSystem.Place(W),
  +hLe: B.PosQ.le(WalletSystem.localNorm(W, p, WalletSystem.mulC(W, H, yp)), ep),
  +n: Nat
) -> B.PosQ.le(WalletSystem.localNorm(W, p, WalletSystem.mulC(W, powCoin(~W, H, n), powCoin(~W, yp, n))), B.PosQ.pow(ep, n)):
  match n:
    case 0n:
      wallet_local_one_mul_one(~W, p)
    case 1n+k:
      +Hk = powCoin(~W, H, k)
      +yk = powCoin(~W, yp, k)
      B.PosQ.le_trans(
        WalletSystem.localNorm(W, p, WalletSystem.mulC(W, WalletSystem.mulC(W, Hk, H), WalletSystem.mulC(W, yk, yp))),
        B.PosQ.mul(WalletSystem.localNorm(W, p, WalletSystem.mulC(W, Hk, yk)), WalletSystem.localNorm(W, p, WalletSystem.mulC(W, H, yp))),
        B.PosQ.mul(B.PosQ.pow(ep, k), ep),
        B.PosQ.le_of_eq(
          WalletSystem.localNorm(W, p, WalletSystem.mulC(W, WalletSystem.mulC(W, Hk, H), WalletSystem.mulC(W, yk, yp))),
          B.PosQ.mul(WalletSystem.localNorm(W, p, WalletSystem.mulC(W, Hk, yk)), WalletSystem.localNorm(W, p, WalletSystem.mulC(W, H, yp))),
          wallet_local_mul4(~W, Hk, H, yk, yp, p)),
        B.PosQ.le_mul_le(
          WalletSystem.localNorm(W, p, WalletSystem.mulC(W, Hk, yk)), B.PosQ.pow(ep, k),
          WalletSystem.localNorm(W, p, WalletSystem.mulC(W, H, yp)), ep,
          wallet_local_pow_le(~W, H, yp, ep, p, hLe, k),
          hLe))

def LocalBounds.pow(
  ~W: WalletSystem,
  +H: WalletSystem.Coin(W),
  -y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -E: WalletSystem.Place(W) -> B.PosQ,
  +n: Nat,
  +L: List<&2, WalletSystem.Place(W)>,
  +lb: LocalBounds(W, H, y, E, L)
) -> LocalBounds(W, powCoin(~W, H, n), powFamily(~W, y, n), p => B.PosQ.pow(E(p), n), L):
  match L:
    case Nil{}:
      match lb:
        case LBNil{}:
          LBNil{}
    case Con{p, ps}:
      match lb:
        case LBCons{yp, eqY, ep, eqE, hLe, rest}:
          LBCons{
            powCoin(~W, yp, n),
            Equal.cong(WalletSystem.Coin(W), WalletSystem.Coin(W), c => powCoin(~W, c, n), yp, y(p), eqY),
            B.PosQ.pow(ep, n),
            Equal.cong(B.PosQ, B.PosQ, x => B.PosQ.pow(x, n), ep, E(p), eqE),
            wallet_local_pow_le(~W, H, yp, ep, p, hLe, n),
            LocalBounds.pow(~W, H, y, E, n, ps, rest)}

def LocalBounds.prod_pow(
  ~W: WalletSystem,
  +H: WalletSystem.Coin(W),
  -y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -E: WalletSystem.Place(W) -> B.PosQ,
  +n: Nat,
  +L: List<&2, WalletSystem.Place(W)>,
  +lb: LocalBounds(W, H, y, E, L)
) -> B.PosQ.eq(
  LocalBounds.prod(W, powCoin(~W, H, n), powFamily(~W, y, n), p => B.PosQ.pow(E(p), n), L, LocalBounds.pow(~W, H, y, E, n, L, lb)),
  B.PosQ.pow(LocalBounds.prod(W, H, y, E, L, lb), n)
):
  match L:
    case Nil{}:
      match lb:
        case LBNil{}:
          B.PosQ.eq_sym(B.PosQ.pow(B.PosQ.one(), n), B.PosQ.one(), PosQ.pow_one(n))
    case Con{p, ps}:
      match lb:
        case LBCons{yp, eqY, ep, eqE, hLe, rest}:
          +pr = LocalBounds.prod(W, H, y, E, ps, rest)
          +prn = LocalBounds.prod(W, powCoin(~W, H, n), powFamily(~W, y, n), q => B.PosQ.pow(E(q), n), ps, LocalBounds.pow(~W, H, y, E, n, ps, rest))
          +epn = B.PosQ.pow(ep, n)
          ih = LocalBounds.prod_pow(~W, H, y, E, n, ps, rest)
          s1 = PosQ.mul_congr(epn, epn, prn, B.PosQ.pow(pr, n), B.PosQ.eq_refl(epn), ih)
          s2 = B.PosQ.eq_sym(B.PosQ.pow(B.PosQ.mul(ep, pr), n), B.PosQ.mul(epn, B.PosQ.pow(pr, n)), PosQ.pow_mul(ep, pr, n))
          B.PosQ.eq_trans(B.PosQ.mul(epn, prn), B.PosQ.mul(epn, B.PosQ.pow(pr, n)), B.PosQ.pow(B.PosQ.mul(ep, pr), n), s1, s2)

def heightLe_pow.step(
  ~W: WalletSystem,
  +H: WalletSystem.Coin(W),
  +A: B.PosQ,
  +C: B.PosQ,
  -y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  -E: WalletSystem.Place(W) -> B.PosQ,
  +n: Nat,
  +L: List<&2, WalletSystem.Place(W)>,
  ex: B.PEx<&2, &2, LocalBounds(W, H, y, E, L), lb => B.PosQ.le(B.PosQ.mul(A, LocalBounds.prod(W, H, y, E, L, lb)), C)>
) -> B.PEx<&2, &2, LocalBounds(W, powCoin(~W, H, n), powFamily(~W, y, n), p => B.PosQ.pow(E(p), n), L), lb => B.PosQ.le(B.PosQ.mul(B.PosQ.pow(A, n), LocalBounds.prod(W, powCoin(~W, H, n), powFamily(~W, y, n), p => B.PosQ.pow(E(p), n), L, lb)), B.PosQ.pow(C, n))>:
  match ex:
    case B.ExIntro{+lb, +hB}:
      +lbn = LocalBounds.pow(~W, H, y, E, n, L, lb)
      +P = LocalBounds.prod(W, H, y, E, L, lb)
      +Pn = LocalBounds.prod(W, powCoin(~W, H, n), powFamily(~W, y, n), p => B.PosQ.pow(E(p), n), L, lbn)
      +An = B.PosQ.pow(A, n)
      s1 = B.PosQ.le_mul_le(An, An, Pn, B.PosQ.pow(P, n), B.PosQ.le_refl(An), B.PosQ.le_of_eq(Pn, B.PosQ.pow(P, n), LocalBounds.prod_pow(~W, H, y, E, n, L, lb)))
      s2 = B.PosQ.le_of_eq(B.PosQ.mul(An, B.PosQ.pow(P, n)), B.PosQ.pow(B.PosQ.mul(A, P), n), B.PosQ.eq_sym(B.PosQ.pow(B.PosQ.mul(A, P), n), B.PosQ.mul(An, B.PosQ.pow(P, n)), PosQ.pow_mul(A, P, n)))
      s3 = PosQ.le_pow(B.PosQ.mul(A, P), C, hB, n)
      B.ExIntro{
        lbn,
        B.PosQ.le_trans(B.PosQ.mul(An, Pn), B.PosQ.mul(An, B.PosQ.pow(P, n)), B.PosQ.pow(C, n), s1,
          B.PosQ.le_trans(B.PosQ.mul(An, B.PosQ.pow(P, n)), B.PosQ.pow(B.PosQ.mul(A, P), n), B.PosQ.pow(C, n), s2, s3))}

def heightLe_pow(
  ~W: WalletSystem,
  +C: B.PosQ,
  -y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  h: HeightLe<W, C, y>,
  +n: Nat
) -> HeightLe<W, B.PosQ.pow(C, n), powFamily(~W, y, n)>:
  match h:
    case MkHeightLe{+H, +A, E, +hA, hL}:
      MkHeightLe{
        powCoin(~W, H, n),
        B.PosQ.pow(A, n),
        p => B.PosQ.pow(E(p), n),
        wallet_arch_pow_le(~W, H, A, hA, n),
        +L => heightLe_pow.step(~W, H, A, C, y, E, n, L, hL(L))
      }

# --- `heightLe_intro` ---

def LocalBounds.of_fn(
  ~W: WalletSystem,
  ~y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  ~bound: WalletSystem.Place(W) -> B.PosQ,
  ~detG0: WalletSystem.Coin(W),
  ~hLoc: @p: WalletSystem.Place(W) -> B.PosQ.le(WalletSystem.localNorm(W, p, WalletSystem.mulC(W, detG0, y(p))), bound(p)),
  +L: List<&2, WalletSystem.Place(W)>
) -> LocalBounds(W, detG0, y, bound, L):
  match L:
    case Nil{}:
      LBNil{}
    case Con{p, ps}:
      LBCons{y(p), {==}, bound(p), {==}, hLoc(p), LocalBounds.of_fn(~W, ~y, ~bound, ~detG0, ~hLoc, ps)}

def heightLe_intro_lb(
  ~W: WalletSystem,
  +detG0: WalletSystem.Coin(W),
  +A: B.PosQ,
  +B: B.PosQ,
  -y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  bound: WalletSystem.Place(W) -> B.PosQ,
  hA: B.PosQ.le(WalletSystem.archNorm(W, detG0), A),
  hLoc: @L: List<&2, WalletSystem.Place(W)> -> LocalBounds(W, detG0, y, bound, L),
  hProd: @L: List<&2, WalletSystem.Place(W)> -> B.PosQ.le(B.PosQ.prod(B.PosQ.map(~WalletSystem.Place(W), ~bound, L)), B)
) -> HeightLe<W, B.PosQ.mul(A, B), y>:
  MkHeightLe{
    detG0,
    A,
    bound,
    hA,
    +L => (
      +lb = hLoc(L)
      eProd = LocalBounds.prod_eq_map(W, detG0, y, bound, L, lb)
      hPL = B.Eq.subst(
        B.PosQ,
        t => B.PosQ.le(t, B),
        B.PosQ.prod(B.PosQ.map(~WalletSystem.Place(W), ~bound, L)),
        LocalBounds.prod(W, detG0, y, bound, L, lb),
        Equal.sym(B.PosQ, LocalBounds.prod(W, detG0, y, bound, L, lb), B.PosQ.prod(B.PosQ.map(~WalletSystem.Place(W), ~bound, L)), eProd),
        hProd(L))
      B.ExIntro{lb, B.PosQ.le_mul_le(A, A, LocalBounds.prod(W, detG0, y, bound, L, lb), B, B.PosQ.le_refl(A), hPL)}
    )
  }

def heightLe_intro(
  ~W: WalletSystem,
  ~y: WalletSystem.Place(W) -> WalletSystem.Coin(W),
  ~bound: WalletSystem.Place(W) -> B.PosQ,
  ~detG0: WalletSystem.Coin(W),
  ~hLoc: @p: WalletSystem.Place(W) -> B.PosQ.le(WalletSystem.localNorm(W, p, WalletSystem.mulC(W, detG0, y(p))), bound(p)),
  +A: B.PosQ,
  +B: B.PosQ,
  hA: B.PosQ.le(WalletSystem.archNorm(W, detG0), A),
  hProd: @L: List<&2, WalletSystem.Place(W)> -> B.PosQ.le(B.PosQ.prod(B.PosQ.map(~WalletSystem.Place(W), ~bound, L)), B)
) -> HeightLe<W, B.PosQ.mul(A, B), y>:
  heightLe_intro_lb(~W, detG0, A, B, y, bound, hA, +L => LocalBounds.of_fn(~W, ~y, ~bound, ~detG0, ~hLoc, L), hProd)

# --- `heightLe_nonneg` (Product-Formula Lower Bound: `HeightLe W C 1 ⇒ 1 ≼ C`) ---

def wallet_local_mul_one_le(
  ~W: WalletSystem,
  +H: WalletSystem.Coin(W),
  +p: WalletSystem.Place(W),
  +ep: B.PosQ,
  hLe: B.PosQ.le(WalletSystem.localNorm(W, p, WalletSystem.mulC(W, H, WalletSystem.oneC(W))), ep)
) -> B.PosQ.le(WalletSystem.localNorm(W, p, H), ep):
  +nH = WalletSystem.localNorm(W, p, H)
  +no = WalletSystem.localNorm(W, p, WalletSystem.oneC(W))
  +nHo = WalletSystem.localNorm(W, p, WalletSystem.mulC(W, H, WalletSystem.oneC(W)))
  e1 = B.PosQ.eq_sym(B.PosQ.mul(nH, B.PosQ.one()), nH, B.PosQ.mul_one_r(nH))
  e2 = PosQ.mul_congr(nH, nH, B.PosQ.one(), no, B.PosQ.eq_refl(nH), B.PosQ.eq_sym(no, B.PosQ.one(), WalletSystem.local_one(W, p)))
  e3 = B.PosQ.eq_sym(nHo, B.PosQ.mul(nH, no), WalletSystem.local_mul(W, p, H, WalletSystem.oneC(W)))
  eTot = B.PosQ.eq_trans(nH, B.PosQ.mul(nH, B.PosQ.one()), nHo, e1, B.PosQ.eq_trans(B.PosQ.mul(nH, B.PosQ.one()), B.PosQ.mul(nH, no), nHo, e2, e3))
  B.PosQ.le_trans(nH, nHo, ep, B.PosQ.le_of_eq(nH, nHo, eTot), hLe)

def LocalBounds.unit_prod_le(
  ~W: WalletSystem,
  +H: WalletSystem.Coin(W),
  -E: WalletSystem.Place(W) -> B.PosQ,
  +L: List<&2, WalletSystem.Place(W)>,
  +lb: LocalBounds(W, H, unitFamily(~W), E, L)
) -> B.PosQ.le(prodLocal(~W, H, L), LocalBounds.prod(W, H, unitFamily(~W), E, L, lb)):
  match L:
    case Nil{}:
      match lb:
        case LBNil{}:
          B.PosQ.le_refl(B.PosQ.one())
    case Con{p, ps}:
      match lb:
        case LBCons{yp, eqY, ep, _, hLe, rest}:
          hLe1 = B.Eq.subst(
            WalletSystem.Coin(W),
            c => B.PosQ.le(WalletSystem.localNorm(W, p, WalletSystem.mulC(W, H, c)), ep),
            yp,
            WalletSystem.oneC(W),
            eqY,
            hLe)
          hHead = wallet_local_mul_one_le(~W, H, p, ep, hLe1)
          hTail = LocalBounds.unit_prod_le(~W, H, E, ps, rest)
          B.PosQ.le_mul_le(
            WalletSystem.localNorm(W, p, H), ep,
            prodLocal(~W, H, ps), LocalBounds.prod(W, H, unitFamily(~W), E, ps, rest),
            hHead, hTail)

def heightLe_nonneg.step(
  ~W: WalletSystem,
  +H: WalletSystem.Coin(W),
  +A: B.PosQ,
  +C: B.PosQ,
  -E: WalletSystem.Place(W) -> B.PosQ,
  hA: B.PosQ.le(WalletSystem.archNorm(W, H), A),
  ex: B.PEx<&2, &2, LocalBounds(W, H, unitFamily(~W), E, WalletSystem.support(W, H)), lb => B.PosQ.le(B.PosQ.mul(A, LocalBounds.prod(W, H, unitFamily(~W), E, WalletSystem.support(W, H), lb)), C)>
) -> B.PosQ.le(B.PosQ.one(), C):
  match ex:
    case B.ExIntro{+lb, hB}:
      +L = WalletSystem.support(W, H)
      +nH = WalletSystem.archNorm(W, H)
      +pLoc = prodLocal(~W, H, L)
      +pE = LocalBounds.prod(W, H, unitFamily(~W), E, L, lb)
      hPF0 = WalletSystem.product_formula(W, H)
      eMap = Equal.sym(B.PosQ, pLoc, B.PosQ.prod(B.PosQ.map(~WalletSystem.Place(W), ~(p => WalletSystem.localNorm(W, p, H)), L)), prodLocal_eq(~W, H, L))
      hPF = B.Eq.subst(
        B.PosQ,
        t => B.PosQ.eq(B.PosQ.mul(nH, t), B.PosQ.one()),
        B.PosQ.prod(B.PosQ.map(~WalletSystem.Place(W), ~(p => WalletSystem.localNorm(W, p, H)), L)),
        pLoc,
        eMap,
        hPF0)
      hLocLe = LocalBounds.unit_prod_le(~W, H, E, L, lb)
      B.PosQ.le_trans(
        B.PosQ.one(),
        B.PosQ.mul(nH, pLoc),
        C,
        B.PosQ.le_of_eq(B.PosQ.one(), B.PosQ.mul(nH, pLoc), B.PosQ.eq_sym(B.PosQ.mul(nH, pLoc), B.PosQ.one(), hPF)),
        B.PosQ.le_trans(
          B.PosQ.mul(nH, pLoc),
          B.PosQ.mul(A, pE),
          C,
          B.PosQ.le_mul_le(nH, A, pLoc, pE, hA, hLocLe),
          hB))

def heightLe_nonneg(
  ~W: WalletSystem,
  +C: B.PosQ,
  h: HeightLe<W, C, unitFamily(~W)>
) -> B.PosQ.le(B.PosQ.one(), C):
  match h:
    case MkHeightLe{+H, +A, E, hA, hL}:
      heightLe_nonneg.step(~W, H, A, C, E, hA, hL(WalletSystem.support(W, H)))
