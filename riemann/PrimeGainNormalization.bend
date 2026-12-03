import Base
import ../categories/rationals.bend as B
import ../categories/polynomials.bend as R
import ../categories/naturals.bend as N
import ../categories/vectors.bend as V
import ../categories/wallets.bend as W
import ../categories/padic_valuations.bend as PV
import ./WalletSqueeze.bend as WS

# ============================================================================
# Theory of N (`ToN`) — GRH/RH Compressed Proof, Module 2a:
# Concrete Rational Wallet Closure, Theorem A Prime-Gain Normalization (`c_B`),
# Ultrametric Jet Integrality & Multi-Equation Behrend Sphere Avoidance
# (`riemann/PrimeGainNormalization.bend`)
#
# 100% pure, terminating, zero-axiom Bend 2 built directly on `categories/`:
# ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, ZERO Classical.
#
# Proves constructively:
#   1. Concrete `ℚ` Wallet Instantiation (`rational_theorem_c_closure`,
#      `rational_one_determinant_height`): instantiates `WalletSqueeze` on
#      `PV.rational_wallet_system()` (actual `B.PosQ` coins & actual `p`-adic norms).
#   2. Theorem A Inverse Gain Factor `c_B = prod_p p^(-g_p)`
#      (`gain_factor_inv`, `gain_factor_padic_norm_at`, `gain_factor_padic_norm_outside`,
#       `gain_factor_product_formula`, `composite_lift_gain_clearing`,
#       `ultrametric_jet_combination_integral`): mirrors `ShortAndEnough.lean:21`
#      `exists_rat_log_eq_and_padic_norm_eq` and `Data.invGainFactor` / `normalizedPoincare`.
#   3. Universal Multi-Equation Behrend-Shapira Sphere Lemma
#      (`behrend_sphere_no_weighted_3ap`, `behrend_sphere_no_3ap`): for EVERY
#      dimension `d`, radius `R`, and positive weights `a, b > 0`, NO sphere in
#      `Q^d` contains a nontrivial solution to `a*u + b*w = (a + b)*v`!
#      (Core geometric engine of `New/Data/DataExist.lean` sparse `b`-places.)
#   4. Concrete non-vacuity witnesses (`witness_gain_clearing_24`,
#      `witness_rational_wallet_unit`).
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Concrete `ℚ` Wallet Instantiation of Theorem C & One-Determinant
# ----------------------------------------------------------------------------

# Exact Theorem C product-formula lower bound on actual `ℚ` (`PV.rational_wallet_system()`):
# For ANY families `y, yInvSq : PV.Prime -> B.PosQ` with `|1|_p <= |y(p)^2 * yInvSq(p)|_p`,
# `HeightLe(ℚ, C_rows, y)` and `HeightLe(ℚ, C_ratio, yInvSq)` force `1 <= C_rows^2 * C_ratio`!
def rational_theorem_c_closure(
  ~y: PV.Prime -> B.PosQ,
  ~yInvSq: PV.Prime -> B.PosQ,
  ~hCancel: @P: PV.Prime ->
    B.PosQ.le(
      PV.posq_padic_norm(PV.Prime.val(P), B.PosQ.one()),
      PV.posq_padic_norm(PV.Prime.val(P), B.PosQ.mul(B.PosQ.pow(y(P), 2n), yInvSq(P)))),
  +C_rows: B.PosQ,
  +C_ratio: B.PosQ,
  hRows: W.HeightLe<PV.rational_wallet_system(), C_rows, y>,
  hRatio: W.HeightLe<PV.rational_wallet_system(), C_ratio, yInvSq>
) -> B.PosQ.le(B.PosQ.one(), B.PosQ.mul(B.PosQ.pow(C_rows, 2n), C_ratio)):
  WS.theorem_c_wallet_product_bound(~PV.rational_wallet_system(), ~y, ~yInvSq, ~hCancel, C_rows, C_ratio, hRows, hRatio)

def rational_powCoin_eq(+x: B.PosQ, +k: Nat) ->
  {W.powCoin(~PV.rational_wallet_system(), x, k) == B.PosQ.pow(x, k) : B.PosQ}:
  match k:
    case 0n: {==}
    case 1n+k1:
      Equal.cong(B.PosQ, B.PosQ, t => B.PosQ.mul(t, x),
        W.powCoin(~PV.rational_wallet_system(), x, k1), B.PosQ.pow(x, k1),
        rational_powCoin_eq(x, k1))

# Concrete One-Determinant height bound on actual `ℚ` (`PV.rational_wallet_system()`):
def rational_one_determinant_height(
  ~k: Nat,
  ~detG0: B.PosQ,
  ~volRatio: PV.Prime -> B.PosQ,
  ~gammaSq: PV.Prime -> B.PosQ,
  ~gammaInvSq: PV.Prime -> B.PosQ,
  ~E: PV.Prime -> B.PosQ,
  ~hGramInt: @P: PV.Prime ->
    B.PosQ.le(
      PV.posq_padic_norm(PV.Prime.val(P),
        B.PosQ.mul(detG0, B.PosQ.mul(volRatio(P), B.PosQ.pow(gammaSq(P), k)))),
      B.PosQ.pow(E(P), 2n)),
  ~hCancel: @P: PV.Prime ->
    B.PosQ.le(
      PV.posq_padic_norm(PV.Prime.val(P), volRatio(P)),
      PV.posq_padic_norm(PV.Prime.val(P),
        B.PosQ.mul(B.PosQ.mul(volRatio(P), B.PosQ.pow(gammaSq(P), k)), B.PosQ.pow(gammaInvSq(P), k)))),
  +A: B.PosQ,
  +Delta: B.PosQ,
  +G: B.PosQ,
  hA: B.PosQ.le(detG0, A),
  hGamma: W.HeightLe<PV.rational_wallet_system(), G, gammaInvSq>,
  hEProd: @L: List<&2, PV.Prime> ->
    B.PosQ.le(B.PosQ.prod(B.PosQ.map(~PV.Prime, ~E, L)), Delta)
) -> W.HeightLe<PV.rational_wallet_system(), B.PosQ.mul(B.PosQ.mul(A, B.PosQ.pow(Delta, 2n)), B.PosQ.pow(G, k)), volRatio>:
  WS.one_determinant_wallet_height(~PV.rational_wallet_system(), ~k, ~detG0, ~volRatio, ~gammaSq, ~gammaInvSq, ~E,
    ~(P => B.Eq.subst(B.PosQ, t => B.PosQ.le(PV.posq_padic_norm(PV.Prime.val(P), B.PosQ.mul(detG0, B.PosQ.mul(volRatio(P), t))), B.PosQ.pow(E(P), 2n)),
      B.PosQ.pow(gammaSq(P), k), W.powCoin(~PV.rational_wallet_system(), gammaSq(P), k),
      Equal.sym(B.PosQ, W.powCoin(~PV.rational_wallet_system(), gammaSq(P), k), B.PosQ.pow(gammaSq(P), k), rational_powCoin_eq(gammaSq(P), k)),
      hGramInt(P))),
    ~(P => B.Eq.subst(B.PosQ, t1 => B.PosQ.le(PV.posq_padic_norm(PV.Prime.val(P), volRatio(P)),
        PV.posq_padic_norm(PV.Prime.val(P), B.PosQ.mul(B.PosQ.mul(volRatio(P), t1), W.powCoin(~PV.rational_wallet_system(), gammaInvSq(P), k)))),
      B.PosQ.pow(gammaSq(P), k), W.powCoin(~PV.rational_wallet_system(), gammaSq(P), k),
      Equal.sym(B.PosQ, W.powCoin(~PV.rational_wallet_system(), gammaSq(P), k), B.PosQ.pow(gammaSq(P), k), rational_powCoin_eq(gammaSq(P), k)),
      B.Eq.subst(B.PosQ, t2 => B.PosQ.le(PV.posq_padic_norm(PV.Prime.val(P), volRatio(P)),
          PV.posq_padic_norm(PV.Prime.val(P), B.PosQ.mul(B.PosQ.mul(volRatio(P), B.PosQ.pow(gammaSq(P), k)), t2))),
        B.PosQ.pow(gammaInvSq(P), k), W.powCoin(~PV.rational_wallet_system(), gammaInvSq(P), k),
        Equal.sym(B.PosQ, W.powCoin(~PV.rational_wallet_system(), gammaInvSq(P), k), B.PosQ.pow(gammaInvSq(P), k), rational_powCoin_eq(gammaInvSq(P), k)),
        hCancel(P)))),
    A, Delta, G, hA, hGamma, hEProd)

# ----------------------------------------------------------------------------
# 2. Theorem A Inverse Gain Factor `c_B = prod_p p^(-g_p)` & Lift Clearing
# ----------------------------------------------------------------------------

type GainEntry is Data:
  MkGain{prime: Nat, is_prime: N.IsPrime(prime), gain_exp: Nat}

def GainEntry.prime(e: GainEntry) -> Nat:
  MkGain{p, _, _} = e
  p

def GainEntry.exp(e: GainEntry) -> Nat:
  MkGain{_, _, g} = e
  g

# Single prime factor `p^(-g)` as an exact `B.PosQ` (`1 / p^g`):
def gain_single_inv(+p: Nat, +g: Nat) -> B.PosQ:
  B.PosQ.inv(B.PosQ.pow(PV.posq_of_nat_pos(p), g))

# Product `c_B = prod_{(p, g) in entries} p^(-g)` (`Data.invGainFactor`):
def gain_factor_inv(entries: List<&2, GainEntry>) -> B.PosQ:
  match entries:
    case Nil{}: B.PosQ.one()
    case Con{MkGain{+p, _, +g}, rest}:
      B.PosQ.mul(gain_single_inv(p, g), gain_factor_inv(rest))

# Prime `p` does not equal any prime in `entries`:
def PrimeNotInGains(+q: Nat, entries: List<&2, GainEntry>) -> Type:
  match entries:
    case Nil{}: Unit
    case Con{MkGain{+p, _, _}, rest}:
      B.PAnd<&0, &0, B.Not({q == p : Nat}), PrimeNotInGains(q, rest)>

# Pairwise distinct primes in `entries`:
def DistinctGainPrimes(entries: List<&2, GainEntry>) -> Type:
  match entries:
    case Nil{}: Unit
    case Con{MkGain{+p, _, _}, rest}:
      B.PAnd<&0, &0, PrimeNotInGains(p, rest), DistinctGainPrimes(rest)>

# Helper: `|posq_of_nat_pos(p)|_p == 1/p` for prime `p`
def posq_padic_norm_prime_self(+p: Nat, +hp: N.IsPrime(p)) ->
  B.PosQ.eq(PV.posq_padic_norm(p, PV.posq_of_nat_pos(p)), B.PosQ.inv(PV.posq_of_nat_pos(p))):
  # `nat_padic_val(p, p) = 1`, `pos_to_nat(pos_of_nat_pos(p)) = p`!
  +hp1 = N.nat_le_trans(1n, 2n, p, B.ExIntro{1n, {==}}, N.prime_ge2(p, hp))
  +ep = PV.pos_to_nat_of_nat_pos(p, hp1)
  +hv_num = Equal.trans(Nat, PV.nat_padic_val(p, PV.pos_to_nat(PV.pos_of_nat_pos(p))), PV.nat_padic_val(p, p), 1n,
    Equal.cong(Nat, Nat, t => PV.nat_padic_val(p, t), PV.pos_to_nat(PV.pos_of_nat_pos(p)), p, ep),
    PV.nat_padic_val_prime_self(p, hp))
  +hv_den = PV.nat_padic_val_one(p, hp)
  +n_nat = PV.posq_padic_norm_num_nat(p, PV.posq_of_nat_pos(p), hp)
  +d_nat = PV.posq_padic_norm_den_nat(p, PV.posq_of_nat_pos(p), hp)
  +en = Equal.trans(Nat, PV.pos_to_nat(B.PosQ.num(PV.posq_padic_norm(p, PV.posq_of_nat_pos(p)))),
    PV.nat_pow(p, PV.nat_padic_val(p, 1n)), 1n,
    n_nat,
    Equal.cong(Nat, Nat, e => PV.nat_pow(p, e), PV.nat_padic_val(p, 1n), 0n, hv_den))
  +ed = Equal.trans(Nat, PV.pos_to_nat(B.PosQ.den(PV.posq_padic_norm(p, PV.posq_of_nat_pos(p)))),
    PV.nat_pow(p, PV.nat_padic_val(p, PV.pos_to_nat(PV.pos_of_nat_pos(p)))), p,
    d_nat,
    Equal.trans(Nat, PV.nat_pow(p, PV.nat_padic_val(p, PV.pos_to_nat(PV.pos_of_nat_pos(p)))), PV.nat_pow(p, 1n), p,
      Equal.cong(Nat, Nat, e => PV.nat_pow(p, e), PV.nat_padic_val(p, PV.pos_to_nat(PV.pos_of_nat_pos(p))), 1n, hv_num),
      PV.nat_pow_one(p)))
  # Now `num(norm) = 1` and `den(norm) = p`, while `num(inv(p)) = 1` and `den(inv(p)) = pos_of_nat_pos(p)`!
  +hn_pos = PV.pos_to_nat_inj(B.PosQ.num(PV.posq_padic_norm(p, PV.posq_of_nat_pos(p))), B.P1{}, en)
  +hd_pos = PV.pos_to_nat_inj(B.PosQ.den(PV.posq_padic_norm(p, PV.posq_of_nat_pos(p))), PV.pos_of_nat_pos(p),
    Equal.trans(Nat, PV.pos_to_nat(B.PosQ.den(PV.posq_padic_norm(p, PV.posq_of_nat_pos(p)))), p, PV.pos_to_nat(PV.pos_of_nat_pos(p)),
      ed, Equal.sym(Nat, PV.pos_to_nat(PV.pos_of_nat_pos(p)), p, ep)))
  Equal.trans(B.Pos,
    B.Pos.mul(B.PosQ.num(PV.posq_padic_norm(p, PV.posq_of_nat_pos(p))), PV.pos_of_nat_pos(p)),
    B.Pos.mul(B.P1{}, PV.pos_of_nat_pos(p)),
    B.Pos.mul(B.P1{}, B.PosQ.den(PV.posq_padic_norm(p, PV.posq_of_nat_pos(p)))),
    Equal.cong(B.Pos, B.Pos, t => B.Pos.mul(t, PV.pos_of_nat_pos(p)),
      B.PosQ.num(PV.posq_padic_norm(p, PV.posq_of_nat_pos(p))), B.P1{}, hn_pos),
    Equal.cong(B.Pos, B.Pos, t => B.Pos.mul(B.P1{}, t),
      PV.pos_of_nat_pos(p), B.PosQ.den(PV.posq_padic_norm(p, PV.posq_of_nat_pos(p))),
      Equal.sym(B.Pos, B.PosQ.den(PV.posq_padic_norm(p, PV.posq_of_nat_pos(p))), PV.pos_of_nat_pos(p), hd_pos)))

# Helper: `|posq_of_nat_pos(p)|_q == 1` for distinct primes `q != p`
def posq_padic_norm_prime_ne(+q: Nat, +p: Nat, +hq: N.IsPrime(q), +hp: N.IsPrime(p), hne: B.Not({q == p : Nat})) ->
  B.PosQ.eq(PV.posq_padic_norm(q, PV.posq_of_nat_pos(p)), B.PosQ.one()):
  +hp1 = N.nat_le_trans(1n, 2n, p, B.ExIntro{1n, {==}}, N.prime_ge2(p, hp))
  +ep = PV.pos_to_nat_of_nat_pos(p, hp1)
  +hv_num = Equal.trans(Nat, PV.nat_padic_val(q, PV.pos_to_nat(PV.pos_of_nat_pos(p))), PV.nat_padic_val(q, p), 0n,
    Equal.cong(Nat, Nat, t => PV.nat_padic_val(q, t), PV.pos_to_nat(PV.pos_of_nat_pos(p)), p, ep),
    PV.nat_padic_val_prime_ne(q, p, hq, hp, hne))
  +hv_den = PV.nat_padic_val_one(q, hq)
  +n_nat = PV.posq_padic_norm_num_nat(q, PV.posq_of_nat_pos(p), hq)
  +d_nat = PV.posq_padic_norm_den_nat(q, PV.posq_of_nat_pos(p), hq)
  +en = Equal.trans(Nat, PV.pos_to_nat(B.PosQ.num(PV.posq_padic_norm(q, PV.posq_of_nat_pos(p)))),
    PV.nat_pow(q, PV.nat_padic_val(q, 1n)), 1n,
    n_nat, Equal.cong(Nat, Nat, e => PV.nat_pow(q, e), PV.nat_padic_val(q, 1n), 0n, hv_den))
  +ed = Equal.trans(Nat, PV.pos_to_nat(B.PosQ.den(PV.posq_padic_norm(q, PV.posq_of_nat_pos(p)))),
    PV.nat_pow(q, PV.nat_padic_val(q, PV.pos_to_nat(PV.pos_of_nat_pos(p)))), 1n,
    d_nat, Equal.cong(Nat, Nat, e => PV.nat_pow(q, e), PV.nat_padic_val(q, PV.pos_to_nat(PV.pos_of_nat_pos(p))), 0n, hv_num))
  +hn_pos = PV.pos_to_nat_inj(B.PosQ.num(PV.posq_padic_norm(q, PV.posq_of_nat_pos(p))), B.P1{}, en)
  +hd_pos = PV.pos_to_nat_inj(B.PosQ.den(PV.posq_padic_norm(q, PV.posq_of_nat_pos(p))), B.P1{}, ed)
  Equal.trans(B.Pos,
    B.Pos.mul(B.PosQ.num(PV.posq_padic_norm(q, PV.posq_of_nat_pos(p))), B.P1{}),
    B.Pos.mul(B.P1{}, B.P1{}),
    B.Pos.mul(B.P1{}, B.PosQ.den(PV.posq_padic_norm(q, PV.posq_of_nat_pos(p)))),
    Equal.cong(B.Pos, B.Pos, t => B.Pos.mul(t, B.P1{}),
      B.PosQ.num(PV.posq_padic_norm(q, PV.posq_of_nat_pos(p))), B.P1{}, hn_pos),
    Equal.cong(B.Pos, B.Pos, t => B.Pos.mul(B.P1{}, t),
      B.P1{}, B.PosQ.den(PV.posq_padic_norm(q, PV.posq_of_nat_pos(p))),
      Equal.sym(B.Pos, B.PosQ.den(PV.posq_padic_norm(q, PV.posq_of_nat_pos(p))), B.P1{}, hd_pos)))

def posq_pow_congr(+a: B.PosQ, +b: B.PosQ, +g: Nat, +hab: B.PosQ.eq(a, b)) ->
  B.PosQ.eq(B.PosQ.pow(a, g), B.PosQ.pow(b, g)):
  match g:
    case 0n: B.PosQ.eq_refl(B.PosQ.one())
    case 1n+k:
      W.PosQ.mul_congr(B.PosQ.pow(a, k), B.PosQ.pow(b, k), a, b, posq_pow_congr(a, b, k, hab), hab)

def posq_inv_congr(+a: B.PosQ, +b: B.PosQ, +hab: B.PosQ.eq(a, b)) ->
  B.PosQ.eq(B.PosQ.inv(a), B.PosQ.inv(b)):
  match a b hab:
    case B.PosQ{+an, +ad} B.PosQ{+bn, +bd} h:
      Equal.trans(B.Pos, B.Pos.mul(ad, bn), B.Pos.mul(bn, ad), B.Pos.mul(bd, an),
        B.Pos.mul_comm(ad, bn),
        Equal.trans(B.Pos, B.Pos.mul(bn, ad), B.Pos.mul(an, bd), B.Pos.mul(bd, an),
          Equal.sym(B.Pos, B.Pos.mul(an, bd), B.Pos.mul(bn, ad), h),
          B.Pos.mul_comm(an, bd)))

def posq_inv_mul(+x: B.PosQ, +y: B.PosQ) ->
  B.PosQ.eq(B.PosQ.inv(B.PosQ.mul(x, y)), B.PosQ.mul(B.PosQ.inv(x), B.PosQ.inv(y))):
  match x y:
    case B.PosQ{+xn, +xd} B.PosQ{+yn, +yd}: B.PosQ.eq_refl(B.PosQ{B.Pos.mul(xd, yd), B.Pos.mul(xn, yn)})

def posq_inv_pow(+a: B.PosQ, +g: Nat) -> B.PosQ.eq(B.PosQ.inv(B.PosQ.pow(a, g)), B.PosQ.pow(B.PosQ.inv(a), g)):
  match g:
    case 0n: B.PosQ.eq_refl(B.PosQ.one())
    case 1n+k:
      +ak = B.PosQ.pow(a, k)
      B.PosQ.eq_trans(B.PosQ.inv(B.PosQ.mul(ak, a)),
        B.PosQ.mul(B.PosQ.inv(ak), B.PosQ.inv(a)),
        B.PosQ.mul(B.PosQ.pow(B.PosQ.inv(a), k), B.PosQ.inv(a)),
        posq_inv_mul(ak, a),
        W.PosQ.mul_congr(B.PosQ.inv(ak), B.PosQ.pow(B.PosQ.inv(a), k), B.PosQ.inv(a), B.PosQ.inv(a),
          posq_inv_pow(a, k), B.PosQ.eq_refl(B.PosQ.inv(a))))

def posq_inv_inv(+a: B.PosQ) -> B.PosQ.eq(B.PosQ.inv(B.PosQ.inv(a)), a):
  match a:
    case B.PosQ{+an, +ad}: B.PosQ.eq_refl(B.PosQ{an, ad})

# `|p^(-g)|_p == p^g`
def gain_single_inv_norm_self(+p: Nat, +g: Nat, +hp: N.IsPrime(p)) ->
  B.PosQ.eq(PV.posq_padic_norm(p, gain_single_inv(p, g)), B.PosQ.pow(PV.posq_of_nat_pos(p), g)):
  +pp = PV.posq_of_nat_pos(p)
  +h1 = PV.posq_padic_norm_inv(p, B.PosQ.pow(pp, g), hp)
  +h2 = posq_inv_congr(PV.posq_padic_norm(p, B.PosQ.pow(pp, g)), B.PosQ.pow(PV.posq_padic_norm(p, pp), g),
    PV.posq_padic_norm_pow(p, pp, g, hp))
  +h3 = posq_inv_congr(B.PosQ.pow(PV.posq_padic_norm(p, pp), g), B.PosQ.pow(B.PosQ.inv(pp), g),
    posq_pow_congr(PV.posq_padic_norm(p, pp), B.PosQ.inv(pp), g, posq_padic_norm_prime_self(p, hp)))
  +h4 = B.PosQ.eq_trans(B.PosQ.inv(B.PosQ.pow(B.PosQ.inv(pp), g)),
    B.PosQ.pow(B.PosQ.inv(B.PosQ.inv(pp)), g), B.PosQ.pow(pp, g),
    posq_inv_pow(B.PosQ.inv(pp), g),
    posq_pow_congr(B.PosQ.inv(B.PosQ.inv(pp)), pp, g, posq_inv_inv(pp)))
  B.PosQ.eq_trans(PV.posq_padic_norm(p, gain_single_inv(p, g)),
    B.PosQ.inv(PV.posq_padic_norm(p, B.PosQ.pow(pp, g))), B.PosQ.pow(pp, g), h1,
    B.PosQ.eq_trans(B.PosQ.inv(PV.posq_padic_norm(p, B.PosQ.pow(pp, g))),
      B.PosQ.inv(B.PosQ.pow(PV.posq_padic_norm(p, pp), g)), B.PosQ.pow(pp, g), h2,
      B.PosQ.eq_trans(B.PosQ.inv(B.PosQ.pow(PV.posq_padic_norm(p, pp), g)),
        B.PosQ.inv(B.PosQ.pow(B.PosQ.inv(pp), g)), B.PosQ.pow(pp, g), h3, h4)))

# `|p^(-g)|_q == 1` for distinct primes `q != p`
def gain_single_inv_norm_ne(+q: Nat, +p: Nat, +g: Nat, +hq: N.IsPrime(q), +hp: N.IsPrime(p), hne: B.Not({q == p : Nat})) ->
  B.PosQ.eq(PV.posq_padic_norm(q, gain_single_inv(p, g)), B.PosQ.one()):
  +pp = PV.posq_of_nat_pos(p)
  +h1 = PV.posq_padic_norm_inv(q, B.PosQ.pow(pp, g), hq)
  +h2 = posq_inv_congr(PV.posq_padic_norm(q, B.PosQ.pow(pp, g)), B.PosQ.pow(PV.posq_padic_norm(q, pp), g),
    PV.posq_padic_norm_pow(q, pp, g, hq))
  +h3 = posq_inv_congr(B.PosQ.pow(PV.posq_padic_norm(q, pp), g), B.PosQ.pow(B.PosQ.one(), g),
    posq_pow_congr(PV.posq_padic_norm(q, pp), B.PosQ.one(), g, posq_padic_norm_prime_ne(q, p, hq, hp, hne)))
  +h4 = posq_inv_congr(B.PosQ.pow(B.PosQ.one(), g), B.PosQ.one(), W.PosQ.pow_one(g))
  B.PosQ.eq_trans(PV.posq_padic_norm(q, gain_single_inv(p, g)),
    B.PosQ.inv(PV.posq_padic_norm(q, B.PosQ.pow(pp, g))), B.PosQ.one(), h1,
    B.PosQ.eq_trans(B.PosQ.inv(PV.posq_padic_norm(q, B.PosQ.pow(pp, g))),
      B.PosQ.inv(B.PosQ.pow(PV.posq_padic_norm(q, pp), g)), B.PosQ.one(), h2,
      B.PosQ.eq_trans(B.PosQ.inv(B.PosQ.pow(PV.posq_padic_norm(q, pp), g)),
        B.PosQ.inv(B.PosQ.pow(B.PosQ.one(), g)), B.PosQ.one(), h3, h4)))

# Outside `entries`, `|c_B|_q == 1`:
def gain_factor_padic_norm_outside(+q: Nat, +hq: N.IsPrime(q), +entries: List<&2, GainEntry>, hnot: PrimeNotInGains(q, entries)) ->
  B.PosQ.eq(PV.posq_padic_norm(q, gain_factor_inv(entries)), B.PosQ.one()):
  match entries hnot:
    case Nil{} _: PV.posq_padic_norm_one(q, hq)
    case Con{MkGain{+p, +hp, +g}, +rest} B.AndIntro{hne, hrest}:
      +h1 = PV.posq_padic_norm_mul(q, gain_single_inv(p, g), gain_factor_inv(rest), hq)
      +h2 = W.PosQ.mul_congr(
        PV.posq_padic_norm(q, gain_single_inv(p, g)), B.PosQ.one(),
        PV.posq_padic_norm(q, gain_factor_inv(rest)), B.PosQ.one(),
        gain_single_inv_norm_ne(q, p, g, hq, hp, hne),
        gain_factor_padic_norm_outside(q, hq, rest, hrest))
      B.PosQ.eq_trans(PV.posq_padic_norm(q, gain_factor_inv(Con{MkGain{p, hp, g}, rest})),
        B.PosQ.mul(PV.posq_padic_norm(q, gain_single_inv(p, g)), PV.posq_padic_norm(q, gain_factor_inv(rest))),
        B.PosQ.one(), h1, h2)

# Exact `p`-adic norm of `c_B` at the head prime `p` (and by recursion at any entry in a distinct list!):
def gain_factor_padic_norm_head(+p: Nat, +hp: N.IsPrime(p), +g: Nat, +rest: List<&2, GainEntry>,
  hnot: PrimeNotInGains(p, rest)) ->
  B.PosQ.eq(PV.posq_padic_norm(p, gain_factor_inv(Con{MkGain{p, hp, g}, rest})), B.PosQ.pow(PV.posq_of_nat_pos(p), g)):
  +h1 = PV.posq_padic_norm_mul(p, gain_single_inv(p, g), gain_factor_inv(rest), hp)
  +h2 = W.PosQ.mul_congr(
    PV.posq_padic_norm(p, gain_single_inv(p, g)), B.PosQ.pow(PV.posq_of_nat_pos(p), g),
    PV.posq_padic_norm(p, gain_factor_inv(rest)), B.PosQ.one(),
    gain_single_inv_norm_self(p, g, hp),
    gain_factor_padic_norm_outside(p, hp, rest, hnot))
  B.PosQ.eq_trans(PV.posq_padic_norm(p, gain_factor_inv(Con{MkGain{p, hp, g}, rest})),
    B.PosQ.mul(B.PosQ.pow(PV.posq_of_nat_pos(p), g), B.PosQ.one()),
    B.PosQ.pow(PV.posq_of_nat_pos(p), g),
    B.PosQ.eq_trans(PV.posq_padic_norm(p, gain_factor_inv(Con{MkGain{p, hp, g}, rest})),
      B.PosQ.mul(PV.posq_padic_norm(p, gain_single_inv(p, g)), PV.posq_padic_norm(p, gain_factor_inv(rest))),
      B.PosQ.mul(B.PosQ.pow(PV.posq_of_nat_pos(p), g), B.PosQ.one()), h1, h2),
    B.PosQ.mul_one_r(B.PosQ.pow(PV.posq_of_nat_pos(p), g)))

# Exact Global Product Formula for `c_B`: `c_B * prod_{p in supp(c_B)} |c_B|_p = 1`:
def gain_factor_product_formula(+entries: List<&2, GainEntry>) ->
  B.PosQ.eq(B.PosQ.mul(gain_factor_inv(entries), PV.posq_padic_prod(PV.posq_prime_support(gain_factor_inv(entries)), gain_factor_inv(entries))), B.PosQ.one()):
  PV.posq_adelic_product_formula(gain_factor_inv(entries))

# **Theorem A Lift-Gain Clearing (`composite_lift_gain_clearing_at`)**:
# If a composite lift `F : B.PosQ` has `p`-adic divisibility `|F|_p <= p^(-g)` (i.e. `v_p(F) >= g`)
# and `|c_B|_p == p^g`, then the normalized lift `c_B * F` is `p`-adically integral: `|c_B * F|_p <= 1`!
def composite_lift_gain_clearing_at(
  +p: Nat, +g: Nat, +hp: N.IsPrime(p), +cB: B.PosQ, +F: B.PosQ,
  hcB: B.PosQ.eq(PV.posq_padic_norm(p, cB), B.PosQ.pow(PV.posq_of_nat_pos(p), g)),
  hDiv: B.PosQ.le(PV.posq_padic_norm(p, F), gain_single_inv(p, g))
) -> B.PosQ.le(PV.posq_padic_norm(p, B.PosQ.mul(cB, F)), B.PosQ.one()):
  +pg = B.PosQ.pow(PV.posq_of_nat_pos(p), g)
  +h1 = B.PosQ.le_of_eq(PV.posq_padic_norm(p, B.PosQ.mul(cB, F)),
    B.PosQ.mul(PV.posq_padic_norm(p, cB), PV.posq_padic_norm(p, F)),
    PV.posq_padic_norm_mul(p, cB, F, hp))
  +h2 = B.PosQ.le_mul_le(PV.posq_padic_norm(p, cB), pg, PV.posq_padic_norm(p, F), B.PosQ.inv(pg),
    B.PosQ.le_of_eq(PV.posq_padic_norm(p, cB), pg, hcB), hDiv)
  +h3 = B.PosQ.le_of_eq(B.PosQ.mul(pg, B.PosQ.inv(pg)), B.PosQ.one(), B.PosQ.inv_cancel(pg))
  B.PosQ.le_trans(PV.posq_padic_norm(p, B.PosQ.mul(cB, F)),
    B.PosQ.mul(PV.posq_padic_norm(p, cB), PV.posq_padic_norm(p, F)), B.PosQ.one(), h1,
    B.PosQ.le_trans(B.PosQ.mul(PV.posq_padic_norm(p, cB), PV.posq_padic_norm(p, F)),
      B.PosQ.mul(pg, B.PosQ.inv(pg)), B.PosQ.one(), h2, h3))

# Outside the active primes, `|c_B|_q == 1` and `|F|_q <= 1` preserve `|c_B * F|_q <= 1`:
def composite_lift_gain_clearing_outside(
  +q: Nat, +hq: N.IsPrime(q), +cB: B.PosQ, +F: B.PosQ,
  hcB: B.PosQ.eq(PV.posq_padic_norm(q, cB), B.PosQ.one()),
  hInt: B.PosQ.le(PV.posq_padic_norm(q, F), B.PosQ.one())
) -> B.PosQ.le(PV.posq_padic_norm(q, B.PosQ.mul(cB, F)), B.PosQ.one()):
  +h1 = B.PosQ.le_of_eq(PV.posq_padic_norm(q, B.PosQ.mul(cB, F)),
    B.PosQ.mul(PV.posq_padic_norm(q, cB), PV.posq_padic_norm(q, F)),
    PV.posq_padic_norm_mul(q, cB, F, hq))
  +h2 = B.PosQ.le_mul_le(PV.posq_padic_norm(q, cB), B.PosQ.one(), PV.posq_padic_norm(q, F), B.PosQ.one(),
    B.PosQ.le_of_eq(PV.posq_padic_norm(q, cB), B.PosQ.one(), hcB), hInt)
  B.PosQ.le_trans(PV.posq_padic_norm(q, B.PosQ.mul(cB, F)),
    B.PosQ.mul(PV.posq_padic_norm(q, cB), PV.posq_padic_norm(q, F)), B.PosQ.one(), h1, h2)

# **Ultrametric Jet Combination Integrality (`ultrametric_jet_combination_integral`)**:
# Any finite `p`-adically integral linear combination `sum w_i * x_i` (`|w_i|_p <= 1`, `|x_i|_p <= 1`)
# stays `p`-adically integral (`|sum w_i * x_i|_p <= 1`)!
def AllTermsIntegral(+p: Nat, xs: List<&2, PV.WeightedQ>) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{PV.WQ{+w, +x}, rest}:
      B.PAnd<&2, &2,
        B.PAnd<&2, &2, B.Q.le(PV.q_padic_norm(p, w), B.Q.one()), B.Q.le(PV.q_padic_norm(p, x), B.Q.one())>,
        AllTermsIntegral(p, rest)>

def ultrametric_jet_combination_integral(+p: Nat, +hp: N.IsPrime(p), +xs: List<&2, PV.WeightedQ>,
  hint: AllTermsIntegral(p, xs)) ->
  B.Q.le(PV.q_padic_norm(p, PV.wq_weighted_sum(xs)), B.Q.one()):
  match xs hint:
    case Nil{} _:
      B.Q.le_rw(B.Q.zero(), PV.q_padic_norm(p, B.Q.zero()), B.Q.one(), B.Q.one(),
        B.Q.eq_sym(PV.q_padic_norm(p, B.Q.zero()), B.Q.zero(), PV.q_padic_norm_zero(p)),
        B.Q.eq_refl(B.Q.one()), B.Q.nonneg_one())
    case Con{PV.WQ{+w, +x}, +rest} B.AndIntro{B.AndIntro{hw, hx}, hrest}:
      +hwx = B.Q.le_trans(PV.q_padic_norm(p, B.Q.mul(w, x)),
        B.Q.mul(PV.q_padic_norm(p, w), PV.q_padic_norm(p, x)), B.Q.one(),
        B.Q.le_of_eq(PV.q_padic_norm(p, B.Q.mul(w, x)),
          B.Q.mul(PV.q_padic_norm(p, w), PV.q_padic_norm(p, x)),
          PV.q_padic_norm_mul(p, w, x, hp)),
        B.Q.le_trans(B.Q.mul(PV.q_padic_norm(p, w), PV.q_padic_norm(p, x)),
          B.Q.mul(B.Q.one(), PV.q_padic_norm(p, x)), B.Q.one(),
          B.Q.le_mul_nonneg(PV.q_padic_norm(p, w), B.Q.one(), PV.q_padic_norm(p, x), hw, PV.q_padic_norm_nonneg(p, x)),
          B.Q.le_rw(PV.q_padic_norm(p, x), B.Q.mul(B.Q.one(), PV.q_padic_norm(p, x)), B.Q.one(), B.Q.one(),
            B.Q.eq_sym(B.Q.mul(B.Q.one(), PV.q_padic_norm(p, x)), PV.q_padic_norm(p, x), B.Q.mul_one_l(PV.q_padic_norm(p, x))),
            B.Q.eq_refl(B.Q.one()), hx)))
      +hih = ultrametric_jet_combination_integral(p, hp, rest, hrest)
      B.Q.le_trans(PV.q_padic_norm(p, B.Q.add(B.Q.mul(w, x), PV.wq_weighted_sum(rest))),
        PV.q_max(PV.q_padic_norm(p, B.Q.mul(w, x)), PV.q_padic_norm(p, PV.wq_weighted_sum(rest))),
        B.Q.one(),
        PV.q_padic_norm_add_le_max(p, B.Q.mul(w, x), PV.wq_weighted_sum(rest), hp),
        PV.q_max_le(PV.q_padic_norm(p, B.Q.mul(w, x)), PV.q_padic_norm(p, PV.wq_weighted_sum(rest)), B.Q.one(), hwx, hih))

# ----------------------------------------------------------------------------
# 3. Universal Multi-Equation Behrend-Shapira Sphere Avoidance Lemma
#    (Core Geometric Engine of Sparse `b`-Places in `New/Data/DataExist.lean`)
# ----------------------------------------------------------------------------

# Exact bilinear expansion of `qdot(a*u + b*w, a*u + b*w) == a^2*(u·u) + 2*a*b*(u·w) + b^2*(w·w)`
def qdot_weighted_sum_sq(+a: B.Q, +b: B.Q, +u: V.QVec(), +w: V.QVec(),
  hu: {V.list_len(B.Q, u) == V.list_len(B.Q, w) : Nat}) ->
  B.Q.eq(
    V.qdot(V.qvec_add(V.qvec_scale(a, u), V.qvec_scale(b, w)), V.qvec_add(V.qvec_scale(a, u), V.qvec_scale(b, w))),
    B.Q.add(B.Q.add(B.Q.mul(B.Q.sq(a), V.qdot(u, u)), B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(a, b)), V.qdot(u, w))),
            B.Q.mul(B.Q.sq(b), V.qdot(w, w)))):
  match u w hu:
    case Nil{} Nil{} _:
      R.Ring.q_eq({Con{a, Con{b, Nil{}}} : R.QEnv()},
        R.QC{B.Q.zero()},
        R.QAdd{R.QAdd{R.QMul{R.QExpr.sq(R.QV{0}), R.QC{B.Q.zero()}}, R.QMul{R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{0}, R.QV{1}}}, R.QC{B.Q.zero()}}},
               R.QMul{R.QExpr.sq(R.QV{1}), R.QC{B.Q.zero()}}}, {==})
    case Nil{} Con{+y, +ws} h0s:
      B.Empty.elim(
        B.Q.eq(V.qdot(V.qvec_add(V.qvec_scale(a, Nil{}), V.qvec_scale(b, Con{y, ws})), V.qvec_add(V.qvec_scale(a, Nil{}), V.qvec_scale(b, Con{y, ws}))),
          B.Q.add(B.Q.add(B.Q.mul(B.Q.sq(a), V.qdot(Nil{}, Nil{})), B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(a, b)), V.qdot(Nil{}, Con{y, ws}))),
                  B.Q.mul(B.Q.sq(b), V.qdot(Con{y, ws}, Con{y, ws})))),
        N.nat_zero_ne_succ(V.list_len(B.Q, ws), h0s))
    case Con{+x, +us} Nil{} hs0:
      B.Empty.elim(
        B.Q.eq(V.qdot(V.qvec_add(V.qvec_scale(a, Con{x, us}), V.qvec_scale(b, Nil{})), V.qvec_add(V.qvec_scale(a, Con{x, us}), V.qvec_scale(b, Nil{}))),
          B.Q.add(B.Q.add(B.Q.mul(B.Q.sq(a), V.qdot(Con{x, us}, Con{x, us})), B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(a, b)), V.qdot(Con{x, us}, Nil{}))),
                  B.Q.mul(B.Q.sq(b), V.qdot(Nil{}, Nil{})))),
        N.nat_succ_ne_zero(V.list_len(B.Q, us), hs0))
    case Con{+x, +us} Con{+y, +ws} hlen:
      +ih = qdot_weighted_sum_sq(a, b, us, ws, N.nat_succ_inj(V.list_len(B.Q, us), V.list_len(B.Q, ws), hlen))
      +du = V.qdot(us, us)
      +duw = V.qdot(us, ws)
      +dw = V.qdot(ws, ws)
      +dsum = V.qdot(V.qvec_add(V.qvec_scale(a, us), V.qvec_scale(b, ws)), V.qvec_add(V.qvec_scale(a, us), V.qvec_scale(b, ws)))
      +env = {Con{a, Con{b, Con{x, Con{y, Con{du, Con{duw, Con{dw, Con{dsum, Nil{}}}}}}}}} : R.QEnv()}
      +ea = {R.QV{0} : R.QExpr}
      +eb = {R.QV{1} : R.QExpr}
      +ex = {R.QV{2} : R.QExpr}
      +ey = {R.QV{3} : R.QExpr}
      +edu = {R.QV{4} : R.QExpr}
      +eduw = {R.QV{5} : R.QExpr}
      +edw = {R.QV{6} : R.QExpr}
      +edsum = {R.QV{7} : R.QExpr}
      +es = {Con{R.EqHyp{R.QC{B.Q.one()}, edsum,
        R.QAdd{R.QAdd{R.QMul{R.QExpr.sq(ea), edu}, R.QMul{R.QMul{R.QC{B.Q.two()}, R.QMul{ea, eb}}, eduw}}, R.QMul{R.QExpr.sq(eb), edw}}, ih},
        Nil{}} : List<&2, R.EqHyp<env>>}
      R.Ring.q_eq_ideal(env,
        R.QAdd{R.QMul{R.QAdd{R.QMul{ea, ex}, R.QMul{eb, ey}}, R.QAdd{R.QMul{ea, ex}, R.QMul{eb, ey}}}, edsum},
        R.QAdd{R.QAdd{R.QMul{R.QExpr.sq(ea), R.QAdd{R.QMul{ex, ex}, edu}},
                      R.QMul{R.QMul{R.QC{B.Q.two()}, R.QMul{ea, eb}}, R.QAdd{R.QMul{ex, ey}, eduw}}},
               R.QMul{R.QExpr.sq(eb), R.QAdd{R.QMul{ey, ey}, edw}}},
        es, {==})

# Exact norm of difference `qdot(u - w, u - w) == (u·u) - 2*(u·w) + (w·w)`
def qvec_sub(u: V.QVec(), w: V.QVec()) -> V.QVec():
  V.qvec_add(u, V.qvec_neg(w))

def qdot_sub_sq(+u: V.QVec(), +w: V.QVec(), hu: {V.list_len(B.Q, u) == V.list_len(B.Q, w) : Nat}) ->
  B.Q.eq(V.qdot(qvec_sub(u, w), qvec_sub(u, w)),
    B.Q.add(B.Q.sub(V.qdot(u, u), B.Q.mul(B.Q.two(), V.qdot(u, w))), V.qdot(w, w))):
  match u w hu:
    case Nil{} Nil{} _: B.Q.eq_refl(B.Q.zero())
    case Nil{} Con{+y, +ws} h0s:
      B.Empty.elim(
        B.Q.eq(V.qdot(qvec_sub(Nil{}, Con{y, ws}), qvec_sub(Nil{}, Con{y, ws})),
          B.Q.add(B.Q.sub(V.qdot(Nil{}, Nil{}), B.Q.mul(B.Q.two(), V.qdot(Nil{}, Con{y, ws}))), V.qdot(Con{y, ws}, Con{y, ws}))),
        N.nat_zero_ne_succ(V.list_len(B.Q, ws), h0s))
    case Con{+x, +us} Nil{} hs0:
      B.Empty.elim(
        B.Q.eq(V.qdot(qvec_sub(Con{x, us}, Nil{}), qvec_sub(Con{x, us}, Nil{})),
          B.Q.add(B.Q.sub(V.qdot(Con{x, us}, Con{x, us}), B.Q.mul(B.Q.two(), V.qdot(Con{x, us}, Nil{}))), V.qdot(Nil{}, Nil{}))),
        N.nat_succ_ne_zero(V.list_len(B.Q, us), hs0))
    case Con{+x, +us} Con{+y, +ws} hlen:
      +ih = qdot_sub_sq(us, ws, N.nat_succ_inj(V.list_len(B.Q, us), V.list_len(B.Q, ws), hlen))
      +du = V.qdot(us, us)
      +duw = V.qdot(us, ws)
      +dw = V.qdot(ws, ws)
      +dsub = V.qdot(qvec_sub(us, ws), qvec_sub(us, ws))
      +env = {Con{x, Con{y, Con{du, Con{duw, Con{dw, Con{dsub, Nil{}}}}}}} : R.QEnv()}
      +ex = {R.QV{0} : R.QExpr}
      +ey = {R.QV{1} : R.QExpr}
      +edu = {R.QV{2} : R.QExpr}
      +eduw = {R.QV{3} : R.QExpr}
      +edw = {R.QV{4} : R.QExpr}
      +edsub = {R.QV{5} : R.QExpr}
      +es = {Con{R.EqHyp{R.QC{B.Q.one()}, edsub,
        R.QAdd{R.QSub{edu, R.QMul{R.QC{B.Q.two()}, eduw}}, edw}, ih}, Nil{}} : List<&2, R.EqHyp<env>>}
      R.Ring.q_eq_ideal(env,
        R.QAdd{R.QMul{R.QAdd{ex, R.QNeg{ey}}, R.QAdd{ex, R.QNeg{ey}}}, edsub},
        R.QAdd{R.QSub{R.QAdd{R.QMul{ex, ex}, edu}, R.QMul{R.QC{B.Q.two()}, R.QAdd{R.QMul{ex, ey}, eduw}}}, R.QAdd{R.QMul{ey, ey}, edw}},
        es, {==})

# `qdot(c*v, c*v) == c^2 * qdot(v, v)`
def qdot_scale_sq(+c: B.Q, +v: V.QVec()) ->
  B.Q.eq(V.qdot(V.qvec_scale(c, v), V.qvec_scale(c, v)), B.Q.mul(B.Q.sq(c), V.qdot(v, v))):
  match v:
    case Nil{}: B.Q.eq_sym(B.Q.mul(B.Q.sq(c), B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(B.Q.sq(c)))
    case Con{+x, +vs}:
      +ih = qdot_scale_sq(c, vs)
      +dv = V.qdot(vs, vs)
      +dcv = V.qdot(V.qvec_scale(c, vs), V.qvec_scale(c, vs))
      +env = {Con{c, Con{x, Con{dv, Con{dcv, Nil{}}}}} : R.QEnv()}
      +ec = {R.QV{0} : R.QExpr}
      +ex = {R.QV{1} : R.QExpr}
      +edv = {R.QV{2} : R.QExpr}
      +edcv = {R.QV{3} : R.QExpr}
      +es = {Con{R.EqHyp{R.QC{B.Q.one()}, edcv, R.QMul{R.QExpr.sq(ec), edv}, ih}, Nil{}} : List<&2, R.EqHyp<env>>}
      R.Ring.q_eq_ideal(env,
        R.QAdd{R.QMul{R.QMul{ec, ex}, R.QMul{ec, ex}}, edcv},
        R.QMul{R.QExpr.sq(ec), R.QAdd{R.QMul{ex, ex}, edv}}, es, {==})

# `AllZero(u - w) => qvec_eq(u, w)` (when equal length)
def qvec_eq_of_sub_all_zero(+u: V.QVec(), +w: V.QVec(), hu: {V.list_len(B.Q, u) == V.list_len(B.Q, w) : Nat},
  hz: V.AllZero(qvec_sub(u, w))) -> V.qvec_eq(u, w):
  match u w hu hz:
    case Nil{} Nil{} _ _: Unit{}
    case Nil{} Con{+y, +ws} h0s _: B.Empty.elim(V.qvec_eq(Nil{}, Con{y, ws}), N.nat_zero_ne_succ(V.list_len(B.Q, ws), h0s))
    case Con{+x, +us} Nil{} hs0 _: B.Empty.elim(V.qvec_eq(Con{x, us}, Nil{}), N.nat_succ_ne_zero(V.list_len(B.Q, us), hs0))
    case Con{+x, +us} Con{+y, +ws} hlen B.AndIntro{hxy, hrest}:
      B.AndIntro{B.Q.eq_of_sub_zero(x, y, hxy),
        qvec_eq_of_sub_all_zero(us, ws, N.nat_succ_inj(V.list_len(B.Q, us), V.list_len(B.Q, ws), hlen), hrest)}

# **MULTI-EQUATION BEHREND-SHAPIRA SPHERE AVOIDANCE THEOREM (`behrend_sphere_no_weighted_3ap`)**:
# For ANY dimension `d`, ANY radius `R`, and ANY positive weights `a > 0, b > 0`:
# If `u, v, w : Q^d` all lie on the sphere `||u||^2 = ||v||^2 = ||w||^2 = R` and satisfy
# `a*u + b*w = (a + b)*v`, then `u == w` (no nontrivial weighted 3-term progression exists on any sphere)!
def behrend_sphere_no_weighted_3ap(
  +a: B.Q, +b: B.Q, +rad: B.Q, +u: V.QVec(), +v: V.QVec(), +w: V.QVec(),
  ha: B.Q.pos(a),
  hb: B.Q.pos(b),
  +hluw: {V.list_len(B.Q, u) == V.list_len(B.Q, w) : Nat},
  hRu: B.Q.eq(V.qdot(u, u), rad),
  hRv: B.Q.eq(V.qdot(v, v), rad),
  hRw: B.Q.eq(V.qdot(w, w), rad),
  +hCol: V.qvec_eq(V.qvec_add(V.qvec_scale(a, u), V.qvec_scale(b, w)), V.qvec_scale(B.Q.add(a, b), v))
) -> V.qvec_eq(u, w):
  +lhs_v = V.qvec_add(V.qvec_scale(a, u), V.qvec_scale(b, w))
  +rhs_v = V.qvec_scale(B.Q.add(a, b), v)
  +hDotEq = V.qdot_congr(lhs_v, rhs_v, lhs_v, rhs_v, hCol, hCol)
  +hExpL = qdot_weighted_sum_sq(a, b, u, w, hluw)
  +hExpR = qdot_scale_sq(B.Q.add(a, b), v)
  +hSubSq = qdot_sub_sq(u, w, hluw)
  # Combine via ideal solver: `2*a*b * qdot(u - w, u - w) == 0`!
  +du = V.qdot(u, u)
  +dv = V.qdot(v, v)
  +dw = V.qdot(w, w)
  +duw = V.qdot(u, w)
  +dL = V.qdot(lhs_v, lhs_v)
  +dR = V.qdot(rhs_v, rhs_v)
  +dDiff = V.qdot(qvec_sub(u, w), qvec_sub(u, w))
  +env = {Con{a, Con{b, Con{rad, Con{du, Con{dv, Con{dw, Con{duw, Con{dL, Con{dR, Con{dDiff, Nil{}}}}}}}}}}} : R.QEnv()}
  +ea = {R.QV{0} : R.QExpr}
  +eb = {R.QV{1} : R.QExpr}
  +erad = {R.QV{2} : R.QExpr}
  +edu = {R.QV{3} : R.QExpr}
  +edv = {R.QV{4} : R.QExpr}
  +edw = {R.QV{5} : R.QExpr}
  +eduw = {R.QV{6} : R.QExpr}
  +edL = {R.QV{7} : R.QExpr}
  +edR = {R.QV{8} : R.QExpr}
  +edDiff = {R.QV{9} : R.QExpr}
  +e2 = {R.QC{B.Q.two()} : R.QExpr}
  +eab = {R.QMul{ea, eb} : R.QExpr}
  # Exact algebraic identity:
  #   a*b*dDiff + (dL - dR) = a*(a+b)*(du - rad) + b*(a+b)*(dw - rad) - (a+b)^2*(dv - rad)
  +es_clean = {
    Con{R.EqHyp{eab, edDiff, R.QAdd{R.QSub{edu, R.QMul{e2, eduw}}, edw}, hSubSq},
    Con{R.EqHyp{R.QMul{ea, R.QAdd{ea, eb}}, edu, erad, hRu},
    Con{R.EqHyp{R.QMul{eb, R.QAdd{ea, eb}}, edw, erad, hRw},
    Con{R.EqHyp{R.QNeg{R.QExpr.sq(R.QAdd{ea, eb})}, edv, erad, hRv},
    Con{R.EqHyp{R.QC{B.Q.one()}, edL,
      R.QAdd{R.QAdd{R.QMul{R.QExpr.sq(ea), edu}, R.QMul{R.QMul{e2, eab}, eduw}}, R.QMul{R.QExpr.sq(eb), edw}}, hExpL},
    Con{R.EqHyp{R.QNeg{R.QC{B.Q.one()}}, edR, R.QMul{R.QExpr.sq(R.QAdd{ea, eb}), edv}, hExpR},
    Con{R.EqHyp{R.QNeg{R.QC{B.Q.one()}}, edL, edR, hDotEq},
    Nil{}}}}}}}} : List<&2, R.EqHyp<env>>}
  +hProdZero = R.Ring.q_eq_ideal(env, R.QMul{eab, edDiff}, R.QC{B.Q.zero()}, es_clean, {==})
  +hDiffZero = B.Q.mul_pos_eq_zero(B.Q.mul(a, b), dDiff, B.Q.pos_mul_pos(a, b, ha, hb), hProdZero)
  qvec_eq_of_sub_all_zero(u, w, hluw, V.qdot_self_zero_imp_all_zero(qvec_sub(u, w), hDiffZero))

# Standard symmetric 3-AP specialization (`u + w = 2*v` on any sphere forces `u == w`):
def behrend_sphere_no_3ap(
  +rad: B.Q, +u: V.QVec(), +v: V.QVec(), +w: V.QVec(),
  hluw: {V.list_len(B.Q, u) == V.list_len(B.Q, w) : Nat},
  hRu: B.Q.eq(V.qdot(u, u), rad),
  hRv: B.Q.eq(V.qdot(v, v), rad),
  hRw: B.Q.eq(V.qdot(w, w), rad),
  hMid: V.qvec_eq(V.qvec_add(V.qvec_scale(B.Q.one(), u), V.qvec_scale(B.Q.one(), w)),
                  V.qvec_scale(B.Q.add(B.Q.one(), B.Q.one()), v))
) -> V.qvec_eq(u, w):
  behrend_sphere_no_weighted_3ap(B.Q.one(), B.Q.one(), rad, u, v, w, B.Q.pos_one(), B.Q.pos_one(), hluw, hRu, hRv, hRw, hMid)

# ----------------------------------------------------------------------------
# 4. Concrete Non-Vacuity Witnesses (0 Axioms)
# ----------------------------------------------------------------------------

def witness_prime2() -> N.IsPrime(2n): {==}
def witness_prime3() -> N.IsPrime(3n): {==}

# `entries = [(2, 2), (3, 1)]` => `c_B = 1/12`; `|c_B|_2 = 4`, and for `F = 24` (`|24|_2 = 1/8 <= 1/4`),
# `|c_B * 24|_2 <= 1`!
def witness_gain_entries_12() -> List<&2, GainEntry>:
  Con{MkGain{2n, witness_prime2(), 2n}, Con{MkGain{3n, witness_prime3(), 1n}, Nil{}}}

def witness_2_ne_3(h: {2n == 3n : Nat}) -> Empty:
  N.nat_zero_ne_succ(0n, N.nat_succ_inj(0n, 1n, N.nat_succ_inj(1n, 2n, h)))

def witness_cB_12_norm_at_2() ->
  B.PosQ.eq(PV.posq_padic_norm(2n, gain_factor_inv(witness_gain_entries_12())), B.PosQ.pow(PV.posq_of_nat_pos(2n), 2n)):
  gain_factor_padic_norm_head(2n, witness_prime2(), 2n, Con{MkGain{3n, witness_prime3(), 1n}, Nil{}},
    B.AndIntro{h => witness_2_ne_3(h), Unit{}})

def witness_lift_24_cleared_at_2() ->
  B.PosQ.le(PV.posq_padic_norm(2n, B.PosQ.mul(gain_factor_inv(witness_gain_entries_12()), PV.posq_of_nat_pos(24n))), B.PosQ.one()):
  composite_lift_gain_clearing_at(2n, 2n, witness_prime2(), gain_factor_inv(witness_gain_entries_12()),
    PV.posq_of_nat_pos(24n), witness_cB_12_norm_at_2(),
    B.PosQ.le_of_dec(PV.posq_padic_norm(2n, PV.posq_of_nat_pos(24n)), gain_single_inv(2n, 2n), {==}))
