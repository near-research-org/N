import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./naturals.bend as N
import ./wallets.bend as W

# ============================================================================
# Theory of N (`ToN`) — Exact p-Adic Valuations, Ultrametric Norm, Adelic
# Product Formula & Tested Clearing Denominators (`categories/padic_valuations.bend`)
#
# Built directly on `rationals.bend`, `polynomials.bend`, `naturals.bend`,
# and `wallets.bend` in 100% pure, terminating, constructive Bend 2
# (completely postulate-free, total, and decidably verified).
#
# Sections:
#   0. Arithmetic bridges (`Nat` <-> `Pos` <-> `BNat` <-> `Z` <-> `PosQ`),
#      `nat_pow`, `nat_min`, `q_max`, `q_pow`, and `W.powPosQ` exact laws.
#   1. Exact `p`-adic valuation on positive naturals (`nat_padic_val`,
#      `nat_padic_decomp`, `nat_padic_val_unique`, `nat_padic_val_one`,
#      `nat_padic_val_prime_self`, `nat_padic_val_prime_ne`,
#      `nat_padic_val_mul`, `nat_padic_val_pow`, `nat_padic_pow_div_iff`,
#      `nat_padic_val_add_ge_min`, `nat_padic_val_diff_ge_min`).
#   2. Exact `p`-adic valuation and rational `p`-adic norm on `B.PosQ` & `B.Q`
#      (`posq_padic_val`, `posq_padic_norm`, `q_padic_norm`, congruence,
#      multiplicativity, inversion, negation, powers, ultrametric triangle
#      inequality `q_padic_norm_add_le_max`, finite sum bound
#      `q_padic_norm_sum_le_max`, and `ultrametric_averaging`).
#   3. Bridge to `categories/wallets.bend`: full rational adelic product
#      formula (`posq_prime_support`, `posq_to_factor_entries`,
#      `posq_adelic_product_formula`, `rational_wallet_system`) and exact
#      tested clearing denominator (`tested_clearing_multiplier`,
#      `tested_clearing_multiplier_exact`).
#   4. Concrete non-vacuity checks (`v_2(12) = 2`, `|3/4|_2 = 4`,
#      `|3/4|_3 = 1/3`, product formula witness for `12/35`, clearing check).
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Arithmetic Bridges (`Nat`, `Pos`, `BNat`, `Z`, `PosQ`, `Q`) & Powers
# ----------------------------------------------------------------------------

def nat_mul_pos(+a: Nat, +b: Nat, ha: N.NatLe(1n, a), hb: N.NatLe(1n, b)) -> N.NatLe(1n, N.nat_mul(a, b)):
  match ha hb:
    case B.ExIntro{+da, hda} B.ExIntro{+db, hdb}:
      +h = Equal.trans(Nat, 1n+Nat.add(db, N.nat_mul(da, 1n+db)), N.nat_mul(1n+da, 1n+db), N.nat_mul(a, b),
        {==},
        Equal.trans(Nat, N.nat_mul(1n+da, 1n+db), N.nat_mul(a, 1n+db), N.nat_mul(a, b),
          Equal.cong(Nat, Nat, t => N.nat_mul(t, 1n+db), 1n+da, a, hda),
          Equal.cong(Nat, Nat, t => N.nat_mul(a, t), 1n+db, b, hdb)))
      B.ExIntro{Nat.add(db, N.nat_mul(da, 1n+db)), h}

def nat_add_pos_l(+a: Nat, +b: Nat, ha: N.NatLe(1n, a)) -> N.NatLe(1n, Nat.add(a, b)):
  match ha:
    case B.ExIntro{+da, hda}:
      B.ExIntro{Nat.add(da, b),
        Equal.trans(Nat, 1n+Nat.add(da, b), Nat.add(1n+da, b), Nat.add(a, b),
          {==}, Equal.cong(Nat, Nat, t => Nat.add(t, b), 1n+da, a, hda))}

def nat_mul_cancel_pos(+k: Nat, +a: Nat, +b: Nat, hk: N.NatLe(1n, k), h: {N.nat_mul(k, a) == N.nat_mul(k, b) : Nat}) -> {a == b : Nat}:
  match hk:
    case B.ExIntro{+dk, +hdk}:
      N.nat_mul_cancel_l(dk, a, b,
        Equal.trans(Nat, N.nat_mul(1n+dk, a), N.nat_mul(k, a), N.nat_mul(1n+dk, b),
          Equal.cong(Nat, Nat, t => N.nat_mul(t, a), 1n+dk, k, hdk),
          Equal.trans(Nat, N.nat_mul(k, a), N.nat_mul(k, b), N.nat_mul(1n+dk, b),
            h, Equal.cong(Nat, Nat, t => N.nat_mul(t, b), k, 1n+dk, Equal.sym(Nat, 1n+dk, k, hdk)))))

def nat_mul_pos_factor_r(+a: Nat, +b: Nat, hpos: N.NatLe(1n, N.nat_mul(a, b))) -> N.NatLe(1n, b):
  match b hpos:
    case 0n B.ExIntro{+d, hd}:
      B.Empty.elim(N.NatLe(1n, 0n),
        N.nat_succ_ne_zero(d, Equal.trans(Nat, 1n+d, N.nat_mul(a, 0n), 0n, hd, N.nat_mul_zero_r(a))))
    case 1n+b1 _: B.ExIntro{b1, {==}}

def nat_mul_pos_factor_l(+a: Nat, +b: Nat, hpos: N.NatLe(1n, N.nat_mul(a, b))) -> N.NatLe(1n, a):
  nat_mul_pos_factor_r(b, a,
    B.Eq.subst(Nat, t => N.NatLe(1n, t), N.nat_mul(a, b), N.nat_mul(b, a), N.nat_mul_comm(a, b), hpos))

def nat_le_of_ge2(+n: Nat, h: N.NatLe(2n, n)) -> N.NatLe(1n, n):
  match h:
    case B.ExIntro{+d, hd}: B.ExIntro{1n+d, hd}

def nat_succ_pred(+n: Nat, hpos: N.NatLe(1n, n)) -> {1n+N.nat_pred(n) == n : Nat}:
  match n hpos:
    case 0n B.ExIntro{+d, hd}: B.Empty.elim({1n == 0n : Nat}, N.nat_succ_ne_zero(d, hd))
    case 1n+n1 _: {==}

def nat_mul4(+a: Nat, +b: Nat, +c: Nat, +d: Nat) ->
  {N.nat_mul(N.nat_mul(a, b), N.nat_mul(c, d)) == N.nat_mul(N.nat_mul(a, c), N.nat_mul(b, d)) : Nat}:
  Equal.trans(Nat, N.nat_mul(N.nat_mul(a, b), N.nat_mul(c, d)), N.nat_mul(a, N.nat_mul(b, N.nat_mul(c, d))),
    N.nat_mul(N.nat_mul(a, c), N.nat_mul(b, d)),
    N.nat_mul_assoc(a, b, N.nat_mul(c, d)),
    Equal.trans(Nat, N.nat_mul(a, N.nat_mul(b, N.nat_mul(c, d))), N.nat_mul(a, N.nat_mul(c, N.nat_mul(b, d))),
      N.nat_mul(N.nat_mul(a, c), N.nat_mul(b, d)),
      Equal.cong(Nat, Nat, t => N.nat_mul(a, t), N.nat_mul(b, N.nat_mul(c, d)), N.nat_mul(c, N.nat_mul(b, d)),
        Equal.trans(Nat, N.nat_mul(b, N.nat_mul(c, d)), N.nat_mul(N.nat_mul(b, c), d), N.nat_mul(c, N.nat_mul(b, d)),
          Equal.sym(Nat, N.nat_mul(N.nat_mul(b, c), d), N.nat_mul(b, N.nat_mul(c, d)), N.nat_mul_assoc(b, c, d)),
          Equal.trans(Nat, N.nat_mul(N.nat_mul(b, c), d), N.nat_mul(N.nat_mul(c, b), d), N.nat_mul(c, N.nat_mul(b, d)),
            Equal.cong(Nat, Nat, t => N.nat_mul(t, d), N.nat_mul(b, c), N.nat_mul(c, b), N.nat_mul_comm(b, c)),
            N.nat_mul_assoc(c, b, d)))),
      Equal.sym(Nat, N.nat_mul(N.nat_mul(a, c), N.nat_mul(b, d)), N.nat_mul(a, N.nat_mul(c, N.nat_mul(b, d))),
        N.nat_mul_assoc(a, c, N.nat_mul(b, d)))))

def nat_add4(+a: Nat, +b: Nat, +c: Nat, +d: Nat) ->
  {Nat.add(Nat.add(a, b), Nat.add(c, d)) == Nat.add(Nat.add(a, c), Nat.add(b, d)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.add(c, d)), Nat.add(a, Nat.add(b, Nat.add(c, d))),
    Nat.add(Nat.add(a, c), Nat.add(b, d)),
    N.nat_add_assoc(a, b, Nat.add(c, d)),
    Equal.trans(Nat, Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(a, Nat.add(c, Nat.add(b, d))),
      Nat.add(Nat.add(a, c), Nat.add(b, d)),
      Equal.cong(Nat, Nat, t => Nat.add(a, t), Nat.add(b, Nat.add(c, d)), Nat.add(c, Nat.add(b, d)),
        Equal.trans(Nat, Nat.add(b, Nat.add(c, d)), Nat.add(Nat.add(b, c), d), Nat.add(c, Nat.add(b, d)),
          Equal.sym(Nat, Nat.add(Nat.add(b, c), d), Nat.add(b, Nat.add(c, d)), N.nat_add_assoc(b, c, d)),
          Equal.trans(Nat, Nat.add(Nat.add(b, c), d), Nat.add(Nat.add(c, b), d), Nat.add(c, Nat.add(b, d)),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), Nat.add(b, c), Nat.add(c, b), N.nat_add_comm(b, c)),
            N.nat_add_assoc(c, b, d)))),
      Equal.sym(Nat, Nat.add(Nat.add(a, c), Nat.add(b, d)), Nat.add(a, Nat.add(c, Nat.add(b, d))),
        N.nat_add_assoc(a, c, Nat.add(b, d)))))

def nat_le_add_le(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: N.NatLe(a, b), h2: N.NatLe(c, d)) ->
  N.NatLe(Nat.add(a, c), Nat.add(b, d)):
  match h1 h2:
    case B.ExIntro{+k1, e1} B.ExIntro{+k2, e2}:
      B.ExIntro{Nat.add(k1, k2),
        Equal.trans(Nat, Nat.add(Nat.add(a, c), Nat.add(k1, k2)), Nat.add(Nat.add(a, k1), Nat.add(c, k2)), Nat.add(b, d),
          nat_add4(a, c, k1, k2),
          Equal.trans(Nat, Nat.add(Nat.add(a, k1), Nat.add(c, k2)), Nat.add(b, Nat.add(c, k2)), Nat.add(b, d),
            Equal.cong(Nat, Nat, t => Nat.add(t, Nat.add(c, k2)), Nat.add(a, k1), b, e1),
            Equal.cong(Nat, Nat, t => Nat.add(b, t), Nat.add(c, k2), d, e2)))}

def nat_le_add_cancel_l(+k: Nat, +a: Nat, +b: Nat, h: N.NatLe(Nat.add(k, a), Nat.add(k, b))) -> N.NatLe(a, b):
  match h:
    case B.ExIntro{+d, hd}:
      B.ExIntro{d, N.nat_add_cancel_l(k, Nat.add(a, d), b,
        Equal.trans(Nat, Nat.add(k, Nat.add(a, d)), Nat.add(Nat.add(k, a), d), Nat.add(k, b),
          Equal.sym(Nat, Nat.add(Nat.add(k, a), d), Nat.add(k, Nat.add(a, d)), N.nat_add_assoc(k, a, d)), hd))}

def nat_le_add_cancel_r(+k: Nat, +a: Nat, +b: Nat, h: N.NatLe(Nat.add(a, k), Nat.add(b, k))) -> N.NatLe(a, b):
  nat_le_add_cancel_l(k, a, b,
    B.Eq.subst(Nat, t => N.NatLe(t, Nat.add(k, b)), Nat.add(a, k), Nat.add(k, a), N.nat_add_comm(a, k),
      B.Eq.subst(Nat, t => N.NatLe(Nat.add(a, k), t), Nat.add(b, k), Nat.add(k, b), N.nat_add_comm(b, k), h)))

def nat_le_mul_l(+k: Nat, +a: Nat, +b: Nat, h: N.NatLe(a, b)) -> N.NatLe(N.nat_mul(k, a), N.nat_mul(k, b)):
  match h:
    case B.ExIntro{+d, hd}:
      B.ExIntro{N.nat_mul(k, d),
        Equal.trans(Nat, Nat.add(N.nat_mul(k, a), N.nat_mul(k, d)), N.nat_mul(k, Nat.add(a, d)), N.nat_mul(k, b),
          Equal.sym(Nat, N.nat_mul(k, Nat.add(a, d)), Nat.add(N.nat_mul(k, a), N.nat_mul(k, d)), N.nat_mul_add_l(k, a, d)),
          Equal.cong(Nat, Nat, t => N.nat_mul(k, t), Nat.add(a, d), b, hd))}

def nat_lt_trans(+a: Nat, +b: Nat, +c: Nat, h1: N.NatLt(a, b), h2: N.NatLt(b, c)) -> N.NatLt(a, c):
  match h1 h2:
    case B.ExIntro{+d1, e1} B.ExIntro{+d2, e2}:
      B.ExIntro{Nat.add(d1, 1n+d2),
        Equal.trans(Nat, 1n+Nat.add(a, Nat.add(d1, 1n+d2)), Nat.add(1n+Nat.add(a, d1), 1n+d2), c,
          Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a, Nat.add(d1, 1n+d2)), Nat.add(Nat.add(a, d1), 1n+d2),
            Equal.sym(Nat, Nat.add(Nat.add(a, d1), 1n+d2), Nat.add(a, Nat.add(d1, 1n+d2)), N.nat_add_assoc(a, d1, 1n+d2))),
          Equal.trans(Nat, Nat.add(1n+Nat.add(a, d1), 1n+d2), Nat.add(b, 1n+d2), c,
            Equal.cong(Nat, Nat, t => Nat.add(t, 1n+d2), 1n+Nat.add(a, d1), b, e1),
            Equal.trans(Nat, Nat.add(b, 1n+d2), 1n+Nat.add(b, d2), c, N.nat_add_succ_r(b, d2), e2)))}

def nat_lt_ne(+a: Nat, +b: Nat, hlt: N.NatLt(a, b), heq: {a == b : Nat}) -> Empty:
  N.nat_lt_irrefl(b, B.Eq.subst(Nat, t => N.NatLt(t, b), a, b, heq, hlt))

# --- `nat_min` ---

def nat_min(a: Nat, b: Nat) -> Nat:
  match a b:
    case 0n _: 0n
    case 1n+_ 0n: 0n
    case 1n+a1 1n+b1: 1n+nat_min(a1, b1)

def nat_le_succ_cong(+x: Nat, +y: Nat, h: N.NatLe(x, y)) -> N.NatLe(1n+x, 1n+y):
  match h:
    case B.ExIntro{+d, hd}: B.ExIntro{d, Equal.cong(Nat, Nat, t => 1n+t, Nat.add(x, d), y, hd)}

def nat_min_le_l(+a: Nat, +b: Nat) -> N.NatLe(nat_min(a, b), a):
  match a b:
    case 0n _: B.ExIntro{0n, {==}}
    case 1n+a1 0n: B.ExIntro{1n+a1, {==}}
    case 1n+a1 1n+b1: nat_le_succ_cong(nat_min(a1, b1), a1, nat_min_le_l(a1, b1))

def nat_min_le_r(+a: Nat, +b: Nat) -> N.NatLe(nat_min(a, b), b):
  match a b:
    case 0n b: B.ExIntro{b, {==}}
    case 1n+_ 0n: B.ExIntro{0n, {==}}
    case 1n+a1 1n+b1: nat_le_succ_cong(nat_min(a1, b1), b1, nat_min_le_r(a1, b1))

def nat_min_eq_l(+a: Nat, +b: Nat, h: N.NatLe(a, b)) -> {nat_min(a, b) == a : Nat}:
  match a b h:
    case 0n _ _: {==}
    case 1n+a1 0n B.ExIntro{+d, hd}:
      B.Empty.elim({0n == 1n+a1 : Nat}, N.nat_succ_ne_zero(Nat.add(a1, d), hd))
    case 1n+a1 1n+b1 B.ExIntro{+d, hd}:
      Equal.cong(Nat, Nat, t => 1n+t, nat_min(a1, b1), a1,
        nat_min_eq_l(a1, b1, B.ExIntro{d, N.nat_succ_inj(Nat.add(a1, d), b1, hd)}))

def nat_min_comm(+a: Nat, +b: Nat) -> {nat_min(a, b) == nat_min(b, a) : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+a1 1n+b1: Equal.cong(Nat, Nat, t => 1n+t, nat_min(a1, b1), nat_min(b1, a1), nat_min_comm(a1, b1))

def nat_min_eq_r(+a: Nat, +b: Nat, h: N.NatLe(b, a)) -> {nat_min(a, b) == b : Nat}:
  Equal.trans(Nat, nat_min(a, b), nat_min(b, a), b, nat_min_comm(a, b), nat_min_eq_l(b, a, h))

# --- `nat_pow` ---

def nat_pow(+base: Nat, exp: Nat) -> Nat:
  match exp:
    case 0n: 1n
    case 1n+e: N.nat_mul(base, nat_pow(base, e))

def nat_pow_one(+a: Nat) -> {nat_pow(a, 1n) == a : Nat}:
  N.nat_mul_one_r(a)

def nat_pow_add(+a: Nat, +m: Nat, +n: Nat) -> {nat_pow(a, Nat.add(m, n)) == N.nat_mul(nat_pow(a, m), nat_pow(a, n)) : Nat}:
  match m:
    case 0n: Equal.sym(Nat, Nat.add(nat_pow(a, n), 0n), nat_pow(a, n), N.nat_add_zero_r(nat_pow(a, n)))
    case 1n+m1:
      Equal.trans(Nat, N.nat_mul(a, nat_pow(a, Nat.add(m1, n))), N.nat_mul(a, N.nat_mul(nat_pow(a, m1), nat_pow(a, n))),
        N.nat_mul(N.nat_mul(a, nat_pow(a, m1)), nat_pow(a, n)),
        Equal.cong(Nat, Nat, t => N.nat_mul(a, t), nat_pow(a, Nat.add(m1, n)), N.nat_mul(nat_pow(a, m1), nat_pow(a, n)), nat_pow_add(a, m1, n)),
        Equal.sym(Nat, N.nat_mul(N.nat_mul(a, nat_pow(a, m1)), nat_pow(a, n)), N.nat_mul(a, N.nat_mul(nat_pow(a, m1), nat_pow(a, n))),
          N.nat_mul_assoc(a, nat_pow(a, m1), nat_pow(a, n))))

def nat_pow_pos(+a: Nat, +e: Nat, +ha: N.NatLe(1n, a)) -> N.NatLe(1n, nat_pow(a, e)):
  match e:
    case 0n: B.ExIntro{0n, {==}}
    case 1n+e1: nat_mul_pos(a, nat_pow(a, e1), ha, nat_pow_pos(a, e1, ha))

def nat_le_mul_r(+a: Nat, +b: Nat, +k: Nat, h: N.NatLe(a, b)) -> N.NatLe(N.nat_mul(a, k), N.nat_mul(b, k)):
  B.Eq.subst(Nat, t => N.NatLe(t, N.nat_mul(b, k)), N.nat_mul(k, a), N.nat_mul(a, k), N.nat_mul_comm(k, a),
    B.Eq.subst(Nat, t => N.NatLe(N.nat_mul(k, a), t), N.nat_mul(k, b), N.nat_mul(b, k), N.nat_mul_comm(k, b),
      nat_le_mul_l(k, a, b, h)))

def nat_pow_ge2_pos(+a: Nat, +e: Nat, +ha: N.NatLe(2n, a)) -> N.NatLe(2n, nat_pow(a, 1n+e)):
  N.nat_le_trans(2n, N.nat_mul(2n, nat_pow(a, e)), N.nat_mul(a, nat_pow(a, e)),
    nat_le_mul_l(2n, 1n, nat_pow(a, e), nat_pow_pos(a, e, nat_le_of_ge2(a, ha))),
    nat_le_mul_r(2n, a, nat_pow(a, e), ha))

def nat_pow_div_of_le(+a: Nat, +e1: Nat, +e2: Nat, hle: N.NatLe(e1, e2)) -> N.Divides(nat_pow(a, e1), nat_pow(a, e2)):
  match hle:
    case B.ExIntro{+d, hd}:
      B.ExIntro{nat_pow(a, d),
        Equal.trans(Nat, N.nat_mul(nat_pow(a, e1), nat_pow(a, d)), nat_pow(a, Nat.add(e1, d)), nat_pow(a, e2),
          Equal.sym(Nat, nat_pow(a, Nat.add(e1, d)), N.nat_mul(nat_pow(a, e1), nat_pow(a, d)), nat_pow_add(a, e1, d)),
          Equal.cong(Nat, Nat, t => nat_pow(a, t), Nat.add(e1, d), e2, hd))}

def nat_pow_le_mono(+a: Nat, +e1: Nat, +e2: Nat, ha: N.NatLe(1n, a), hle: N.NatLe(e1, e2)) ->
  N.NatLe(nat_pow(a, e1), nat_pow(a, e2)):
  N.div_le(nat_pow(a, e1), nat_pow(a, e2), nat_pow_pos(a, e2, ha), nat_pow_div_of_le(a, e1, e2, hle))

def nat_pow_strict_mono.go(+a: Nat, +e1: Nat, +e2: Nat, +d: Nat,
  hmul: {N.nat_mul(nat_pow(a, e1), nat_pow(a, 1n+d)) == nat_pow(a, e2) : Nat},
  h1: N.NatLe(1n, nat_pow(a, e1)), h2: N.NatLe(2n, nat_pow(a, 1n+d))) -> N.NatLt(nat_pow(a, e1), nat_pow(a, e2)):
  match h1 h2:
    case B.ExIntro{+k1, hk1} B.ExIntro{+k2, hk2}:
      +hsum = Equal.trans(Nat,
        1n+Nat.add(nat_pow(a, e1), Nat.add(k1, N.nat_mul(nat_pow(a, e1), k2))),
        N.nat_mul(nat_pow(a, e1), 2n+k2), nat_pow(a, e2),
        Equal.trans(Nat,
          1n+Nat.add(nat_pow(a, e1), Nat.add(k1, N.nat_mul(nat_pow(a, e1), k2))),
          Nat.add(nat_pow(a, e1), Nat.add(1n+k1, N.nat_mul(nat_pow(a, e1), k2))),
          N.nat_mul(nat_pow(a, e1), 2n+k2),
          Equal.sym(Nat, Nat.add(nat_pow(a, e1), 1n+Nat.add(k1, N.nat_mul(nat_pow(a, e1), k2))),
            1n+Nat.add(nat_pow(a, e1), Nat.add(k1, N.nat_mul(nat_pow(a, e1), k2))),
            N.nat_add_succ_r(nat_pow(a, e1), Nat.add(k1, N.nat_mul(nat_pow(a, e1), k2)))),
          Equal.trans(Nat,
            Nat.add(nat_pow(a, e1), Nat.add(1n+k1, N.nat_mul(nat_pow(a, e1), k2))),
            Nat.add(nat_pow(a, e1), Nat.add(nat_pow(a, e1), N.nat_mul(nat_pow(a, e1), k2))),
            N.nat_mul(nat_pow(a, e1), 2n+k2),
            Equal.cong(Nat, Nat, t => Nat.add(nat_pow(a, e1), Nat.add(t, N.nat_mul(nat_pow(a, e1), k2))), 1n+k1, nat_pow(a, e1), hk1),
            Equal.trans(Nat,
              Nat.add(nat_pow(a, e1), Nat.add(nat_pow(a, e1), N.nat_mul(nat_pow(a, e1), k2))),
              Nat.add(nat_pow(a, e1), N.nat_mul(nat_pow(a, e1), 1n+k2)),
              N.nat_mul(nat_pow(a, e1), 2n+k2),
              Equal.cong(Nat, Nat, t => Nat.add(nat_pow(a, e1), t),
                Nat.add(nat_pow(a, e1), N.nat_mul(nat_pow(a, e1), k2)), N.nat_mul(nat_pow(a, e1), 1n+k2),
                Equal.sym(Nat, N.nat_mul(nat_pow(a, e1), 1n+k2), Nat.add(nat_pow(a, e1), N.nat_mul(nat_pow(a, e1), k2)),
                  N.nat_mul_succ_r(nat_pow(a, e1), k2))),
              Equal.sym(Nat, N.nat_mul(nat_pow(a, e1), 2n+k2), Nat.add(nat_pow(a, e1), N.nat_mul(nat_pow(a, e1), 1n+k2)),
                N.nat_mul_succ_r(nat_pow(a, e1), 1n+k2))))),
        Equal.trans(Nat, N.nat_mul(nat_pow(a, e1), 2n+k2), N.nat_mul(nat_pow(a, e1), nat_pow(a, 1n+d)), nat_pow(a, e2),
          Equal.cong(Nat, Nat, t => N.nat_mul(nat_pow(a, e1), t), 2n+k2, nat_pow(a, 1n+d), hk2), hmul))
      B.ExIntro{Nat.add(k1, N.nat_mul(nat_pow(a, e1), k2)), hsum}

def nat_pow_strict_mono(+a: Nat, +e1: Nat, +e2: Nat, +ha: N.NatLe(2n, a), hlt: N.NatLt(e1, e2)) ->
  N.NatLt(nat_pow(a, e1), nat_pow(a, e2)):
  match hlt:
    case B.ExIntro{+d, hd}:
      +he2 = Equal.trans(Nat, Nat.add(e1, 1n+d), 1n+Nat.add(e1, d), e2, N.nat_add_succ_r(e1, d), hd)
      +hmul = Equal.trans(Nat, N.nat_mul(nat_pow(a, e1), nat_pow(a, 1n+d)), nat_pow(a, Nat.add(e1, 1n+d)), nat_pow(a, e2),
        Equal.sym(Nat, nat_pow(a, Nat.add(e1, 1n+d)), N.nat_mul(nat_pow(a, e1), nat_pow(a, 1n+d)), nat_pow_add(a, e1, 1n+d)),
        Equal.cong(Nat, Nat, t => nat_pow(a, t), Nat.add(e1, 1n+d), e2, he2))
      nat_pow_strict_mono.go(a, e1, e2, d, hmul, nat_pow_pos(a, e1, nat_le_of_ge2(a, ha)), nat_pow_ge2_pos(a, d, ha))

def nat_pow_le_rev.go(+a: Nat, +e1: Nat, +e2: Nat, ha: N.NatLe(2n, a),
  hle: N.NatLe(nat_pow(a, e1), nat_pow(a, e2)),
  cmp: B.POr<&2, &2, {e1 == e2 : Nat}, B.POr<&2, &2, N.NatLt(e1, e2), N.NatLt(e2, e1)>>) -> N.NatLe(e1, e2):
  match cmp:
    case B.OrL{heq}: B.ExIntro{0n, Equal.trans(Nat, Nat.add(e1, 0n), e1, e2, N.nat_add_zero_r(e1), heq)}
    case B.OrR{B.OrL{hlt}}: N.nat_le_of_lt(e1, e2, hlt)
    case B.OrR{B.OrR{hgt}}:
      B.Empty.elim(N.NatLe(e1, e2), N.nat_lt_not_le(nat_pow(a, e2), nat_pow(a, e1), nat_pow_strict_mono(a, e2, e1, ha, hgt), hle))

def nat_pow_le_rev(+a: Nat, +e1: Nat, +e2: Nat, ha: N.NatLe(2n, a), hle: N.NatLe(nat_pow(a, e1), nat_pow(a, e2))) ->
  N.NatLe(e1, e2):
  nat_pow_le_rev.go(a, e1, e2, ha, hle, N.nat_trichotomy(e1, e2))

# --- `Pos <-> Nat` and `BNat <-> Nat` bridges ---

def pos_to_nat(p: B.Pos) -> Nat:
  match p:
    case B.P1{}: 1n
    case B.P0{q}:
      +n = pos_to_nat(q)
      Nat.add(n, n)
    case B.PI{q}:
      +n = pos_to_nat(q)
      1n+Nat.add(n, n)

def pos_to_nat_pos(+p: B.Pos) -> N.NatLe(1n, pos_to_nat(p)):
  match p:
    case B.P1{}: B.ExIntro{0n, {==}}
    case B.P0{q}: nat_add_pos_l(pos_to_nat(q), pos_to_nat(q), pos_to_nat_pos(q))
    case B.PI{q}: B.ExIntro{Nat.add(pos_to_nat(q), pos_to_nat(q)), {==}}

def pos_to_nat_succ(+p: B.Pos) -> {pos_to_nat(B.Pos.succ(p)) == 1n+pos_to_nat(p) : Nat}:
  match p:
    case B.P1{}: {==}
    case B.P0{_}: {==}
    case B.PI{q}:
      +n = pos_to_nat(q)
      +ih = pos_to_nat_succ(q)
      Equal.trans(Nat, Nat.add(pos_to_nat(B.Pos.succ(q)), pos_to_nat(B.Pos.succ(q))),
        Nat.add(1n+n, 1n+n), 2n+Nat.add(n, n),
        Equal.trans(Nat, Nat.add(pos_to_nat(B.Pos.succ(q)), pos_to_nat(B.Pos.succ(q))),
          Nat.add(1n+n, pos_to_nat(B.Pos.succ(q))), Nat.add(1n+n, 1n+n),
          Equal.cong(Nat, Nat, t => Nat.add(t, pos_to_nat(B.Pos.succ(q))), pos_to_nat(B.Pos.succ(q)), 1n+n, ih),
          Equal.cong(Nat, Nat, t => Nat.add(1n+n, t), pos_to_nat(B.Pos.succ(q)), 1n+n, ih)),
        Equal.cong(Nat, Nat, t => 1n+t, Nat.add(n, 1n+n), 1n+Nat.add(n, n), N.nat_add_succ_r(n, n)))

def pos_to_nat_add.dbl(+p: B.Pos, +q: B.Pos,
  +ih: {pos_to_nat(B.Pos.add(p, q)) == Nat.add(pos_to_nat(p), pos_to_nat(q)) : Nat}) ->
  {Nat.add(pos_to_nat(B.Pos.add(p, q)), pos_to_nat(B.Pos.add(p, q))) == Nat.add(Nat.add(pos_to_nat(p), pos_to_nat(p)), Nat.add(pos_to_nat(q), pos_to_nat(q))) : Nat}:
  +np = pos_to_nat(p)
  +nq = pos_to_nat(q)
  Equal.trans(Nat, Nat.add(pos_to_nat(B.Pos.add(p, q)), pos_to_nat(B.Pos.add(p, q))),
    Nat.add(Nat.add(np, nq), Nat.add(np, nq)), Nat.add(Nat.add(np, np), Nat.add(nq, nq)),
    Equal.trans(Nat, Nat.add(pos_to_nat(B.Pos.add(p, q)), pos_to_nat(B.Pos.add(p, q))),
      Nat.add(Nat.add(np, nq), pos_to_nat(B.Pos.add(p, q))), Nat.add(Nat.add(np, nq), Nat.add(np, nq)),
      Equal.cong(Nat, Nat, t => Nat.add(t, pos_to_nat(B.Pos.add(p, q))), pos_to_nat(B.Pos.add(p, q)), Nat.add(np, nq), ih),
      Equal.cong(Nat, Nat, t => Nat.add(Nat.add(np, nq), t), pos_to_nat(B.Pos.add(p, q)), Nat.add(np, nq), ih)),
    nat_add4(np, nq, np, nq))

def pos_to_nat_add(+a: B.Pos, +b: B.Pos) -> {pos_to_nat(B.Pos.add(a, b)) == Nat.add(pos_to_nat(a), pos_to_nat(b)) : Nat}:
  match a b:
    case B.P1{} b: pos_to_nat_succ(b)
    case B.P0{p} B.P1{}:
      +np = pos_to_nat(p)
      Equal.sym(Nat, Nat.add(Nat.add(np, np), 1n), 1n+Nat.add(np, np),
        Equal.trans(Nat, Nat.add(Nat.add(np, np), 1n), 1n+Nat.add(Nat.add(np, np), 0n), 1n+Nat.add(np, np),
          N.nat_add_succ_r(Nat.add(np, np), 0n),
          Equal.cong(Nat, Nat, t => 1n+t, Nat.add(Nat.add(np, np), 0n), Nat.add(np, np), N.nat_add_zero_r(Nat.add(np, np)))))
    case B.PI{p} B.P1{}:
      +np = pos_to_nat(p)
      Equal.trans(Nat, pos_to_nat(B.P0{B.Pos.succ(p)}), 2n+Nat.add(np, np), Nat.add(1n+Nat.add(np, np), 1n),
        pos_to_nat_succ(B.PI{p}),
        Equal.sym(Nat, Nat.add(1n+Nat.add(np, np), 1n), 2n+Nat.add(np, np),
          Equal.trans(Nat, Nat.add(1n+Nat.add(np, np), 1n), 1n+Nat.add(1n+Nat.add(np, np), 0n), 2n+Nat.add(np, np),
            N.nat_add_succ_r(1n+Nat.add(np, np), 0n),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(1n+Nat.add(np, np), 0n), 1n+Nat.add(np, np), N.nat_add_zero_r(1n+Nat.add(np, np))))))
    case B.P0{p} B.P0{q}:
      pos_to_nat_add.dbl(p, q, pos_to_nat_add(p, q))
    case B.P0{p} B.PI{q}:
      +np = pos_to_nat(p)
      +nq = pos_to_nat(q)
      Equal.trans(Nat, 1n+pos_to_nat(B.P0{B.Pos.add(p, q)}), 1n+Nat.add(Nat.add(np, np), Nat.add(nq, nq)),
        Nat.add(Nat.add(np, np), 1n+Nat.add(nq, nq)),
        Equal.cong(Nat, Nat, t => 1n+t, pos_to_nat(B.P0{B.Pos.add(p, q)}), Nat.add(Nat.add(np, np), Nat.add(nq, nq)),
          pos_to_nat_add.dbl(p, q, pos_to_nat_add(p, q))),
        Equal.sym(Nat, Nat.add(Nat.add(np, np), 1n+Nat.add(nq, nq)), 1n+Nat.add(Nat.add(np, np), Nat.add(nq, nq)),
          N.nat_add_succ_r(Nat.add(np, np), Nat.add(nq, nq))))
    case B.PI{p} B.P0{q}:
      +np = pos_to_nat(p)
      +nq = pos_to_nat(q)
      Equal.cong(Nat, Nat, t => 1n+t, pos_to_nat(B.P0{B.Pos.add(p, q)}), Nat.add(Nat.add(np, np), Nat.add(nq, nq)),
        pos_to_nat_add.dbl(p, q, pos_to_nat_add(p, q)))
    case B.PI{p} B.PI{q}:
      +np = pos_to_nat(p)
      +nq = pos_to_nat(q)
      Equal.trans(Nat, pos_to_nat(B.P0{B.Pos.succ(B.Pos.add(p, q))}), 2n+pos_to_nat(B.P0{B.Pos.add(p, q)}),
        Nat.add(1n+Nat.add(np, np), 1n+Nat.add(nq, nq)),
        pos_to_nat_succ(B.PI{B.Pos.add(p, q)}),
        Equal.trans(Nat, 2n+pos_to_nat(B.P0{B.Pos.add(p, q)}), 2n+Nat.add(Nat.add(np, np), Nat.add(nq, nq)),
          Nat.add(1n+Nat.add(np, np), 1n+Nat.add(nq, nq)),
          Equal.cong(Nat, Nat, t => 2n+t, pos_to_nat(B.P0{B.Pos.add(p, q)}), Nat.add(Nat.add(np, np), Nat.add(nq, nq)),
            pos_to_nat_add.dbl(p, q, pos_to_nat_add(p, q))),
          Equal.cong(Nat, Nat, t => 1n+t, 1n+Nat.add(Nat.add(np, np), Nat.add(nq, nq)), Nat.add(Nat.add(np, np), 1n+Nat.add(nq, nq)),
            Equal.sym(Nat, Nat.add(Nat.add(np, np), 1n+Nat.add(nq, nq)), 1n+Nat.add(Nat.add(np, np), Nat.add(nq, nq)),
              N.nat_add_succ_r(Nat.add(np, np), Nat.add(nq, nq))))))

def pos_to_nat_mul.dbl(+p: B.Pos, +b: B.Pos,
  +ih: {pos_to_nat(B.Pos.mul(p, b)) == N.nat_mul(pos_to_nat(p), pos_to_nat(b)) : Nat}) ->
  {Nat.add(pos_to_nat(B.Pos.mul(p, b)), pos_to_nat(B.Pos.mul(p, b))) == N.nat_mul(Nat.add(pos_to_nat(p), pos_to_nat(p)), pos_to_nat(b)) : Nat}:
  +np = pos_to_nat(p)
  +nb = pos_to_nat(b)
  Equal.trans(Nat, Nat.add(pos_to_nat(B.Pos.mul(p, b)), pos_to_nat(B.Pos.mul(p, b))),
    Nat.add(N.nat_mul(np, nb), N.nat_mul(np, nb)), N.nat_mul(Nat.add(np, np), nb),
    Equal.trans(Nat, Nat.add(pos_to_nat(B.Pos.mul(p, b)), pos_to_nat(B.Pos.mul(p, b))),
      Nat.add(N.nat_mul(np, nb), pos_to_nat(B.Pos.mul(p, b))), Nat.add(N.nat_mul(np, nb), N.nat_mul(np, nb)),
      Equal.cong(Nat, Nat, t => Nat.add(t, pos_to_nat(B.Pos.mul(p, b))), pos_to_nat(B.Pos.mul(p, b)), N.nat_mul(np, nb), ih),
      Equal.cong(Nat, Nat, t => Nat.add(N.nat_mul(np, nb), t), pos_to_nat(B.Pos.mul(p, b)), N.nat_mul(np, nb), ih)),
    Equal.sym(Nat, N.nat_mul(Nat.add(np, np), nb), Nat.add(N.nat_mul(np, nb), N.nat_mul(np, nb)), N.nat_mul_add_r(np, np, nb)))

def pos_to_nat_mul(+a: B.Pos, +b: B.Pos) -> {pos_to_nat(B.Pos.mul(a, b)) == N.nat_mul(pos_to_nat(a), pos_to_nat(b)) : Nat}:
  match a:
    case B.P1{}: Equal.sym(Nat, Nat.add(pos_to_nat(b), 0n), pos_to_nat(b), N.nat_add_zero_r(pos_to_nat(b)))
    case B.P0{p}: pos_to_nat_mul.dbl(p, b, pos_to_nat_mul(p, b))
    case B.PI{p}:
      +np = pos_to_nat(p)
      +nb = pos_to_nat(b)
      Equal.trans(Nat, pos_to_nat(B.Pos.add(b, B.P0{B.Pos.mul(p, b)})),
        Nat.add(nb, pos_to_nat(B.P0{B.Pos.mul(p, b)})), Nat.add(nb, N.nat_mul(Nat.add(np, np), nb)),
        pos_to_nat_add(b, B.P0{B.Pos.mul(p, b)}),
        Equal.cong(Nat, Nat, t => Nat.add(nb, t), pos_to_nat(B.P0{B.Pos.mul(p, b)}), N.nat_mul(Nat.add(np, np), nb),
          pos_to_nat_mul.dbl(p, b, pos_to_nat_mul(p, b))))

def pos_add_self(+p: B.Pos) -> {B.Pos.add(p, p) == B.P0{p} : B.Pos}:
  match p:
    case B.P1{}: {==}
    case B.P0{q}: Equal.cong(B.Pos, B.Pos, t => B.P0{t}, B.Pos.add(q, q), B.P0{q}, pos_add_self(q))
    case B.PI{q}: Equal.cong(B.Pos, B.Pos, t => B.P0{B.Pos.succ(t)}, B.Pos.add(q, q), B.P0{q}, pos_add_self(q))

def pos_of_nat_succ_to_nat(+n: Nat) -> {pos_to_nat(B.Pos.of_nat_succ(n)) == 1n+n : Nat}:
  match n:
    case 0n: {==}
    case 1n+k:
      Equal.trans(Nat, pos_to_nat(B.Pos.succ(B.Pos.of_nat_succ(k))), 1n+pos_to_nat(B.Pos.of_nat_succ(k)), 2n+k,
        pos_to_nat_succ(B.Pos.of_nat_succ(k)),
        Equal.cong(Nat, Nat, t => 1n+t, pos_to_nat(B.Pos.of_nat_succ(k)), 1n+k, pos_of_nat_succ_to_nat(k)))

def pos_of_nat_pos(n: Nat) -> B.Pos:
  B.Pos.of_nat_succ(N.nat_pred(n))

def pos_to_nat_of_nat_pos(+n: Nat, hpos: N.NatLe(1n, n)) -> {pos_to_nat(pos_of_nat_pos(n)) == n : Nat}:
  Equal.trans(Nat, pos_to_nat(B.Pos.of_nat_succ(N.nat_pred(n))), 1n+N.nat_pred(n), n,
    pos_of_nat_succ_to_nat(N.nat_pred(n)), nat_succ_pred(n, hpos))

def pos_of_nat_pos_to_nat.dbl(+q: B.Pos, +ih: {pos_of_nat_pos(pos_to_nat(q)) == q : B.Pos}) ->
  {pos_of_nat_pos(Nat.add(pos_to_nat(q), pos_to_nat(q))) == B.P0{q} : B.Pos}:
  +k = N.nat_pred(pos_to_nat(q))
  +hk = nat_succ_pred(pos_to_nat(q), pos_to_nat_pos(q))
  +hpred = Equal.trans(Nat, N.nat_pred(Nat.add(pos_to_nat(q), pos_to_nat(q))),
    N.nat_pred(Nat.add(1n+k, pos_to_nat(q))), Nat.add(k, 1n+k),
    Equal.cong(Nat, Nat, t => N.nat_pred(Nat.add(t, pos_to_nat(q))), pos_to_nat(q), 1n+k,
      Equal.sym(Nat, 1n+k, pos_to_nat(q), hk)),
    Equal.cong(Nat, Nat, t => N.nat_pred(Nat.add(1n+k, t)), pos_to_nat(q), 1n+k,
      Equal.sym(Nat, 1n+k, pos_to_nat(q), hk)))
  Equal.trans(B.Pos, B.Pos.of_nat_succ(N.nat_pred(Nat.add(pos_to_nat(q), pos_to_nat(q)))),
    B.Pos.of_nat_succ(Nat.add(k, 1n+k)), B.P0{q},
    Equal.cong(Nat, B.Pos, B.Pos.of_nat_succ, N.nat_pred(Nat.add(pos_to_nat(q), pos_to_nat(q))), Nat.add(k, 1n+k), hpred),
    Equal.trans(B.Pos, B.Pos.of_nat_succ(Nat.add(k, 1n+k)), B.Pos.add(B.Pos.of_nat_succ(k), B.Pos.of_nat_succ(k)), B.P0{q},
      N.pos_of_nat_succ_add(k, k),
      Equal.trans(B.Pos, B.Pos.add(B.Pos.of_nat_succ(k), B.Pos.of_nat_succ(k)), B.Pos.add(q, q), B.P0{q},
        Equal.trans(B.Pos, B.Pos.add(B.Pos.of_nat_succ(k), B.Pos.of_nat_succ(k)),
          B.Pos.add(q, B.Pos.of_nat_succ(k)), B.Pos.add(q, q),
          Equal.cong(B.Pos, B.Pos, t => B.Pos.add(t, B.Pos.of_nat_succ(k)), B.Pos.of_nat_succ(k), q, ih),
          Equal.cong(B.Pos, B.Pos, t => B.Pos.add(q, t), B.Pos.of_nat_succ(k), q, ih)),
        pos_add_self(q))))

def pos_of_nat_pos_to_nat(+p: B.Pos) -> {pos_of_nat_pos(pos_to_nat(p)) == p : B.Pos}:
  match p:
    case B.P1{}: {==}
    case B.P0{q}: pos_of_nat_pos_to_nat.dbl(q, pos_of_nat_pos_to_nat(q))
    case B.PI{q}:
      +n = pos_to_nat(B.P0{q})
      +hn = nat_succ_pred(n, pos_to_nat_pos(B.P0{q}))
      Equal.trans(B.Pos, B.Pos.of_nat_succ(n), B.Pos.of_nat_succ(1n+N.nat_pred(n)), B.PI{q},
        Equal.cong(Nat, B.Pos, B.Pos.of_nat_succ, n, 1n+N.nat_pred(n), Equal.sym(Nat, 1n+N.nat_pred(n), n, hn)),
        Equal.cong(B.Pos, B.Pos, B.Pos.succ, pos_of_nat_pos(n), B.P0{q},
          pos_of_nat_pos_to_nat.dbl(q, pos_of_nat_pos_to_nat(q))))

def pos_to_nat_inj(+a: B.Pos, +b: B.Pos, h: {pos_to_nat(a) == pos_to_nat(b) : Nat}) -> {a == b : B.Pos}:
  Equal.trans(B.Pos, a, pos_of_nat_pos(pos_to_nat(a)), b,
    Equal.sym(B.Pos, pos_of_nat_pos(pos_to_nat(a)), a, pos_of_nat_pos_to_nat(a)),
    Equal.trans(B.Pos, pos_of_nat_pos(pos_to_nat(a)), pos_of_nat_pos(pos_to_nat(b)), b,
      Equal.cong(Nat, B.Pos, pos_of_nat_pos, pos_to_nat(a), pos_to_nat(b), h),
      pos_of_nat_pos_to_nat(b)))

def bnat_of_nat(n: Nat) -> B.BNat:
  match n:
    case 0n: B.BZ{}
    case 1n+k: B.BP{B.Pos.of_nat_succ(k)}

def bnat_to_nat(b: B.BNat) -> Nat:
  match b:
    case B.BZ{}: 0n
    case B.BP{p}: pos_to_nat(p)

def bnat_to_nat_of_nat(+n: Nat) -> {bnat_to_nat(bnat_of_nat(n)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+k: pos_of_nat_succ_to_nat(k)

def bnat_of_nat_to_nat(+b: B.BNat) -> {bnat_of_nat(bnat_to_nat(b)) == b : B.BNat}:
  match b:
    case B.BZ{}: {==}
    case B.BP{p}:
      +hn = nat_succ_pred(pos_to_nat(p), pos_to_nat_pos(p))
      Equal.trans(B.BNat, bnat_of_nat(pos_to_nat(p)), bnat_of_nat(1n+N.nat_pred(pos_to_nat(p))), B.BP{p},
        Equal.cong(Nat, B.BNat, bnat_of_nat, pos_to_nat(p), 1n+N.nat_pred(pos_to_nat(p)),
          Equal.sym(Nat, 1n+N.nat_pred(pos_to_nat(p)), pos_to_nat(p), hn)),
        Equal.cong(B.Pos, B.BNat, t => B.BP{t}, pos_of_nat_pos(pos_to_nat(p)), p, pos_of_nat_pos_to_nat(p)))

def bnat_to_nat_add(+a: B.BNat, +b: B.BNat) -> {bnat_to_nat(B.BNat.add(a, b)) == Nat.add(bnat_to_nat(a), bnat_to_nat(b)) : Nat}:
  match a b:
    case B.BZ{} _: {==}
    case B.BP{p} B.BZ{}: Equal.sym(Nat, Nat.add(pos_to_nat(p), 0n), pos_to_nat(p), N.nat_add_zero_r(pos_to_nat(p)))
    case B.BP{p} B.BP{q}: pos_to_nat_add(p, q)

def bnat_of_nat_add(+a: Nat, +b: Nat) -> {bnat_of_nat(Nat.add(a, b)) == B.BNat.add(bnat_of_nat(a), bnat_of_nat(b)) : B.BNat}:
  match a b:
    case 0n _: {==}
    case 1n+a1 0n:
      Equal.cong(Nat, B.BNat, t => bnat_of_nat(1n+t), Nat.add(a1, 0n), a1, N.nat_add_zero_r(a1))
    case 1n+a1 1n+b1:
      Equal.cong(B.Pos, B.BNat, t => B.BP{t},
        B.Pos.of_nat_succ(Nat.add(a1, 1n+b1)), B.Pos.add(B.Pos.of_nat_succ(a1), B.Pos.of_nat_succ(b1)),
        N.pos_of_nat_succ_add(a1, b1))

def bnat_of_nat_inj(+a: Nat, +b: Nat, h: {bnat_of_nat(a) == bnat_of_nat(b) : B.BNat}) -> {a == b : Nat}:
  Equal.trans(Nat, a, bnat_to_nat(bnat_of_nat(a)), b,
    Equal.sym(Nat, bnat_to_nat(bnat_of_nat(a)), a, bnat_to_nat_of_nat(a)),
    Equal.trans(Nat, bnat_to_nat(bnat_of_nat(a)), bnat_to_nat(bnat_of_nat(b)), b,
      Equal.cong(B.BNat, Nat, bnat_to_nat, bnat_of_nat(a), bnat_of_nat(b), h),
      bnat_to_nat_of_nat(b)))

def bnat_le_of_nat_le(+a: Nat, +b: Nat, h: N.NatLe(a, b)) -> B.BNat.le(bnat_of_nat(a), bnat_of_nat(b)):
  match h:
    case B.ExIntro{+d, hd}:
      B.ExIntro{bnat_of_nat(d),
        Equal.trans(B.BNat, B.BNat.add(bnat_of_nat(a), bnat_of_nat(d)), bnat_of_nat(Nat.add(a, d)), bnat_of_nat(b),
          Equal.sym(B.BNat, bnat_of_nat(Nat.add(a, d)), B.BNat.add(bnat_of_nat(a), bnat_of_nat(d)), bnat_of_nat_add(a, d)),
          Equal.cong(Nat, B.BNat, bnat_of_nat, Nat.add(a, d), b, hd))}

def nat_le_of_bnat_le(+a: B.BNat, +b: B.BNat, h: B.BNat.le(a, b)) -> N.NatLe(bnat_to_nat(a), bnat_to_nat(b)):
  match h:
    case B.ExIntro{+d, hd}:
      B.ExIntro{bnat_to_nat(d),
        Equal.trans(Nat, Nat.add(bnat_to_nat(a), bnat_to_nat(d)), bnat_to_nat(B.BNat.add(a, d)), bnat_to_nat(b),
          Equal.sym(Nat, bnat_to_nat(B.BNat.add(a, d)), Nat.add(bnat_to_nat(a), bnat_to_nat(d)), bnat_to_nat_add(a, d)),
          Equal.cong(B.BNat, Nat, bnat_to_nat, B.BNat.add(a, d), b, hd))}

def nat_le_of_bnat_of_nat_le(+a: Nat, +b: Nat, h: B.BNat.le(bnat_of_nat(a), bnat_of_nat(b))) -> N.NatLe(a, b):
  B.Eq.subst(Nat, t => N.NatLe(t, b), bnat_to_nat(bnat_of_nat(a)), a, bnat_to_nat_of_nat(a),
    B.Eq.subst(Nat, t => N.NatLe(bnat_to_nat(bnat_of_nat(a)), t), bnat_to_nat(bnat_of_nat(b)), b, bnat_to_nat_of_nat(b),
      nat_le_of_bnat_le(bnat_of_nat(a), bnat_of_nat(b), h)))

def posq_le_of_nat_le(+a: B.PosQ, +b: B.PosQ,
  h: N.NatLe(N.nat_mul(pos_to_nat(B.PosQ.num(a)), pos_to_nat(B.PosQ.den(b))),
             N.nat_mul(pos_to_nat(B.PosQ.num(b)), pos_to_nat(B.PosQ.den(a))))) -> B.PosQ.le(a, b):
  +lhs = B.Pos.mul(B.PosQ.num(a), B.PosQ.den(b))
  +rhs = B.Pos.mul(B.PosQ.num(b), B.PosQ.den(a))
  +h1 = B.Eq.subst(Nat, t => N.NatLe(t, pos_to_nat(rhs)),
    N.nat_mul(pos_to_nat(B.PosQ.num(a)), pos_to_nat(B.PosQ.den(b))), pos_to_nat(lhs),
    Equal.sym(Nat, pos_to_nat(lhs), N.nat_mul(pos_to_nat(B.PosQ.num(a)), pos_to_nat(B.PosQ.den(b))),
      pos_to_nat_mul(B.PosQ.num(a), B.PosQ.den(b))),
    B.Eq.subst(Nat, t => N.NatLe(N.nat_mul(pos_to_nat(B.PosQ.num(a)), pos_to_nat(B.PosQ.den(b))), t),
      N.nat_mul(pos_to_nat(B.PosQ.num(b)), pos_to_nat(B.PosQ.den(a))), pos_to_nat(rhs),
      Equal.sym(Nat, pos_to_nat(rhs), N.nat_mul(pos_to_nat(B.PosQ.num(b)), pos_to_nat(B.PosQ.den(a))),
        pos_to_nat_mul(B.PosQ.num(b), B.PosQ.den(a))), h))
  B.BNat.le_rw(bnat_of_nat(pos_to_nat(lhs)), B.BP{lhs}, bnat_of_nat(pos_to_nat(rhs)), B.BP{rhs},
    bnat_of_nat_to_nat(B.BP{lhs}), bnat_of_nat_to_nat(B.BP{rhs}),
    bnat_le_of_nat_le(pos_to_nat(lhs), pos_to_nat(rhs), h1))

def nat_le_of_posq_le(+a: B.PosQ, +b: B.PosQ, h: B.PosQ.le(a, b)) ->
  N.NatLe(N.nat_mul(pos_to_nat(B.PosQ.num(a)), pos_to_nat(B.PosQ.den(b))),
          N.nat_mul(pos_to_nat(B.PosQ.num(b)), pos_to_nat(B.PosQ.den(a)))):
  +lhs = B.Pos.mul(B.PosQ.num(a), B.PosQ.den(b))
  +rhs = B.Pos.mul(B.PosQ.num(b), B.PosQ.den(a))
  B.Eq.subst(Nat, t => N.NatLe(t, N.nat_mul(pos_to_nat(B.PosQ.num(b)), pos_to_nat(B.PosQ.den(a)))),
    pos_to_nat(lhs), N.nat_mul(pos_to_nat(B.PosQ.num(a)), pos_to_nat(B.PosQ.den(b))),
    pos_to_nat_mul(B.PosQ.num(a), B.PosQ.den(b)),
    B.Eq.subst(Nat, t => N.NatLe(pos_to_nat(lhs), t),
      pos_to_nat(rhs), N.nat_mul(pos_to_nat(B.PosQ.num(b)), pos_to_nat(B.PosQ.den(a))),
      pos_to_nat_mul(B.PosQ.num(b), B.PosQ.den(a)),
      nat_le_of_bnat_le(B.BP{lhs}, B.BP{rhs}, h)))

# --- `W.powPosQ` exact bridge to `nat_pow` ---

def posq_mul_num(+a: B.PosQ, +b: B.PosQ) -> {B.PosQ.num(B.PosQ.mul(a, b)) == B.Pos.mul(B.PosQ.num(a), B.PosQ.num(b)) : B.Pos}:
  match a b:
    case B.PosQ{_, _} B.PosQ{_, _}: {==}

def posq_mul_den(+a: B.PosQ, +b: B.PosQ) -> {B.PosQ.den(B.PosQ.mul(a, b)) == B.Pos.mul(B.PosQ.den(a), B.PosQ.den(b)) : B.Pos}:
  match a b:
    case B.PosQ{_, _} B.PosQ{_, _}: {==}

def powPosQ_den(+bM1: Nat, +e: Nat) -> {B.PosQ.den(W.powPosQ(bM1, e)) == B.P1{} : B.Pos}:
  match e:
    case 0n: {==}
    case 1n+e1:
      +base = B.PosQ.of_pos(B.Pos.of_nat_succ(bM1))
      Equal.trans(B.Pos, B.PosQ.den(B.PosQ.mul(W.powPosQ(bM1, e1), base)),
        B.Pos.mul(B.PosQ.den(W.powPosQ(bM1, e1)), B.P1{}), B.P1{},
        posq_mul_den(W.powPosQ(bM1, e1), base),
        Equal.trans(B.Pos, B.Pos.mul(B.PosQ.den(W.powPosQ(bM1, e1)), B.P1{}),
          B.PosQ.den(W.powPosQ(bM1, e1)), B.P1{},
          B.Pos.mul_one_r(B.PosQ.den(W.powPosQ(bM1, e1))), powPosQ_den(bM1, e1)))

def powPosQ_num_nat(+bM1: Nat, +e: Nat) -> {pos_to_nat(B.PosQ.num(W.powPosQ(bM1, e))) == nat_pow(1n+bM1, e) : Nat}:
  match e:
    case 0n: {==}
    case 1n+e1:
      +base = B.PosQ.of_pos(B.Pos.of_nat_succ(bM1))
      Equal.trans(Nat, pos_to_nat(B.PosQ.num(B.PosQ.mul(W.powPosQ(bM1, e1), base))),
        pos_to_nat(B.Pos.mul(B.PosQ.num(W.powPosQ(bM1, e1)), B.Pos.of_nat_succ(bM1))),
        N.nat_mul(1n+bM1, nat_pow(1n+bM1, e1)),
        Equal.cong(B.Pos, Nat, pos_to_nat,
          B.PosQ.num(B.PosQ.mul(W.powPosQ(bM1, e1), base)),
          B.Pos.mul(B.PosQ.num(W.powPosQ(bM1, e1)), B.Pos.of_nat_succ(bM1)),
          posq_mul_num(W.powPosQ(bM1, e1), base)),
        Equal.trans(Nat, pos_to_nat(B.Pos.mul(B.PosQ.num(W.powPosQ(bM1, e1)), B.Pos.of_nat_succ(bM1))),
          N.nat_mul(pos_to_nat(B.PosQ.num(W.powPosQ(bM1, e1))), pos_to_nat(B.Pos.of_nat_succ(bM1))),
          N.nat_mul(1n+bM1, nat_pow(1n+bM1, e1)),
          pos_to_nat_mul(B.PosQ.num(W.powPosQ(bM1, e1)), B.Pos.of_nat_succ(bM1)),
          Equal.trans(Nat, N.nat_mul(pos_to_nat(B.PosQ.num(W.powPosQ(bM1, e1))), pos_to_nat(B.Pos.of_nat_succ(bM1))),
            N.nat_mul(nat_pow(1n+bM1, e1), 1n+bM1), N.nat_mul(1n+bM1, nat_pow(1n+bM1, e1)),
            Equal.trans(Nat, N.nat_mul(pos_to_nat(B.PosQ.num(W.powPosQ(bM1, e1))), pos_to_nat(B.Pos.of_nat_succ(bM1))),
              N.nat_mul(nat_pow(1n+bM1, e1), pos_to_nat(B.Pos.of_nat_succ(bM1))), N.nat_mul(nat_pow(1n+bM1, e1), 1n+bM1),
              Equal.cong(Nat, Nat, t => N.nat_mul(t, pos_to_nat(B.Pos.of_nat_succ(bM1))),
                pos_to_nat(B.PosQ.num(W.powPosQ(bM1, e1))), nat_pow(1n+bM1, e1), powPosQ_num_nat(bM1, e1)),
              Equal.cong(Nat, Nat, t => N.nat_mul(nat_pow(1n+bM1, e1), t),
                pos_to_nat(B.Pos.of_nat_succ(bM1)), 1n+bM1, pos_of_nat_succ_to_nat(bM1))),
            N.nat_mul_comm(nat_pow(1n+bM1, e1), 1n+bM1))))

def powPosQ_add(+bM1: Nat, +e1: Nat, +e2: Nat) ->
  B.PosQ.eq(W.powPosQ(bM1, Nat.add(e1, e2)), B.PosQ.mul(W.powPosQ(bM1, e1), W.powPosQ(bM1, e2))):
  +p12 = W.powPosQ(bM1, Nat.add(e1, e2))
  +p1 = W.powPosQ(bM1, e1)
  +p2 = W.powPosQ(bM1, e2)
  +hnum = posq_mul_num(p1, p2)
  +hden = posq_mul_den(p1, p2)
  B.Eq.subst(B.Pos, t => {B.Pos.mul(B.PosQ.num(p12), t) == B.Pos.mul(B.PosQ.num(B.PosQ.mul(p1, p2)), B.PosQ.den(p12)) : B.Pos},
    B.Pos.mul(B.PosQ.den(p1), B.PosQ.den(p2)), B.PosQ.den(B.PosQ.mul(p1, p2)),
    Equal.sym(B.Pos, B.PosQ.den(B.PosQ.mul(p1, p2)), B.Pos.mul(B.PosQ.den(p1), B.PosQ.den(p2)), hden),
    B.Eq.subst(B.Pos, t => {B.Pos.mul(B.PosQ.num(p12), B.Pos.mul(B.PosQ.den(p1), B.PosQ.den(p2))) == B.Pos.mul(t, B.PosQ.den(p12)) : B.Pos},
      B.Pos.mul(B.PosQ.num(p1), B.PosQ.num(p2)), B.PosQ.num(B.PosQ.mul(p1, p2)),
      Equal.sym(B.Pos, B.PosQ.num(B.PosQ.mul(p1, p2)), B.Pos.mul(B.PosQ.num(p1), B.PosQ.num(p2)), hnum),
      pos_to_nat_inj(B.Pos.mul(B.PosQ.num(p12), B.Pos.mul(B.PosQ.den(p1), B.PosQ.den(p2))),
        B.Pos.mul(B.Pos.mul(B.PosQ.num(p1), B.PosQ.num(p2)), B.PosQ.den(p12)),
        Equal.trans(Nat, pos_to_nat(B.Pos.mul(B.PosQ.num(p12), B.Pos.mul(B.PosQ.den(p1), B.PosQ.den(p2)))),
          nat_pow(1n+bM1, Nat.add(e1, e2)),
          pos_to_nat(B.Pos.mul(B.Pos.mul(B.PosQ.num(p1), B.PosQ.num(p2)), B.PosQ.den(p12))),
          Equal.trans(Nat, pos_to_nat(B.Pos.mul(B.PosQ.num(p12), B.Pos.mul(B.PosQ.den(p1), B.PosQ.den(p2)))),
            pos_to_nat(B.Pos.mul(B.PosQ.num(p12), B.P1{})), nat_pow(1n+bM1, Nat.add(e1, e2)),
            Equal.cong(B.Pos, Nat, t => pos_to_nat(B.Pos.mul(B.PosQ.num(p12), t)),
              B.Pos.mul(B.PosQ.den(p1), B.PosQ.den(p2)), B.P1{},
              Equal.trans(B.Pos, B.Pos.mul(B.PosQ.den(p1), B.PosQ.den(p2)), B.Pos.mul(B.P1{}, B.PosQ.den(p2)), B.P1{},
                Equal.cong(B.Pos, B.Pos, t => B.Pos.mul(t, B.PosQ.den(p2)), B.PosQ.den(p1), B.P1{}, powPosQ_den(bM1, e1)),
                powPosQ_den(bM1, e2))),
            Equal.trans(Nat, pos_to_nat(B.Pos.mul(B.PosQ.num(p12), B.P1{})), pos_to_nat(B.PosQ.num(p12)), nat_pow(1n+bM1, Nat.add(e1, e2)),
              Equal.cong(B.Pos, Nat, pos_to_nat, B.Pos.mul(B.PosQ.num(p12), B.P1{}), B.PosQ.num(p12), B.Pos.mul_one_r(B.PosQ.num(p12))),
              powPosQ_num_nat(bM1, Nat.add(e1, e2)))),
          Equal.trans(Nat, nat_pow(1n+bM1, Nat.add(e1, e2)), N.nat_mul(nat_pow(1n+bM1, e1), nat_pow(1n+bM1, e2)),
            pos_to_nat(B.Pos.mul(B.Pos.mul(B.PosQ.num(p1), B.PosQ.num(p2)), B.PosQ.den(p12))),
            nat_pow_add(1n+bM1, e1, e2),
            Equal.sym(Nat, pos_to_nat(B.Pos.mul(B.Pos.mul(B.PosQ.num(p1), B.PosQ.num(p2)), B.PosQ.den(p12))),
              N.nat_mul(nat_pow(1n+bM1, e1), nat_pow(1n+bM1, e2)),
              Equal.trans(Nat, pos_to_nat(B.Pos.mul(B.Pos.mul(B.PosQ.num(p1), B.PosQ.num(p2)), B.PosQ.den(p12))),
                pos_to_nat(B.Pos.mul(B.PosQ.num(p1), B.PosQ.num(p2))), N.nat_mul(nat_pow(1n+bM1, e1), nat_pow(1n+bM1, e2)),
                Equal.cong(B.Pos, Nat, pos_to_nat,
                  B.Pos.mul(B.Pos.mul(B.PosQ.num(p1), B.PosQ.num(p2)), B.PosQ.den(p12)),
                  B.Pos.mul(B.PosQ.num(p1), B.PosQ.num(p2)),
                  Equal.trans(B.Pos, B.Pos.mul(B.Pos.mul(B.PosQ.num(p1), B.PosQ.num(p2)), B.PosQ.den(p12)),
                    B.Pos.mul(B.Pos.mul(B.PosQ.num(p1), B.PosQ.num(p2)), B.P1{}),
                    B.Pos.mul(B.PosQ.num(p1), B.PosQ.num(p2)),
                    Equal.cong(B.Pos, B.Pos, t => B.Pos.mul(B.Pos.mul(B.PosQ.num(p1), B.PosQ.num(p2)), t),
                      B.PosQ.den(p12), B.P1{}, powPosQ_den(bM1, Nat.add(e1, e2))),
                    B.Pos.mul_one_r(B.Pos.mul(B.PosQ.num(p1), B.PosQ.num(p2))))),
                Equal.trans(Nat, pos_to_nat(B.Pos.mul(B.PosQ.num(p1), B.PosQ.num(p2))),
                  N.nat_mul(pos_to_nat(B.PosQ.num(p1)), pos_to_nat(B.PosQ.num(p2))),
                  N.nat_mul(nat_pow(1n+bM1, e1), nat_pow(1n+bM1, e2)),
                  pos_to_nat_mul(B.PosQ.num(p1), B.PosQ.num(p2)),
                  Equal.trans(Nat, N.nat_mul(pos_to_nat(B.PosQ.num(p1)), pos_to_nat(B.PosQ.num(p2))),
                    N.nat_mul(nat_pow(1n+bM1, e1), pos_to_nat(B.PosQ.num(p2))),
                    N.nat_mul(nat_pow(1n+bM1, e1), nat_pow(1n+bM1, e2)),
                    Equal.cong(Nat, Nat, t => N.nat_mul(t, pos_to_nat(B.PosQ.num(p2))),
                      pos_to_nat(B.PosQ.num(p1)), nat_pow(1n+bM1, e1), powPosQ_num_nat(bM1, e1)),
                    Equal.cong(Nat, Nat, t => N.nat_mul(nat_pow(1n+bM1, e1), t),
                      pos_to_nat(B.PosQ.num(p2)), nat_pow(1n+bM1, e2), powPosQ_num_nat(bM1, e2)))))))))))

def posq_of_nat_pos(n: Nat) -> B.PosQ:
  B.PosQ.of_pos(pos_of_nat_pos(n))

def posq_ratio_nat(n: Nat, d: Nat) -> B.PosQ:
  B.PosQ{pos_of_nat_pos(n), pos_of_nat_pos(d)}

# ----------------------------------------------------------------------------
# 1. Exact p-Adic Valuation on Positive Naturals (`nat_padic_val`)
# ----------------------------------------------------------------------------

def nat_padic_val.step(+p2: Nat, +n: Nat, rec: Nat -> Nat, dr: N.DivRem<2n+p2, n>) -> Nat:
  match dr:
    case N.DR{q, r, _, _}:
      match r:
        case 0n: 1n+rec(q)
        case 1n+_: 0n

def nat_padic_val.go(fuel: Nat, +p2: Nat, +n: Nat) -> Nat:
  match fuel n:
    case 0n _: 0n
    case 1n+_ 0n: 0n
    case 1n+f1 1n+n1:
      nat_padic_val.step(p2, 1n+n1, q => nat_padic_val.go(f1, p2, q), N.nat_div_rem(1n+p2, 1n+n1))

def nat_padic_val(+p: Nat, +n: Nat) -> Nat:
  match p:
    case 0n: 0n
    case 1n: 0n
    case 2n+p2: nat_padic_val.go(n, p2, n)

type PadicDecompAt<-p: Nat, -n: Nat, -v: Nat> is Type:
  PDecompAt{
    m: Nat,
    hm_pos: N.NatLe(1n, m),
    hndiv: B.Not(N.Divides(p, m)),
    heq: {N.nat_mul(nat_pow(p, v), m) == n : Nat}
  }

def PadicDecomp(p: Nat, n: Nat) -> Type:
  PadicDecompAt<p, n, nat_padic_val(p, n)>

def nat_padic_decomp.q_lt(+p2: Nat, +n1: Nat, +q: Nat, hq_pos: N.NatLe(1n, q),
  hmul: {N.nat_mul(2n+p2, q) == 1n+n1 : Nat}) -> N.NatLt(q, 1n+n1):
  match q hq_pos hmul:
    case 0n B.ExIntro{+d, hd} _:
      B.Empty.elim(N.NatLt(0n, 1n+n1), N.nat_succ_ne_zero(d, hd))
    case 1n+q1 _ h1:
      B.ExIntro{Nat.add(q1, N.nat_mul(p2, 1n+q1)),
        Equal.trans(Nat, 1n+Nat.add(1n+q1, Nat.add(q1, N.nat_mul(p2, 1n+q1))),
          Nat.add(1n+q1, 1n+Nat.add(q1, N.nat_mul(p2, 1n+q1))), 1n+n1,
          Equal.sym(Nat, Nat.add(1n+q1, 1n+Nat.add(q1, N.nat_mul(p2, 1n+q1))),
            1n+Nat.add(1n+q1, Nat.add(q1, N.nat_mul(p2, 1n+q1))),
            N.nat_add_succ_r(1n+q1, Nat.add(q1, N.nat_mul(p2, 1n+q1)))),
          h1)}

def nat_padic_decomp.q_le(+n1: Nat, +f1: Nat, +q: Nat, hlt: N.NatLt(q, 1n+n1), hle: N.NatLe(1n+n1, 1n+f1)) ->
  N.NatLe(q, f1):
  match hlt hle:
    case B.ExIntro{+dq, hdq} B.ExIntro{+df, hdf}:
      +h1 = Equal.trans(Nat, 1n+Nat.add(q, Nat.add(dq, df)), Nat.add(1n+Nat.add(q, dq), df), 1n+f1,
        Equal.cong(Nat, Nat, t => 1n+t, Nat.add(q, Nat.add(dq, df)), Nat.add(Nat.add(q, dq), df),
          Equal.sym(Nat, Nat.add(Nat.add(q, dq), df), Nat.add(q, Nat.add(dq, df)), N.nat_add_assoc(q, dq, df))),
        Equal.trans(Nat, Nat.add(1n+Nat.add(q, dq), df), Nat.add(1n+n1, df), 1n+f1,
          Equal.cong(Nat, Nat, t => Nat.add(t, df), 1n+Nat.add(q, dq), 1n+n1, hdq), hdf))
      B.ExIntro{Nat.add(dq, df), N.nat_succ_inj(Nat.add(q, Nat.add(dq, df)), f1, h1)}

def nat_padic_decomp.lift(+p2: Nat, +n1: Nat, +q: Nat, +v: Nat,
  hmul: {N.nat_mul(2n+p2, q) == 1n+n1 : Nat},
  dec: PadicDecompAt<2n+p2, q, v>) -> PadicDecompAt<2n+p2, 1n+n1, 1n+v>:
  match dec:
    case PDecompAt{+m, hm_pos, hndiv, hqm}:
      PDecompAt{m, hm_pos, hndiv,
        Equal.trans(Nat, N.nat_mul(N.nat_mul(2n+p2, nat_pow(2n+p2, v)), m),
          N.nat_mul(2n+p2, N.nat_mul(nat_pow(2n+p2, v), m)), 1n+n1,
          N.nat_mul_assoc(2n+p2, nat_pow(2n+p2, v), m),
          Equal.trans(Nat, N.nat_mul(2n+p2, N.nat_mul(nat_pow(2n+p2, v), m)),
            N.nat_mul(2n+p2, q), 1n+n1,
            Equal.cong(Nat, Nat, t => N.nat_mul(2n+p2, t), N.nat_mul(nat_pow(2n+p2, v), m), q, hqm), hmul))}

def nat_padic_decomp.step(+f1: Nat, +p2: Nat, +n1: Nat,
  rec: @+q: Nat -> N.NatLe(1n, q) -> N.NatLe(q, f1) -> PadicDecompAt<2n+p2, q, nat_padic_val.go(f1, p2, q)>,
  hle: N.NatLe(1n+n1, 1n+f1),
  dr: N.DivRem<2n+p2, 1n+n1>) ->
  PadicDecompAt<2n+p2, 1n+n1, nat_padic_val.step(p2, 1n+n1, q => nat_padic_val.go(f1, p2, q), dr)>:
  match dr:
    case N.DR{+q, +r, hlt, heq}:
      match r hlt heq:
        case 0n _ h0:
          +hmul = Equal.trans(Nat, N.nat_mul(2n+p2, q), Nat.add(N.nat_mul(2n+p2, q), 0n), 1n+n1,
            Equal.sym(Nat, Nat.add(N.nat_mul(2n+p2, q), 0n), N.nat_mul(2n+p2, q), N.nat_add_zero_r(N.nat_mul(2n+p2, q))), h0)
          +hq_pos = nat_mul_pos_factor_r(2n+p2, q,
            B.Eq.subst(Nat, t => N.NatLe(1n, t), 1n+n1, N.nat_mul(2n+p2, q),
              Equal.sym(Nat, N.nat_mul(2n+p2, q), 1n+n1, hmul), B.ExIntro{n1, {==}}))
          +hq_lt = nat_padic_decomp.q_lt(p2, n1, q, hq_pos, hmul)
          +hq_le = nat_padic_decomp.q_le(n1, f1, q, hq_lt, hle)
          nat_padic_decomp.lift(p2, n1, q, nat_padic_val.go(f1, p2, q), hmul, rec(q, hq_pos, hq_le))
        case 1n+r1 hlt1 heq1:
          PDecompAt{1n+n1, B.ExIntro{n1, {==}},
            hdiv => N.div_bool_false_of_dr(1n+p2, 1n+n1, N.DR{q, 1n+r1, hlt1, heq1}, {==}, hdiv),
            N.nat_add_zero_r(1n+n1)}

def nat_padic_decomp.go(+fuel: Nat, +p2: Nat, +n: Nat, hpos: N.NatLe(1n, n), hle: N.NatLe(n, fuel)) ->
  PadicDecompAt<2n+p2, n, nat_padic_val.go(fuel, p2, n)>:
  match fuel n hpos hle:
    case _ 0n B.ExIntro{+d, hd} _:
      B.Empty.elim(PadicDecompAt<2n+p2, 0n, nat_padic_val.go(fuel, p2, 0n)>, N.nat_succ_ne_zero(d, hd))
    case 0n 1n+n1 _ B.ExIntro{+d, hd}:
      B.Empty.elim(PadicDecompAt<2n+p2, 1n+n1, 0n>, N.nat_succ_ne_zero(Nat.add(n1, d), hd))
    case 1n+f1 1n+n1 _ hle1:
      nat_padic_decomp.step(f1, p2, n1,
        q => hp => hl => nat_padic_decomp.go(f1, p2, q, hp, hl),
        hle1, N.nat_div_rem(1n+p2, 1n+n1))

def nat_padic_decomp(+p: Nat, +n: Nat, +hp: N.IsPrime(p), hpos: N.NatLe(1n, n)) -> PadicDecomp(p, n):
  match p hp:
    case 0n hf: B.Empty.elim(PadicDecomp(0n, n), N.bool_false_ne_true(hf))
    case 1n hf: B.Empty.elim(PadicDecomp(1n, n), N.bool_false_ne_true(hf))
    case 2n+p2 _: nat_padic_decomp.go(n, p2, n, hpos, N.nat_le_refl(n))

# Uniqueness of p-adic decomposition (`v1 == v2` and `m1 == m2`)
def nat_padic_val_unique.cmp(+p: Nat, +n: Nat, +v1: Nat, +m1: Nat, +v2: Nat, +m2: Nat,
  +hp_pos: N.NatLe(1n, p),
  hndiv1: B.Not(N.Divides(p, m1)), hndiv2: B.Not(N.Divides(p, m2)),
  heq12: {N.nat_mul(nat_pow(p, v1), m1) == N.nat_mul(nat_pow(p, v2), m2) : Nat},
  cmp: B.POr<&2, &2, {v1 == v2 : Nat}, B.POr<&2, &2, N.NatLt(v1, v2), N.NatLt(v2, v1)>>) ->
  B.PAnd<&2, &2, {v1 == v2 : Nat}, {m1 == m2 : Nat}>:
  match cmp:
    case B.OrL{+hv}:
      +hm_mul = Equal.trans(Nat, N.nat_mul(nat_pow(p, v1), m1), N.nat_mul(nat_pow(p, v2), m2), N.nat_mul(nat_pow(p, v1), m2),
        heq12, Equal.cong(Nat, Nat, t => N.nat_mul(nat_pow(p, t), m2), v2, v1, Equal.sym(Nat, v1, v2, hv)))
      B.AndIntro{hv, nat_mul_cancel_pos(nat_pow(p, v1), m1, m2, nat_pow_pos(p, v1, hp_pos), hm_mul)}
    case B.OrR{B.OrL{B.ExIntro{+d, hd}}}:
      +hv2 = Equal.trans(Nat, Nat.add(v1, 1n+d), 1n+Nat.add(v1, d), v2, N.nat_add_succ_r(v1, d), hd)
      +hstep = Equal.trans(Nat, N.nat_mul(nat_pow(p, v1), m1), N.nat_mul(nat_pow(p, v2), m2),
        N.nat_mul(nat_pow(p, v1), N.nat_mul(nat_pow(p, 1n+d), m2)),
        heq12,
        Equal.trans(Nat, N.nat_mul(nat_pow(p, v2), m2), N.nat_mul(nat_pow(p, Nat.add(v1, 1n+d)), m2),
          N.nat_mul(nat_pow(p, v1), N.nat_mul(nat_pow(p, 1n+d), m2)),
          Equal.cong(Nat, Nat, t => N.nat_mul(nat_pow(p, t), m2), v2, Nat.add(v1, 1n+d), Equal.sym(Nat, Nat.add(v1, 1n+d), v2, hv2)),
          Equal.trans(Nat, N.nat_mul(nat_pow(p, Nat.add(v1, 1n+d)), m2),
            N.nat_mul(N.nat_mul(nat_pow(p, v1), nat_pow(p, 1n+d)), m2),
            N.nat_mul(nat_pow(p, v1), N.nat_mul(nat_pow(p, 1n+d), m2)),
            Equal.cong(Nat, Nat, t => N.nat_mul(t, m2), nat_pow(p, Nat.add(v1, 1n+d)),
              N.nat_mul(nat_pow(p, v1), nat_pow(p, 1n+d)), nat_pow_add(p, v1, 1n+d)),
            N.nat_mul_assoc(nat_pow(p, v1), nat_pow(p, 1n+d), m2))))
      +hm1 = nat_mul_cancel_pos(nat_pow(p, v1), m1, N.nat_mul(nat_pow(p, 1n+d), m2), nat_pow_pos(p, v1, hp_pos), hstep)
      +hdiv1 = {B.ExIntro{N.nat_mul(nat_pow(p, d), m2),
        Equal.trans(Nat, N.nat_mul(p, N.nat_mul(nat_pow(p, d), m2)),
          N.nat_mul(N.nat_mul(p, nat_pow(p, d)), m2), m1,
          Equal.sym(Nat, N.nat_mul(N.nat_mul(p, nat_pow(p, d)), m2), N.nat_mul(p, N.nat_mul(nat_pow(p, d), m2)),
            N.nat_mul_assoc(p, nat_pow(p, d), m2)),
          Equal.sym(Nat, m1, N.nat_mul(nat_pow(p, 1n+d), m2), hm1))} : N.Divides(p, m1)}
      B.Empty.elim(B.PAnd<&2, &2, {v1 == v2 : Nat}, {m1 == m2 : Nat}>, hndiv1(hdiv1))
    case B.OrR{B.OrR{B.ExIntro{+d, hd}}}:
      +hv1 = Equal.trans(Nat, Nat.add(v2, 1n+d), 1n+Nat.add(v2, d), v1, N.nat_add_succ_r(v2, d), hd)
      +hstep = Equal.trans(Nat, N.nat_mul(nat_pow(p, v2), m2), N.nat_mul(nat_pow(p, v1), m1),
        N.nat_mul(nat_pow(p, v2), N.nat_mul(nat_pow(p, 1n+d), m1)),
        Equal.sym(Nat, N.nat_mul(nat_pow(p, v1), m1), N.nat_mul(nat_pow(p, v2), m2), heq12),
        Equal.trans(Nat, N.nat_mul(nat_pow(p, v1), m1), N.nat_mul(nat_pow(p, Nat.add(v2, 1n+d)), m1),
          N.nat_mul(nat_pow(p, v2), N.nat_mul(nat_pow(p, 1n+d), m1)),
          Equal.cong(Nat, Nat, t => N.nat_mul(nat_pow(p, t), m1), v1, Nat.add(v2, 1n+d), Equal.sym(Nat, Nat.add(v2, 1n+d), v1, hv1)),
          Equal.trans(Nat, N.nat_mul(nat_pow(p, Nat.add(v2, 1n+d)), m1),
            N.nat_mul(N.nat_mul(nat_pow(p, v2), nat_pow(p, 1n+d)), m1),
            N.nat_mul(nat_pow(p, v2), N.nat_mul(nat_pow(p, 1n+d), m1)),
            Equal.cong(Nat, Nat, t => N.nat_mul(t, m1), nat_pow(p, Nat.add(v2, 1n+d)),
              N.nat_mul(nat_pow(p, v2), nat_pow(p, 1n+d)), nat_pow_add(p, v2, 1n+d)),
            N.nat_mul_assoc(nat_pow(p, v2), nat_pow(p, 1n+d), m1))))
      +hm2 = nat_mul_cancel_pos(nat_pow(p, v2), m2, N.nat_mul(nat_pow(p, 1n+d), m1), nat_pow_pos(p, v2, hp_pos), hstep)
      +hdiv2 = {B.ExIntro{N.nat_mul(nat_pow(p, d), m1),
        Equal.trans(Nat, N.nat_mul(p, N.nat_mul(nat_pow(p, d), m1)),
          N.nat_mul(N.nat_mul(p, nat_pow(p, d)), m1), m2,
          Equal.sym(Nat, N.nat_mul(N.nat_mul(p, nat_pow(p, d)), m1), N.nat_mul(p, N.nat_mul(nat_pow(p, d), m1)),
            N.nat_mul_assoc(p, nat_pow(p, d), m1)),
          Equal.sym(Nat, m2, N.nat_mul(nat_pow(p, 1n+d), m1), hm2))} : N.Divides(p, m2)}
      B.Empty.elim(B.PAnd<&2, &2, {v1 == v2 : Nat}, {m1 == m2 : Nat}>, hndiv2(hdiv2))

def nat_padic_decomp_unique(+p: Nat, +n: Nat, +v1: Nat, +m1: Nat, +v2: Nat, +m2: Nat,
  +hp: N.IsPrime(p),
  hndiv1: B.Not(N.Divides(p, m1)), hndiv2: B.Not(N.Divides(p, m2)),
  heq1: {N.nat_mul(nat_pow(p, v1), m1) == n : Nat},
  heq2: {N.nat_mul(nat_pow(p, v2), m2) == n : Nat}) ->
  B.PAnd<&2, &2, {v1 == v2 : Nat}, {m1 == m2 : Nat}>:
  nat_padic_val_unique.cmp(p, n, v1, m1, v2, m2, nat_le_of_ge2(p, N.prime_ge2(p, hp)),
    hndiv1, hndiv2,
    Equal.trans(Nat, N.nat_mul(nat_pow(p, v1), m1), n, N.nat_mul(nat_pow(p, v2), m2),
      heq1, Equal.sym(Nat, N.nat_mul(nat_pow(p, v2), m2), n, heq2)),
    N.nat_trichotomy(v1, v2))

def nat_padic_val_unique.from_decomp(+p: Nat, +n: Nat, +v: Nat, +m: Nat,
  +hp: N.IsPrime(p), hndiv: B.Not(N.Divides(p, m)),
  heq: {N.nat_mul(nat_pow(p, v), m) == n : Nat},
  dec: PadicDecomp(p, n)) -> {nat_padic_val(p, n) == v : Nat}:
  match dec:
    case PDecompAt{+m0, _, hndiv0, heq0}:
      B.PAnd.fst(&2, &2, {nat_padic_val(p, n) == v : Nat}, {m0 == m : Nat},
        nat_padic_decomp_unique(p, n, nat_padic_val(p, n), m0, v, m, hp, hndiv0, hndiv, heq0, heq))

def nat_padic_val_unique(+p: Nat, +n: Nat, +v: Nat, +m: Nat,
  +hp: N.IsPrime(p), hn_pos: N.NatLe(1n, n),
  hndiv: B.Not(N.Divides(p, m)),
  heq: {N.nat_mul(nat_pow(p, v), m) == n : Nat}) -> {nat_padic_val(p, n) == v : Nat}:
  nat_padic_val_unique.from_decomp(p, n, v, m, hp, hndiv, heq, nat_padic_decomp(p, n, hp, hn_pos))

# --- Exact Laws of `nat_padic_val` ---

def prime_not_div_one(+p: Nat, +hp: N.IsPrime(p), hdiv: N.Divides(p, 1n)) -> Empty:
  N.prime_not_one(p, N.prime_ge2(p, hp), N.div_one_eq_one(p, hdiv))

def nat_padic_val_one(+p: Nat, +hp: N.IsPrime(p)) -> {nat_padic_val(p, 1n) == 0n : Nat}:
  nat_padic_val_unique(p, 1n, 0n, 1n, hp, B.ExIntro{0n, {==}},
    hdiv => prime_not_div_one(p, hp, hdiv), {==})

def nat_padic_val_prime_self(+p: Nat, +hp: N.IsPrime(p)) -> {nat_padic_val(p, p) == 1n : Nat}:
  nat_padic_val_unique(p, p, 1n, 1n, hp, nat_le_of_ge2(p, N.prime_ge2(p, hp)),
    hdiv => prime_not_div_one(p, hp, hdiv),
    Equal.trans(Nat, N.nat_mul(nat_pow(p, 1n), 1n), nat_pow(p, 1n), p,
      N.nat_mul_one_r(nat_pow(p, 1n)), nat_pow_one(p)))

def nat_padic_val_prime_ne(+p: Nat, +q: Nat, +hp: N.IsPrime(p), +hq: N.IsPrime(q),
  hne: B.Not({p == q : Nat})) -> {nat_padic_val(p, q) == 0n : Nat}:
  nat_padic_val_unique(p, q, 0n, q, hp, nat_le_of_ge2(q, N.prime_ge2(q, hq)),
    hdiv => hne(N.prime_divides_prime_eq(p, q, hp, hq, hdiv)),
    N.nat_add_zero_r(q))

def nat_padic_val_mul.not_div(-p: Nat, -ma: Nat, -mb: Nat,
  hna: B.Not(N.Divides(p, ma)), hnb: B.Not(N.Divides(p, mb)),
  split: B.POr<&2, &2, N.Divides(p, ma), N.Divides(p, mb)>) -> Empty:
  match split:
    case B.OrL{ha}: hna(ha)
    case B.OrR{hb}: hnb(hb)

def nat_padic_val_mul.go(+p: Nat, +a: Nat, +b: Nat, +hp: N.IsPrime(p),
  ha: N.NatLe(1n, a), hb: N.NatLe(1n, b),
  da: PadicDecomp(p, a), db: PadicDecomp(p, b)) ->
  {nat_padic_val(p, N.nat_mul(a, b)) == Nat.add(nat_padic_val(p, a), nat_padic_val(p, b)) : Nat}:
  match da db:
    case PDecompAt{+ma, _, hna, hea} PDecompAt{+mb, _, hnb, heb}:
      +va = nat_padic_val(p, a)
      +vb = nat_padic_val(p, b)
      +heq_ab = Equal.trans(Nat, N.nat_mul(nat_pow(p, Nat.add(va, vb)), N.nat_mul(ma, mb)),
        N.nat_mul(N.nat_mul(nat_pow(p, va), nat_pow(p, vb)), N.nat_mul(ma, mb)), N.nat_mul(a, b),
        Equal.cong(Nat, Nat, t => N.nat_mul(t, N.nat_mul(ma, mb)),
          nat_pow(p, Nat.add(va, vb)), N.nat_mul(nat_pow(p, va), nat_pow(p, vb)), nat_pow_add(p, va, vb)),
        Equal.trans(Nat, N.nat_mul(N.nat_mul(nat_pow(p, va), nat_pow(p, vb)), N.nat_mul(ma, mb)),
          N.nat_mul(N.nat_mul(nat_pow(p, va), ma), N.nat_mul(nat_pow(p, vb), mb)), N.nat_mul(a, b),
          nat_mul4(nat_pow(p, va), nat_pow(p, vb), ma, mb),
          Equal.trans(Nat, N.nat_mul(N.nat_mul(nat_pow(p, va), ma), N.nat_mul(nat_pow(p, vb), mb)),
            N.nat_mul(a, N.nat_mul(nat_pow(p, vb), mb)), N.nat_mul(a, b),
            Equal.cong(Nat, Nat, t => N.nat_mul(t, N.nat_mul(nat_pow(p, vb), mb)),
              N.nat_mul(nat_pow(p, va), ma), a, hea),
            Equal.cong(Nat, Nat, t => N.nat_mul(a, t), N.nat_mul(nat_pow(p, vb), mb), b, heb))))
      nat_padic_val_unique(p, N.nat_mul(a, b), Nat.add(va, vb), N.nat_mul(ma, mb), hp,
        nat_mul_pos(a, b, ha, hb),
        hdiv => nat_padic_val_mul.not_div(p, ma, mb, hna, hnb, N.prime_divides_mul(p, hp, ma, mb, hdiv)),
        heq_ab)

def nat_padic_val_mul(+p: Nat, +a: Nat, +b: Nat, +hp: N.IsPrime(p),
  +ha: N.NatLe(1n, a), +hb: N.NatLe(1n, b)) ->
  {nat_padic_val(p, N.nat_mul(a, b)) == Nat.add(nat_padic_val(p, a), nat_padic_val(p, b)) : Nat}:
  nat_padic_val_mul.go(p, a, b, hp, ha, hb, nat_padic_decomp(p, a, hp, ha), nat_padic_decomp(p, b, hp, hb))

def nat_padic_val_pow(+p: Nat, +a: Nat, +k: Nat, +hp: N.IsPrime(p), +ha: N.NatLe(1n, a)) ->
  {nat_padic_val(p, nat_pow(a, k)) == N.nat_mul(k, nat_padic_val(p, a)) : Nat}:
  match k:
    case 0n: nat_padic_val_one(p, hp)
    case 1n+k1:
      Equal.trans(Nat, nat_padic_val(p, N.nat_mul(a, nat_pow(a, k1))),
        Nat.add(nat_padic_val(p, a), nat_padic_val(p, nat_pow(a, k1))),
        Nat.add(nat_padic_val(p, a), N.nat_mul(k1, nat_padic_val(p, a))),
        nat_padic_val_mul(p, a, nat_pow(a, k1), hp, ha, nat_pow_pos(a, k1, ha)),
        Equal.cong(Nat, Nat, t => Nat.add(nat_padic_val(p, a), t),
          nat_padic_val(p, nat_pow(a, k1)), N.nat_mul(k1, nat_padic_val(p, a)),
          nat_padic_val_pow(p, a, k1, hp, ha)))

def nat_padic_val_pow_self(+p: Nat, +k: Nat, +hp: N.IsPrime(p)) -> {nat_padic_val(p, nat_pow(p, k)) == k : Nat}:
  Equal.trans(Nat, nat_padic_val(p, nat_pow(p, k)), N.nat_mul(k, nat_padic_val(p, p)), k,
    nat_padic_val_pow(p, p, k, hp, nat_le_of_ge2(p, N.prime_ge2(p, hp))),
    Equal.trans(Nat, N.nat_mul(k, nat_padic_val(p, p)), N.nat_mul(k, 1n), k,
      Equal.cong(Nat, Nat, t => N.nat_mul(k, t), nat_padic_val(p, p), 1n, nat_padic_val_prime_self(p, hp)),
      N.nat_mul_one_r(k)))

# Divisibility characterization: `p^k | n <-> k <= v_p(n)`
def nat_padic_pow_div_imp_le(+p: Nat, +k: Nat, +n: Nat, +hp: N.IsPrime(p),
  hn: N.NatLe(1n, n), hdiv: N.Divides(nat_pow(p, k), n)) -> N.NatLe(k, nat_padic_val(p, n)):
  match hdiv:
    case B.ExIntro{+q, +hq}:
      +hq_pos = nat_mul_pos_factor_r(nat_pow(p, k), q,
        B.Eq.subst(Nat, t => N.NatLe(1n, t), n, N.nat_mul(nat_pow(p, k), q),
          Equal.sym(Nat, N.nat_mul(nat_pow(p, k), q), n, hq), hn))
      +hp_pos = nat_le_of_ge2(p, N.prime_ge2(p, hp))
      +hv = Equal.trans(Nat, Nat.add(k, nat_padic_val(p, q)),
        Nat.add(nat_padic_val(p, nat_pow(p, k)), nat_padic_val(p, q)), nat_padic_val(p, n),
        Equal.cong(Nat, Nat, t => Nat.add(t, nat_padic_val(p, q)), k, nat_padic_val(p, nat_pow(p, k)),
          Equal.sym(Nat, nat_padic_val(p, nat_pow(p, k)), k, nat_padic_val_pow_self(p, k, hp))),
        Equal.trans(Nat, Nat.add(nat_padic_val(p, nat_pow(p, k)), nat_padic_val(p, q)),
          nat_padic_val(p, N.nat_mul(nat_pow(p, k), q)), nat_padic_val(p, n),
          Equal.sym(Nat, nat_padic_val(p, N.nat_mul(nat_pow(p, k), q)),
            Nat.add(nat_padic_val(p, nat_pow(p, k)), nat_padic_val(p, q)),
            nat_padic_val_mul(p, nat_pow(p, k), q, hp, nat_pow_pos(p, k, hp_pos), hq_pos)),
          Equal.cong(Nat, Nat, t => nat_padic_val(p, t), N.nat_mul(nat_pow(p, k), q), n, hq)))
      B.ExIntro{nat_padic_val(p, q), hv}

def nat_padic_le_imp_pow_div.go(+p: Nat, +k: Nat, +n: Nat,
  hle: N.NatLe(k, nat_padic_val(p, n)), dec: PadicDecomp(p, n)) -> N.Divides(nat_pow(p, k), n):
  match hle dec:
    case B.ExIntro{+d, hd} PDecompAt{+m, _, _, hm}:
      B.ExIntro{N.nat_mul(nat_pow(p, d), m),
        Equal.trans(Nat, N.nat_mul(nat_pow(p, k), N.nat_mul(nat_pow(p, d), m)),
          N.nat_mul(N.nat_mul(nat_pow(p, k), nat_pow(p, d)), m), n,
          Equal.sym(Nat, N.nat_mul(N.nat_mul(nat_pow(p, k), nat_pow(p, d)), m),
            N.nat_mul(nat_pow(p, k), N.nat_mul(nat_pow(p, d), m)),
            N.nat_mul_assoc(nat_pow(p, k), nat_pow(p, d), m)),
          Equal.trans(Nat, N.nat_mul(N.nat_mul(nat_pow(p, k), nat_pow(p, d)), m),
            N.nat_mul(nat_pow(p, Nat.add(k, d)), m), n,
            Equal.cong(Nat, Nat, t => N.nat_mul(t, m),
              N.nat_mul(nat_pow(p, k), nat_pow(p, d)), nat_pow(p, Nat.add(k, d)),
              Equal.sym(Nat, nat_pow(p, Nat.add(k, d)), N.nat_mul(nat_pow(p, k), nat_pow(p, d)), nat_pow_add(p, k, d))),
            Equal.trans(Nat, N.nat_mul(nat_pow(p, Nat.add(k, d)), m),
              N.nat_mul(nat_pow(p, nat_padic_val(p, n)), m), n,
              Equal.cong(Nat, Nat, t => N.nat_mul(nat_pow(p, t), m), Nat.add(k, d), nat_padic_val(p, n), hd), hm)))}

def nat_padic_le_imp_pow_div(+p: Nat, +k: Nat, +n: Nat, +hp: N.IsPrime(p),
  hn: N.NatLe(1n, n), hle: N.NatLe(k, nat_padic_val(p, n))) -> N.Divides(nat_pow(p, k), n):
  nat_padic_le_imp_pow_div.go(p, k, n, hle, nat_padic_decomp(p, n, hp, hn))

def nat_padic_pow_div_iff(+p: Nat, +k: Nat, +n: Nat, +hp: N.IsPrime(p), +hn: N.NatLe(1n, n)) ->
  B.PAnd<&0, &0,
    N.Divides(nat_pow(p, k), n) -> N.NatLe(k, nat_padic_val(p, n)),
    N.NatLe(k, nat_padic_val(p, n)) -> N.Divides(nat_pow(p, k), n)>:
  B.AndIntro{
    hdiv => nat_padic_pow_div_imp_le(p, k, n, hp, hn, hdiv),
    hle => nat_padic_le_imp_pow_div(p, k, n, hp, hn, hle)}

def nat_padic_val_le_of_div(+p: Nat, +a: Nat, +b: Nat, +hp: N.IsPrime(p),
  +ha: N.NatLe(1n, a), +hb: N.NatLe(1n, b), hdiv: N.Divides(a, b)) ->
  N.NatLe(nat_padic_val(p, a), nat_padic_val(p, b)):
  nat_padic_pow_div_imp_le(p, nat_padic_val(p, a), b, hp, hb,
    N.div_trans(nat_pow(p, nat_padic_val(p, a)), a, b,
      nat_padic_le_imp_pow_div(p, nat_padic_val(p, a), a, hp, ha, N.nat_le_refl(nat_padic_val(p, a))), hdiv))

# Ultrametric sum and difference bounds on `Nat`
def nat_padic_val_add_ge_min(+p: Nat, +a: Nat, +b: Nat, +hp: N.IsPrime(p),
  +ha: N.NatLe(1n, a), +hb: N.NatLe(1n, b)) ->
  N.NatLe(nat_min(nat_padic_val(p, a), nat_padic_val(p, b)), nat_padic_val(p, Nat.add(a, b))):
  +k = nat_min(nat_padic_val(p, a), nat_padic_val(p, b))
  +hda = nat_padic_le_imp_pow_div(p, k, a, hp, ha, nat_min_le_l(nat_padic_val(p, a), nat_padic_val(p, b)))
  +hdb = nat_padic_le_imp_pow_div(p, k, b, hp, hb, nat_min_le_r(nat_padic_val(p, a), nat_padic_val(p, b)))
  nat_padic_pow_div_imp_le(p, k, Nat.add(a, b), hp, nat_add_pos_l(a, b, ha), N.div_add(nat_pow(p, k), a, b, hda, hdb))

def nat_padic_val_diff_ge_min(+p: Nat, +a: Nat, +b: Nat, +c: Nat, +hp: N.IsPrime(p),
  +ha: N.NatLe(1n, a), +hb: N.NatLe(1n, b), +hc: N.NatLe(1n, c),
  heq: {Nat.add(a, c) == b : Nat}) ->
  N.NatLe(nat_min(nat_padic_val(p, a), nat_padic_val(p, b)), nat_padic_val(p, c)):
  +k = nat_min(nat_padic_val(p, a), nat_padic_val(p, b))
  +hda = nat_padic_le_imp_pow_div(p, k, a, hp, ha, nat_min_le_l(nat_padic_val(p, a), nat_padic_val(p, b)))
  +hdb = nat_padic_le_imp_pow_div(p, k, b, hp, hb, nat_min_le_r(nat_padic_val(p, a), nat_padic_val(p, b)))
  +hdac = N.div_rew_r(nat_pow(p, k), b, Nat.add(a, c), Equal.sym(Nat, Nat.add(a, c), b, heq), hdb)
  nat_padic_pow_div_imp_le(p, k, c, hp, hc, N.div_sub_eq(nat_pow(p, k), a, c, hda, hdac))

# ----------------------------------------------------------------------------
# 2. Exact p-Adic Valuation & Rational p-Adic Norm on `B.PosQ` and `B.Q`
# ----------------------------------------------------------------------------

def posq_padic_val(+p: Nat, +x: B.PosQ) -> B.Z:
  B.PosQ{num, den} = x
  B.Z{bnat_of_nat(nat_padic_val(p, pos_to_nat(num))),
      bnat_of_nat(nat_padic_val(p, pos_to_nat(den)))}

def posq_padic_norm(+p: Nat, +x: B.PosQ) -> B.PosQ:
  B.PosQ{num, den} = x
  +pM1 = N.nat_pred(p)
  B.PosQ.mul(W.powPosQ(pM1, nat_padic_val(p, pos_to_nat(den))),
             B.PosQ.inv(W.powPosQ(pM1, nat_padic_val(p, pos_to_nat(num)))))

def posq_inv_num(+x: B.PosQ) -> {B.PosQ.num(B.PosQ.inv(x)) == B.PosQ.den(x) : B.Pos}:
  match x:
    case B.PosQ{_, _}: {==}

def posq_inv_den(+x: B.PosQ) -> {B.PosQ.den(B.PosQ.inv(x)) == B.PosQ.num(x) : B.Pos}:
  match x:
    case B.PosQ{_, _}: {==}

def pow_ratio_num_nat(+bM1: Nat, +e_num: Nat, +e_den: Nat) ->
  {pos_to_nat(B.PosQ.num(B.PosQ.mul(W.powPosQ(bM1, e_num), B.PosQ.inv(W.powPosQ(bM1, e_den))))) == nat_pow(1n+bM1, e_num) : Nat}:
  +a = W.powPosQ(bM1, e_num)
  +b = W.powPosQ(bM1, e_den)
  Equal.trans(Nat, pos_to_nat(B.PosQ.num(B.PosQ.mul(a, B.PosQ.inv(b)))),
    pos_to_nat(B.Pos.mul(B.PosQ.num(a), B.PosQ.num(B.PosQ.inv(b)))), nat_pow(1n+bM1, e_num),
    Equal.cong(B.Pos, Nat, pos_to_nat, B.PosQ.num(B.PosQ.mul(a, B.PosQ.inv(b))),
      B.Pos.mul(B.PosQ.num(a), B.PosQ.num(B.PosQ.inv(b))), posq_mul_num(a, B.PosQ.inv(b))),
    Equal.trans(Nat, pos_to_nat(B.Pos.mul(B.PosQ.num(a), B.PosQ.num(B.PosQ.inv(b)))),
      pos_to_nat(B.PosQ.num(a)), nat_pow(1n+bM1, e_num),
      Equal.cong(B.Pos, Nat, pos_to_nat, B.Pos.mul(B.PosQ.num(a), B.PosQ.num(B.PosQ.inv(b))), B.PosQ.num(a),
        Equal.trans(B.Pos, B.Pos.mul(B.PosQ.num(a), B.PosQ.num(B.PosQ.inv(b))),
          B.Pos.mul(B.PosQ.num(a), B.P1{}), B.PosQ.num(a),
          Equal.cong(B.Pos, B.Pos, t => B.Pos.mul(B.PosQ.num(a), t),
            B.PosQ.num(B.PosQ.inv(b)), B.P1{},
            Equal.trans(B.Pos, B.PosQ.num(B.PosQ.inv(b)), B.PosQ.den(b), B.P1{},
              posq_inv_num(b), powPosQ_den(bM1, e_den))),
          B.Pos.mul_one_r(B.PosQ.num(a)))),
      powPosQ_num_nat(bM1, e_num)))

def pow_ratio_den_nat(+bM1: Nat, +e_num: Nat, +e_den: Nat) ->
  {pos_to_nat(B.PosQ.den(B.PosQ.mul(W.powPosQ(bM1, e_num), B.PosQ.inv(W.powPosQ(bM1, e_den))))) == nat_pow(1n+bM1, e_den) : Nat}:
  +a = W.powPosQ(bM1, e_num)
  +b = W.powPosQ(bM1, e_den)
  Equal.trans(Nat, pos_to_nat(B.PosQ.den(B.PosQ.mul(a, B.PosQ.inv(b)))),
    pos_to_nat(B.Pos.mul(B.PosQ.den(a), B.PosQ.den(B.PosQ.inv(b)))), nat_pow(1n+bM1, e_den),
    Equal.cong(B.Pos, Nat, pos_to_nat, B.PosQ.den(B.PosQ.mul(a, B.PosQ.inv(b))),
      B.Pos.mul(B.PosQ.den(a), B.PosQ.den(B.PosQ.inv(b))), posq_mul_den(a, B.PosQ.inv(b))),
    Equal.trans(Nat, pos_to_nat(B.Pos.mul(B.PosQ.den(a), B.PosQ.den(B.PosQ.inv(b)))),
      pos_to_nat(B.PosQ.num(b)), nat_pow(1n+bM1, e_den),
      Equal.cong(B.Pos, Nat, pos_to_nat, B.Pos.mul(B.PosQ.den(a), B.PosQ.den(B.PosQ.inv(b))), B.PosQ.num(b),
        Equal.trans(B.Pos, B.Pos.mul(B.PosQ.den(a), B.PosQ.den(B.PosQ.inv(b))),
          B.Pos.mul(B.P1{}, B.PosQ.num(b)), B.PosQ.num(b),
          Equal.trans(B.Pos, B.Pos.mul(B.PosQ.den(a), B.PosQ.den(B.PosQ.inv(b))),
            B.Pos.mul(B.P1{}, B.PosQ.den(B.PosQ.inv(b))), B.Pos.mul(B.P1{}, B.PosQ.num(b)),
            Equal.cong(B.Pos, B.Pos, t => B.Pos.mul(t, B.PosQ.den(B.PosQ.inv(b))),
              B.PosQ.den(a), B.P1{}, powPosQ_den(bM1, e_num)),
            Equal.cong(B.Pos, B.Pos, t => B.Pos.mul(B.P1{}, t),
              B.PosQ.den(B.PosQ.inv(b)), B.PosQ.num(b), posq_inv_den(b))),
          {==})),
      powPosQ_num_nat(bM1, e_den)))

def posq_padic_norm_num_nat(+p: Nat, +x: B.PosQ, +hp: N.IsPrime(p)) ->
  {pos_to_nat(B.PosQ.num(posq_padic_norm(p, x))) == nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))) : Nat}:
  match x:
    case B.PosQ{num, den}:
      +hsp = nat_succ_pred(p, nat_le_of_ge2(p, N.prime_ge2(p, hp)))
      Equal.trans(Nat,
        pos_to_nat(B.PosQ.num(posq_padic_norm(p, B.PosQ{num, den}))),
        nat_pow(1n+N.nat_pred(p), nat_padic_val(p, pos_to_nat(den))),
        nat_pow(p, nat_padic_val(p, pos_to_nat(den))),
        pow_ratio_num_nat(N.nat_pred(p), nat_padic_val(p, pos_to_nat(den)), nat_padic_val(p, pos_to_nat(num))),
        Equal.cong(Nat, Nat, t => nat_pow(t, nat_padic_val(p, pos_to_nat(den))), 1n+N.nat_pred(p), p, hsp))

def posq_padic_norm_den_nat(+p: Nat, +x: B.PosQ, +hp: N.IsPrime(p)) ->
  {pos_to_nat(B.PosQ.den(posq_padic_norm(p, x))) == nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))) : Nat}:
  match x:
    case B.PosQ{num, den}:
      +hsp = nat_succ_pred(p, nat_le_of_ge2(p, N.prime_ge2(p, hp)))
      Equal.trans(Nat,
        pos_to_nat(B.PosQ.den(posq_padic_norm(p, B.PosQ{num, den}))),
        nat_pow(1n+N.nat_pred(p), nat_padic_val(p, pos_to_nat(num))),
        nat_pow(p, nat_padic_val(p, pos_to_nat(num))),
        pow_ratio_den_nat(N.nat_pred(p), nat_padic_val(p, pos_to_nat(den)), nat_padic_val(p, pos_to_nat(num))),
        Equal.cong(Nat, Nat, t => nat_pow(t, nat_padic_val(p, pos_to_nat(num))), 1n+N.nat_pred(p), p, hsp))

# Order equivalence: `|x|_p <= |y|_p <-> v_p(y) <= v_p(x)` on `B.PosQ`!
def posq_padic_norm_le_of_val_le(+p: Nat, +x: B.PosQ, +y: B.PosQ, +hp: N.IsPrime(p),
  hval: B.Z.le(posq_padic_val(p, y), posq_padic_val(p, x))) ->
  B.PosQ.le(posq_padic_norm(p, x), posq_padic_norm(p, y)):
  match x y hval:
    case B.PosQ{xn, xd} B.PosQ{yn, yd} hval:
      +vxn = nat_padic_val(p, pos_to_nat(xn))
      +vxd = nat_padic_val(p, pos_to_nat(xd))
      +vyn = nat_padic_val(p, pos_to_nat(yn))
      +vyd = nat_padic_val(p, pos_to_nat(yd))
      +hle_bnat = B.BNat.le_rw(
        B.BNat.add(bnat_of_nat(vyn), bnat_of_nat(vxd)), bnat_of_nat(Nat.add(vxd, vyn)),
        B.BNat.add(bnat_of_nat(vxn), bnat_of_nat(vyd)), bnat_of_nat(Nat.add(vyd, vxn)),
        Equal.trans(B.BNat, B.BNat.add(bnat_of_nat(vyn), bnat_of_nat(vxd)),
          B.BNat.add(bnat_of_nat(vxd), bnat_of_nat(vyn)), bnat_of_nat(Nat.add(vxd, vyn)),
          B.BNat.add_comm(bnat_of_nat(vyn), bnat_of_nat(vxd)),
          Equal.sym(B.BNat, bnat_of_nat(Nat.add(vxd, vyn)), B.BNat.add(bnat_of_nat(vxd), bnat_of_nat(vyn)), bnat_of_nat_add(vxd, vyn))),
        Equal.trans(B.BNat, B.BNat.add(bnat_of_nat(vxn), bnat_of_nat(vyd)),
          B.BNat.add(bnat_of_nat(vyd), bnat_of_nat(vxn)), bnat_of_nat(Nat.add(vyd, vxn)),
          B.BNat.add_comm(bnat_of_nat(vxn), bnat_of_nat(vyd)),
          Equal.sym(B.BNat, bnat_of_nat(Nat.add(vyd, vxn)), B.BNat.add(bnat_of_nat(vyd), bnat_of_nat(vxn)), bnat_of_nat_add(vyd, vxn))),
        hval)
      +hle_nat = nat_le_of_bnat_of_nat_le(Nat.add(vxd, vyn), Nat.add(vyd, vxn), hle_bnat)
      +hle_pow = nat_pow_le_mono(p, Nat.add(vxd, vyn), Nat.add(vyd, vxn), nat_le_of_ge2(p, N.prime_ge2(p, hp)), hle_nat)
      +nx = posq_padic_norm(p, B.PosQ{xn, xd})
      +ny = posq_padic_norm(p, B.PosQ{yn, yd})
      +eL = Equal.trans(Nat, nat_pow(p, Nat.add(vxd, vyn)), N.nat_mul(nat_pow(p, vxd), nat_pow(p, vyn)),
        N.nat_mul(pos_to_nat(B.PosQ.num(nx)), pos_to_nat(B.PosQ.den(ny))),
        nat_pow_add(p, vxd, vyn),
        Equal.trans(Nat, N.nat_mul(nat_pow(p, vxd), nat_pow(p, vyn)),
          N.nat_mul(pos_to_nat(B.PosQ.num(nx)), nat_pow(p, vyn)),
          N.nat_mul(pos_to_nat(B.PosQ.num(nx)), pos_to_nat(B.PosQ.den(ny))),
          Equal.cong(Nat, Nat, t => N.nat_mul(t, nat_pow(p, vyn)), nat_pow(p, vxd), pos_to_nat(B.PosQ.num(nx)),
            Equal.sym(Nat, pos_to_nat(B.PosQ.num(nx)), nat_pow(p, vxd), posq_padic_norm_num_nat(p, B.PosQ{xn, xd}, hp))),
          Equal.cong(Nat, Nat, t => N.nat_mul(pos_to_nat(B.PosQ.num(nx)), t), nat_pow(p, vyn), pos_to_nat(B.PosQ.den(ny)),
            Equal.sym(Nat, pos_to_nat(B.PosQ.den(ny)), nat_pow(p, vyn), posq_padic_norm_den_nat(p, B.PosQ{yn, yd}, hp)))))
      +eR = Equal.trans(Nat, nat_pow(p, Nat.add(vyd, vxn)), N.nat_mul(nat_pow(p, vyd), nat_pow(p, vxn)),
        N.nat_mul(pos_to_nat(B.PosQ.num(ny)), pos_to_nat(B.PosQ.den(nx))),
        nat_pow_add(p, vyd, vxn),
        Equal.trans(Nat, N.nat_mul(nat_pow(p, vyd), nat_pow(p, vxn)),
          N.nat_mul(pos_to_nat(B.PosQ.num(ny)), nat_pow(p, vxn)),
          N.nat_mul(pos_to_nat(B.PosQ.num(ny)), pos_to_nat(B.PosQ.den(nx))),
          Equal.cong(Nat, Nat, t => N.nat_mul(t, nat_pow(p, vxn)), nat_pow(p, vyd), pos_to_nat(B.PosQ.num(ny)),
            Equal.sym(Nat, pos_to_nat(B.PosQ.num(ny)), nat_pow(p, vyd), posq_padic_norm_num_nat(p, B.PosQ{yn, yd}, hp))),
          Equal.cong(Nat, Nat, t => N.nat_mul(pos_to_nat(B.PosQ.num(ny)), t), nat_pow(p, vxn), pos_to_nat(B.PosQ.den(nx)),
            Equal.sym(Nat, pos_to_nat(B.PosQ.den(nx)), nat_pow(p, vxn), posq_padic_norm_den_nat(p, B.PosQ{xn, xd}, hp)))))
      posq_le_of_nat_le(nx, ny,
        B.Eq.subst(Nat, t => N.NatLe(t, N.nat_mul(pos_to_nat(B.PosQ.num(ny)), pos_to_nat(B.PosQ.den(nx)))),
          nat_pow(p, Nat.add(vxd, vyn)), N.nat_mul(pos_to_nat(B.PosQ.num(nx)), pos_to_nat(B.PosQ.den(ny))), eL,
          B.Eq.subst(Nat, t => N.NatLe(nat_pow(p, Nat.add(vxd, vyn)), t),
            nat_pow(p, Nat.add(vyd, vxn)), N.nat_mul(pos_to_nat(B.PosQ.num(ny)), pos_to_nat(B.PosQ.den(nx))), eR, hle_pow)))

def posq_padic_val_le_of_norm_le(+p: Nat, +x: B.PosQ, +y: B.PosQ, +hp: N.IsPrime(p),
  hnorm: B.PosQ.le(posq_padic_norm(p, x), posq_padic_norm(p, y))) ->
  B.Z.le(posq_padic_val(p, y), posq_padic_val(p, x)):
  match x y hnorm:
    case B.PosQ{xn, xd} B.PosQ{yn, yd} hnorm:
      +vxn = nat_padic_val(p, pos_to_nat(xn))
      +vxd = nat_padic_val(p, pos_to_nat(xd))
      +vyn = nat_padic_val(p, pos_to_nat(yn))
      +vyd = nat_padic_val(p, pos_to_nat(yd))
      +nx = posq_padic_norm(p, B.PosQ{xn, xd})
      +ny = posq_padic_norm(p, B.PosQ{yn, yd})
      +hnat = nat_le_of_posq_le(nx, ny, hnorm)
      +eL = Equal.trans(Nat, N.nat_mul(pos_to_nat(B.PosQ.num(nx)), pos_to_nat(B.PosQ.den(ny))),
        N.nat_mul(nat_pow(p, vxd), nat_pow(p, vyn)), nat_pow(p, Nat.add(vxd, vyn)),
        Equal.trans(Nat, N.nat_mul(pos_to_nat(B.PosQ.num(nx)), pos_to_nat(B.PosQ.den(ny))),
          N.nat_mul(nat_pow(p, vxd), pos_to_nat(B.PosQ.den(ny))), N.nat_mul(nat_pow(p, vxd), nat_pow(p, vyn)),
          Equal.cong(Nat, Nat, t => N.nat_mul(t, pos_to_nat(B.PosQ.den(ny))),
            pos_to_nat(B.PosQ.num(nx)), nat_pow(p, vxd), posq_padic_norm_num_nat(p, B.PosQ{xn, xd}, hp)),
          Equal.cong(Nat, Nat, t => N.nat_mul(nat_pow(p, vxd), t),
            pos_to_nat(B.PosQ.den(ny)), nat_pow(p, vyn), posq_padic_norm_den_nat(p, B.PosQ{yn, yd}, hp))),
        Equal.sym(Nat, nat_pow(p, Nat.add(vxd, vyn)), N.nat_mul(nat_pow(p, vxd), nat_pow(p, vyn)), nat_pow_add(p, vxd, vyn)))
      +eR = Equal.trans(Nat, N.nat_mul(pos_to_nat(B.PosQ.num(ny)), pos_to_nat(B.PosQ.den(nx))),
        N.nat_mul(nat_pow(p, vyd), nat_pow(p, vxn)), nat_pow(p, Nat.add(vyd, vxn)),
        Equal.trans(Nat, N.nat_mul(pos_to_nat(B.PosQ.num(ny)), pos_to_nat(B.PosQ.den(nx))),
          N.nat_mul(nat_pow(p, vyd), pos_to_nat(B.PosQ.den(nx))), N.nat_mul(nat_pow(p, vyd), nat_pow(p, vxn)),
          Equal.cong(Nat, Nat, t => N.nat_mul(t, pos_to_nat(B.PosQ.den(nx))),
            pos_to_nat(B.PosQ.num(ny)), nat_pow(p, vyd), posq_padic_norm_num_nat(p, B.PosQ{yn, yd}, hp)),
          Equal.cong(Nat, Nat, t => N.nat_mul(nat_pow(p, vyd), t),
            pos_to_nat(B.PosQ.den(nx)), nat_pow(p, vxn), posq_padic_norm_den_nat(p, B.PosQ{xn, xd}, hp))),
        Equal.sym(Nat, nat_pow(p, Nat.add(vyd, vxn)), N.nat_mul(nat_pow(p, vyd), nat_pow(p, vxn)), nat_pow_add(p, vyd, vxn)))
      +hle_pow = B.Eq.subst(Nat, t => N.NatLe(t, nat_pow(p, Nat.add(vyd, vxn))),
        N.nat_mul(pos_to_nat(B.PosQ.num(nx)), pos_to_nat(B.PosQ.den(ny))), nat_pow(p, Nat.add(vxd, vyn)), eL,
        B.Eq.subst(Nat, t => N.NatLe(N.nat_mul(pos_to_nat(B.PosQ.num(nx)), pos_to_nat(B.PosQ.den(ny))), t),
          N.nat_mul(pos_to_nat(B.PosQ.num(ny)), pos_to_nat(B.PosQ.den(nx))), nat_pow(p, Nat.add(vyd, vxn)), eR, hnat))
      +hle_exp = nat_pow_le_rev(p, Nat.add(vxd, vyn), Nat.add(vyd, vxn), N.prime_ge2(p, hp), hle_pow)
      B.BNat.le_rw(
        bnat_of_nat(Nat.add(vxd, vyn)), B.BNat.add(bnat_of_nat(vyn), bnat_of_nat(vxd)),
        bnat_of_nat(Nat.add(vyd, vxn)), B.BNat.add(bnat_of_nat(vxn), bnat_of_nat(vyd)),
        Equal.trans(B.BNat, bnat_of_nat(Nat.add(vxd, vyn)), B.BNat.add(bnat_of_nat(vxd), bnat_of_nat(vyn)),
          B.BNat.add(bnat_of_nat(vyn), bnat_of_nat(vxd)), bnat_of_nat_add(vxd, vyn), B.BNat.add_comm(bnat_of_nat(vxd), bnat_of_nat(vyn))),
        Equal.trans(B.BNat, bnat_of_nat(Nat.add(vyd, vxn)), B.BNat.add(bnat_of_nat(vyd), bnat_of_nat(vxn)),
          B.BNat.add(bnat_of_nat(vxn), bnat_of_nat(vyd)), bnat_of_nat_add(vyd, vxn), B.BNat.add_comm(bnat_of_nat(vyd), bnat_of_nat(vxn))),
        bnat_le_of_nat_le(Nat.add(vxd, vyn), Nat.add(vyd, vxn), hle_exp))

def posq_padic_norm_eq_of_val_eq(+p: Nat, +x: B.PosQ, +y: B.PosQ, +hp: N.IsPrime(p),
  +hval: B.Z.eq(posq_padic_val(p, x), posq_padic_val(p, y))) ->
  B.PosQ.eq(posq_padic_norm(p, x), posq_padic_norm(p, y)):
  B.PosQ.le_antisymm(posq_padic_norm(p, x), posq_padic_norm(p, y),
    posq_padic_norm_le_of_val_le(p, x, y, hp, B.Z.le_of_eq(posq_padic_val(p, y), posq_padic_val(p, x),
      B.Z.eq_sym(posq_padic_val(p, x), posq_padic_val(p, y), hval))),
    posq_padic_norm_le_of_val_le(p, y, x, hp, B.Z.le_of_eq(posq_padic_val(p, x), posq_padic_val(p, y), hval)))

# Congruence, multiplicativity, inversion, and powers on `B.PosQ`
def posq_padic_val_congr(+p: Nat, +x: B.PosQ, +y: B.PosQ, +hp: N.IsPrime(p),
  heq: B.PosQ.eq(x, y)) -> B.Z.eq(posq_padic_val(p, x), posq_padic_val(p, y)):
  match x y heq:
    case B.PosQ{xn, xd} B.PosQ{yn, yd} heq:
      +hnat = Equal.trans(Nat, N.nat_mul(pos_to_nat(xn), pos_to_nat(yd)), pos_to_nat(B.Pos.mul(xn, yd)),
        N.nat_mul(pos_to_nat(yn), pos_to_nat(xd)),
        Equal.sym(Nat, pos_to_nat(B.Pos.mul(xn, yd)), N.nat_mul(pos_to_nat(xn), pos_to_nat(yd)), pos_to_nat_mul(xn, yd)),
        Equal.trans(Nat, pos_to_nat(B.Pos.mul(xn, yd)), pos_to_nat(B.Pos.mul(yn, xd)),
          N.nat_mul(pos_to_nat(yn), pos_to_nat(xd)),
          Equal.cong(B.Pos, Nat, pos_to_nat, B.Pos.mul(xn, yd), B.Pos.mul(yn, xd), heq),
          pos_to_nat_mul(yn, xd)))
      +hval = Equal.trans(Nat, Nat.add(nat_padic_val(p, pos_to_nat(xn)), nat_padic_val(p, pos_to_nat(yd))),
        nat_padic_val(p, N.nat_mul(pos_to_nat(xn), pos_to_nat(yd))),
        Nat.add(nat_padic_val(p, pos_to_nat(yn)), nat_padic_val(p, pos_to_nat(xd))),
        Equal.sym(Nat, nat_padic_val(p, N.nat_mul(pos_to_nat(xn), pos_to_nat(yd))),
          Nat.add(nat_padic_val(p, pos_to_nat(xn)), nat_padic_val(p, pos_to_nat(yd))),
          nat_padic_val_mul(p, pos_to_nat(xn), pos_to_nat(yd), hp, pos_to_nat_pos(xn), pos_to_nat_pos(yd))),
        Equal.trans(Nat, nat_padic_val(p, N.nat_mul(pos_to_nat(xn), pos_to_nat(yd))),
          nat_padic_val(p, N.nat_mul(pos_to_nat(yn), pos_to_nat(xd))),
          Nat.add(nat_padic_val(p, pos_to_nat(yn)), nat_padic_val(p, pos_to_nat(xd))),
          Equal.cong(Nat, Nat, t => nat_padic_val(p, t),
            N.nat_mul(pos_to_nat(xn), pos_to_nat(yd)), N.nat_mul(pos_to_nat(yn), pos_to_nat(xd)), hnat),
          nat_padic_val_mul(p, pos_to_nat(yn), pos_to_nat(xd), hp, pos_to_nat_pos(yn), pos_to_nat_pos(xd))))
      Equal.trans(B.BNat,
        B.BNat.add(bnat_of_nat(nat_padic_val(p, pos_to_nat(xn))), bnat_of_nat(nat_padic_val(p, pos_to_nat(yd)))),
        bnat_of_nat(Nat.add(nat_padic_val(p, pos_to_nat(xn)), nat_padic_val(p, pos_to_nat(yd)))),
        B.BNat.add(bnat_of_nat(nat_padic_val(p, pos_to_nat(yn))), bnat_of_nat(nat_padic_val(p, pos_to_nat(xd)))),
        Equal.sym(B.BNat, bnat_of_nat(Nat.add(nat_padic_val(p, pos_to_nat(xn)), nat_padic_val(p, pos_to_nat(yd)))),
          B.BNat.add(bnat_of_nat(nat_padic_val(p, pos_to_nat(xn))), bnat_of_nat(nat_padic_val(p, pos_to_nat(yd)))),
          bnat_of_nat_add(nat_padic_val(p, pos_to_nat(xn)), nat_padic_val(p, pos_to_nat(yd)))),
        Equal.trans(B.BNat,
          bnat_of_nat(Nat.add(nat_padic_val(p, pos_to_nat(xn)), nat_padic_val(p, pos_to_nat(yd)))),
          bnat_of_nat(Nat.add(nat_padic_val(p, pos_to_nat(yn)), nat_padic_val(p, pos_to_nat(xd)))),
          B.BNat.add(bnat_of_nat(nat_padic_val(p, pos_to_nat(yn))), bnat_of_nat(nat_padic_val(p, pos_to_nat(xd)))),
          Equal.cong(Nat, B.BNat, bnat_of_nat,
            Nat.add(nat_padic_val(p, pos_to_nat(xn)), nat_padic_val(p, pos_to_nat(yd))),
            Nat.add(nat_padic_val(p, pos_to_nat(yn)), nat_padic_val(p, pos_to_nat(xd))), hval),
          bnat_of_nat_add(nat_padic_val(p, pos_to_nat(yn)), nat_padic_val(p, pos_to_nat(xd)))))

def posq_padic_norm_congr(+p: Nat, +x: B.PosQ, +y: B.PosQ, +hp: N.IsPrime(p),
  heq: B.PosQ.eq(x, y)) -> B.PosQ.eq(posq_padic_norm(p, x), posq_padic_norm(p, y)):
  posq_padic_norm_eq_of_val_eq(p, x, y, hp, posq_padic_val_congr(p, x, y, hp, heq))

def posq_padic_val_one(+p: Nat, +hp: N.IsPrime(p)) -> B.Z.eq(posq_padic_val(p, B.PosQ.one()), B.Z.zero()):
  +h0 = nat_padic_val_one(p, hp)
  +eb = Equal.cong(Nat, B.BNat, bnat_of_nat, nat_padic_val(p, 1n), 0n, h0)
  B.Z.eq_rw(B.Z{B.BZ{}, B.BZ{}}, posq_padic_val(p, B.PosQ.one()), B.Z.zero(), B.Z.zero(),
    B.Z.mk_cong(B.BZ{}, bnat_of_nat(nat_padic_val(p, 1n)), B.BZ{}, bnat_of_nat(nat_padic_val(p, 1n)),
      Equal.sym(B.BNat, bnat_of_nat(nat_padic_val(p, 1n)), B.BZ{}, eb),
      Equal.sym(B.BNat, bnat_of_nat(nat_padic_val(p, 1n)), B.BZ{}, eb)),
    {==}, B.Z.eq_refl(B.Z.zero()))

def posq_padic_norm_one(+p: Nat, +hp: N.IsPrime(p)) -> B.PosQ.eq(posq_padic_norm(p, B.PosQ.one()), B.PosQ.one()):
  +h0 = nat_padic_val_one(p, hp)
  +pM1 = N.nat_pred(p)
  +h = Equal.cong(Nat, B.PosQ, e => B.PosQ.mul(W.powPosQ(pM1, e), B.PosQ.inv(W.powPosQ(pM1, e))),
    nat_padic_val(p, 1n), 0n, h0)
  B.Eq.subst(B.PosQ, t => B.PosQ.eq(t, B.PosQ.one()), B.PosQ.one(), posq_padic_norm(p, B.PosQ.one()),
    Equal.sym(B.PosQ, posq_padic_norm(p, B.PosQ.one()), B.PosQ.one(), h), B.PosQ.eq_refl(B.PosQ.one()))

def posq_padic_val_mul(+p: Nat, +x: B.PosQ, +y: B.PosQ, +hp: N.IsPrime(p)) ->
  B.Z.eq(posq_padic_val(p, B.PosQ.mul(x, y)), B.Z.add(posq_padic_val(p, x), posq_padic_val(p, y))):
  match x y:
    case B.PosQ{xn, xd} B.PosQ{yn, yd}:
      +hn = Equal.trans(Nat, nat_padic_val(p, pos_to_nat(B.Pos.mul(xn, yn))),
        nat_padic_val(p, N.nat_mul(pos_to_nat(xn), pos_to_nat(yn))),
        Nat.add(nat_padic_val(p, pos_to_nat(xn)), nat_padic_val(p, pos_to_nat(yn))),
        Equal.cong(Nat, Nat, t => nat_padic_val(p, t), pos_to_nat(B.Pos.mul(xn, yn)),
          N.nat_mul(pos_to_nat(xn), pos_to_nat(yn)), pos_to_nat_mul(xn, yn)),
        nat_padic_val_mul(p, pos_to_nat(xn), pos_to_nat(yn), hp, pos_to_nat_pos(xn), pos_to_nat_pos(yn)))
      +hd = Equal.trans(Nat, nat_padic_val(p, pos_to_nat(B.Pos.mul(xd, yd))),
        nat_padic_val(p, N.nat_mul(pos_to_nat(xd), pos_to_nat(yd))),
        Nat.add(nat_padic_val(p, pos_to_nat(xd)), nat_padic_val(p, pos_to_nat(yd))),
        Equal.cong(Nat, Nat, t => nat_padic_val(p, t), pos_to_nat(B.Pos.mul(xd, yd)),
          N.nat_mul(pos_to_nat(xd), pos_to_nat(yd)), pos_to_nat_mul(xd, yd)),
        nat_padic_val_mul(p, pos_to_nat(xd), pos_to_nat(yd), hp, pos_to_nat_pos(xd), pos_to_nat_pos(yd)))
      +ep = Equal.trans(B.BNat, bnat_of_nat(nat_padic_val(p, pos_to_nat(B.Pos.mul(xn, yn)))),
        bnat_of_nat(Nat.add(nat_padic_val(p, pos_to_nat(xn)), nat_padic_val(p, pos_to_nat(yn)))),
        B.BNat.add(bnat_of_nat(nat_padic_val(p, pos_to_nat(xn))), bnat_of_nat(nat_padic_val(p, pos_to_nat(yn)))),
        Equal.cong(Nat, B.BNat, bnat_of_nat, nat_padic_val(p, pos_to_nat(B.Pos.mul(xn, yn))),
          Nat.add(nat_padic_val(p, pos_to_nat(xn)), nat_padic_val(p, pos_to_nat(yn))), hn),
        bnat_of_nat_add(nat_padic_val(p, pos_to_nat(xn)), nat_padic_val(p, pos_to_nat(yn))))
      +en = Equal.trans(B.BNat, bnat_of_nat(nat_padic_val(p, pos_to_nat(B.Pos.mul(xd, yd)))),
        bnat_of_nat(Nat.add(nat_padic_val(p, pos_to_nat(xd)), nat_padic_val(p, pos_to_nat(yd)))),
        B.BNat.add(bnat_of_nat(nat_padic_val(p, pos_to_nat(xd))), bnat_of_nat(nat_padic_val(p, pos_to_nat(yd)))),
        Equal.cong(Nat, B.BNat, bnat_of_nat, nat_padic_val(p, pos_to_nat(B.Pos.mul(xd, yd))),
          Nat.add(nat_padic_val(p, pos_to_nat(xd)), nat_padic_val(p, pos_to_nat(yd))), hd),
        bnat_of_nat_add(nat_padic_val(p, pos_to_nat(xd)), nat_padic_val(p, pos_to_nat(yd))))
      +ez = B.Z.mk_cong(
        bnat_of_nat(nat_padic_val(p, pos_to_nat(B.Pos.mul(xn, yn)))),
        B.BNat.add(bnat_of_nat(nat_padic_val(p, pos_to_nat(xn))), bnat_of_nat(nat_padic_val(p, pos_to_nat(yn)))),
        bnat_of_nat(nat_padic_val(p, pos_to_nat(B.Pos.mul(xd, yd)))),
        B.BNat.add(bnat_of_nat(nat_padic_val(p, pos_to_nat(xd))), bnat_of_nat(nat_padic_val(p, pos_to_nat(yd)))),
        ep, en)
      B.Z.eq_rw(posq_padic_val(p, B.PosQ.mul(B.PosQ{xn, xd}, B.PosQ{yn, yd})),
        posq_padic_val(p, B.PosQ.mul(B.PosQ{xn, xd}, B.PosQ{yn, yd})),
        posq_padic_val(p, B.PosQ.mul(B.PosQ{xn, xd}, B.PosQ{yn, yd})),
        B.Z.add(posq_padic_val(p, B.PosQ{xn, xd}), posq_padic_val(p, B.PosQ{yn, yd})),
        {==}, ez, B.Z.eq_refl(posq_padic_val(p, B.PosQ.mul(B.PosQ{xn, xd}, B.PosQ{yn, yd}))))

def posq_padic_norm_mul(+p: Nat, +x: B.PosQ, +y: B.PosQ, +hp: N.IsPrime(p)) ->
  B.PosQ.eq(posq_padic_norm(p, B.PosQ.mul(x, y)), B.PosQ.mul(posq_padic_norm(p, x), posq_padic_norm(p, y))):
  +xy = B.PosQ.mul(x, y)
  +nxy = posq_padic_norm(p, xy)
  +nx = posq_padic_norm(p, x)
  +ny = posq_padic_norm(p, y)
  +nxy_rhs = B.PosQ.mul(nx, ny)
  +hnum_lhs = posq_padic_norm_num_nat(p, xy, hp)
  +hden_lhs = posq_padic_norm_den_nat(p, xy, hp)
  +hnum_xy = Equal.trans(Nat, pos_to_nat(B.PosQ.num(nxy)),
    nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(xy)))),
    pos_to_nat(B.PosQ.num(nxy_rhs)),
    hnum_lhs,
    Equal.trans(Nat, nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(xy)))),
      N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))), nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(y))))),
      pos_to_nat(B.PosQ.num(nxy_rhs)),
      Equal.trans(Nat, nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(xy)))),
        nat_pow(p, Nat.add(nat_padic_val(p, pos_to_nat(B.PosQ.den(x))), nat_padic_val(p, pos_to_nat(B.PosQ.den(y))))),
        N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))), nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(y))))),
        Equal.cong(Nat, Nat, t => nat_pow(p, t), nat_padic_val(p, pos_to_nat(B.PosQ.den(xy))),
          Nat.add(nat_padic_val(p, pos_to_nat(B.PosQ.den(x))), nat_padic_val(p, pos_to_nat(B.PosQ.den(y)))),
          Equal.trans(Nat, nat_padic_val(p, pos_to_nat(B.PosQ.den(xy))),
            nat_padic_val(p, N.nat_mul(pos_to_nat(B.PosQ.den(x)), pos_to_nat(B.PosQ.den(y)))),
            Nat.add(nat_padic_val(p, pos_to_nat(B.PosQ.den(x))), nat_padic_val(p, pos_to_nat(B.PosQ.den(y)))),
            Equal.cong(Nat, Nat, t => nat_padic_val(p, t), pos_to_nat(B.PosQ.den(xy)),
              N.nat_mul(pos_to_nat(B.PosQ.den(x)), pos_to_nat(B.PosQ.den(y))),
              Equal.trans(Nat, pos_to_nat(B.PosQ.den(xy)), pos_to_nat(B.Pos.mul(B.PosQ.den(x), B.PosQ.den(y))),
                N.nat_mul(pos_to_nat(B.PosQ.den(x)), pos_to_nat(B.PosQ.den(y))),
                Equal.cong(B.Pos, Nat, pos_to_nat, B.PosQ.den(xy), B.Pos.mul(B.PosQ.den(x), B.PosQ.den(y)), posq_mul_den(x, y)),
                pos_to_nat_mul(B.PosQ.den(x), B.PosQ.den(y)))),
            nat_padic_val_mul(p, pos_to_nat(B.PosQ.den(x)), pos_to_nat(B.PosQ.den(y)), hp,
              pos_to_nat_pos(B.PosQ.den(x)), pos_to_nat_pos(B.PosQ.den(y))))),
        nat_pow_add(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(x))), nat_padic_val(p, pos_to_nat(B.PosQ.den(y))))),
      Equal.sym(Nat, pos_to_nat(B.PosQ.num(nxy_rhs)),
        N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))), nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(y))))),
        Equal.trans(Nat, pos_to_nat(B.PosQ.num(nxy_rhs)),
          N.nat_mul(pos_to_nat(B.PosQ.num(nx)), pos_to_nat(B.PosQ.num(ny))),
          N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))), nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(y))))),
          Equal.trans(Nat, pos_to_nat(B.PosQ.num(nxy_rhs)), pos_to_nat(B.Pos.mul(B.PosQ.num(nx), B.PosQ.num(ny))),
            N.nat_mul(pos_to_nat(B.PosQ.num(nx)), pos_to_nat(B.PosQ.num(ny))),
            Equal.cong(B.Pos, Nat, pos_to_nat, B.PosQ.num(nxy_rhs), B.Pos.mul(B.PosQ.num(nx), B.PosQ.num(ny)), posq_mul_num(nx, ny)),
            pos_to_nat_mul(B.PosQ.num(nx), B.PosQ.num(ny))),
          Equal.trans(Nat, N.nat_mul(pos_to_nat(B.PosQ.num(nx)), pos_to_nat(B.PosQ.num(ny))),
            N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))), pos_to_nat(B.PosQ.num(ny))),
            N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))), nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(y))))),
            Equal.cong(Nat, Nat, t => N.nat_mul(t, pos_to_nat(B.PosQ.num(ny))),
              pos_to_nat(B.PosQ.num(nx)), nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))), posq_padic_norm_num_nat(p, x, hp)),
            Equal.cong(Nat, Nat, t => N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))), t),
              pos_to_nat(B.PosQ.num(ny)), nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(y)))), posq_padic_norm_num_nat(p, y, hp)))))))
  +hden_xy = Equal.trans(Nat, pos_to_nat(B.PosQ.den(nxy)),
    nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(xy)))),
    pos_to_nat(B.PosQ.den(nxy_rhs)),
    hden_lhs,
    Equal.trans(Nat, nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(xy)))),
      N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))), nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(y))))),
      pos_to_nat(B.PosQ.den(nxy_rhs)),
      Equal.trans(Nat, nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(xy)))),
        nat_pow(p, Nat.add(nat_padic_val(p, pos_to_nat(B.PosQ.num(x))), nat_padic_val(p, pos_to_nat(B.PosQ.num(y))))),
        N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))), nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(y))))),
        Equal.cong(Nat, Nat, t => nat_pow(p, t), nat_padic_val(p, pos_to_nat(B.PosQ.num(xy))),
          Nat.add(nat_padic_val(p, pos_to_nat(B.PosQ.num(x))), nat_padic_val(p, pos_to_nat(B.PosQ.num(y)))),
          Equal.trans(Nat, nat_padic_val(p, pos_to_nat(B.PosQ.num(xy))),
            nat_padic_val(p, N.nat_mul(pos_to_nat(B.PosQ.num(x)), pos_to_nat(B.PosQ.num(y)))),
            Nat.add(nat_padic_val(p, pos_to_nat(B.PosQ.num(x))), nat_padic_val(p, pos_to_nat(B.PosQ.num(y)))),
            Equal.cong(Nat, Nat, t => nat_padic_val(p, t), pos_to_nat(B.PosQ.num(xy)),
              N.nat_mul(pos_to_nat(B.PosQ.num(x)), pos_to_nat(B.PosQ.num(y))),
              Equal.trans(Nat, pos_to_nat(B.PosQ.num(xy)), pos_to_nat(B.Pos.mul(B.PosQ.num(x), B.PosQ.num(y))),
                N.nat_mul(pos_to_nat(B.PosQ.num(x)), pos_to_nat(B.PosQ.num(y))),
                Equal.cong(B.Pos, Nat, pos_to_nat, B.PosQ.num(xy), B.Pos.mul(B.PosQ.num(x), B.PosQ.num(y)), posq_mul_num(x, y)),
                pos_to_nat_mul(B.PosQ.num(x), B.PosQ.num(y)))),
            nat_padic_val_mul(p, pos_to_nat(B.PosQ.num(x)), pos_to_nat(B.PosQ.num(y)), hp,
              pos_to_nat_pos(B.PosQ.num(x)), pos_to_nat_pos(B.PosQ.num(y))))),
        nat_pow_add(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(x))), nat_padic_val(p, pos_to_nat(B.PosQ.num(y))))),
      Equal.sym(Nat, pos_to_nat(B.PosQ.den(nxy_rhs)),
        N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))), nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(y))))),
        Equal.trans(Nat, pos_to_nat(B.PosQ.den(nxy_rhs)),
          N.nat_mul(pos_to_nat(B.PosQ.den(nx)), pos_to_nat(B.PosQ.den(ny))),
          N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))), nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(y))))),
          Equal.trans(Nat, pos_to_nat(B.PosQ.den(nxy_rhs)), pos_to_nat(B.Pos.mul(B.PosQ.den(nx), B.PosQ.den(ny))),
            N.nat_mul(pos_to_nat(B.PosQ.den(nx)), pos_to_nat(B.PosQ.den(ny))),
            Equal.cong(B.Pos, Nat, pos_to_nat, B.PosQ.den(nxy_rhs), B.Pos.mul(B.PosQ.den(nx), B.PosQ.den(ny)), posq_mul_den(nx, ny)),
            pos_to_nat_mul(B.PosQ.den(nx), B.PosQ.den(ny))),
          Equal.trans(Nat, N.nat_mul(pos_to_nat(B.PosQ.den(nx)), pos_to_nat(B.PosQ.den(ny))),
            N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))), pos_to_nat(B.PosQ.den(ny))),
            N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))), nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(y))))),
            Equal.cong(Nat, Nat, t => N.nat_mul(t, pos_to_nat(B.PosQ.den(ny))),
              pos_to_nat(B.PosQ.den(nx)), nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))), posq_padic_norm_den_nat(p, x, hp)),
            Equal.cong(Nat, Nat, t => N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))), t),
              pos_to_nat(B.PosQ.den(ny)), nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(y)))), posq_padic_norm_den_nat(p, y, hp)))))))
  +en = pos_to_nat_inj(B.PosQ.num(nxy), B.PosQ.num(nxy_rhs), hnum_xy)
  +ed = pos_to_nat_inj(B.PosQ.den(nxy), B.PosQ.den(nxy_rhs), hden_xy)
  Equal.trans(B.Pos, B.Pos.mul(B.PosQ.num(nxy), B.PosQ.den(nxy_rhs)),
    B.Pos.mul(B.PosQ.num(nxy_rhs), B.PosQ.den(nxy_rhs)),
    B.Pos.mul(B.PosQ.num(nxy_rhs), B.PosQ.den(nxy)),
    Equal.cong(B.Pos, B.Pos, t => B.Pos.mul(t, B.PosQ.den(nxy_rhs)), B.PosQ.num(nxy), B.PosQ.num(nxy_rhs), en),
    Equal.cong(B.Pos, B.Pos, t => B.Pos.mul(B.PosQ.num(nxy_rhs), t), B.PosQ.den(nxy_rhs), B.PosQ.den(nxy),
      Equal.sym(B.Pos, B.PosQ.den(nxy), B.PosQ.den(nxy_rhs), ed)))

def posq_padic_val_inv(+p: Nat, +x: B.PosQ) -> B.Z.eq(posq_padic_val(p, B.PosQ.inv(x)), B.Z.neg(posq_padic_val(p, x))):
  match x:
    case B.PosQ{_, _}: B.Z.eq_refl(posq_padic_val(p, B.PosQ.inv(x)))

def posq_padic_norm_inv(+p: Nat, +x: B.PosQ, +hp: N.IsPrime(p)) ->
  B.PosQ.eq(posq_padic_norm(p, B.PosQ.inv(x)), B.PosQ.inv(posq_padic_norm(p, x))):
  +n1 = posq_padic_norm(p, B.PosQ.inv(x))
  +n2 = B.PosQ.inv(posq_padic_norm(p, x))
  +en = pos_to_nat_inj(B.PosQ.num(n1), B.PosQ.num(n2),
    Equal.trans(Nat, pos_to_nat(B.PosQ.num(n1)), nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))),
      pos_to_nat(B.PosQ.num(n2)),
      Equal.trans(Nat, pos_to_nat(B.PosQ.num(n1)), nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(B.PosQ.inv(x))))),
        nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))),
        posq_padic_norm_num_nat(p, B.PosQ.inv(x), hp),
        Equal.cong(B.Pos, Nat, t => nat_pow(p, nat_padic_val(p, pos_to_nat(t))),
          B.PosQ.den(B.PosQ.inv(x)), B.PosQ.num(x), posq_inv_den(x))),
      Equal.trans(Nat, nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))),
        pos_to_nat(B.PosQ.den(posq_padic_norm(p, x))), pos_to_nat(B.PosQ.num(n2)),
        Equal.sym(Nat, pos_to_nat(B.PosQ.den(posq_padic_norm(p, x))),
          nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))), posq_padic_norm_den_nat(p, x, hp)),
        Equal.cong(B.Pos, Nat, pos_to_nat, B.PosQ.den(posq_padic_norm(p, x)), B.PosQ.num(n2),
          Equal.sym(B.Pos, B.PosQ.num(n2), B.PosQ.den(posq_padic_norm(p, x)), posq_inv_num(posq_padic_norm(p, x)))))))
  +ed = pos_to_nat_inj(B.PosQ.den(n1), B.PosQ.den(n2),
    Equal.trans(Nat, pos_to_nat(B.PosQ.den(n1)), nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))),
      pos_to_nat(B.PosQ.den(n2)),
      Equal.trans(Nat, pos_to_nat(B.PosQ.den(n1)), nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(B.PosQ.inv(x))))),
        nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))),
        posq_padic_norm_den_nat(p, B.PosQ.inv(x), hp),
        Equal.cong(B.Pos, Nat, t => nat_pow(p, nat_padic_val(p, pos_to_nat(t))),
          B.PosQ.num(B.PosQ.inv(x)), B.PosQ.den(x), posq_inv_num(x))),
      Equal.trans(Nat, nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))),
        pos_to_nat(B.PosQ.num(posq_padic_norm(p, x))), pos_to_nat(B.PosQ.den(n2)),
        Equal.sym(Nat, pos_to_nat(B.PosQ.num(posq_padic_norm(p, x))),
          nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))), posq_padic_norm_num_nat(p, x, hp)),
        Equal.cong(B.Pos, Nat, pos_to_nat, B.PosQ.num(posq_padic_norm(p, x)), B.PosQ.den(n2),
          Equal.sym(B.Pos, B.PosQ.den(n2), B.PosQ.num(posq_padic_norm(p, x)), posq_inv_den(posq_padic_norm(p, x)))))))
  Equal.trans(B.Pos, B.Pos.mul(B.PosQ.num(n1), B.PosQ.den(n2)),
    B.Pos.mul(B.PosQ.num(n2), B.PosQ.den(n2)),
    B.Pos.mul(B.PosQ.num(n2), B.PosQ.den(n1)),
    Equal.cong(B.Pos, B.Pos, t => B.Pos.mul(t, B.PosQ.den(n2)), B.PosQ.num(n1), B.PosQ.num(n2), en),
    Equal.cong(B.Pos, B.Pos, t => B.Pos.mul(B.PosQ.num(n2), t), B.PosQ.den(n2), B.PosQ.den(n1),
      Equal.sym(B.Pos, B.PosQ.den(n1), B.PosQ.den(n2), ed)))

def posq_padic_norm_pow(+p: Nat, +x: B.PosQ, +k: Nat, +hp: N.IsPrime(p)) ->
  B.PosQ.eq(posq_padic_norm(p, B.PosQ.pow(x, k)), B.PosQ.pow(posq_padic_norm(p, x), k)):
  match k:
    case 0n: posq_padic_norm_one(p, hp)
    case 1n+k1:
      B.PosQ.eq_trans(
        posq_padic_norm(p, B.PosQ.mul(B.PosQ.pow(x, k1), x)),
        B.PosQ.mul(posq_padic_norm(p, B.PosQ.pow(x, k1)), posq_padic_norm(p, x)),
        B.PosQ.mul(B.PosQ.pow(posq_padic_norm(p, x), k1), posq_padic_norm(p, x)),
        posq_padic_norm_mul(p, B.PosQ.pow(x, k1), x, hp),
        W.PosQ.mul_congr(
          posq_padic_norm(p, B.PosQ.pow(x, k1)), B.PosQ.pow(posq_padic_norm(p, x), k1),
          posq_padic_norm(p, x), posq_padic_norm(p, x),
          posq_padic_norm_pow(p, x, k1, hp), B.PosQ.eq_refl(posq_padic_norm(p, x))))

# Integrality characterization on `B.PosQ`: `|num/den|_p <= 1 <-> v_p(den) <= v_p(num)`
def posq_padic_norm_le_one_of_val_le.z(+p: Nat, +x: B.PosQ,
  hle: N.NatLe(nat_padic_val(p, pos_to_nat(B.PosQ.den(x))), nat_padic_val(p, pos_to_nat(B.PosQ.num(x))))) ->
  B.Z.le(B.Z.zero(), posq_padic_val(p, x)):
  match x hle:
    case B.PosQ{num, den} hle:
      +vn = nat_padic_val(p, pos_to_nat(num))
      +vd = nat_padic_val(p, pos_to_nat(den))
      B.BNat.le_rw(bnat_of_nat(vd), B.BNat.add(B.BZ{}, bnat_of_nat(vd)),
        bnat_of_nat(vn), B.BNat.add(bnat_of_nat(vn), B.BZ{}),
        {==}, Equal.sym(B.BNat, B.BNat.add(bnat_of_nat(vn), B.BZ{}), bnat_of_nat(vn), B.BNat.add_zero_r(bnat_of_nat(vn))),
        bnat_le_of_nat_le(vd, vn, hle))

def posq_padic_norm_le_one_of_val_le(+p: Nat, +x: B.PosQ, +hp: N.IsPrime(p),
  hle: N.NatLe(nat_padic_val(p, pos_to_nat(B.PosQ.den(x))), nat_padic_val(p, pos_to_nat(B.PosQ.num(x))))) ->
  B.PosQ.le(posq_padic_norm(p, x), B.PosQ.one()):
  +h1 = posq_padic_norm_le_of_val_le(p, x, B.PosQ.one(), hp,
    B.Z.le_trans(posq_padic_val(p, B.PosQ.one()), B.Z.zero(), posq_padic_val(p, x),
      B.Z.le_of_eq(posq_padic_val(p, B.PosQ.one()), B.Z.zero(), posq_padic_val_one(p, hp)),
      posq_padic_norm_le_one_of_val_le.z(p, x, hle)))
  W.PosQ.le_rw(posq_padic_norm(p, x), posq_padic_norm(p, x), posq_padic_norm(p, B.PosQ.one()), B.PosQ.one(),
    B.PosQ.eq_refl(posq_padic_norm(p, x)), posq_padic_norm_one(p, hp), h1)

def posq_padic_val_le_of_norm_le_one.go(+p: Nat, +x: B.PosQ, h2: B.Z.le(B.Z.zero(), posq_padic_val(p, x))) ->
  N.NatLe(nat_padic_val(p, pos_to_nat(B.PosQ.den(x))), nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))):
  match x h2:
    case B.PosQ{num, den} h2:
      +vn = nat_padic_val(p, pos_to_nat(num))
      +vd = nat_padic_val(p, pos_to_nat(den))
      nat_le_of_bnat_of_nat_le(vd, vn,
        B.BNat.le_rw(B.BNat.add(B.BZ{}, bnat_of_nat(vd)), bnat_of_nat(vd),
          B.BNat.add(bnat_of_nat(vn), B.BZ{}), bnat_of_nat(vn),
          {==}, B.BNat.add_zero_r(bnat_of_nat(vn)), h2))

def posq_padic_val_le_of_norm_le_one(+p: Nat, +x: B.PosQ, +hp: N.IsPrime(p),
  hle: B.PosQ.le(posq_padic_norm(p, x), B.PosQ.one())) ->
  N.NatLe(nat_padic_val(p, pos_to_nat(B.PosQ.den(x))), nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))):
  +h1 = posq_padic_val_le_of_norm_le(p, x, B.PosQ.one(), hp,
    W.PosQ.le_rw(posq_padic_norm(p, x), posq_padic_norm(p, x), B.PosQ.one(), posq_padic_norm(p, B.PosQ.one()),
      B.PosQ.eq_refl(posq_padic_norm(p, x)),
      B.PosQ.eq_sym(posq_padic_norm(p, B.PosQ.one()), B.PosQ.one(), posq_padic_norm_one(p, hp)), hle))
  +h2 = B.Z.le_trans(B.Z.zero(), posq_padic_val(p, B.PosQ.one()), posq_padic_val(p, x),
    B.Z.le_of_eq(B.Z.zero(), posq_padic_val(p, B.PosQ.one()),
      B.Z.eq_sym(posq_padic_val(p, B.PosQ.one()), B.Z.zero(), posq_padic_val_one(p, hp))), h1)
  posq_padic_val_le_of_norm_le_one.go(p, x, h2)

# --- `B.Q` sign classification, `q_padic_norm`, `q_max`, `q_pow` ---

type ZNormed<-z: B.Z> is Data:
  ZNZero{heq: B.Z.eq(z, B.Z.zero())}
  ZNPos{k: B.Pos, heq: B.Z.eq(z, B.Z.of_pos(k))}
  ZNNeg{k: B.Pos, heq: B.Z.eq(z, B.Z.neg(B.Z.of_pos(k)))}

def z_classify.pos(+p: B.Pos, +n: B.Pos, w: B.Pos.CmpContWitness<EQ{}, p, n>) -> ZNormed<B.Z{B.BP{p}, B.BP{n}}>:
  match w:
    case B.CCLT{B.ExIntro{+k, e}, _}:
      ZNNeg{k, Equal.cong(B.Pos, B.BNat, t => B.BP{t}, B.Pos.add(p, k), n, e)}
    case B.CCEQ{e, _}:
      ZNZero{Equal.trans(B.BNat, B.BNat.add(B.BP{p}, B.BZ{}), B.BP{p}, B.BP{n},
        B.BNat.add_zero_r(B.BP{p}), Equal.cong(B.Pos, B.BNat, t => B.BP{t}, p, n, e))}
    case B.CCGT{B.ExIntro{+k, e}, _}:
      ZNPos{k, Equal.trans(B.BNat, B.BNat.add(B.BP{p}, B.BZ{}), B.BP{p}, B.BP{B.Pos.add(k, n)},
        B.BNat.add_zero_r(B.BP{p}),
        Equal.cong(B.Pos, B.BNat, t => B.BP{t}, p, B.Pos.add(k, n),
          Equal.trans(B.Pos, p, B.Pos.add(n, k), B.Pos.add(k, n),
            Equal.sym(B.Pos, B.Pos.add(n, k), p, e), B.Pos.add_comm(n, k))))}

def z_classify(+z: B.Z) -> ZNormed<z>:
  match z:
    case B.Z{B.BZ{}, B.BZ{}}: ZNZero{{==}}
    case B.Z{B.BP{p}, B.BZ{}}: ZNPos{p, B.Z.eq_refl(B.Z.of_pos(p))}
    case B.Z{B.BZ{}, B.BP{n}}: ZNNeg{n, B.Z.eq_refl(B.Z.neg(B.Z.of_pos(n)))}
    case B.Z{B.BP{p}, B.BP{n}}: z_classify.pos(p, n, B.Pos.cmp_cont_witness(p, n, EQ{}))

def q_padic_norm_of_zn(+p: Nat, +den: B.Pos, -z: B.Z, zn: ZNormed<z>) -> B.Q:
  match zn:
    case ZNZero{_}: B.Q.zero()
    case ZNPos{k, _}: B.Q.of_posq(posq_padic_norm(p, B.PosQ{k, den}))
    case ZNNeg{k, _}: B.Q.of_posq(posq_padic_norm(p, B.PosQ{k, den}))

def q_padic_norm(+p: Nat, +x: B.Q) -> B.Q:
  B.Q{num, den} = x
  q_padic_norm_of_zn(p, den, num, z_classify(num))

def q_pow(+x: B.Q, k: Nat) -> B.Q:
  match k:
    case 0n: B.Q.one()
    case 1n+k1: B.Q.mul(q_pow(x, k1), x)

def q_max.go(+x: B.Q, +y: B.Q, b: Bool) -> B.Q:
  match b:
    case True{}: y
    case False{}: x

def q_max(+x: B.Q, +y: B.Q) -> B.Q:
  q_max.go(x, y, B.Q.dec_le(x, y))

def q_le_max_l.go(+x: B.Q, +y: B.Q, b: Bool, hb: {B.Q.dec_le(x, y) == b : Bool}) -> B.Q.le(x, q_max.go(x, y, b)):
  match b hb:
    case True{} ht: B.Q.le_of_dec(x, y, ht)
    case False{} _: B.Q.le_refl(x)

def q_le_max_l(+x: B.Q, +y: B.Q) -> B.Q.le(x, q_max(x, y)):
  q_le_max_l.go(x, y, B.Q.dec_le(x, y), {==})

def q_le_max_r.go(+x: B.Q, +y: B.Q, b: Bool, hb: {B.Q.dec_le(x, y) == b : Bool}) -> B.Q.le(y, q_max.go(x, y, b)):
  match b hb:
    case True{} _: B.Q.le_refl(y)
    case False{} hf: B.Q.le_of_lt(y, x, B.Q.lt_of_dec(y, x, hf))

def q_le_max_r(+x: B.Q, +y: B.Q) -> B.Q.le(y, q_max(x, y)):
  q_le_max_r.go(x, y, B.Q.dec_le(x, y), {==})

def q_max_le.go(+x: B.Q, +y: B.Q, +z: B.Q, hx: B.Q.le(x, z), hy: B.Q.le(y, z), b: Bool) -> B.Q.le(q_max.go(x, y, b), z):
  match b:
    case True{}: hy
    case False{}: hx

def q_max_le(+x: B.Q, +y: B.Q, +z: B.Q, hx: B.Q.le(x, z), hy: B.Q.le(y, z)) -> B.Q.le(q_max(x, y), z):
  q_max_le.go(x, y, z, hx, hy, B.Q.dec_le(x, y))

def q_max_mono(+x1: B.Q, +x2: B.Q, +y1: B.Q, +y2: B.Q, hx: B.Q.le(x1, x2), hy: B.Q.le(y1, y2)) ->
  B.Q.le(q_max(x1, y1), q_max(x2, y2)):
  q_max_le(x1, y1, q_max(x2, y2),
    B.Q.le_trans(x1, x2, q_max(x2, y2), hx, q_le_max_l(x2, y2)),
    B.Q.le_trans(y1, y2, q_max(x2, y2), hy, q_le_max_r(x2, y2)))

def q_max_choice.go(+x: B.Q, +y: B.Q, b: Bool) ->
  B.POr<&2, &2, B.Q.eq(q_max.go(x, y, b), x), B.Q.eq(q_max.go(x, y, b), y)>:
  match b:
    case True{}: B.OrR{B.Q.eq_refl(y)}
    case False{}: B.OrL{B.Q.eq_refl(x)}

def q_max_choice(+x: B.Q, +y: B.Q) -> B.POr<&2, &2, B.Q.eq(q_max(x, y), x), B.Q.eq(q_max(x, y), y)>:
  q_max_choice.go(x, y, B.Q.dec_le(x, y))

def q_eq_of_z_eq(+z1: B.Z, +z2: B.Z, +d: B.Pos, hz: B.Z.eq(z1, z2)) -> B.Q.eq(B.Q{z1, d}, B.Q{z2, d}):
  B.Z.eq_mul_pos(d, z1, z2, hz)

def q_zero_of_z_zero(+z: B.Z, +d: B.Pos, hz: B.Z.eq(z, B.Z.zero())) -> B.Q.eq(B.Q{z, d}, B.Q.zero()):
  B.Q.eq_trans(B.Q{z, d}, B.Q{B.Z.zero(), d}, B.Q.zero(), q_eq_of_z_eq(z, B.Z.zero(), d, hz), {==})

def q_posq_ne_zero(+px: B.PosQ, h: B.Q.eq(B.Q.of_posq(px), B.Q.zero())) -> Empty:
  B.Q.lt_not_le(B.Q.zero(), B.Q.of_posq(px), B.PosQ.q_pos(px), B.Q.le_of_eq(B.Q.of_posq(px), B.Q.zero(), h))

def q_neg_posq_ne_zero(+px: B.PosQ, h: B.Q.eq(B.Q.neg(B.Q.of_posq(px)), B.Q.zero())) -> Empty:
  +h1 = B.Q.eq_trans(B.Q.of_posq(px), B.Q.neg(B.Q.neg(B.Q.of_posq(px))), B.Q.zero(),
    B.Q.eq_sym(B.Q.neg(B.Q.neg(B.Q.of_posq(px))), B.Q.of_posq(px), B.Q.neg_neg(B.Q.of_posq(px))),
    B.Q.eq_trans(B.Q.neg(B.Q.neg(B.Q.of_posq(px))), B.Q.neg(B.Q.zero()), B.Q.zero(),
      B.Q.neg_congr(B.Q.neg(B.Q.of_posq(px)), B.Q.zero(), h), {==}))
  q_posq_ne_zero(px, h1)

def q_posq_ne_neg_posq(+pa: B.PosQ, +pb: B.PosQ, h: B.Q.eq(B.Q.of_posq(pa), B.Q.neg(B.Q.of_posq(pb)))) -> Empty:
  +hsum = B.Q.eq_trans(B.Q.add(B.Q.of_posq(pa), B.Q.of_posq(pb)),
    B.Q.add(B.Q.neg(B.Q.of_posq(pb)), B.Q.of_posq(pb)), B.Q.zero(),
    B.Q.add_congr(B.Q.of_posq(pa), B.Q.neg(B.Q.of_posq(pb)), B.Q.of_posq(pb), B.Q.of_posq(pb), h, B.Q.eq_refl(B.Q.of_posq(pb))),
    B.Q.neg_add_self(B.Q.of_posq(pb)))
  B.Q.lt_not_le(B.Q.zero(), B.Q.add(B.Q.of_posq(pa), B.Q.of_posq(pb)),
    B.Q.pos_add_pos(B.Q.of_posq(pa), B.Q.of_posq(pb), B.PosQ.q_pos(pa), B.PosQ.q_pos(pb)),
    B.Q.le_of_eq(B.Q.add(B.Q.of_posq(pa), B.Q.of_posq(pb)), B.Q.zero(), hsum))

def q_neg_inj(+a: B.Q, +b: B.Q, h: B.Q.eq(B.Q.neg(a), B.Q.neg(b))) -> B.Q.eq(a, b):
  B.Q.eq_trans(a, B.Q.neg(B.Q.neg(a)), b,
    B.Q.eq_sym(B.Q.neg(B.Q.neg(a)), a, B.Q.neg_neg(a)),
    B.Q.eq_trans(B.Q.neg(B.Q.neg(a)), B.Q.neg(B.Q.neg(b)), b,
      B.Q.neg_congr(B.Q.neg(a), B.Q.neg(b), h), B.Q.neg_neg(b)))

def q_padic_norm_zero(+p: Nat) -> B.Q.eq(q_padic_norm(p, B.Q.zero()), B.Q.zero()):
  B.Q.eq_refl(B.Q.zero())

def q_padic_norm_of_posq(+p: Nat, +px: B.PosQ) -> B.Q.eq(q_padic_norm(p, B.Q.of_posq(px)), B.Q.of_posq(posq_padic_norm(p, px))):
  match px:
    case B.PosQ{_, _}: B.Q.eq_refl(B.Q.of_posq(posq_padic_norm(p, px)))

def q_padic_norm_of_neg_posq(+p: Nat, +px: B.PosQ) -> B.Q.eq(q_padic_norm(p, B.Q.neg(B.Q.of_posq(px))), B.Q.of_posq(posq_padic_norm(p, px))):
  match px:
    case B.PosQ{_, _}: B.Q.eq_refl(B.Q.of_posq(posq_padic_norm(p, px)))

def q_padic_norm_one(+p: Nat, +hp: N.IsPrime(p)) -> B.Q.eq(q_padic_norm(p, B.Q.one()), B.Q.one()):
  B.PosQ.q_eq_of_eq(posq_padic_norm(p, B.PosQ.one()), B.PosQ.one(), posq_padic_norm_one(p, hp))

def q_padic_norm_nonneg.go(+p: Nat, +den: B.Pos, -z: B.Z, zn: ZNormed<z>) -> B.Q.nonneg(q_padic_norm_of_zn(p, den, z, zn)):
  match zn:
    case ZNZero{_}: B.Q.nonneg_zero()
    case ZNPos{k, _}: B.PosQ.q_nonneg(posq_padic_norm(p, B.PosQ{k, den}))
    case ZNNeg{k, _}: B.PosQ.q_nonneg(posq_padic_norm(p, B.PosQ{k, den}))

def q_padic_norm_nonneg(+p: Nat, +x: B.Q) -> B.Q.nonneg(q_padic_norm(p, x)):
  match x:
    case B.Q{num, den}: q_padic_norm_nonneg.go(p, den, num, z_classify(num))

def q_padic_norm_congr.go(+p: Nat, +hp: N.IsPrime(p),
  +an: B.Z, +ad: B.Pos, +bn: B.Z, +bd: B.Pos,
  za: ZNormed<an>, zb: ZNormed<bn>, hab: B.Q.eq(B.Q{an, ad}, B.Q{bn, bd})) ->
  B.Q.eq(q_padic_norm_of_zn(p, ad, an, za), q_padic_norm_of_zn(p, bd, bn, zb)):
  match za zb:
    case ZNZero{_} ZNZero{_}: B.Q.eq_refl(B.Q.zero())
    case ZNZero{ha0} ZNPos{+kb, hb}:
      +h = B.Q.eq_trans(B.Q.of_posq(B.PosQ{kb, bd}), B.Q{bn, bd}, B.Q.zero(),
        B.Q.eq_sym(B.Q{bn, bd}, B.Q.of_posq(B.PosQ{kb, bd}), q_eq_of_z_eq(bn, B.Z.of_pos(kb), bd, hb)),
        B.Q.eq_trans(B.Q{bn, bd}, B.Q{an, ad}, B.Q.zero(),
          B.Q.eq_sym(B.Q{an, ad}, B.Q{bn, bd}, hab), q_zero_of_z_zero(an, ad, ha0)))
      B.Empty.elim(B.Q.eq(B.Q.zero(), B.Q.of_posq(posq_padic_norm(p, B.PosQ{kb, bd}))), q_posq_ne_zero(B.PosQ{kb, bd}, h))
    case ZNZero{ha0} ZNNeg{+kb, hb}:
      +h = B.Q.eq_trans(B.Q.neg(B.Q.of_posq(B.PosQ{kb, bd})), B.Q{bn, bd}, B.Q.zero(),
        B.Q.eq_sym(B.Q{bn, bd}, B.Q.neg(B.Q.of_posq(B.PosQ{kb, bd})), q_eq_of_z_eq(bn, B.Z.neg(B.Z.of_pos(kb)), bd, hb)),
        B.Q.eq_trans(B.Q{bn, bd}, B.Q{an, ad}, B.Q.zero(),
          B.Q.eq_sym(B.Q{an, ad}, B.Q{bn, bd}, hab), q_zero_of_z_zero(an, ad, ha0)))
      B.Empty.elim(B.Q.eq(B.Q.zero(), B.Q.of_posq(posq_padic_norm(p, B.PosQ{kb, bd}))), q_neg_posq_ne_zero(B.PosQ{kb, bd}, h))
    case ZNPos{+ka, ha} ZNZero{hb0}:
      +h = B.Q.eq_trans(B.Q.of_posq(B.PosQ{ka, ad}), B.Q{an, ad}, B.Q.zero(),
        B.Q.eq_sym(B.Q{an, ad}, B.Q.of_posq(B.PosQ{ka, ad}), q_eq_of_z_eq(an, B.Z.of_pos(ka), ad, ha)),
        B.Q.eq_trans(B.Q{an, ad}, B.Q{bn, bd}, B.Q.zero(), hab, q_zero_of_z_zero(bn, bd, hb0)))
      B.Empty.elim(B.Q.eq(B.Q.of_posq(posq_padic_norm(p, B.PosQ{ka, ad})), B.Q.zero()), q_posq_ne_zero(B.PosQ{ka, ad}, h))
    case ZNNeg{+ka, ha} ZNZero{hb0}:
      +h = B.Q.eq_trans(B.Q.neg(B.Q.of_posq(B.PosQ{ka, ad})), B.Q{an, ad}, B.Q.zero(),
        B.Q.eq_sym(B.Q{an, ad}, B.Q.neg(B.Q.of_posq(B.PosQ{ka, ad})), q_eq_of_z_eq(an, B.Z.neg(B.Z.of_pos(ka)), ad, ha)),
        B.Q.eq_trans(B.Q{an, ad}, B.Q{bn, bd}, B.Q.zero(), hab, q_zero_of_z_zero(bn, bd, hb0)))
      B.Empty.elim(B.Q.eq(B.Q.of_posq(posq_padic_norm(p, B.PosQ{ka, ad})), B.Q.zero()), q_neg_posq_ne_zero(B.PosQ{ka, ad}, h))
    case ZNPos{+ka, ha} ZNPos{+kb, hb}:
      +h = B.Q.eq_trans(B.Q.of_posq(B.PosQ{ka, ad}), B.Q{an, ad}, B.Q.of_posq(B.PosQ{kb, bd}),
        B.Q.eq_sym(B.Q{an, ad}, B.Q.of_posq(B.PosQ{ka, ad}), q_eq_of_z_eq(an, B.Z.of_pos(ka), ad, ha)),
        B.Q.eq_trans(B.Q{an, ad}, B.Q{bn, bd}, B.Q.of_posq(B.PosQ{kb, bd}), hab, q_eq_of_z_eq(bn, B.Z.of_pos(kb), bd, hb)))
      B.PosQ.q_eq_of_eq(posq_padic_norm(p, B.PosQ{ka, ad}), posq_padic_norm(p, B.PosQ{kb, bd}),
        posq_padic_norm_congr(p, B.PosQ{ka, ad}, B.PosQ{kb, bd}, hp, B.PosQ.eq_of_q_eq(B.PosQ{ka, ad}, B.PosQ{kb, bd}, h)))
    case ZNPos{+ka, ha} ZNNeg{+kb, hb}:
      +h = B.Q.eq_trans(B.Q.of_posq(B.PosQ{ka, ad}), B.Q{an, ad}, B.Q.neg(B.Q.of_posq(B.PosQ{kb, bd})),
        B.Q.eq_sym(B.Q{an, ad}, B.Q.of_posq(B.PosQ{ka, ad}), q_eq_of_z_eq(an, B.Z.of_pos(ka), ad, ha)),
        B.Q.eq_trans(B.Q{an, ad}, B.Q{bn, bd}, B.Q.neg(B.Q.of_posq(B.PosQ{kb, bd})), hab, q_eq_of_z_eq(bn, B.Z.neg(B.Z.of_pos(kb)), bd, hb)))
      B.Empty.elim(B.Q.eq(B.Q.of_posq(posq_padic_norm(p, B.PosQ{ka, ad})), B.Q.of_posq(posq_padic_norm(p, B.PosQ{kb, bd}))),
        q_posq_ne_neg_posq(B.PosQ{ka, ad}, B.PosQ{kb, bd}, h))
    case ZNNeg{+ka, ha} ZNPos{+kb, hb}:
      +h = B.Q.eq_trans(B.Q.of_posq(B.PosQ{kb, bd}), B.Q{bn, bd}, B.Q.neg(B.Q.of_posq(B.PosQ{ka, ad})),
        B.Q.eq_sym(B.Q{bn, bd}, B.Q.of_posq(B.PosQ{kb, bd}), q_eq_of_z_eq(bn, B.Z.of_pos(kb), bd, hb)),
        B.Q.eq_trans(B.Q{bn, bd}, B.Q{an, ad}, B.Q.neg(B.Q.of_posq(B.PosQ{ka, ad})),
          B.Q.eq_sym(B.Q{an, ad}, B.Q{bn, bd}, hab), q_eq_of_z_eq(an, B.Z.neg(B.Z.of_pos(ka)), ad, ha)))
      B.Empty.elim(B.Q.eq(B.Q.of_posq(posq_padic_norm(p, B.PosQ{ka, ad})), B.Q.of_posq(posq_padic_norm(p, B.PosQ{kb, bd}))),
        q_posq_ne_neg_posq(B.PosQ{kb, bd}, B.PosQ{ka, ad}, h))
    case ZNNeg{+ka, ha} ZNNeg{+kb, hb}:
      +h = B.Q.eq_trans(B.Q.neg(B.Q.of_posq(B.PosQ{ka, ad})), B.Q{an, ad}, B.Q.neg(B.Q.of_posq(B.PosQ{kb, bd})),
        B.Q.eq_sym(B.Q{an, ad}, B.Q.neg(B.Q.of_posq(B.PosQ{ka, ad})), q_eq_of_z_eq(an, B.Z.neg(B.Z.of_pos(ka)), ad, ha)),
        B.Q.eq_trans(B.Q{an, ad}, B.Q{bn, bd}, B.Q.neg(B.Q.of_posq(B.PosQ{kb, bd})), hab, q_eq_of_z_eq(bn, B.Z.neg(B.Z.of_pos(kb)), bd, hb)))
      B.PosQ.q_eq_of_eq(posq_padic_norm(p, B.PosQ{ka, ad}), posq_padic_norm(p, B.PosQ{kb, bd}),
        posq_padic_norm_congr(p, B.PosQ{ka, ad}, B.PosQ{kb, bd}, hp,
          B.PosQ.eq_of_q_eq(B.PosQ{ka, ad}, B.PosQ{kb, bd}, q_neg_inj(B.Q.of_posq(B.PosQ{ka, ad}), B.Q.of_posq(B.PosQ{kb, bd}), h))))

def q_padic_norm_congr(+p: Nat, +a: B.Q, +b: B.Q, +hp: N.IsPrime(p), hab: B.Q.eq(a, b)) ->
  B.Q.eq(q_padic_norm(p, a), q_padic_norm(p, b)):
  match a b hab:
    case B.Q{an, ad} B.Q{bn, bd} hab:
      q_padic_norm_congr.go(p, hp, an, ad, bn, bd, z_classify(an), z_classify(bn), hab)

def q_padic_norm_neg.go(+p: Nat, +hp: N.IsPrime(p), +num: B.Z, +den: B.Pos, zn: ZNormed<num>) ->
  B.Q.eq(q_padic_norm(p, B.Q.neg(B.Q{num, den})), q_padic_norm_of_zn(p, den, num, zn)):
  match zn:
    case ZNZero{hz}:
      q_padic_norm_congr(p, B.Q.neg(B.Q{num, den}), B.Q.zero(), hp,
        B.Q.eq_trans(B.Q.neg(B.Q{num, den}), B.Q.neg(B.Q.zero()), B.Q.zero(),
          B.Q.neg_congr(B.Q{num, den}, B.Q.zero(), q_zero_of_z_zero(num, den, hz)), {==}))
    case ZNPos{+k, hk}:
      B.Q.eq_trans(q_padic_norm(p, B.Q.neg(B.Q{num, den})),
        q_padic_norm(p, B.Q.neg(B.Q.of_posq(B.PosQ{k, den}))),
        B.Q.of_posq(posq_padic_norm(p, B.PosQ{k, den})),
        q_padic_norm_congr(p, B.Q.neg(B.Q{num, den}), B.Q.neg(B.Q.of_posq(B.PosQ{k, den})), hp,
          B.Q.neg_congr(B.Q{num, den}, B.Q.of_posq(B.PosQ{k, den}), q_eq_of_z_eq(num, B.Z.of_pos(k), den, hk))),
        q_padic_norm_of_neg_posq(p, B.PosQ{k, den}))
    case ZNNeg{+k, hk}:
      B.Q.eq_trans(q_padic_norm(p, B.Q.neg(B.Q{num, den})),
        q_padic_norm(p, B.Q.of_posq(B.PosQ{k, den})),
        B.Q.of_posq(posq_padic_norm(p, B.PosQ{k, den})),
        q_padic_norm_congr(p, B.Q.neg(B.Q{num, den}), B.Q.of_posq(B.PosQ{k, den}), hp,
          B.Q.eq_trans(B.Q.neg(B.Q{num, den}), B.Q.neg(B.Q.neg(B.Q.of_posq(B.PosQ{k, den}))), B.Q.of_posq(B.PosQ{k, den}),
            B.Q.neg_congr(B.Q{num, den}, B.Q.neg(B.Q.of_posq(B.PosQ{k, den})), q_eq_of_z_eq(num, B.Z.neg(B.Z.of_pos(k)), den, hk)),
            B.Q.neg_neg(B.Q.of_posq(B.PosQ{k, den})))),
        q_padic_norm_of_posq(p, B.PosQ{k, den}))

def q_padic_norm_neg(+p: Nat, +x: B.Q, +hp: N.IsPrime(p)) -> B.Q.eq(q_padic_norm(p, B.Q.neg(x)), q_padic_norm(p, x)):
  match x:
    case B.Q{num, den}: q_padic_norm_neg.go(p, hp, num, den, z_classify(num))

def q_padic_norm_mul.go(+p: Nat, +hp: N.IsPrime(p),
  +an: B.Z, +ad: B.Pos, +bn: B.Z, +bd: B.Pos, za: ZNormed<an>, +zb: ZNormed<bn>) ->
  B.Q.eq(q_padic_norm(p, B.Q.mul(B.Q{an, ad}, B.Q{bn, bd})),
         B.Q.mul(q_padic_norm_of_zn(p, ad, an, za), q_padic_norm_of_zn(p, bd, bn, zb))):
  match za zb:
    case ZNZero{ha0} +zb:
      +a = {B.Q{an, ad} : B.Q}
      +b = {B.Q{bn, bd} : B.Q}
      +hm = B.Q.eq_trans(B.Q.mul(a, b), B.Q.mul(B.Q.zero(), b), B.Q.zero(),
        B.Q.mul_congr(a, B.Q.zero(), b, b, q_zero_of_z_zero(an, ad, ha0), B.Q.eq_refl(b)),
        B.Q.mul_zero_l(b))
      B.Q.eq_trans(q_padic_norm(p, B.Q.mul(a, b)), B.Q.zero(), B.Q.mul(B.Q.zero(), q_padic_norm_of_zn(p, bd, bn, zb)),
        q_padic_norm_congr(p, B.Q.mul(a, b), B.Q.zero(), hp, hm),
        B.Q.eq_sym(B.Q.mul(B.Q.zero(), q_padic_norm_of_zn(p, bd, bn, zb)), B.Q.zero(), B.Q.mul_zero_l(q_padic_norm_of_zn(p, bd, bn, zb))))
    case ZNPos{+ka, _} ZNZero{hb0}:
      +a = {B.Q{an, ad} : B.Q}
      +b = {B.Q{bn, bd} : B.Q}
      +hm = B.Q.eq_trans(B.Q.mul(a, b), B.Q.mul(a, B.Q.zero()), B.Q.zero(),
        B.Q.mul_congr(a, a, b, B.Q.zero(), B.Q.eq_refl(a), q_zero_of_z_zero(bn, bd, hb0)),
        B.Q.mul_zero_r(a))
      B.Q.eq_trans(q_padic_norm(p, B.Q.mul(a, b)), B.Q.zero(), B.Q.mul(B.Q.of_posq(posq_padic_norm(p, B.PosQ{ka, ad})), B.Q.zero()),
        q_padic_norm_congr(p, B.Q.mul(a, b), B.Q.zero(), hp, hm),
        B.Q.eq_sym(B.Q.mul(B.Q.of_posq(posq_padic_norm(p, B.PosQ{ka, ad})), B.Q.zero()), B.Q.zero(),
          B.Q.mul_zero_r(B.Q.of_posq(posq_padic_norm(p, B.PosQ{ka, ad})))))
    case ZNNeg{+ka, _} ZNZero{hb0}:
      +a = {B.Q{an, ad} : B.Q}
      +b = {B.Q{bn, bd} : B.Q}
      +hm = B.Q.eq_trans(B.Q.mul(a, b), B.Q.mul(a, B.Q.zero()), B.Q.zero(),
        B.Q.mul_congr(a, a, b, B.Q.zero(), B.Q.eq_refl(a), q_zero_of_z_zero(bn, bd, hb0)),
        B.Q.mul_zero_r(a))
      B.Q.eq_trans(q_padic_norm(p, B.Q.mul(a, b)), B.Q.zero(), B.Q.mul(B.Q.of_posq(posq_padic_norm(p, B.PosQ{ka, ad})), B.Q.zero()),
        q_padic_norm_congr(p, B.Q.mul(a, b), B.Q.zero(), hp, hm),
        B.Q.eq_sym(B.Q.mul(B.Q.of_posq(posq_padic_norm(p, B.PosQ{ka, ad})), B.Q.zero()), B.Q.zero(),
          B.Q.mul_zero_r(B.Q.of_posq(posq_padic_norm(p, B.PosQ{ka, ad})))))
    case ZNPos{+ka, ha} ZNPos{+kb, hb}:
      +a = {B.Q{an, ad} : B.Q}
      +b = {B.Q{bn, bd} : B.Q}
      +pa = {B.PosQ{ka, ad} : B.PosQ}
      +pb = {B.PosQ{kb, bd} : B.PosQ}
      +hm = B.Q.eq_trans(B.Q.mul(a, b), B.Q.mul(B.Q.of_posq(pa), B.Q.of_posq(pb)), B.Q.of_posq(B.PosQ.mul(pa, pb)),
        B.Q.mul_congr(a, B.Q.of_posq(pa), b, B.Q.of_posq(pb), q_eq_of_z_eq(an, B.Z.of_pos(ka), ad, ha), q_eq_of_z_eq(bn, B.Z.of_pos(kb), bd, hb)),
        B.Q.eq_sym(B.Q.of_posq(B.PosQ.mul(pa, pb)), B.Q.mul(B.Q.of_posq(pa), B.Q.of_posq(pb)), B.PosQ.q_mul(pa, pb)))
      B.Q.eq_trans(q_padic_norm(p, B.Q.mul(a, b)), q_padic_norm(p, B.Q.of_posq(B.PosQ.mul(pa, pb))),
        B.Q.mul(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb))),
        q_padic_norm_congr(p, B.Q.mul(a, b), B.Q.of_posq(B.PosQ.mul(pa, pb)), hp, hm),
        B.Q.eq_trans(q_padic_norm(p, B.Q.of_posq(B.PosQ.mul(pa, pb))),
          B.Q.of_posq(posq_padic_norm(p, B.PosQ.mul(pa, pb))),
          B.Q.mul(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb))),
          q_padic_norm_of_posq(p, B.PosQ.mul(pa, pb)),
          B.Q.eq_trans(B.Q.of_posq(posq_padic_norm(p, B.PosQ.mul(pa, pb))),
            B.Q.of_posq(B.PosQ.mul(posq_padic_norm(p, pa), posq_padic_norm(p, pb))),
            B.Q.mul(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb))),
            B.PosQ.q_eq_of_eq(posq_padic_norm(p, B.PosQ.mul(pa, pb)), B.PosQ.mul(posq_padic_norm(p, pa), posq_padic_norm(p, pb)),
              posq_padic_norm_mul(p, pa, pb, hp)),
            B.PosQ.q_mul(posq_padic_norm(p, pa), posq_padic_norm(p, pb)))))
    case ZNPos{+ka, ha} ZNNeg{+kb, hb}:
      +a = {B.Q{an, ad} : B.Q}
      +b = {B.Q{bn, bd} : B.Q}
      +pa = {B.PosQ{ka, ad} : B.PosQ}
      +pb = {B.PosQ{kb, bd} : B.PosQ}
      +hm = B.Q.eq_trans(B.Q.mul(a, b), B.Q.mul(B.Q.of_posq(pa), B.Q.neg(B.Q.of_posq(pb))), B.Q.neg(B.Q.of_posq(B.PosQ.mul(pa, pb))),
        B.Q.mul_congr(a, B.Q.of_posq(pa), b, B.Q.neg(B.Q.of_posq(pb)),
          q_eq_of_z_eq(an, B.Z.of_pos(ka), ad, ha), q_eq_of_z_eq(bn, B.Z.neg(B.Z.of_pos(kb)), bd, hb)),
        B.Q.eq_trans(B.Q.mul(B.Q.of_posq(pa), B.Q.neg(B.Q.of_posq(pb))),
          B.Q.neg(B.Q.mul(B.Q.of_posq(pa), B.Q.of_posq(pb))), B.Q.neg(B.Q.of_posq(B.PosQ.mul(pa, pb))),
          B.Q.mul_neg_r(B.Q.of_posq(pa), B.Q.of_posq(pb)),
          B.Q.neg_congr(B.Q.mul(B.Q.of_posq(pa), B.Q.of_posq(pb)), B.Q.of_posq(B.PosQ.mul(pa, pb)),
            B.Q.eq_sym(B.Q.of_posq(B.PosQ.mul(pa, pb)), B.Q.mul(B.Q.of_posq(pa), B.Q.of_posq(pb)), B.PosQ.q_mul(pa, pb)))))
      B.Q.eq_trans(q_padic_norm(p, B.Q.mul(a, b)), q_padic_norm(p, B.Q.neg(B.Q.of_posq(B.PosQ.mul(pa, pb)))),
        B.Q.mul(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb))),
        q_padic_norm_congr(p, B.Q.mul(a, b), B.Q.neg(B.Q.of_posq(B.PosQ.mul(pa, pb))), hp, hm),
        B.Q.eq_trans(q_padic_norm(p, B.Q.neg(B.Q.of_posq(B.PosQ.mul(pa, pb)))),
          B.Q.of_posq(posq_padic_norm(p, B.PosQ.mul(pa, pb))),
          B.Q.mul(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb))),
          q_padic_norm_of_neg_posq(p, B.PosQ.mul(pa, pb)),
          B.Q.eq_trans(B.Q.of_posq(posq_padic_norm(p, B.PosQ.mul(pa, pb))),
            B.Q.of_posq(B.PosQ.mul(posq_padic_norm(p, pa), posq_padic_norm(p, pb))),
            B.Q.mul(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb))),
            B.PosQ.q_eq_of_eq(posq_padic_norm(p, B.PosQ.mul(pa, pb)), B.PosQ.mul(posq_padic_norm(p, pa), posq_padic_norm(p, pb)),
              posq_padic_norm_mul(p, pa, pb, hp)),
            B.PosQ.q_mul(posq_padic_norm(p, pa), posq_padic_norm(p, pb)))))
    case ZNNeg{+ka, ha} ZNPos{+kb, hb}:
      +a = {B.Q{an, ad} : B.Q}
      +b = {B.Q{bn, bd} : B.Q}
      +pa = {B.PosQ{ka, ad} : B.PosQ}
      +pb = {B.PosQ{kb, bd} : B.PosQ}
      +hm = B.Q.eq_trans(B.Q.mul(a, b), B.Q.mul(B.Q.neg(B.Q.of_posq(pa)), B.Q.of_posq(pb)), B.Q.neg(B.Q.of_posq(B.PosQ.mul(pa, pb))),
        B.Q.mul_congr(a, B.Q.neg(B.Q.of_posq(pa)), b, B.Q.of_posq(pb),
          q_eq_of_z_eq(an, B.Z.neg(B.Z.of_pos(ka)), ad, ha), q_eq_of_z_eq(bn, B.Z.of_pos(kb), bd, hb)),
        B.Q.eq_trans(B.Q.mul(B.Q.neg(B.Q.of_posq(pa)), B.Q.of_posq(pb)),
          B.Q.neg(B.Q.mul(B.Q.of_posq(pa), B.Q.of_posq(pb))), B.Q.neg(B.Q.of_posq(B.PosQ.mul(pa, pb))),
          B.Q.mul_neg_l(B.Q.of_posq(pa), B.Q.of_posq(pb)),
          B.Q.neg_congr(B.Q.mul(B.Q.of_posq(pa), B.Q.of_posq(pb)), B.Q.of_posq(B.PosQ.mul(pa, pb)),
            B.Q.eq_sym(B.Q.of_posq(B.PosQ.mul(pa, pb)), B.Q.mul(B.Q.of_posq(pa), B.Q.of_posq(pb)), B.PosQ.q_mul(pa, pb)))))
      B.Q.eq_trans(q_padic_norm(p, B.Q.mul(a, b)), q_padic_norm(p, B.Q.neg(B.Q.of_posq(B.PosQ.mul(pa, pb)))),
        B.Q.mul(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb))),
        q_padic_norm_congr(p, B.Q.mul(a, b), B.Q.neg(B.Q.of_posq(B.PosQ.mul(pa, pb))), hp, hm),
        B.Q.eq_trans(q_padic_norm(p, B.Q.neg(B.Q.of_posq(B.PosQ.mul(pa, pb)))),
          B.Q.of_posq(posq_padic_norm(p, B.PosQ.mul(pa, pb))),
          B.Q.mul(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb))),
          q_padic_norm_of_neg_posq(p, B.PosQ.mul(pa, pb)),
          B.Q.eq_trans(B.Q.of_posq(posq_padic_norm(p, B.PosQ.mul(pa, pb))),
            B.Q.of_posq(B.PosQ.mul(posq_padic_norm(p, pa), posq_padic_norm(p, pb))),
            B.Q.mul(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb))),
            B.PosQ.q_eq_of_eq(posq_padic_norm(p, B.PosQ.mul(pa, pb)), B.PosQ.mul(posq_padic_norm(p, pa), posq_padic_norm(p, pb)),
              posq_padic_norm_mul(p, pa, pb, hp)),
            B.PosQ.q_mul(posq_padic_norm(p, pa), posq_padic_norm(p, pb)))))
    case ZNNeg{+ka, ha} ZNNeg{+kb, hb}:
      +a = {B.Q{an, ad} : B.Q}
      +b = {B.Q{bn, bd} : B.Q}
      +pa = {B.PosQ{ka, ad} : B.PosQ}
      +pb = {B.PosQ{kb, bd} : B.PosQ}
      +hm = B.Q.eq_trans(B.Q.mul(a, b), B.Q.mul(B.Q.neg(B.Q.of_posq(pa)), B.Q.neg(B.Q.of_posq(pb))), B.Q.of_posq(B.PosQ.mul(pa, pb)),
        B.Q.mul_congr(a, B.Q.neg(B.Q.of_posq(pa)), b, B.Q.neg(B.Q.of_posq(pb)),
          q_eq_of_z_eq(an, B.Z.neg(B.Z.of_pos(ka)), ad, ha), q_eq_of_z_eq(bn, B.Z.neg(B.Z.of_pos(kb)), bd, hb)),
        B.Q.eq_trans(B.Q.mul(B.Q.neg(B.Q.of_posq(pa)), B.Q.neg(B.Q.of_posq(pb))),
          B.Q.mul(B.Q.of_posq(pa), B.Q.of_posq(pb)), B.Q.of_posq(B.PosQ.mul(pa, pb)),
          B.Q.mul_neg_neg(B.Q.of_posq(pa), B.Q.of_posq(pb)),
          B.Q.eq_sym(B.Q.of_posq(B.PosQ.mul(pa, pb)), B.Q.mul(B.Q.of_posq(pa), B.Q.of_posq(pb)), B.PosQ.q_mul(pa, pb))))
      B.Q.eq_trans(q_padic_norm(p, B.Q.mul(a, b)), q_padic_norm(p, B.Q.of_posq(B.PosQ.mul(pa, pb))),
        B.Q.mul(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb))),
        q_padic_norm_congr(p, B.Q.mul(a, b), B.Q.of_posq(B.PosQ.mul(pa, pb)), hp, hm),
        B.Q.eq_trans(q_padic_norm(p, B.Q.of_posq(B.PosQ.mul(pa, pb))),
          B.Q.of_posq(posq_padic_norm(p, B.PosQ.mul(pa, pb))),
          B.Q.mul(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb))),
          q_padic_norm_of_posq(p, B.PosQ.mul(pa, pb)),
          B.Q.eq_trans(B.Q.of_posq(posq_padic_norm(p, B.PosQ.mul(pa, pb))),
            B.Q.of_posq(B.PosQ.mul(posq_padic_norm(p, pa), posq_padic_norm(p, pb))),
            B.Q.mul(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb))),
            B.PosQ.q_eq_of_eq(posq_padic_norm(p, B.PosQ.mul(pa, pb)), B.PosQ.mul(posq_padic_norm(p, pa), posq_padic_norm(p, pb)),
              posq_padic_norm_mul(p, pa, pb, hp)),
            B.PosQ.q_mul(posq_padic_norm(p, pa), posq_padic_norm(p, pb)))))

def q_padic_norm_mul(+p: Nat, +a: B.Q, +b: B.Q, +hp: N.IsPrime(p)) ->
  B.Q.eq(q_padic_norm(p, B.Q.mul(a, b)), B.Q.mul(q_padic_norm(p, a), q_padic_norm(p, b))):
  match a b:
    case B.Q{an, ad} B.Q{bn, bd}:
      q_padic_norm_mul.go(p, hp, an, ad, bn, bd, z_classify(an), z_classify(bn))

def q_padic_norm_pow(+p: Nat, +a: B.Q, +k: Nat, +hp: N.IsPrime(p)) ->
  B.Q.eq(q_padic_norm(p, q_pow(a, k)), q_pow(q_padic_norm(p, a), k)):
  match k:
    case 0n: q_padic_norm_one(p, hp)
    case 1n+k1:
      B.Q.eq_trans(q_padic_norm(p, B.Q.mul(q_pow(a, k1), a)),
        B.Q.mul(q_padic_norm(p, q_pow(a, k1)), q_padic_norm(p, a)),
        B.Q.mul(q_pow(q_padic_norm(p, a), k1), q_padic_norm(p, a)),
        q_padic_norm_mul(p, q_pow(a, k1), a, hp),
        B.Q.mul_congr(q_padic_norm(p, q_pow(a, k1)), q_pow(q_padic_norm(p, a), k1),
          q_padic_norm(p, a), q_padic_norm(p, a),
          q_padic_norm_pow(p, a, k1, hp), B.Q.eq_refl(q_padic_norm(p, a))))

# --- Ultrametric Triangle Inequality on `B.PosQ` and `B.Q` ---

def posq_padic_norm_common_den_le(+p: Nat, +k: B.Pos, +x: B.Pos, +d: B.Pos, +hp: N.IsPrime(p),
  hle: N.NatLe(nat_padic_val(p, pos_to_nat(x)), nat_padic_val(p, pos_to_nat(k)))) ->
  B.PosQ.le(posq_padic_norm(p, B.PosQ{k, d}), posq_padic_norm(p, B.PosQ{x, d})):
  +vk = nat_padic_val(p, pos_to_nat(k))
  +vx = nat_padic_val(p, pos_to_nat(x))
  +vd = nat_padic_val(p, pos_to_nat(d))
  posq_padic_norm_le_of_val_le(p, B.PosQ{k, d}, B.PosQ{x, d}, hp,
    B.BNat.le_add_r(bnat_of_nat(vx), bnat_of_nat(vk), bnat_of_nat(vd), bnat_le_of_nat_le(vx, vk, hle)))

def posq_padic_norm_min_bound.cmp(+p: Nat, +hp: N.IsPrime(p),
  +an: B.Pos, +ad: B.Pos, +bn: B.Pos, +bd: B.Pos, +k: B.Pos,
  hmin: N.NatLe(nat_min(nat_padic_val(p, pos_to_nat(B.Pos.mul(an, bd))),
                        nat_padic_val(p, pos_to_nat(B.Pos.mul(bn, ad)))),
                nat_padic_val(p, pos_to_nat(k))),
  cmp: B.POr<&2, &2,
    N.NatLe(nat_padic_val(p, pos_to_nat(B.Pos.mul(an, bd))), nat_padic_val(p, pos_to_nat(B.Pos.mul(bn, ad)))),
    N.NatLe(nat_padic_val(p, pos_to_nat(B.Pos.mul(bn, ad))), nat_padic_val(p, pos_to_nat(B.Pos.mul(an, bd))))>) ->
  B.Q.le(B.Q.of_posq(posq_padic_norm(p, B.PosQ{k, B.Pos.mul(ad, bd)})),
         q_max(B.Q.of_posq(posq_padic_norm(p, B.PosQ{an, ad})), B.Q.of_posq(posq_padic_norm(p, B.PosQ{bn, bd})))):
  match cmp:
    case B.OrL{hxy}:
      +X = B.Pos.mul(an, bd)
      +Y = B.Pos.mul(bn, ad)
      +D = B.Pos.mul(ad, bd)
      +pa = {B.PosQ{an, ad} : B.PosQ}
      +pb = {B.PosQ{bn, bd} : B.PosQ}
      +eXa = Equal.trans(B.Pos, B.Pos.mul(X, ad), B.Pos.mul(an, B.Pos.mul(bd, ad)), B.Pos.mul(an, D),
        B.Pos.mul_assoc(an, bd, ad), Equal.cong(B.Pos, B.Pos, t => B.Pos.mul(an, t), B.Pos.mul(bd, ad), D, B.Pos.mul_comm(bd, ad)))
      +hle_k = B.Eq.subst(Nat, t => N.NatLe(t, nat_padic_val(p, pos_to_nat(k))),
        nat_min(nat_padic_val(p, pos_to_nat(X)), nat_padic_val(p, pos_to_nat(Y))), nat_padic_val(p, pos_to_nat(X)),
        nat_min_eq_l(nat_padic_val(p, pos_to_nat(X)), nat_padic_val(p, pos_to_nat(Y)), hxy), hmin)
      +h1 = W.PosQ.le_rw(posq_padic_norm(p, B.PosQ{k, D}), posq_padic_norm(p, B.PosQ{k, D}),
        posq_padic_norm(p, B.PosQ{X, D}), posq_padic_norm(p, pa),
        B.PosQ.eq_refl(posq_padic_norm(p, B.PosQ{k, D})),
        posq_padic_norm_congr(p, B.PosQ{X, D}, pa, hp, eXa),
        posq_padic_norm_common_den_le(p, k, X, D, hp, hle_k))
      B.Q.le_trans(B.Q.of_posq(posq_padic_norm(p, B.PosQ{k, D})),
        B.Q.of_posq(posq_padic_norm(p, pa)),
        q_max(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb))),
        B.PosQ.q_le_of_le(posq_padic_norm(p, B.PosQ{k, D}), posq_padic_norm(p, pa), h1),
        q_le_max_l(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb))))
    case B.OrR{hyx}:
      +X = B.Pos.mul(an, bd)
      +Y = B.Pos.mul(bn, ad)
      +D = B.Pos.mul(ad, bd)
      +pa = {B.PosQ{an, ad} : B.PosQ}
      +pb = {B.PosQ{bn, bd} : B.PosQ}
      +eYb = Equal.trans(B.Pos, B.Pos.mul(Y, bd), B.Pos.mul(bn, B.Pos.mul(ad, bd)), B.Pos.mul(bn, D),
        B.Pos.mul_assoc(bn, ad, bd), {==})
      +hle_k = B.Eq.subst(Nat, t => N.NatLe(t, nat_padic_val(p, pos_to_nat(k))),
        nat_min(nat_padic_val(p, pos_to_nat(X)), nat_padic_val(p, pos_to_nat(Y))), nat_padic_val(p, pos_to_nat(Y)),
        nat_min_eq_r(nat_padic_val(p, pos_to_nat(X)), nat_padic_val(p, pos_to_nat(Y)), hyx), hmin)
      +h1 = W.PosQ.le_rw(posq_padic_norm(p, B.PosQ{k, D}), posq_padic_norm(p, B.PosQ{k, D}),
        posq_padic_norm(p, B.PosQ{Y, D}), posq_padic_norm(p, pb),
        B.PosQ.eq_refl(posq_padic_norm(p, B.PosQ{k, D})),
        posq_padic_norm_congr(p, B.PosQ{Y, D}, pb, hp, eYb),
        posq_padic_norm_common_den_le(p, k, Y, D, hp, hle_k))
      B.Q.le_trans(B.Q.of_posq(posq_padic_norm(p, B.PosQ{k, D})),
        B.Q.of_posq(posq_padic_norm(p, pb)),
        q_max(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb))),
        B.PosQ.q_le_of_le(posq_padic_norm(p, B.PosQ{k, D}), posq_padic_norm(p, pb), h1),
        q_le_max_r(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb))))

def posq_padic_norm_add_le_max(+p: Nat, +pa: B.PosQ, +pb: B.PosQ, +hp: N.IsPrime(p)) ->
  B.Q.le(B.Q.of_posq(posq_padic_norm(p, B.PosQ.add(pa, pb))),
         q_max(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb)))):
  match pa pb:
    case B.PosQ{an, ad} B.PosQ{bn, bd}:
      +X = B.Pos.mul(an, bd)
      +Y = B.Pos.mul(bn, ad)
      +hmin = B.Eq.subst(Nat, t => N.NatLe(nat_min(nat_padic_val(p, pos_to_nat(X)), nat_padic_val(p, pos_to_nat(Y))), nat_padic_val(p, t)),
        Nat.add(pos_to_nat(X), pos_to_nat(Y)), pos_to_nat(B.Pos.add(X, Y)),
        Equal.sym(Nat, pos_to_nat(B.Pos.add(X, Y)), Nat.add(pos_to_nat(X), pos_to_nat(Y)), pos_to_nat_add(X, Y)),
        nat_padic_val_add_ge_min(p, pos_to_nat(X), pos_to_nat(Y), hp, pos_to_nat_pos(X), pos_to_nat_pos(Y)))
      posq_padic_norm_min_bound.cmp(p, hp, an, ad, bn, bd, B.Pos.add(X, Y), hmin,
        N.nat_le_total(nat_padic_val(p, pos_to_nat(X)), nat_padic_val(p, pos_to_nat(Y))))

def q_padic_norm_pos_sub_raw(+an: B.Pos, +ad: B.Pos, +bn: B.Pos, +bd: B.Pos) ->
  B.Q.eq(B.Q.add(B.Q.of_posq(B.PosQ{an, ad}), B.Q.neg(B.Q.of_posq(B.PosQ{bn, bd}))),
         B.Q{B.Z{B.BP{B.Pos.mul(an, bd)}, B.BP{B.Pos.mul(bn, ad)}}, B.Pos.mul(ad, bd)}):
  +X = B.Pos.mul(an, bd)
  +Y = B.Pos.mul(bn, ad)
  +D = B.Pos.mul(ad, bd)
  q_eq_of_z_eq(
    B.Z.add(B.Z.mul_pos(bd, B.Z.of_pos(an)), B.Z.mul_pos(ad, B.Z.neg(B.Z.of_pos(bn)))),
    B.Z{B.BP{X}, B.BP{Y}}, D,
    B.Z.eq_rw(
      B.Z{B.BNat.add(B.BP{X}, B.BZ{}), B.BNat.add(B.BZ{}, B.BP{Y})},
      B.Z{B.BP{X}, B.BP{Y}}, B.Z{B.BP{X}, B.BP{Y}}, B.Z{B.BP{X}, B.BP{Y}},
      B.Z.mk_cong(B.BNat.add(B.BP{X}, B.BZ{}), B.BP{X}, B.BNat.add(B.BZ{}, B.BP{Y}), B.BP{Y},
        B.BNat.add_zero_r(B.BP{X}), {==}),
      {==}, B.Z.eq_refl(B.Z{B.BP{X}, B.BP{Y}})))

def q_padic_norm_pos_sub_le_max.cmp(+p: Nat, +hp: N.IsPrime(p),
  +an: B.Pos, +ad: B.Pos, +bn: B.Pos, +bd: B.Pos,
  w: B.Pos.CmpContWitness<EQ{}, B.Pos.mul(an, bd), B.Pos.mul(bn, ad)>) ->
  B.Q.le(q_padic_norm(p, B.Q.add(B.Q.of_posq(B.PosQ{an, ad}), B.Q.neg(B.Q.of_posq(B.PosQ{bn, bd})))),
         q_max(B.Q.of_posq(posq_padic_norm(p, B.PosQ{an, ad})), B.Q.of_posq(posq_padic_norm(p, B.PosQ{bn, bd})))):
  match w:
    case B.CCEQ{heq, _}:
      +pa = {B.PosQ{an, ad} : B.PosQ}
      +pb = {B.PosQ{bn, bd} : B.PosQ}
      +X = B.Pos.mul(an, bd)
      +Y = B.Pos.mul(bn, ad)
      +D = B.Pos.mul(ad, bd)
      +sum = B.Q.add(B.Q.of_posq(pa), B.Q.neg(B.Q.of_posq(pb)))
      +mx = q_max(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb)))
      +h0 = B.Q.eq_trans(sum, B.Q{B.Z{B.BP{X}, B.BP{Y}}, D}, B.Q.zero(),
        q_padic_norm_pos_sub_raw(an, ad, bn, bd),
        q_zero_of_z_zero(B.Z{B.BP{X}, B.BP{Y}}, D,
          Equal.trans(B.BNat, B.BNat.add(B.BP{X}, B.BZ{}), B.BP{X}, B.BP{Y},
            B.BNat.add_zero_r(B.BP{X}), Equal.cong(B.Pos, B.BNat, t => B.BP{t}, X, Y, heq))))
      B.Q.le_rw(B.Q.zero(), q_padic_norm(p, sum), mx, mx,
        B.Q.eq_sym(q_padic_norm(p, sum), B.Q.zero(), q_padic_norm_congr(p, sum, B.Q.zero(), hp, h0)),
        B.Q.eq_refl(mx),
        B.Q.le_trans(B.Q.zero(), B.Q.of_posq(posq_padic_norm(p, pa)), mx,
          B.PosQ.q_nonneg(posq_padic_norm(p, pa)),
          q_le_max_l(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb)))))
    case B.CCLT{B.ExIntro{+k, +hk}, _}:
      +pa = {B.PosQ{an, ad} : B.PosQ}
      +pb = {B.PosQ{bn, bd} : B.PosQ}
      +X = B.Pos.mul(an, bd)
      +Y = B.Pos.mul(bn, ad)
      +D = B.Pos.mul(ad, bd)
      +sum = B.Q.add(B.Q.of_posq(pa), B.Q.neg(B.Q.of_posq(pb)))
      +mx = q_max(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb)))
      +hneg_k = B.Q.eq_trans(sum, B.Q{B.Z{B.BP{X}, B.BP{Y}}, D}, B.Q.neg(B.Q.of_posq(B.PosQ{k, D})),
        q_padic_norm_pos_sub_raw(an, ad, bn, bd),
        q_eq_of_z_eq(B.Z{B.BP{X}, B.BP{Y}}, B.Z.neg(B.Z.of_pos(k)), D,
          Equal.cong(B.Pos, B.BNat, t => B.BP{t}, B.Pos.add(X, k), Y, hk)))
      +hmin = nat_padic_val_diff_ge_min(p, pos_to_nat(X), pos_to_nat(Y), pos_to_nat(k), hp,
        pos_to_nat_pos(X), pos_to_nat_pos(Y), pos_to_nat_pos(k),
        Equal.trans(Nat, Nat.add(pos_to_nat(X), pos_to_nat(k)), pos_to_nat(B.Pos.add(X, k)), pos_to_nat(Y),
          Equal.sym(Nat, pos_to_nat(B.Pos.add(X, k)), Nat.add(pos_to_nat(X), pos_to_nat(k)), pos_to_nat_add(X, k)),
          Equal.cong(B.Pos, Nat, pos_to_nat, B.Pos.add(X, k), Y, hk)))
      B.Q.le_rw(B.Q.of_posq(posq_padic_norm(p, B.PosQ{k, D})), q_padic_norm(p, sum), mx, mx,
        B.Q.eq_sym(q_padic_norm(p, sum), B.Q.of_posq(posq_padic_norm(p, B.PosQ{k, D})),
          B.Q.eq_trans(q_padic_norm(p, sum), q_padic_norm(p, B.Q.neg(B.Q.of_posq(B.PosQ{k, D}))),
            B.Q.of_posq(posq_padic_norm(p, B.PosQ{k, D})),
            q_padic_norm_congr(p, sum, B.Q.neg(B.Q.of_posq(B.PosQ{k, D})), hp, hneg_k),
            q_padic_norm_of_neg_posq(p, B.PosQ{k, D}))),
        B.Q.eq_refl(mx),
        posq_padic_norm_min_bound.cmp(p, hp, an, ad, bn, bd, k, hmin,
          N.nat_le_total(nat_padic_val(p, pos_to_nat(X)), nat_padic_val(p, pos_to_nat(Y)))))
    case B.CCGT{B.ExIntro{+k, +hk}, _}:
      +pa = {B.PosQ{an, ad} : B.PosQ}
      +pb = {B.PosQ{bn, bd} : B.PosQ}
      +X = B.Pos.mul(an, bd)
      +Y = B.Pos.mul(bn, ad)
      +D = B.Pos.mul(ad, bd)
      +sum = B.Q.add(B.Q.of_posq(pa), B.Q.neg(B.Q.of_posq(pb)))
      +mx = q_max(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb)))
      +hpos_k = B.Q.eq_trans(sum, B.Q{B.Z{B.BP{X}, B.BP{Y}}, D}, B.Q.of_posq(B.PosQ{k, D}),
        q_padic_norm_pos_sub_raw(an, ad, bn, bd),
        q_eq_of_z_eq(B.Z{B.BP{X}, B.BP{Y}}, B.Z.of_pos(k), D,
          Equal.trans(B.BNat, B.BNat.add(B.BP{X}, B.BZ{}), B.BP{X}, B.BP{B.Pos.add(k, Y)},
            B.BNat.add_zero_r(B.BP{X}),
            Equal.cong(B.Pos, B.BNat, t => B.BP{t}, X, B.Pos.add(k, Y),
              Equal.trans(B.Pos, X, B.Pos.add(Y, k), B.Pos.add(k, Y),
                Equal.sym(B.Pos, B.Pos.add(Y, k), X, hk), B.Pos.add_comm(Y, k))))))
      +hmin0 = nat_padic_val_diff_ge_min(p, pos_to_nat(Y), pos_to_nat(X), pos_to_nat(k), hp,
        pos_to_nat_pos(Y), pos_to_nat_pos(X), pos_to_nat_pos(k),
        Equal.trans(Nat, Nat.add(pos_to_nat(Y), pos_to_nat(k)), pos_to_nat(B.Pos.add(Y, k)), pos_to_nat(X),
          Equal.sym(Nat, pos_to_nat(B.Pos.add(Y, k)), Nat.add(pos_to_nat(Y), pos_to_nat(k)), pos_to_nat_add(Y, k)),
          Equal.cong(B.Pos, Nat, pos_to_nat, B.Pos.add(Y, k), X, hk)))
      +hmin = B.Eq.subst(Nat, t => N.NatLe(t, nat_padic_val(p, pos_to_nat(k))),
        nat_min(nat_padic_val(p, pos_to_nat(Y)), nat_padic_val(p, pos_to_nat(X))),
        nat_min(nat_padic_val(p, pos_to_nat(X)), nat_padic_val(p, pos_to_nat(Y))),
        nat_min_comm(nat_padic_val(p, pos_to_nat(Y)), nat_padic_val(p, pos_to_nat(X))), hmin0)
      B.Q.le_rw(B.Q.of_posq(posq_padic_norm(p, B.PosQ{k, D})), q_padic_norm(p, sum), mx, mx,
        B.Q.eq_sym(q_padic_norm(p, sum), B.Q.of_posq(posq_padic_norm(p, B.PosQ{k, D})),
          B.Q.eq_trans(q_padic_norm(p, sum), q_padic_norm(p, B.Q.of_posq(B.PosQ{k, D})),
            B.Q.of_posq(posq_padic_norm(p, B.PosQ{k, D})),
            q_padic_norm_congr(p, sum, B.Q.of_posq(B.PosQ{k, D}), hp, hpos_k),
            q_padic_norm_of_posq(p, B.PosQ{k, D}))),
        B.Q.eq_refl(mx),
        posq_padic_norm_min_bound.cmp(p, hp, an, ad, bn, bd, k, hmin,
          N.nat_le_total(nat_padic_val(p, pos_to_nat(X)), nat_padic_val(p, pos_to_nat(Y)))))

def q_padic_norm_add_le_max.go(+p: Nat, +hp: N.IsPrime(p),
  +an: B.Z, +ad: B.Pos, +bn: B.Z, +bd: B.Pos, za: ZNormed<an>, +zb: ZNormed<bn>) ->
  B.Q.le(q_padic_norm(p, B.Q.add(B.Q{an, ad}, B.Q{bn, bd})),
         q_max(q_padic_norm_of_zn(p, ad, an, za), q_padic_norm_of_zn(p, bd, bn, zb))):
  match za zb:
    case ZNZero{ha0} +zb:
      +a = {B.Q{an, ad} : B.Q}
      +b = {B.Q{bn, bd} : B.Q}
      +hsum = B.Q.eq_trans(B.Q.add(a, b), B.Q.add(B.Q.zero(), b), b,
        B.Q.add_congr(a, B.Q.zero(), b, b, q_zero_of_z_zero(an, ad, ha0), B.Q.eq_refl(b)),
        B.Q.add_zero_l(b))
      B.Q.le_rw(q_padic_norm_of_zn(p, bd, bn, zb), q_padic_norm(p, B.Q.add(a, b)),
        q_max(B.Q.zero(), q_padic_norm_of_zn(p, bd, bn, zb)), q_max(B.Q.zero(), q_padic_norm_of_zn(p, bd, bn, zb)),
        B.Q.eq_sym(q_padic_norm(p, B.Q.add(a, b)), q_padic_norm_of_zn(p, bd, bn, zb),
          q_padic_norm_congr.go(p, hp, B.Q.num(B.Q.add(a, b)), B.Q.den(B.Q.add(a, b)), bn, bd, z_classify(B.Q.num(B.Q.add(a, b))), zb, hsum)),
        B.Q.eq_refl(q_max(B.Q.zero(), q_padic_norm_of_zn(p, bd, bn, zb))),
        q_le_max_r(B.Q.zero(), q_padic_norm_of_zn(p, bd, bn, zb)))
    case ZNPos{+ka, ha} ZNZero{hb0}:
      +a = {B.Q{an, ad} : B.Q}
      +b = {B.Q{bn, bd} : B.Q}
      +pa = {B.PosQ{ka, ad} : B.PosQ}
      +hsum = B.Q.eq_trans(B.Q.add(a, b), B.Q.add(a, B.Q.zero()), B.Q.of_posq(pa),
        B.Q.add_congr(a, a, b, B.Q.zero(), B.Q.eq_refl(a), q_zero_of_z_zero(bn, bd, hb0)),
        B.Q.eq_trans(B.Q.add(a, B.Q.zero()), a, B.Q.of_posq(pa), B.Q.add_zero_r(a), q_eq_of_z_eq(an, B.Z.of_pos(ka), ad, ha)))
      B.Q.le_rw(B.Q.of_posq(posq_padic_norm(p, pa)), q_padic_norm(p, B.Q.add(a, b)),
        q_max(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.zero()), q_max(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.zero()),
        B.Q.eq_sym(q_padic_norm(p, B.Q.add(a, b)), B.Q.of_posq(posq_padic_norm(p, pa)),
          B.Q.eq_trans(q_padic_norm(p, B.Q.add(a, b)), q_padic_norm(p, B.Q.of_posq(pa)),
            B.Q.of_posq(posq_padic_norm(p, pa)),
            q_padic_norm_congr(p, B.Q.add(a, b), B.Q.of_posq(pa), hp, hsum), q_padic_norm_of_posq(p, pa))),
        B.Q.eq_refl(q_max(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.zero())),
        q_le_max_l(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.zero()))
    case ZNNeg{+ka, ha} ZNZero{hb0}:
      +a = {B.Q{an, ad} : B.Q}
      +b = {B.Q{bn, bd} : B.Q}
      +pa = {B.PosQ{ka, ad} : B.PosQ}
      +hsum = B.Q.eq_trans(B.Q.add(a, b), B.Q.add(a, B.Q.zero()), B.Q.neg(B.Q.of_posq(pa)),
        B.Q.add_congr(a, a, b, B.Q.zero(), B.Q.eq_refl(a), q_zero_of_z_zero(bn, bd, hb0)),
        B.Q.eq_trans(B.Q.add(a, B.Q.zero()), a, B.Q.neg(B.Q.of_posq(pa)), B.Q.add_zero_r(a), q_eq_of_z_eq(an, B.Z.neg(B.Z.of_pos(ka)), ad, ha)))
      B.Q.le_rw(B.Q.of_posq(posq_padic_norm(p, pa)), q_padic_norm(p, B.Q.add(a, b)),
        q_max(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.zero()), q_max(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.zero()),
        B.Q.eq_sym(q_padic_norm(p, B.Q.add(a, b)), B.Q.of_posq(posq_padic_norm(p, pa)),
          B.Q.eq_trans(q_padic_norm(p, B.Q.add(a, b)), q_padic_norm(p, B.Q.neg(B.Q.of_posq(pa))),
            B.Q.of_posq(posq_padic_norm(p, pa)),
            q_padic_norm_congr(p, B.Q.add(a, b), B.Q.neg(B.Q.of_posq(pa)), hp, hsum), q_padic_norm_of_neg_posq(p, pa))),
        B.Q.eq_refl(q_max(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.zero())),
        q_le_max_l(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.zero()))
    case ZNPos{+ka, ha} ZNPos{+kb, hb}:
      +a = {B.Q{an, ad} : B.Q}
      +b = {B.Q{bn, bd} : B.Q}
      +pa = {B.PosQ{ka, ad} : B.PosQ}
      +pb = {B.PosQ{kb, bd} : B.PosQ}
      +hsum = B.Q.eq_trans(B.Q.add(a, b), B.Q.add(B.Q.of_posq(pa), B.Q.of_posq(pb)), B.Q.of_posq(B.PosQ.add(pa, pb)),
        B.Q.add_congr(a, B.Q.of_posq(pa), b, B.Q.of_posq(pb),
          q_eq_of_z_eq(an, B.Z.of_pos(ka), ad, ha), q_eq_of_z_eq(bn, B.Z.of_pos(kb), bd, hb)),
        B.Q.eq_sym(B.Q.of_posq(B.PosQ.add(pa, pb)), B.Q.add(B.Q.of_posq(pa), B.Q.of_posq(pb)), B.PosQ.q_add(pa, pb)))
      +mx = q_max(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb)))
      B.Q.le_rw(B.Q.of_posq(posq_padic_norm(p, B.PosQ.add(pa, pb))), q_padic_norm(p, B.Q.add(a, b)), mx, mx,
        B.Q.eq_sym(q_padic_norm(p, B.Q.add(a, b)), B.Q.of_posq(posq_padic_norm(p, B.PosQ.add(pa, pb))),
          B.Q.eq_trans(q_padic_norm(p, B.Q.add(a, b)), q_padic_norm(p, B.Q.of_posq(B.PosQ.add(pa, pb))),
            B.Q.of_posq(posq_padic_norm(p, B.PosQ.add(pa, pb))),
            q_padic_norm_congr(p, B.Q.add(a, b), B.Q.of_posq(B.PosQ.add(pa, pb)), hp, hsum),
            q_padic_norm_of_posq(p, B.PosQ.add(pa, pb)))),
        B.Q.eq_refl(mx),
        posq_padic_norm_add_le_max(p, pa, pb, hp))
    case ZNNeg{+ka, ha} ZNNeg{+kb, hb}:
      +a = {B.Q{an, ad} : B.Q}
      +b = {B.Q{bn, bd} : B.Q}
      +pa = {B.PosQ{ka, ad} : B.PosQ}
      +pb = {B.PosQ{kb, bd} : B.PosQ}
      +hsum = B.Q.eq_trans(B.Q.add(a, b), B.Q.add(B.Q.neg(B.Q.of_posq(pa)), B.Q.neg(B.Q.of_posq(pb))),
        B.Q.neg(B.Q.of_posq(B.PosQ.add(pa, pb))),
        B.Q.add_congr(a, B.Q.neg(B.Q.of_posq(pa)), b, B.Q.neg(B.Q.of_posq(pb)),
          q_eq_of_z_eq(an, B.Z.neg(B.Z.of_pos(ka)), ad, ha), q_eq_of_z_eq(bn, B.Z.neg(B.Z.of_pos(kb)), bd, hb)),
        B.Q.eq_trans(B.Q.add(B.Q.neg(B.Q.of_posq(pa)), B.Q.neg(B.Q.of_posq(pb))),
          B.Q.neg(B.Q.add(B.Q.of_posq(pa), B.Q.of_posq(pb))), B.Q.neg(B.Q.of_posq(B.PosQ.add(pa, pb))),
          B.Q.eq_sym(B.Q.neg(B.Q.add(B.Q.of_posq(pa), B.Q.of_posq(pb))),
            B.Q.add(B.Q.neg(B.Q.of_posq(pa)), B.Q.neg(B.Q.of_posq(pb))), B.Q.neg_add(B.Q.of_posq(pa), B.Q.of_posq(pb))),
          B.Q.neg_congr(B.Q.add(B.Q.of_posq(pa), B.Q.of_posq(pb)), B.Q.of_posq(B.PosQ.add(pa, pb)),
            B.Q.eq_sym(B.Q.of_posq(B.PosQ.add(pa, pb)), B.Q.add(B.Q.of_posq(pa), B.Q.of_posq(pb)), B.PosQ.q_add(pa, pb)))))
      +mx = q_max(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb)))
      B.Q.le_rw(B.Q.of_posq(posq_padic_norm(p, B.PosQ.add(pa, pb))), q_padic_norm(p, B.Q.add(a, b)), mx, mx,
        B.Q.eq_sym(q_padic_norm(p, B.Q.add(a, b)), B.Q.of_posq(posq_padic_norm(p, B.PosQ.add(pa, pb))),
          B.Q.eq_trans(q_padic_norm(p, B.Q.add(a, b)), q_padic_norm(p, B.Q.neg(B.Q.of_posq(B.PosQ.add(pa, pb)))),
            B.Q.of_posq(posq_padic_norm(p, B.PosQ.add(pa, pb))),
            q_padic_norm_congr(p, B.Q.add(a, b), B.Q.neg(B.Q.of_posq(B.PosQ.add(pa, pb))), hp, hsum),
            q_padic_norm_of_neg_posq(p, B.PosQ.add(pa, pb)))),
        B.Q.eq_refl(mx),
        posq_padic_norm_add_le_max(p, pa, pb, hp))
    case ZNPos{+ka, ha} ZNNeg{+kb, hb}:
      +a = {B.Q{an, ad} : B.Q}
      +b = {B.Q{bn, bd} : B.Q}
      +pa = {B.PosQ{ka, ad} : B.PosQ}
      +pb = {B.PosQ{kb, bd} : B.PosQ}
      +hsum = B.Q.add_congr(a, B.Q.of_posq(pa), b, B.Q.neg(B.Q.of_posq(pb)),
        q_eq_of_z_eq(an, B.Z.of_pos(ka), ad, ha), q_eq_of_z_eq(bn, B.Z.neg(B.Z.of_pos(kb)), bd, hb))
      +mx = q_max(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb)))
      B.Q.le_rw(q_padic_norm(p, B.Q.add(B.Q.of_posq(pa), B.Q.neg(B.Q.of_posq(pb)))), q_padic_norm(p, B.Q.add(a, b)), mx, mx,
        B.Q.eq_sym(q_padic_norm(p, B.Q.add(a, b)), q_padic_norm(p, B.Q.add(B.Q.of_posq(pa), B.Q.neg(B.Q.of_posq(pb)))),
          q_padic_norm_congr(p, B.Q.add(a, b), B.Q.add(B.Q.of_posq(pa), B.Q.neg(B.Q.of_posq(pb))), hp, hsum)),
        B.Q.eq_refl(mx),
        q_padic_norm_pos_sub_le_max.cmp(p, hp, ka, ad, kb, bd,
          B.Pos.cmp_cont_witness(B.Pos.mul(ka, bd), B.Pos.mul(kb, ad), EQ{})))
    case ZNNeg{+ka, ha} ZNPos{+kb, hb}:
      +a = {B.Q{an, ad} : B.Q}
      +b = {B.Q{bn, bd} : B.Q}
      +pa = {B.PosQ{ka, ad} : B.PosQ}
      +pb = {B.PosQ{kb, bd} : B.PosQ}
      +hsum = B.Q.eq_trans(B.Q.add(a, b), B.Q.add(B.Q.neg(B.Q.of_posq(pa)), B.Q.of_posq(pb)),
        B.Q.add(B.Q.of_posq(pb), B.Q.neg(B.Q.of_posq(pa))),
        B.Q.add_congr(a, B.Q.neg(B.Q.of_posq(pa)), b, B.Q.of_posq(pb),
          q_eq_of_z_eq(an, B.Z.neg(B.Z.of_pos(ka)), ad, ha), q_eq_of_z_eq(bn, B.Z.of_pos(kb), bd, hb)),
        B.Q.add_comm(B.Q.neg(B.Q.of_posq(pa)), B.Q.of_posq(pb)))
      +mx_ab = q_max(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb)))
      +mx_ba = q_max(B.Q.of_posq(posq_padic_norm(p, pb)), B.Q.of_posq(posq_padic_norm(p, pa)))
      +hmx = q_max_le(B.Q.of_posq(posq_padic_norm(p, pb)), B.Q.of_posq(posq_padic_norm(p, pa)), mx_ab,
        q_le_max_r(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb))),
        q_le_max_l(B.Q.of_posq(posq_padic_norm(p, pa)), B.Q.of_posq(posq_padic_norm(p, pb))))
      B.Q.le_trans(q_padic_norm(p, B.Q.add(a, b)), mx_ba, mx_ab,
        B.Q.le_rw(q_padic_norm(p, B.Q.add(B.Q.of_posq(pb), B.Q.neg(B.Q.of_posq(pa)))), q_padic_norm(p, B.Q.add(a, b)), mx_ba, mx_ba,
          B.Q.eq_sym(q_padic_norm(p, B.Q.add(a, b)), q_padic_norm(p, B.Q.add(B.Q.of_posq(pb), B.Q.neg(B.Q.of_posq(pa)))),
            q_padic_norm_congr(p, B.Q.add(a, b), B.Q.add(B.Q.of_posq(pb), B.Q.neg(B.Q.of_posq(pa))), hp, hsum)),
          B.Q.eq_refl(mx_ba),
          q_padic_norm_pos_sub_le_max.cmp(p, hp, kb, bd, ka, ad,
            B.Pos.cmp_cont_witness(B.Pos.mul(kb, ad), B.Pos.mul(ka, bd), EQ{}))),
        hmx)

def q_padic_norm_add_le_max(+p: Nat, +a: B.Q, +b: B.Q, +hp: N.IsPrime(p)) ->
  B.Q.le(q_padic_norm(p, B.Q.add(a, b)), q_max(q_padic_norm(p, a), q_padic_norm(p, b))):
  match a b:
    case B.Q{an, ad} B.Q{bn, bd}:
      q_padic_norm_add_le_max.go(p, hp, an, ad, bn, bd, z_classify(an), z_classify(bn))

def q_padic_norm_sub_le_max(+p: Nat, +a: B.Q, +b: B.Q, +hp: N.IsPrime(p)) ->
  B.Q.le(q_padic_norm(p, B.Q.sub(a, b)), q_max(q_padic_norm(p, a), q_padic_norm(p, b))):
  B.Q.le_trans(q_padic_norm(p, B.Q.add(a, B.Q.neg(b))),
    q_max(q_padic_norm(p, a), q_padic_norm(p, B.Q.neg(b))),
    q_max(q_padic_norm(p, a), q_padic_norm(p, b)),
    q_padic_norm_add_le_max(p, a, B.Q.neg(b), hp),
    q_max_mono(q_padic_norm(p, a), q_padic_norm(p, a), q_padic_norm(p, B.Q.neg(b)), q_padic_norm(p, b),
      B.Q.le_refl(q_padic_norm(p, a)),
      B.Q.le_of_eq(q_padic_norm(p, B.Q.neg(b)), q_padic_norm(p, b), q_padic_norm_neg(p, b, hp))))

# Finite-list sum ultrametric bound
def q_list_max_norm(+p: Nat, xs: List<&2, B.Q>) -> B.Q:
  match xs:
    case Nil{}: B.Q.zero()
    case Con{+x, rest}: q_max(q_padic_norm(p, x), q_list_max_norm(p, rest))

def q_padic_norm_sum_le_max(+p: Nat, +hp: N.IsPrime(p), +xs: List<&2, B.Q>) ->
  B.Q.le(q_padic_norm(p, B.Q.sum(xs)), q_list_max_norm(p, xs)):
  match xs:
    case Nil{}: B.Q.le_refl(B.Q.zero())
    case Con{+x, +rest}:
      B.Q.le_trans(
        q_padic_norm(p, B.Q.add(x, B.Q.sum(rest))),
        q_max(q_padic_norm(p, x), q_padic_norm(p, B.Q.sum(rest))),
        q_max(q_padic_norm(p, x), q_list_max_norm(p, rest)),
        q_padic_norm_add_le_max(p, x, B.Q.sum(rest), hp),
        q_max_mono(q_padic_norm(p, x), q_padic_norm(p, x),
          q_padic_norm(p, B.Q.sum(rest)), q_list_max_norm(p, rest),
          B.Q.le_refl(q_padic_norm(p, x)),
          q_padic_norm_sum_le_max(p, hp, rest)))

# --- Ultrametric Averaging Lemma ---

type WeightedQ is Data:
  WQ{w: B.Q, x: B.Q}

def WeightedQ.w(it: WeightedQ) -> B.Q:
  WQ{w, _} = it
  w

def WeightedQ.x(it: WeightedQ) -> B.Q:
  WQ{_, x} = it
  x

def wq_weighted_sum(xs: List<&2, WeightedQ>) -> B.Q:
  match xs:
    case Nil{}: B.Q.zero()
    case Con{WQ{+w, +x}, rest}: B.Q.add(B.Q.mul(w, x), wq_weighted_sum(rest))

def AllWeightsLeOne(+p: Nat, xs: List<&2, WeightedQ>) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{WQ{+w, _}, rest}:
      B.PAnd<&2, &2, B.Q.le(q_padic_norm(p, w), B.Q.one()), AllWeightsLeOne(p, rest)>

def InWeightedList(item: WeightedQ, xs: List<&2, WeightedQ>) -> Data:
  match xs:
    case Nil{}: Empty
    case Con{h, rest}:
      B.POr<&2, &2, {item == h : WeightedQ}, InWeightedList(item, rest)>

def q_padic_norm_mul_le_right(+p: Nat, +w: B.Q, +x: B.Q, +hp: N.IsPrime(p),
  hw: B.Q.le(q_padic_norm(p, w), B.Q.one())) ->
  B.Q.le(q_padic_norm(p, B.Q.mul(w, x)), q_padic_norm(p, x)):
  B.Q.le_rw(
    B.Q.mul(q_padic_norm(p, w), q_padic_norm(p, x)), q_padic_norm(p, B.Q.mul(w, x)),
    B.Q.mul(B.Q.one(), q_padic_norm(p, x)), q_padic_norm(p, x),
    B.Q.eq_sym(q_padic_norm(p, B.Q.mul(w, x)), B.Q.mul(q_padic_norm(p, w), q_padic_norm(p, x)), q_padic_norm_mul(p, w, x, hp)),
    B.Q.mul_one_l(q_padic_norm(p, x)),
    B.Q.le_mul_nonneg(q_padic_norm(p, w), B.Q.one(), q_padic_norm(p, x), hw, q_padic_norm_nonneg(p, x)))

def ultrametric_averaging.choose(+p: Nat, +hd: WeightedQ, +tl: List<&2, WeightedQ>, +it_tl: WeightedQ,
  hin_tl: InWeightedList(it_tl, tl),
  hbound: B.Q.le(q_padic_norm(p, wq_weighted_sum(Con{hd, tl})), q_max(q_padic_norm(p, WeightedQ.x(hd)), q_padic_norm(p, WeightedQ.x(it_tl)))),
  choice: B.POr<&2, &2,
    B.Q.eq(q_max(q_padic_norm(p, WeightedQ.x(hd)), q_padic_norm(p, WeightedQ.x(it_tl))), q_padic_norm(p, WeightedQ.x(hd))),
    B.Q.eq(q_max(q_padic_norm(p, WeightedQ.x(hd)), q_padic_norm(p, WeightedQ.x(it_tl))), q_padic_norm(p, WeightedQ.x(it_tl)))>) ->
  B.PEx<&2, &2, WeightedQ, it =>
    B.PAnd<&2, &2,
      InWeightedList(it, Con{hd, tl}),
      B.Q.le(q_padic_norm(p, wq_weighted_sum(Con{hd, tl})), q_padic_norm(p, WeightedQ.x(it)))>>:
  match choice:
    case B.OrL{hl}:
      B.ExIntro{hd, B.AndIntro{B.OrL{{==}},
        B.Q.le_rw(q_padic_norm(p, wq_weighted_sum(Con{hd, tl})), q_padic_norm(p, wq_weighted_sum(Con{hd, tl})),
          q_max(q_padic_norm(p, WeightedQ.x(hd)), q_padic_norm(p, WeightedQ.x(it_tl))), q_padic_norm(p, WeightedQ.x(hd)),
          B.Q.eq_refl(q_padic_norm(p, wq_weighted_sum(Con{hd, tl}))), hl, hbound)}}
    case B.OrR{hr}:
      B.ExIntro{it_tl, B.AndIntro{B.OrR{hin_tl},
        B.Q.le_rw(q_padic_norm(p, wq_weighted_sum(Con{hd, tl})), q_padic_norm(p, wq_weighted_sum(Con{hd, tl})),
          q_max(q_padic_norm(p, WeightedQ.x(hd)), q_padic_norm(p, WeightedQ.x(it_tl))), q_padic_norm(p, WeightedQ.x(it_tl)),
          B.Q.eq_refl(q_padic_norm(p, wq_weighted_sum(Con{hd, tl}))), hr, hbound)}}

def ultrametric_averaging.step(+p: Nat, +hp: N.IsPrime(p),
  +w0: B.Q, +x0: B.Q, +hd2: WeightedQ, +tl2: List<&2, WeightedQ>,
  hw0: B.Q.le(q_padic_norm(p, w0), B.Q.one()),
  ih: B.PEx<&2, &2, WeightedQ, it =>
        B.PAnd<&2, &2,
          InWeightedList(it, Con{hd2, tl2}),
          B.Q.le(q_padic_norm(p, wq_weighted_sum(Con{hd2, tl2})), q_padic_norm(p, WeightedQ.x(it)))>>) ->
  B.PEx<&2, &2, WeightedQ, it =>
    B.PAnd<&2, &2,
      InWeightedList(it, Con{WQ{w0, x0}, Con{hd2, tl2}}),
      B.Q.le(q_padic_norm(p, wq_weighted_sum(Con{WQ{w0, x0}, Con{hd2, tl2}})), q_padic_norm(p, WeightedQ.x(it)))>>:
  match ih:
    case B.ExIntro{+it_tl, B.AndIntro{hin_tl, hle_tl}}:
      +hd = {WQ{w0, x0} : WeightedQ}
      +tl = {Con{hd2, tl2} : List<&2, WeightedQ>}
      +hbound = B.Q.le_trans(
        q_padic_norm(p, B.Q.add(B.Q.mul(w0, x0), wq_weighted_sum(tl))),
        q_max(q_padic_norm(p, B.Q.mul(w0, x0)), q_padic_norm(p, wq_weighted_sum(tl))),
        q_max(q_padic_norm(p, x0), q_padic_norm(p, WeightedQ.x(it_tl))),
        q_padic_norm_add_le_max(p, B.Q.mul(w0, x0), wq_weighted_sum(tl), hp),
        q_max_mono(q_padic_norm(p, B.Q.mul(w0, x0)), q_padic_norm(p, x0),
          q_padic_norm(p, wq_weighted_sum(tl)), q_padic_norm(p, WeightedQ.x(it_tl)),
          q_padic_norm_mul_le_right(p, w0, x0, hp, hw0), hle_tl))
      ultrametric_averaging.choose(p, hd, tl, it_tl, hin_tl, hbound,
        q_max_choice(q_padic_norm(p, x0), q_padic_norm(p, WeightedQ.x(it_tl))))

def ultrametric_averaging.go(+p: Nat, +hp: N.IsPrime(p),
  +tl: List<&2, WeightedQ>, +hd: WeightedQ,
  hw: AllWeightsLeOne(p, Con{hd, tl})) ->
  B.PEx<&2, &2, WeightedQ, it =>
    B.PAnd<&2, &2,
      InWeightedList(it, Con{hd, tl}),
      B.Q.le(q_padic_norm(p, wq_weighted_sum(Con{hd, tl})), q_padic_norm(p, WeightedQ.x(it)))>>:
  match tl hd hw:
    case Nil{} WQ{+w0, +x0} B.AndIntro{hw0, _}:
      +hsum = B.Q.add_zero_r(B.Q.mul(w0, x0))
      +hle = B.Q.le_rw(q_padic_norm(p, B.Q.mul(w0, x0)), q_padic_norm(p, B.Q.add(B.Q.mul(w0, x0), B.Q.zero())),
        q_padic_norm(p, x0), q_padic_norm(p, x0),
        B.Q.eq_sym(q_padic_norm(p, B.Q.add(B.Q.mul(w0, x0), B.Q.zero())), q_padic_norm(p, B.Q.mul(w0, x0)),
          q_padic_norm_congr(p, B.Q.add(B.Q.mul(w0, x0), B.Q.zero()), B.Q.mul(w0, x0), hp, hsum)),
        B.Q.eq_refl(q_padic_norm(p, x0)),
        q_padic_norm_mul_le_right(p, w0, x0, hp, hw0))
      B.ExIntro{WQ{w0, x0}, B.AndIntro{B.OrL{{==}}, hle}}
    case Con{+hd2, +tl2} WQ{+w0, +x0} B.AndIntro{hw0, hw_tl}:
      ultrametric_averaging.step(p, hp, w0, x0, hd2, tl2, hw0,
        ultrametric_averaging.go(p, hp, tl2, hd2, hw_tl))

def ultrametric_averaging(+p: Nat, +hp: N.IsPrime(p),
  +hd: WeightedQ, +tl: List<&2, WeightedQ>,
  hw: AllWeightsLeOne(p, Con{hd, tl})) ->
  B.PEx<&2, &2, WeightedQ, it =>
    B.PAnd<&2, &2,
      InWeightedList(it, Con{hd, tl}),
      B.Q.le(q_padic_norm(p, wq_weighted_sum(Con{hd, tl})), q_padic_norm(p, WeightedQ.x(it)))>>:
  ultrametric_averaging.go(p, hp, tl, hd, hw)

# ----------------------------------------------------------------------------
# 3. Bridge to `categories/wallets.bend`: Adelic Product Formula, Concrete
#    Rational `WalletSystem`, Local-Global Integrality & Tested Clearing
# ----------------------------------------------------------------------------

# --- Deduplicated Strictly-Sorted Prime Support ---

def InNatList(x: Nat, xs: List<&2, Nat>) -> Data:
  match xs:
    case Nil{}: Empty
    case Con{y, rest}: B.POr<&2, &2, {x == y : Nat}, InNatList(x, rest)>

def StrictSortedFrom(lo: Nat, xs: List<&2, Nat>) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{+p, rest}: B.PAnd<&2, &2, N.NatLt(lo, p), StrictSortedFrom(p, rest)>

def strict_sorted_weaken(+lo1: Nat, +lo2: Nat, +xs: List<&2, Nat>,
  hlt: N.NatLt(lo1, lo2), hs: StrictSortedFrom(lo2, xs)) -> StrictSortedFrom(lo1, xs):
  match xs hs:
    case Nil{} _: Unit{}
    case Con{+x, _} B.AndIntro{hlo2_x, hrest}:
      B.AndIntro{nat_lt_trans(lo1, lo2, x, hlt, hlo2_x), hrest}

def insert_unique.cmp(+x: Nat, +y: Nat, +rest: List<&2, Nat>, +ins_rest: List<&2, Nat>,
  cmp: B.POr<&2, &2, {x == y : Nat}, B.POr<&2, &2, N.NatLt(x, y), N.NatLt(y, x)>>) -> List<&2, Nat>:
  match cmp:
    case B.OrL{_}: Con{y, rest}
    case B.OrR{B.OrL{_}}: Con{x, Con{y, rest}}
    case B.OrR{B.OrR{_}}: Con{y, ins_rest}

def insert_unique(+x: Nat, +xs: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}: Con{x, Nil{}}
    case Con{+y, +rest}: insert_unique.cmp(x, y, rest, insert_unique(x, rest), N.nat_trichotomy(x, y))

def insert_unique_all_primes.cmp(+x: Nat, +y: Nat, +rest: List<&2, Nat>, +ins_rest: List<&2, Nat>,
  +hx: N.IsPrime(x), +hy: N.IsPrime(y), +hrest: N.AllPrimes(rest), +hins: N.AllPrimes(ins_rest),
  cmp: B.POr<&2, &2, {x == y : Nat}, B.POr<&2, &2, N.NatLt(x, y), N.NatLt(y, x)>>) ->
  N.AllPrimes(insert_unique.cmp(x, y, rest, ins_rest, cmp)):
  match cmp:
    case B.OrL{_}: B.AndIntro{hy, hrest}
    case B.OrR{B.OrL{_}}: B.AndIntro{hx, B.AndIntro{hy, hrest}}
    case B.OrR{B.OrR{_}}: B.AndIntro{hy, hins}

def insert_unique_all_primes(+xs: List<&2, Nat>, +x: Nat, +hx: N.IsPrime(x), +hxs: N.AllPrimes(xs)) ->
  N.AllPrimes(insert_unique(x, xs)):
  match xs hxs:
    case Nil{} _: B.AndIntro{hx, Unit{}}
    case Con{+y, +rest} B.AndIntro{+hy, +hrest}:
      insert_unique_all_primes.cmp(x, y, rest, insert_unique(x, rest), hx, hy, hrest,
        insert_unique_all_primes(rest, x, hx, hrest), N.nat_trichotomy(x, y))

def insert_unique_strict_sorted.cmp(+lo: Nat, +x: Nat, +y: Nat, +rest: List<&2, Nat>, +ins_rest: List<&2, Nat>,
  +hlo_x: N.NatLt(lo, x), +hlo_y: N.NatLt(lo, y), +hrest: StrictSortedFrom(y, rest),
  rec: N.NatLt(y, x) -> StrictSortedFrom(y, ins_rest),
  cmp: B.POr<&2, &2, {x == y : Nat}, B.POr<&2, &2, N.NatLt(x, y), N.NatLt(y, x)>>) ->
  StrictSortedFrom(lo, insert_unique.cmp(x, y, rest, ins_rest, cmp)):
  match cmp:
    case B.OrL{_}: B.AndIntro{hlo_y, hrest}
    case B.OrR{B.OrL{hxy}}: B.AndIntro{hlo_x, B.AndIntro{hxy, hrest}}
    case B.OrR{B.OrR{hyx}}: B.AndIntro{hlo_y, rec(hyx)}

def insert_unique_strict_sorted(+xs: List<&2, Nat>, +lo: Nat, +x: Nat,
  +hlo_x: N.NatLt(lo, x), +hs: StrictSortedFrom(lo, xs)) ->
  StrictSortedFrom(lo, insert_unique(x, xs)):
  match xs hs:
    case Nil{} _: B.AndIntro{hlo_x, Unit{}}
    case Con{+y, +rest} B.AndIntro{+hlo_y, +hrest}:
      insert_unique_strict_sorted.cmp(lo, x, y, rest, insert_unique(x, rest), hlo_x, hlo_y, hrest,
        hyx => insert_unique_strict_sorted(rest, y, x, hyx, hrest), N.nat_trichotomy(x, y))

def insert_unique_mem_self.cmp(+x: Nat, +y: Nat, +rest: List<&2, Nat>, +ins_rest: List<&2, Nat>,
  +hrec: InNatList(x, ins_rest),
  cmp: B.POr<&2, &2, {x == y : Nat}, B.POr<&2, &2, N.NatLt(x, y), N.NatLt(y, x)>>) ->
  InNatList(x, insert_unique.cmp(x, y, rest, ins_rest, cmp)):
  match cmp:
    case B.OrL{heq}: B.OrL{heq}
    case B.OrR{B.OrL{_}}: B.OrL{{==}}
    case B.OrR{B.OrR{_}}: B.OrR{hrec}

def insert_unique_mem_self(+xs: List<&2, Nat>, +x: Nat) -> InNatList(x, insert_unique(x, xs)):
  match xs:
    case Nil{}: B.OrL{{==}}
    case Con{+y, +rest}:
      insert_unique_mem_self.cmp(x, y, rest, insert_unique(x, rest), insert_unique_mem_self(rest, x), N.nat_trichotomy(x, y))

def insert_unique_mem_old.cmp(+x: Nat, +z: Nat, +y: Nat, +rest: List<&2, Nat>, +ins_rest: List<&2, Nat>,
  hin: InNatList(z, Con{y, rest}),
  rec: InNatList(z, rest) -> InNatList(z, ins_rest),
  cmp: B.POr<&2, &2, {x == y : Nat}, B.POr<&2, &2, N.NatLt(x, y), N.NatLt(y, x)>>) ->
  InNatList(z, insert_unique.cmp(x, y, rest, ins_rest, cmp)):
  match hin cmp:
    case hin B.OrL{_}: hin
    case hin B.OrR{B.OrL{_}}: B.OrR{hin}
    case B.OrL{heq} B.OrR{B.OrR{_}}: B.OrL{heq}
    case B.OrR{hr} B.OrR{B.OrR{_}}: B.OrR{rec(hr)}

def insert_unique_mem_old(+xs: List<&2, Nat>, +x: Nat, +z: Nat, hin: InNatList(z, xs)) ->
  InNatList(z, insert_unique(x, xs)):
  match xs hin:
    case Nil{} e: B.Empty.elim(InNatList(z, Con{x, Nil{}}), e)
    case Con{+y, +rest} hin1:
      insert_unique_mem_old.cmp(x, z, y, rest, insert_unique(x, rest), hin1,
        hr => insert_unique_mem_old(rest, x, z, hr), N.nat_trichotomy(x, y))

def insert_all_unique(xs: List<&2, Nat>, +acc: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}: acc
    case Con{+x, rest}: insert_unique(x, insert_all_unique(rest, acc))

def insert_all_unique_all_primes(+xs: List<&2, Nat>, +acc: List<&2, Nat>,
  +hxs: N.AllPrimes(xs), +hacc: N.AllPrimes(acc)) -> N.AllPrimes(insert_all_unique(xs, acc)):
  match xs hxs:
    case Nil{} _: hacc
    case Con{+x, +rest} B.AndIntro{+hx, +hrest}:
      insert_unique_all_primes(insert_all_unique(rest, acc), x, hx,
        insert_all_unique_all_primes(rest, acc, hrest, hacc))

def prime_gt1.go(+p: Nat, hge2: N.NatLe(2n, p)) -> N.NatLt(1n, p):
  match hge2:
    case B.ExIntro{+d, hd}: B.ExIntro{d, hd}

def prime_gt1(+p: Nat, +hp: N.IsPrime(p)) -> N.NatLt(1n, p):
  prime_gt1.go(p, N.prime_ge2(p, hp))

def insert_all_unique_strict_sorted(+xs: List<&2, Nat>, +acc: List<&2, Nat>,
  +hxs: N.AllPrimes(xs), +hacc: StrictSortedFrom(1n, acc)) -> StrictSortedFrom(1n, insert_all_unique(xs, acc)):
  match xs hxs:
    case Nil{} _: hacc
    case Con{+x, +rest} B.AndIntro{+hx, +hrest}:
      insert_unique_strict_sorted(insert_all_unique(rest, acc), 1n, x,
        prime_gt1.go(x, N.prime_ge2(x, hx)),
        insert_all_unique_strict_sorted(rest, acc, hrest, hacc))

def insert_all_unique_mem_l(+xs: List<&2, Nat>, +acc: List<&2, Nat>, +z: Nat, hin: InNatList(z, xs)) ->
  InNatList(z, insert_all_unique(xs, acc)):
  match xs hin:
    case Nil{} e: B.Empty.elim(InNatList(z, acc), e)
    case Con{+x, +rest} B.OrL{heq}:
      B.Eq.subst(Nat, t => InNatList(t, insert_unique(x, insert_all_unique(rest, acc))),
        x, z, Equal.sym(Nat, z, x, heq), insert_unique_mem_self(insert_all_unique(rest, acc), x))
    case Con{+x, +rest} B.OrR{hr}:
      insert_unique_mem_old(insert_all_unique(rest, acc), x, z, insert_all_unique_mem_l(rest, acc, z, hr))

def insert_all_unique_mem_r(+xs: List<&2, Nat>, +acc: List<&2, Nat>, +z: Nat, hin: InNatList(z, acc)) ->
  InNatList(z, insert_all_unique(xs, acc)):
  match xs:
    case Nil{}: hin
    case Con{+x, +rest}:
      insert_unique_mem_old(insert_all_unique(rest, acc), x, z, insert_all_unique_mem_r(rest, acc, z, hin))

def prime_divides_list_prod_in.step(+p: Nat, +q: Nat, +qt: List<&2, Nat>,
  +hp: N.IsPrime(p), +hq: N.IsPrime(q),
  rec: N.Divides(p, N.list_prod(qt)) -> InNatList(p, qt),
  split: B.POr<&2, &2, N.Divides(p, q), N.Divides(p, N.list_prod(qt))>) -> InNatList(p, Con{q, qt}):
  match split:
    case B.OrL{hpq}: B.OrL{N.prime_divides_prime_eq(p, q, hp, hq, hpq)}
    case B.OrR{hpt}: B.OrR{rec(hpt)}

def prime_divides_list_prod_in(+qs: List<&2, Nat>, +p: Nat, +hp: N.IsPrime(p),
  +hqs: N.AllPrimes(qs), hdiv: N.Divides(p, N.list_prod(qs))) -> InNatList(p, qs):
  match qs hqs hdiv:
    case Nil{} _ h1: B.Empty.elim(Empty, prime_not_div_one(p, hp, h1))
    case Con{+q, +qt} B.AndIntro{+hq, +hqt} hdiv_c:
      prime_divides_list_prod_in.step(p, q, qt, hp, hq,
        hd => prime_divides_list_prod_in(qt, p, hp, hqt, hd),
        N.prime_divides_mul(p, hp, q, N.list_prod(qt), hdiv_c))

# --- Exact Prime-Power Product Reconstruction (`nat_prod_pow_val_eq`) ---

def prod_pow_val(ps: List<&2, Nat>, +n: Nat) -> Nat:
  match ps:
    case Nil{}: 1n
    case Con{+p, rest}: N.nat_mul(nat_pow(p, nat_padic_val(p, n)), prod_pow_val(rest, n))

def prod_pow_val_pos(+ps: List<&2, Nat>, +n: Nat, +hps: N.AllPrimes(ps)) -> N.NatLe(1n, prod_pow_val(ps, n)):
  match ps hps:
    case Nil{} _: B.ExIntro{0n, {==}}
    case Con{+p, +rest} B.AndIntro{+hp, +hrest}:
      nat_mul_pos(nat_pow(p, nat_padic_val(p, n)), prod_pow_val(rest, n),
        nat_pow_pos(p, nat_padic_val(p, n), nat_le_of_ge2(p, N.prime_ge2(p, hp))),
        prod_pow_val_pos(rest, n, hrest))

def prod_pow_val_congr_gt(+ps: List<&2, Nat>, +p: Nat, +k: Nat, +m: Nat,
  +hp: N.IsPrime(p), +hm_pos: N.NatLe(1n, m),
  +hps: N.AllPrimes(ps), +hs: StrictSortedFrom(p, ps)) ->
  {prod_pow_val(ps, N.nat_mul(nat_pow(p, k), m)) == prod_pow_val(ps, m) : Nat}:
  match ps hps hs:
    case Nil{} _ _: {==}
    case Con{+r, +rest} B.AndIntro{+hr, +hrest} B.AndIntro{+hp_lt_r, +hs_rest}:
      +hp_pos = nat_le_of_ge2(p, N.prime_ge2(p, hp))
      +hvr_p = nat_padic_val_prime_ne(r, p, hr, hp, heq => nat_lt_ne(p, r, hp_lt_r, Equal.sym(Nat, r, p, heq)))
      +hvr_pk = Equal.trans(Nat, nat_padic_val(r, nat_pow(p, k)), N.nat_mul(k, nat_padic_val(r, p)), 0n,
        nat_padic_val_pow(r, p, k, hr, hp_pos),
        Equal.trans(Nat, N.nat_mul(k, nat_padic_val(r, p)), N.nat_mul(k, 0n), 0n,
          Equal.cong(Nat, Nat, t => N.nat_mul(k, t), nat_padic_val(r, p), 0n, hvr_p), N.nat_mul_zero_r(k)))
      +hvr = Equal.trans(Nat, nat_padic_val(r, N.nat_mul(nat_pow(p, k), m)),
        Nat.add(nat_padic_val(r, nat_pow(p, k)), nat_padic_val(r, m)), nat_padic_val(r, m),
        nat_padic_val_mul(r, nat_pow(p, k), m, hr, nat_pow_pos(p, k, hp_pos), hm_pos),
        Equal.cong(Nat, Nat, t => Nat.add(t, nat_padic_val(r, m)), nat_padic_val(r, nat_pow(p, k)), 0n, hvr_pk))
      +hhead = Equal.cong(Nat, Nat, t => nat_pow(r, t), nat_padic_val(r, N.nat_mul(nat_pow(p, k), m)), nat_padic_val(r, m), hvr)
      +htail = prod_pow_val_congr_gt(rest, p, k, m, hp, hm_pos, hrest, strict_sorted_weaken(p, r, rest, hp_lt_r, hs_rest))
      Equal.trans(Nat,
        N.nat_mul(nat_pow(r, nat_padic_val(r, N.nat_mul(nat_pow(p, k), m))), prod_pow_val(rest, N.nat_mul(nat_pow(p, k), m))),
        N.nat_mul(nat_pow(r, nat_padic_val(r, m)), prod_pow_val(rest, N.nat_mul(nat_pow(p, k), m))),
        N.nat_mul(nat_pow(r, nat_padic_val(r, m)), prod_pow_val(rest, m)),
        Equal.cong(Nat, Nat, t => N.nat_mul(t, prod_pow_val(rest, N.nat_mul(nat_pow(p, k), m))),
          nat_pow(r, nat_padic_val(r, N.nat_mul(nat_pow(p, k), m))), nat_pow(r, nat_padic_val(r, m)), hhead),
        Equal.cong(Nat, Nat, t => N.nat_mul(nat_pow(r, nat_padic_val(r, m)), t),
          prod_pow_val(rest, N.nat_mul(nat_pow(p, k), m)), prod_pow_val(rest, m), htail))

def not_div_to_div_bool_false.go(+p: Nat, +m: Nat, hp_pos: N.NatLe(1n, p),
  hndiv: B.Not(N.Divides(p, m)), b: Bool, hb: {N.div_bool(N.nat_pred(p), m) == b : Bool}) ->
  {N.div_bool(N.nat_pred(p), m) == False{} : Bool}:
  match b hb:
    case False{} hf: hf
    case True{} ht:
      +hd1 = N.div_bool_sound(N.nat_pred(p), m, ht)
      +hdp = N.div_rew_l(1n+N.nat_pred(p), p, m, nat_succ_pred(p, hp_pos), hd1)
      B.Empty.elim({N.div_bool(N.nat_pred(p), m) == False{} : Bool}, hndiv(hdp))

def not_div_to_div_bool_false(+p: Nat, +m: Nat, +hp: N.IsPrime(p), hndiv: B.Not(N.Divides(p, m))) ->
  {N.div_bool(N.nat_pred(p), m) == False{} : Bool}:
  not_div_to_div_bool_false.go(p, m, nat_le_of_ge2(p, N.prime_ge2(p, hp)), hndiv, N.div_bool(N.nat_pred(p), m), {==})

def div_bool_false_to_not_div(+p: Nat, +m: Nat, +hp: N.IsPrime(p),
  hf: {N.div_bool(N.nat_pred(p), m) == False{} : Bool}, hdiv: N.Divides(p, m)) -> Empty:
  +hsp = nat_succ_pred(p, nat_le_of_ge2(p, N.prime_ge2(p, hp)))
  N.div_bool_false_not_div(N.nat_pred(p), m, hf, N.div_rew_l(p, 1n+N.nat_pred(p), m, Equal.sym(Nat, 1n+N.nat_pred(p), p, hsp), hdiv))

def nat_prod_pow_val_eq.nil_ge2(+n2: Nat,
  hcov: @+q: Nat -> @+hq: N.IsPrime(q) -> N.Divides(q, 2n+n2) -> Empty,
  pd: N.PrimeDivisor<2n+n2>) -> {1n == 2n+n2 : Nat}:
  match pd:
    case N.PDiv{+q, +k, +hq, _, hqk}:
      B.Empty.elim({1n == 2n+n2 : Nat}, hcov(q, hq, B.ExIntro{k, hqk}))

def nat_prod_pow_val_eq.nil(+n: Nat, hn_pos: N.NatLe(1n, n),
  hcov: @+q: Nat -> @+hq: N.IsPrime(q) -> N.Divides(q, n) -> Empty) -> {1n == n : Nat}:
  match n hn_pos:
    case 0n B.ExIntro{+d, hd}: B.Empty.elim({1n == 0n : Nat}, N.nat_succ_ne_zero(d, hd))
    case 1n _: {==}
    case 2n+n2 _: nat_prod_pow_val_eq.nil_ge2(n2, hcov, N.find_prime_divisor(n2))

def nat_prod_pow_val_eq.drop_head(+p: Nat, +m: Nat, +q: Nat, +rest: List<&2, Nat>,
  +hp: N.IsPrime(p), +hndiv_b: {N.div_bool(N.nat_pred(p), m) == False{} : Bool},
  hdq_m: N.Divides(q, m), hin: InNatList(q, Con{p, rest})) -> InNatList(q, rest):
  match hin:
    case B.OrL{hqp}:
      B.Empty.elim(InNatList(q, rest),
        div_bool_false_to_not_div(p, m, hp, hndiv_b, N.div_rew_l(q, p, m, hqp, hdq_m)))
    case B.OrR{hr}: hr

def nat_prod_pow_val_eq.cons(+p: Nat, +rest: List<&2, Nat>, +n: Nat,
  +hp: N.IsPrime(p), +hrest: N.AllPrimes(rest), +hs_rest: StrictSortedFrom(p, rest),
  hcov: @+q: Nat -> @+hq: N.IsPrime(q) -> N.Divides(q, n) -> InNatList(q, Con{p, rest}),
  rec: @+m: Nat -> @+hm_pos: N.NatLe(1n, m) ->
       (@+q: Nat -> @+hq: N.IsPrime(q) -> N.Divides(q, m) -> InNatList(q, rest)) ->
       {prod_pow_val(rest, m) == m : Nat},
  dec: PadicDecomp(p, n)) ->
  {N.nat_mul(nat_pow(p, nat_padic_val(p, n)), prod_pow_val(rest, n)) == n : Nat}:
  match dec:
    case PDecompAt{+m, +hm_pos, hndiv, +heq}:
      +hndiv_b = not_div_to_div_bool_false(p, m, hp, hndiv)
      +hrec = rec(m, hm_pos,
        +q => +hq => +hdq =>
          nat_prod_pow_val_eq.drop_head(p, m, q, rest, hp, hndiv_b, hdq,
            hcov(q, hq, N.div_rew_r(q, N.nat_mul(nat_pow(p, nat_padic_val(p, n)), m), n, heq,
              N.div_mul_l(q, nat_pow(p, nat_padic_val(p, n)), m, hdq)))))
      +htail = Equal.trans(Nat, prod_pow_val(rest, n),
        prod_pow_val(rest, N.nat_mul(nat_pow(p, nat_padic_val(p, n)), m)), m,
        Equal.cong(Nat, Nat, t => prod_pow_val(rest, t), n, N.nat_mul(nat_pow(p, nat_padic_val(p, n)), m),
          Equal.sym(Nat, N.nat_mul(nat_pow(p, nat_padic_val(p, n)), m), n, heq)),
        Equal.trans(Nat, prod_pow_val(rest, N.nat_mul(nat_pow(p, nat_padic_val(p, n)), m)),
          prod_pow_val(rest, m), m,
          prod_pow_val_congr_gt(rest, p, nat_padic_val(p, n), m, hp, hm_pos, hrest, hs_rest), hrec))
      Equal.trans(Nat, N.nat_mul(nat_pow(p, nat_padic_val(p, n)), prod_pow_val(rest, n)),
        N.nat_mul(nat_pow(p, nat_padic_val(p, n)), m), n,
        Equal.cong(Nat, Nat, t => N.nat_mul(nat_pow(p, nat_padic_val(p, n)), t), prod_pow_val(rest, n), m, htail), heq)

def nat_prod_pow_val_eq(+ps: List<&2, Nat>, +lo: Nat, +n: Nat, +hn_pos: N.NatLe(1n, n),
  +hps: N.AllPrimes(ps), +hs: StrictSortedFrom(lo, ps),
  hcov: @+q: Nat -> @+hq: N.IsPrime(q) -> N.Divides(q, n) -> InNatList(q, ps)) ->
  {prod_pow_val(ps, n) == n : Nat}:
  match ps hps hs:
    case Nil{} _ _: nat_prod_pow_val_eq.nil(n, hn_pos, hcov)
    case Con{+p, +rest} B.AndIntro{+hp, +hrest} B.AndIntro{_, +hs_rest}:
      nat_prod_pow_val_eq.cons(p, rest, n, hp, hrest, hs_rest, hcov,
        +m => +hm => hc => nat_prod_pow_val_eq(rest, p, m, hm, hrest, hs_rest, hc),
        nat_padic_decomp(p, n, hp, hn_pos))

# --- `posq_prime_support`, `posq_to_factor_entries`, and Full Adelic Product Formula ---

def pfact_ps(-n: Nat, pf: N.PrimeFactorization<n>) -> List<&2, Nat>:
  match pf:
    case N.PFact{ps, _, _, _}: ps

def posq_prime_support(+x: B.PosQ) -> List<&2, Nat>:
  B.PosQ{num, den} = x
  +ps_n = pfact_ps(pos_to_nat(num), N.nat_factorize(pos_to_nat(num), pos_to_nat_pos(num)))
  +ps_d = pfact_ps(pos_to_nat(den), N.nat_factorize(pos_to_nat(den), pos_to_nat_pos(den)))
  insert_all_unique(ps_n, insert_all_unique(ps_d, Nil{}))

def posq_to_factor_entries_list(ps: List<&2, Nat>, +x: B.PosQ) -> List<&2, W.FactorEntry>:
  match ps:
    case Nil{}: Nil{}
    case Con{+p, rest}:
      Con{W.FactorEntry{N.nat_pred(p),
                        nat_padic_val(p, pos_to_nat(B.PosQ.num(x))),
                        nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))},
          posq_to_factor_entries_list(rest, x)}

def posq_to_factor_entries(+x: B.PosQ) -> List<&2, W.FactorEntry>:
  posq_to_factor_entries_list(posq_prime_support(x), x)

def posq_prime_support_all_primes.go(+n: Nat, +d: Nat,
  pfn: N.PrimeFactorization<n>, pfd: N.PrimeFactorization<d>) ->
  N.AllPrimes(insert_all_unique(pfact_ps(n, pfn), insert_all_unique(pfact_ps(d, pfd), Nil{}))):
  match pfn pfd:
    case N.PFact{+psn, +hpn, _, _} N.PFact{+psd, +hpd, _, _}:
      insert_all_unique_all_primes(psn, insert_all_unique(psd, Nil{}), hpn,
        insert_all_unique_all_primes(psd, Nil{}, hpd, Unit{}))

def posq_prime_support_all_primes(+x: B.PosQ) -> N.AllPrimes(posq_prime_support(x)):
  match x:
    case B.PosQ{num, den}:
      posq_prime_support_all_primes.go(pos_to_nat(num), pos_to_nat(den),
        N.nat_factorize(pos_to_nat(num), pos_to_nat_pos(num)),
        N.nat_factorize(pos_to_nat(den), pos_to_nat_pos(den)))

def posq_prime_support_strict_sorted.go(+n: Nat, +d: Nat,
  pfn: N.PrimeFactorization<n>, pfd: N.PrimeFactorization<d>) ->
  StrictSortedFrom(1n, insert_all_unique(pfact_ps(n, pfn), insert_all_unique(pfact_ps(d, pfd), Nil{}))):
  match pfn pfd:
    case N.PFact{+psn, +hpn, _, _} N.PFact{+psd, +hpd, _, _}:
      insert_all_unique_strict_sorted(psn, insert_all_unique(psd, Nil{}), hpn,
        insert_all_unique_strict_sorted(psd, Nil{}, hpd, Unit{}))

def posq_prime_support_strict_sorted(+x: B.PosQ) -> StrictSortedFrom(1n, posq_prime_support(x)):
  match x:
    case B.PosQ{num, den}:
      posq_prime_support_strict_sorted.go(pos_to_nat(num), pos_to_nat(den),
        N.nat_factorize(pos_to_nat(num), pos_to_nat_pos(num)),
        N.nat_factorize(pos_to_nat(den), pos_to_nat_pos(den)))

def posq_prime_support_covers_num.go(+n: Nat, +d: Nat, +q: Nat, +hq: N.IsPrime(q),
  pfn: N.PrimeFactorization<n>, pfd: N.PrimeFactorization<d>, hdiv: N.Divides(q, n)) ->
  InNatList(q, insert_all_unique(pfact_ps(n, pfn), insert_all_unique(pfact_ps(d, pfd), Nil{}))):
  match pfn pfd:
    case N.PFact{+psn, +hpn, _, hprod_n} N.PFact{+psd, _, _, _}:
      +hin_n = prime_divides_list_prod_in(psn, q, hq, hpn,
        N.div_rew_r(q, n, N.list_prod(psn), Equal.sym(Nat, N.list_prod(psn), n, hprod_n), hdiv))
      insert_all_unique_mem_l(psn, insert_all_unique(psd, Nil{}), q, hin_n)

def posq_prime_support_covers_num(+x: B.PosQ, +q: Nat, +hq: N.IsPrime(q),
  hdiv: N.Divides(q, pos_to_nat(B.PosQ.num(x)))) -> InNatList(q, posq_prime_support(x)):
  match x hdiv:
    case B.PosQ{num, den} hdiv:
      posq_prime_support_covers_num.go(pos_to_nat(num), pos_to_nat(den), q, hq,
        N.nat_factorize(pos_to_nat(num), pos_to_nat_pos(num)),
        N.nat_factorize(pos_to_nat(den), pos_to_nat_pos(den)), hdiv)

def posq_prime_support_covers_den.go(+n: Nat, +d: Nat, +q: Nat, +hq: N.IsPrime(q),
  pfn: N.PrimeFactorization<n>, pfd: N.PrimeFactorization<d>, hdiv: N.Divides(q, d)) ->
  InNatList(q, insert_all_unique(pfact_ps(n, pfn), insert_all_unique(pfact_ps(d, pfd), Nil{}))):
  match pfn pfd:
    case N.PFact{+psn, _, _, _} N.PFact{+psd, +hpd, _, hprod_d}:
      +hin_d = prime_divides_list_prod_in(psd, q, hq, hpd,
        N.div_rew_r(q, d, N.list_prod(psd), Equal.sym(Nat, N.list_prod(psd), d, hprod_d), hdiv))
      insert_all_unique_mem_r(psn, insert_all_unique(psd, Nil{}), q, insert_all_unique_mem_l(psd, Nil{}, q, hin_d))

def posq_prime_support_covers_den(+x: B.PosQ, +q: Nat, +hq: N.IsPrime(q),
  hdiv: N.Divides(q, pos_to_nat(B.PosQ.den(x)))) -> InNatList(q, posq_prime_support(x)):
  match x hdiv:
    case B.PosQ{num, den} hdiv:
      posq_prime_support_covers_den.go(pos_to_nat(num), pos_to_nat(den), q, hq,
        N.nat_factorize(pos_to_nat(num), pos_to_nat_pos(num)),
        N.nat_factorize(pos_to_nat(den), pos_to_nat_pos(den)), hdiv)

def posq_padic_prod(ps: List<&2, Nat>, +x: B.PosQ) -> B.PosQ:
  match ps:
    case Nil{}: B.PosQ.one()
    case Con{+p, rest}: B.PosQ.mul(posq_padic_norm(p, x), posq_padic_prod(rest, x))

def factoredPadicProd_eq_padic_prod.go(+ps: List<&2, Nat>, +num: B.Pos, +den: B.Pos) ->
  {W.factoredPadicProd(posq_to_factor_entries_list(ps, B.PosQ{num, den})) ==
   posq_padic_prod(ps, B.PosQ{num, den}) : B.PosQ}:
  match ps:
    case Nil{}: {==}
    case Con{+p, +rest}:
      Equal.cong(B.PosQ, B.PosQ, t => B.PosQ.mul(posq_padic_norm(p, B.PosQ{num, den}), t),
        W.factoredPadicProd(posq_to_factor_entries_list(rest, B.PosQ{num, den})),
        posq_padic_prod(rest, B.PosQ{num, den}),
        factoredPadicProd_eq_padic_prod.go(rest, num, den))

def factoredPadicProd_eq_padic_prod(+ps: List<&2, Nat>, +x: B.PosQ) ->
  {W.factoredPadicProd(posq_to_factor_entries_list(ps, x)) == posq_padic_prod(ps, x) : B.PosQ}:
  match x:
    case B.PosQ{num, den}: factoredPadicProd_eq_padic_prod.go(ps, num, den)

def factoredArch_num_nat(+ps: List<&2, Nat>, +x: B.PosQ, +hps: N.AllPrimes(ps)) ->
  {pos_to_nat(B.PosQ.num(W.factoredArch(posq_to_factor_entries_list(ps, x)))) ==
   prod_pow_val(ps, pos_to_nat(B.PosQ.num(x))) : Nat}:
  match ps hps:
    case Nil{} _: {==}
    case Con{+p, +rest} B.AndIntro{+hp, +hrest}:
      +fe = {W.FactorEntry{N.nat_pred(p), nat_padic_val(p, pos_to_nat(B.PosQ.num(x))), nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))} : W.FactorEntry}
      +ea = W.entryArch(fe)
      +fa = W.factoredArch(posq_to_factor_entries_list(rest, x))
      +hsp = nat_succ_pred(p, nat_le_of_ge2(p, N.prime_ge2(p, hp)))
      +hea = Equal.trans(Nat, pos_to_nat(B.PosQ.num(ea)),
        nat_pow(1n+N.nat_pred(p), nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))),
        nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))),
        pow_ratio_num_nat(N.nat_pred(p), nat_padic_val(p, pos_to_nat(B.PosQ.num(x))), nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))),
        Equal.cong(Nat, Nat, t => nat_pow(t, nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))), 1n+N.nat_pred(p), p, hsp))
      Equal.trans(Nat, pos_to_nat(B.PosQ.num(B.PosQ.mul(ea, fa))),
        N.nat_mul(pos_to_nat(B.PosQ.num(ea)), pos_to_nat(B.PosQ.num(fa))),
        N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))), prod_pow_val(rest, pos_to_nat(B.PosQ.num(x)))),
        Equal.trans(Nat, pos_to_nat(B.PosQ.num(B.PosQ.mul(ea, fa))),
          pos_to_nat(B.Pos.mul(B.PosQ.num(ea), B.PosQ.num(fa))),
          N.nat_mul(pos_to_nat(B.PosQ.num(ea)), pos_to_nat(B.PosQ.num(fa))),
          Equal.cong(B.Pos, Nat, pos_to_nat, B.PosQ.num(B.PosQ.mul(ea, fa)), B.Pos.mul(B.PosQ.num(ea), B.PosQ.num(fa)), posq_mul_num(ea, fa)),
          pos_to_nat_mul(B.PosQ.num(ea), B.PosQ.num(fa))),
        Equal.trans(Nat, N.nat_mul(pos_to_nat(B.PosQ.num(ea)), pos_to_nat(B.PosQ.num(fa))),
          N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))), pos_to_nat(B.PosQ.num(fa))),
          N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))), prod_pow_val(rest, pos_to_nat(B.PosQ.num(x)))),
          Equal.cong(Nat, Nat, t => N.nat_mul(t, pos_to_nat(B.PosQ.num(fa))),
            pos_to_nat(B.PosQ.num(ea)), nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))), hea),
          Equal.cong(Nat, Nat, t => N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))), t),
            pos_to_nat(B.PosQ.num(fa)), prod_pow_val(rest, pos_to_nat(B.PosQ.num(x))), factoredArch_num_nat(rest, x, hrest))))

def factoredArch_den_nat(+ps: List<&2, Nat>, +x: B.PosQ, +hps: N.AllPrimes(ps)) ->
  {pos_to_nat(B.PosQ.den(W.factoredArch(posq_to_factor_entries_list(ps, x)))) ==
   prod_pow_val(ps, pos_to_nat(B.PosQ.den(x))) : Nat}:
  match ps hps:
    case Nil{} _: {==}
    case Con{+p, +rest} B.AndIntro{+hp, +hrest}:
      +fe = {W.FactorEntry{N.nat_pred(p), nat_padic_val(p, pos_to_nat(B.PosQ.num(x))), nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))} : W.FactorEntry}
      +ea = W.entryArch(fe)
      +fa = W.factoredArch(posq_to_factor_entries_list(rest, x))
      +hsp = nat_succ_pred(p, nat_le_of_ge2(p, N.prime_ge2(p, hp)))
      +hea = Equal.trans(Nat, pos_to_nat(B.PosQ.den(ea)),
        nat_pow(1n+N.nat_pred(p), nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))),
        nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))),
        pow_ratio_den_nat(N.nat_pred(p), nat_padic_val(p, pos_to_nat(B.PosQ.num(x))), nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))),
        Equal.cong(Nat, Nat, t => nat_pow(t, nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))), 1n+N.nat_pred(p), p, hsp))
      Equal.trans(Nat, pos_to_nat(B.PosQ.den(B.PosQ.mul(ea, fa))),
        N.nat_mul(pos_to_nat(B.PosQ.den(ea)), pos_to_nat(B.PosQ.den(fa))),
        N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))), prod_pow_val(rest, pos_to_nat(B.PosQ.den(x)))),
        Equal.trans(Nat, pos_to_nat(B.PosQ.den(B.PosQ.mul(ea, fa))),
          pos_to_nat(B.Pos.mul(B.PosQ.den(ea), B.PosQ.den(fa))),
          N.nat_mul(pos_to_nat(B.PosQ.den(ea)), pos_to_nat(B.PosQ.den(fa))),
          Equal.cong(B.Pos, Nat, pos_to_nat, B.PosQ.den(B.PosQ.mul(ea, fa)), B.Pos.mul(B.PosQ.den(ea), B.PosQ.den(fa)), posq_mul_den(ea, fa)),
          pos_to_nat_mul(B.PosQ.den(ea), B.PosQ.den(fa))),
        Equal.trans(Nat, N.nat_mul(pos_to_nat(B.PosQ.den(ea)), pos_to_nat(B.PosQ.den(fa))),
          N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))), pos_to_nat(B.PosQ.den(fa))),
          N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))), prod_pow_val(rest, pos_to_nat(B.PosQ.den(x)))),
          Equal.cong(Nat, Nat, t => N.nat_mul(t, pos_to_nat(B.PosQ.den(fa))),
            pos_to_nat(B.PosQ.den(ea)), nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))), hea),
          Equal.cong(Nat, Nat, t => N.nat_mul(nat_pow(p, nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))), t),
            pos_to_nat(B.PosQ.den(fa)), prod_pow_val(rest, pos_to_nat(B.PosQ.den(x))), factoredArch_den_nat(rest, x, hrest))))

def posq_factoredArch_eq(+x: B.PosQ) -> B.PosQ.eq(W.factoredArch(posq_to_factor_entries(x)), x):
  +ps = posq_prime_support(x)
  +hps = posq_prime_support_all_primes(x)
  +hss = posq_prime_support_strict_sorted(x)
  +fa = W.factoredArch(posq_to_factor_entries(x))
  +hn = pos_to_nat_inj(B.PosQ.num(fa), B.PosQ.num(x),
    Equal.trans(Nat, pos_to_nat(B.PosQ.num(fa)), prod_pow_val(ps, pos_to_nat(B.PosQ.num(x))), pos_to_nat(B.PosQ.num(x)),
      factoredArch_num_nat(ps, x, hps),
      nat_prod_pow_val_eq(ps, 1n, pos_to_nat(B.PosQ.num(x)), pos_to_nat_pos(B.PosQ.num(x)), hps, hss,
        +q => +hq => hdiv => posq_prime_support_covers_num(x, q, hq, hdiv))))
  +hd = pos_to_nat_inj(B.PosQ.den(fa), B.PosQ.den(x),
    Equal.trans(Nat, pos_to_nat(B.PosQ.den(fa)), prod_pow_val(ps, pos_to_nat(B.PosQ.den(x))), pos_to_nat(B.PosQ.den(x)),
      factoredArch_den_nat(ps, x, hps),
      nat_prod_pow_val_eq(ps, 1n, pos_to_nat(B.PosQ.den(x)), pos_to_nat_pos(B.PosQ.den(x)), hps, hss,
        +q => +hq => hdiv => posq_prime_support_covers_den(x, q, hq, hdiv))))
  Equal.trans(B.Pos, B.Pos.mul(B.PosQ.num(fa), B.PosQ.den(x)),
    B.Pos.mul(B.PosQ.num(x), B.PosQ.den(x)), B.Pos.mul(B.PosQ.num(x), B.PosQ.den(fa)),
    Equal.cong(B.Pos, B.Pos, t => B.Pos.mul(t, B.PosQ.den(x)), B.PosQ.num(fa), B.PosQ.num(x), hn),
    Equal.cong(B.Pos, B.Pos, t => B.Pos.mul(B.PosQ.num(x), t), B.PosQ.den(x), B.PosQ.den(fa),
      Equal.sym(B.Pos, B.PosQ.den(fa), B.PosQ.den(x), hd)))

# FULL GLOBAL RATIONAL ADELIC PRODUCT FORMULA: `x * prod_{p in supp(x)} |x|_p = 1`!
def posq_adelic_product_formula(+x: B.PosQ) ->
  B.PosQ.eq(B.PosQ.mul(x, posq_padic_prod(posq_prime_support(x), x)), B.PosQ.one()):
  +fs = posq_to_factor_entries(x)
  +hpf = W.factored_product_formula(fs)
  +hprod = factoredPadicProd_eq_padic_prod(posq_prime_support(x), x)
  +harch = posq_factoredArch_eq(x)
  B.PosQ.eq_trans(
    B.PosQ.mul(x, posq_padic_prod(posq_prime_support(x), x)),
    B.PosQ.mul(W.factoredArch(fs), W.factoredPadicProd(fs)),
    B.PosQ.one(),
    W.PosQ.mul_congr(x, W.factoredArch(fs),
      posq_padic_prod(posq_prime_support(x), x), W.factoredPadicProd(fs),
      B.PosQ.eq_sym(W.factoredArch(fs), x, harch),
      B.Eq.subst(B.PosQ, t => B.PosQ.eq(t, W.factoredPadicProd(fs)),
        W.factoredPadicProd(fs), posq_padic_prod(posq_prime_support(x), x),
        hprod, B.PosQ.eq_refl(W.factoredPadicProd(fs)))),
    hpf)

def posq_padic_norm_outside_support.z(+p: Nat, +x: B.PosQ,
  en: {bnat_of_nat(nat_padic_val(p, pos_to_nat(B.PosQ.num(x)))) == B.BZ{} : B.BNat},
  ed: {bnat_of_nat(nat_padic_val(p, pos_to_nat(B.PosQ.den(x)))) == B.BZ{} : B.BNat}) ->
  B.Z.eq(posq_padic_val(p, x), B.Z.zero()):
  match x en ed:
    case B.PosQ{num, den} en ed:
      B.Z.eq_rw(B.Z.zero(), posq_padic_val(p, B.PosQ{num, den}), B.Z.zero(), B.Z.zero(),
        B.Z.mk_cong(B.BZ{}, bnat_of_nat(nat_padic_val(p, pos_to_nat(num))),
          B.BZ{}, bnat_of_nat(nat_padic_val(p, pos_to_nat(den))),
          Equal.sym(B.BNat, bnat_of_nat(nat_padic_val(p, pos_to_nat(num))), B.BZ{}, en),
          Equal.sym(B.BNat, bnat_of_nat(nat_padic_val(p, pos_to_nat(den))), B.BZ{}, ed)),
        {==}, B.Z.eq_refl(B.Z.zero()))

# Outside support, `|x|_p = 1`
def posq_padic_norm_outside_support(~x: B.PosQ, ~p: Nat, ~hout: B.Not(InNatList(p, posq_prime_support(x))),
  +hp: N.IsPrime(p)) -> B.PosQ.eq(posq_padic_norm(p, x), B.PosQ.one()):
  +hn0 = nat_padic_val_unique(p, pos_to_nat(B.PosQ.num(x)), 0n, pos_to_nat(B.PosQ.num(x)), hp,
    pos_to_nat_pos(B.PosQ.num(x)),
    hdiv => hout(posq_prime_support_covers_num(x, p, hp, hdiv)),
    N.nat_add_zero_r(pos_to_nat(B.PosQ.num(x))))
  +hd0 = nat_padic_val_unique(p, pos_to_nat(B.PosQ.den(x)), 0n, pos_to_nat(B.PosQ.den(x)), hp,
    pos_to_nat_pos(B.PosQ.den(x)),
    hdiv => hout(posq_prime_support_covers_den(x, p, hp, hdiv)),
    N.nat_add_zero_r(pos_to_nat(B.PosQ.den(x))))
  +en = Equal.cong(Nat, B.BNat, bnat_of_nat, nat_padic_val(p, pos_to_nat(B.PosQ.num(x))), 0n, hn0)
  +ed = Equal.cong(Nat, B.BNat, bnat_of_nat, nat_padic_val(p, pos_to_nat(B.PosQ.den(x))), 0n, hd0)
  +hval = B.Z.le_antisymm(posq_padic_val(p, x), posq_padic_val(p, B.PosQ.one()),
    B.Z.le_trans(posq_padic_val(p, x), B.Z.zero(), posq_padic_val(p, B.PosQ.one()),
      B.Z.le_of_eq(posq_padic_val(p, x), B.Z.zero(), posq_padic_norm_outside_support.z(p, x, en, ed)),
      B.Z.le_of_eq(B.Z.zero(), posq_padic_val(p, B.PosQ.one()),
        B.Z.eq_sym(posq_padic_val(p, B.PosQ.one()), B.Z.zero(), posq_padic_val_one(p, hp)))),
    B.Z.le_trans(posq_padic_val(p, B.PosQ.one()), B.Z.zero(), posq_padic_val(p, x),
      B.Z.le_of_eq(posq_padic_val(p, B.PosQ.one()), B.Z.zero(), posq_padic_val_one(p, hp)),
      B.Z.le_of_eq(B.Z.zero(), posq_padic_val(p, x),
        B.Z.eq_sym(posq_padic_val(p, x), B.Z.zero(), posq_padic_norm_outside_support.z(p, x, en, ed)))))
  B.PosQ.eq_trans(posq_padic_norm(p, x), posq_padic_norm(p, B.PosQ.one()), B.PosQ.one(),
    posq_padic_norm_eq_of_val_eq(p, x, B.PosQ.one(), hp, hval), posq_padic_norm_one(p, hp))

# Concrete `W.WalletSystem` instance for `B.PosQ` over all primes `Prime`!
type Prime is Data:
  MkPrime{val: Nat, is_prime: N.IsPrime(val)}

def Prime.val(P: Prime) -> Nat:
  MkPrime{val, _} = P
  val

def Prime.is_prime(+P: Prime) -> N.IsPrime(Prime.val(P)):
  match P:
    case MkPrime{_, hp}: hp

def prime_list_lift(+ps: List<&2, Nat>, +hps: N.AllPrimes(ps)) -> List<&2, Prime>:
  match ps hps:
    case Nil{} _: Nil{}
    case Con{+p, +rest} B.AndIntro{+hp, +hrest}: Con{MkPrime{p, hp}, prime_list_lift(rest, hrest)}

def prime_list_lift_prod_eq(+ps: List<&2, Nat>, +hps: N.AllPrimes(ps), +x: B.PosQ) ->
  {posq_padic_prod(ps, x) == B.PosQ.prod(B.PosQ.map(~Prime, ~(P => posq_padic_norm(Prime.val(P), x)), prime_list_lift(ps, hps))) : B.PosQ}:
  match ps hps:
    case Nil{} _: {==}
    case Con{+p, +rest} B.AndIntro{+hp, +hrest}:
      %prime_list_lift_prod_eq(rest, hrest, x) : {B.PosQ.mul(posq_padic_norm(p, x), posq_padic_prod(rest, x)) == B.PosQ.mul(posq_padic_norm(p, x), _) : B.PosQ}
      {==}

def rational_wallet_support(+x: B.PosQ) -> List<&2, Prime>:
  prime_list_lift(posq_prime_support(x), posq_prime_support_all_primes(x))

def rational_wallet_product_formula(+x: B.PosQ) ->
  B.PosQ.eq(
    B.PosQ.mul(x, B.PosQ.prod(B.PosQ.map(~Prime, ~(P => posq_padic_norm(Prime.val(P), x)), rational_wallet_support(x)))),
    B.PosQ.one()):
  %prime_list_lift_prod_eq(posq_prime_support(x), posq_prime_support_all_primes(x), x) : B.PosQ.eq(B.PosQ.mul(x, _), B.PosQ.one())
  posq_adelic_product_formula(x)

def rational_wallet_system() -> W.WalletSystem:
  W.WalletSystem{
    B.PosQ,
    Prime,
    B.PosQ.one(),
    +x => +y => B.PosQ.mul(x, y),
    +x => x,
    +P => +x => posq_padic_norm(Prime.val(P), x),
    B.PosQ.eq_refl(B.PosQ.one()),
    +P => posq_padic_norm_one(Prime.val(P), Prime.is_prime(P)),
    +x => +y => B.PosQ.eq_refl(B.PosQ.mul(x, y)),
    +P => +x => +y => posq_padic_norm_mul(Prime.val(P), x, y, Prime.is_prime(P)),
    +x => rational_wallet_support(x),
    +x => rational_wallet_product_formula(x)
  }

# --- Local-Global Integrality Principle & Exact Tested Clearing Denominator ---

def div_mul_compat(+d1: Nat, +a1: Nat, +d2: Nat, +a2: Nat, h1: N.Divides(d1, a1), h2: N.Divides(d2, a2)) ->
  N.Divides(N.nat_mul(d1, d2), N.nat_mul(a1, a2)):
  match h1 h2:
    case B.ExIntro{+q1, e1} B.ExIntro{+q2, e2}:
      B.ExIntro{N.nat_mul(q1, q2),
        Equal.trans(Nat, N.nat_mul(N.nat_mul(d1, d2), N.nat_mul(q1, q2)),
          N.nat_mul(N.nat_mul(d1, q1), N.nat_mul(d2, q2)), N.nat_mul(a1, a2),
          nat_mul4(d1, d2, q1, q2),
          Equal.trans(Nat, N.nat_mul(N.nat_mul(d1, q1), N.nat_mul(d2, q2)),
            N.nat_mul(a1, N.nat_mul(d2, q2)), N.nat_mul(a1, a2),
            Equal.cong(Nat, Nat, t => N.nat_mul(t, N.nat_mul(d2, q2)), N.nat_mul(d1, q1), a1, e1),
            Equal.cong(Nat, Nat, t => N.nat_mul(a1, t), N.nat_mul(d2, q2), a2, e2)))}

def AllPrimesValLe(ps: List<&2, Nat>, D: Nat, A: Nat) -> Data:
  match ps:
    case Nil{}: Unit
    case Con{+p, rest}:
      B.PAnd<&2, &2, N.NatLe(nat_padic_val(p, D), nat_padic_val(p, A)), AllPrimesValLe(rest, D, A)>

def AllPrimesNormLeOne(ps: List<&2, Nat>, x: B.PosQ) -> Data:
  match ps:
    case Nil{}: Unit
    case Con{+p, rest}:
      B.PAnd<&2, &2, B.PosQ.le(posq_padic_norm(p, x), B.PosQ.one()), AllPrimesNormLeOne(rest, x)>

def all_primes_val_le_of_fn(
  ~D: Nat, ~A: Nat,
  ~hle: @+p: Nat -> @+hp: N.IsPrime(p) -> N.NatLe(nat_padic_val(p, D), nat_padic_val(p, A)),
  +ps: List<&2, Nat>, +hps: N.AllPrimes(ps)) -> AllPrimesValLe(ps, D, A):
  match ps hps:
    case Nil{} _: Unit{}
    case Con{+p, +rest} B.AndIntro{+hp, +hrest}:
      B.AndIntro{hle(p, hp), all_primes_val_le_of_fn(~D, ~A, ~hle, rest, hrest)}

def all_primes_norm_le_one_of_fn(
  ~x: B.PosQ,
  ~hnorm: @+p: Nat -> @+hp: N.IsPrime(p) -> B.PosQ.le(posq_padic_norm(p, x), B.PosQ.one()),
  +ps: List<&2, Nat>, +hps: N.AllPrimes(ps)) -> AllPrimesNormLeOne(ps, x):
  match ps hps:
    case Nil{} _: Unit{}
    case Con{+p, +rest} B.AndIntro{+hp, +hrest}:
      B.AndIntro{hnorm(p, hp), all_primes_norm_le_one_of_fn(~x, ~hnorm, rest, hrest)}

def prod_pow_val_div(+ps: List<&2, Nat>, +D: Nat, +A: Nat, hle: AllPrimesValLe(ps, D, A)) ->
  N.Divides(prod_pow_val(ps, D), prod_pow_val(ps, A)):
  match ps hle:
    case Nil{} _: N.div_refl(1n)
    case Con{+p, +rest} B.AndIntro{hp_le, hrest}:
      div_mul_compat(nat_pow(p, nat_padic_val(p, D)), nat_pow(p, nat_padic_val(p, A)),
        prod_pow_val(rest, D), prod_pow_val(rest, A),
        nat_pow_div_of_le(p, nat_padic_val(p, D), nat_padic_val(p, A), hp_le),
        prod_pow_val_div(rest, D, A, hrest))

def all_primes_val_le_of_norm_le_one(+ps: List<&2, Nat>, +D: Nat, +A: Nat,
  +hD: N.NatLe(1n, D), +hA: N.NatLe(1n, A),
  +hps: N.AllPrimes(ps), hnorm: AllPrimesNormLeOne(ps, posq_ratio_nat(A, D))) -> AllPrimesValLe(ps, D, A):
  match ps hps hnorm:
    case Nil{} _ _: Unit{}
    case Con{+p, +rest} B.AndIntro{+hp, +hrest} B.AndIntro{hp_n, hn_rest}:
      +hA_eq = pos_to_nat_of_nat_pos(A, hA)
      +hD_eq = pos_to_nat_of_nat_pos(D, hD)
      +hval = B.Eq.subst(Nat, t => N.NatLe(t, nat_padic_val(p, A)),
        nat_padic_val(p, pos_to_nat(pos_of_nat_pos(D))), nat_padic_val(p, D),
        Equal.cong(Nat, Nat, t => nat_padic_val(p, t), pos_to_nat(pos_of_nat_pos(D)), D, hD_eq),
        B.Eq.subst(Nat, t => N.NatLe(nat_padic_val(p, pos_to_nat(pos_of_nat_pos(D))), t),
          nat_padic_val(p, pos_to_nat(pos_of_nat_pos(A))), nat_padic_val(p, A),
          Equal.cong(Nat, Nat, t => nat_padic_val(p, t), pos_to_nat(pos_of_nat_pos(A)), A, hA_eq),
          posq_padic_val_le_of_norm_le_one(p, posq_ratio_nat(A, D), hp, hp_n)))
      B.AndIntro{hval, all_primes_val_le_of_norm_le_one(rest, D, A, hD, hA, hrest, hn_rest)}

def all_primes_norm_le_one_congr(+ps: List<&2, Nat>, +x: B.PosQ, +y: B.PosQ,
  +hps: N.AllPrimes(ps), +heq: B.PosQ.eq(x, y), hx: AllPrimesNormLeOne(ps, x)) -> AllPrimesNormLeOne(ps, y):
  match ps hps hx:
    case Nil{} _ _: Unit{}
    case Con{+p, +rest} B.AndIntro{+hp, +hrest} B.AndIntro{hpx, hx_rest}:
      B.AndIntro{
        W.PosQ.le_rw(posq_padic_norm(p, x), posq_padic_norm(p, y), B.PosQ.one(), B.PosQ.one(),
          posq_padic_norm_congr(p, x, y, hp, heq), B.PosQ.eq_refl(B.PosQ.one()), hpx),
        all_primes_norm_le_one_congr(rest, x, y, hrest, heq, hx_rest)}

def nat_div_of_all_primes_val_le_list(+D: Nat, +A: Nat, +hD: N.NatLe(1n, D), +hA: N.NatLe(1n, A),
  hle: AllPrimesValLe(posq_prime_support(posq_ratio_nat(A, D)), D, A)) -> N.Divides(D, A):
  +x = posq_ratio_nat(A, D)
  +ps = posq_prime_support(x)
  +hps = posq_prime_support_all_primes(x)
  +hss = posq_prime_support_strict_sorted(x)
  +hA_eq = pos_to_nat_of_nat_pos(A, hA)
  +hD_eq = pos_to_nat_of_nat_pos(D, hD)
  +hprod_D = nat_prod_pow_val_eq(ps, 1n, D, hD, hps, hss,
    +q => +hq => hdiv => posq_prime_support_covers_den(x, q, hq,
      N.div_rew_r(q, D, pos_to_nat(pos_of_nat_pos(D)), Equal.sym(Nat, pos_to_nat(pos_of_nat_pos(D)), D, hD_eq), hdiv)))
  +hprod_A = nat_prod_pow_val_eq(ps, 1n, A, hA, hps, hss,
    +q => +hq => hdiv => posq_prime_support_covers_num(x, q, hq,
      N.div_rew_r(q, A, pos_to_nat(pos_of_nat_pos(A)), Equal.sym(Nat, pos_to_nat(pos_of_nat_pos(A)), A, hA_eq), hdiv)))
  N.div_rew_l(prod_pow_val(ps, D), D, A, hprod_D,
    N.div_rew_r(prod_pow_val(ps, D), prod_pow_val(ps, A), A, hprod_A,
      prod_pow_val_div(ps, D, A, hle)))

def nat_div_of_all_primes_val_le(
  ~D: Nat, ~A: Nat,
  ~hle: @+p: Nat -> @+hp: N.IsPrime(p) -> N.NatLe(nat_padic_val(p, D), nat_padic_val(p, A)),
  +hD: N.NatLe(1n, D), +hA: N.NatLe(1n, A)) -> N.Divides(D, A):
  +x = posq_ratio_nat(A, D)
  nat_div_of_all_primes_val_le_list(D, A, hD, hA,
    all_primes_val_le_of_fn(~D, ~A, ~hle, posq_prime_support(x), posq_prime_support_all_primes(x)))

def nat_div_of_all_primes_padic_le_one_list(+D: Nat, +A: Nat, +hD: N.NatLe(1n, D), +hA: N.NatLe(1n, A),
  hnorm: AllPrimesNormLeOne(posq_prime_support(posq_ratio_nat(A, D)), posq_ratio_nat(A, D))) -> N.Divides(D, A):
  +x = posq_ratio_nat(A, D)
  nat_div_of_all_primes_val_le_list(D, A, hD, hA,
    all_primes_val_le_of_norm_le_one(posq_prime_support(x), D, A, hD, hA, posq_prime_support_all_primes(x), hnorm))

def nat_div_of_all_primes_padic_le_one(
  ~D: Nat, ~A: Nat,
  ~hnorm: @+p: Nat -> @+hp: N.IsPrime(p) -> B.PosQ.le(posq_padic_norm(p, posq_ratio_nat(A, D)), B.PosQ.one()),
  +hD: N.NatLe(1n, D), +hA: N.NatLe(1n, A)) -> N.Divides(D, A):
  +x = posq_ratio_nat(A, D)
  nat_div_of_all_primes_padic_le_one_list(D, A, hD, hA,
    all_primes_norm_le_one_of_fn(~posq_ratio_nat(A, D), ~hnorm, posq_prime_support(x), posq_prime_support_all_primes(x)))

def posq_mul_nat_ratio_eq(+C: Nat, +AB: Nat, +D: Nat,
  +hC: N.NatLe(1n, C), +hAB: N.NatLe(1n, AB), +hD: N.NatLe(1n, D)) ->
  B.PosQ.eq(B.PosQ.mul(posq_of_nat_pos(C), posq_ratio_nat(AB, D)), posq_ratio_nat(N.nat_mul(C, AB), D)):
  +pC = pos_of_nat_pos(C)
  +pAB = pos_of_nat_pos(AB)
  +pD = pos_of_nat_pos(D)
  +pCAB = pos_of_nat_pos(N.nat_mul(C, AB))
  +hmul = pos_to_nat_inj(B.Pos.mul(pC, pAB), pCAB,
    Equal.trans(Nat, pos_to_nat(B.Pos.mul(pC, pAB)), N.nat_mul(pos_to_nat(pC), pos_to_nat(pAB)), pos_to_nat(pCAB),
      pos_to_nat_mul(pC, pAB),
      Equal.trans(Nat, N.nat_mul(pos_to_nat(pC), pos_to_nat(pAB)), N.nat_mul(C, AB), pos_to_nat(pCAB),
        Equal.trans(Nat, N.nat_mul(pos_to_nat(pC), pos_to_nat(pAB)), N.nat_mul(C, pos_to_nat(pAB)), N.nat_mul(C, AB),
          Equal.cong(Nat, Nat, t => N.nat_mul(t, pos_to_nat(pAB)), pos_to_nat(pC), C, pos_to_nat_of_nat_pos(C, hC)),
          Equal.cong(Nat, Nat, t => N.nat_mul(C, t), pos_to_nat(pAB), AB, pos_to_nat_of_nat_pos(AB, hAB))),
        Equal.sym(Nat, pos_to_nat(pCAB), N.nat_mul(C, AB), pos_to_nat_of_nat_pos(N.nat_mul(C, AB), nat_mul_pos(C, AB, hC, hAB))))))
  Equal.cong(B.Pos, B.Pos, t => B.Pos.mul(t, pD), B.Pos.mul(pC, pAB), pCAB, hmul)

# Exact Tested Clearing Denominator (`M = D / gcd(D, a*b)`)
def bg_ka(-a: Nat, -b: Nat, bg: N.BezoutGcd<a, b>) -> Nat:
  match bg:
    case N.BG{_, ka, _, _, _, _, _, _}: ka

def tested_clearing_multiplier(+D: Nat, +a: Nat, +b: Nat) -> Nat:
  bg_ka(D, N.nat_mul(a, b), N.gcd_bezout(D, N.nat_mul(a, b)))

def bezout_quotients_coprime.go(+D: Nat, +AB: Nat, +g: Nat, +M: Nat, +K: Nat, +u: Nat, +v: Nat,
  hg_pos: N.NatLe(1n, g), hM: {N.nat_mul(g, M) == D : Nat}, hK: {N.nat_mul(g, K) == AB : Nat},
  hbez: B.POr<&2, &2, {N.nat_mul(u, D) == Nat.add(g, N.nat_mul(v, AB)) : Nat},
                      {N.nat_mul(v, AB) == Nat.add(g, N.nat_mul(u, D)) : Nat}>) -> N.IsBezoutCoprime(M, K):
  match hbez:
    case B.OrL{hl}:
      +h1 = Equal.trans(Nat, N.nat_mul(g, N.nat_mul(u, M)), N.nat_mul(u, D), N.nat_mul(g, 1n+N.nat_mul(v, K)),
        Equal.trans(Nat, N.nat_mul(g, N.nat_mul(u, M)), N.nat_mul(u, N.nat_mul(g, M)), N.nat_mul(u, D),
          Equal.trans(Nat, N.nat_mul(g, N.nat_mul(u, M)), N.nat_mul(N.nat_mul(g, u), M), N.nat_mul(u, N.nat_mul(g, M)),
            Equal.sym(Nat, N.nat_mul(N.nat_mul(g, u), M), N.nat_mul(g, N.nat_mul(u, M)), N.nat_mul_assoc(g, u, M)),
            Equal.trans(Nat, N.nat_mul(N.nat_mul(g, u), M), N.nat_mul(N.nat_mul(u, g), M), N.nat_mul(u, N.nat_mul(g, M)),
              Equal.cong(Nat, Nat, t => N.nat_mul(t, M), N.nat_mul(g, u), N.nat_mul(u, g), N.nat_mul_comm(g, u)),
              N.nat_mul_assoc(u, g, M))),
          Equal.cong(Nat, Nat, t => N.nat_mul(u, t), N.nat_mul(g, M), D, hM)),
        Equal.trans(Nat, N.nat_mul(u, D), Nat.add(g, N.nat_mul(v, AB)), N.nat_mul(g, 1n+N.nat_mul(v, K)),
          hl,
          Equal.trans(Nat, Nat.add(g, N.nat_mul(v, AB)), Nat.add(g, N.nat_mul(g, N.nat_mul(v, K))), N.nat_mul(g, 1n+N.nat_mul(v, K)),
            Equal.cong(Nat, Nat, t => Nat.add(g, t), N.nat_mul(v, AB), N.nat_mul(g, N.nat_mul(v, K)),
              Equal.trans(Nat, N.nat_mul(v, AB), N.nat_mul(v, N.nat_mul(g, K)), N.nat_mul(g, N.nat_mul(v, K)),
                Equal.cong(Nat, Nat, t => N.nat_mul(v, t), AB, N.nat_mul(g, K), Equal.sym(Nat, N.nat_mul(g, K), AB, hK)),
                Equal.trans(Nat, N.nat_mul(v, N.nat_mul(g, K)), N.nat_mul(N.nat_mul(v, g), K), N.nat_mul(g, N.nat_mul(v, K)),
                  Equal.sym(Nat, N.nat_mul(N.nat_mul(v, g), K), N.nat_mul(v, N.nat_mul(g, K)), N.nat_mul_assoc(v, g, K)),
                  Equal.trans(Nat, N.nat_mul(N.nat_mul(v, g), K), N.nat_mul(N.nat_mul(g, v), K), N.nat_mul(g, N.nat_mul(v, K)),
                    Equal.cong(Nat, Nat, t => N.nat_mul(t, K), N.nat_mul(v, g), N.nat_mul(g, v), N.nat_mul_comm(v, g)),
                    N.nat_mul_assoc(g, v, K))))),
            Equal.sym(Nat, N.nat_mul(g, 1n+N.nat_mul(v, K)), Nat.add(g, N.nat_mul(g, N.nat_mul(v, K))),
              N.nat_mul_succ_r(g, N.nat_mul(v, K))))))
      B.ExIntro{u, B.ExIntro{v, B.OrL{nat_mul_cancel_pos(g, N.nat_mul(u, M), 1n+N.nat_mul(v, K), hg_pos, h1)}}}
    case B.OrR{hr}:
      +h1 = Equal.trans(Nat, N.nat_mul(g, N.nat_mul(v, K)), N.nat_mul(v, AB), N.nat_mul(g, 1n+N.nat_mul(u, M)),
        Equal.trans(Nat, N.nat_mul(g, N.nat_mul(v, K)), N.nat_mul(v, N.nat_mul(g, K)), N.nat_mul(v, AB),
          Equal.trans(Nat, N.nat_mul(g, N.nat_mul(v, K)), N.nat_mul(N.nat_mul(g, v), K), N.nat_mul(v, N.nat_mul(g, K)),
            Equal.sym(Nat, N.nat_mul(N.nat_mul(g, v), K), N.nat_mul(g, N.nat_mul(v, K)), N.nat_mul_assoc(g, v, K)),
            Equal.trans(Nat, N.nat_mul(N.nat_mul(g, v), K), N.nat_mul(N.nat_mul(v, g), K), N.nat_mul(v, N.nat_mul(g, K)),
              Equal.cong(Nat, Nat, t => N.nat_mul(t, K), N.nat_mul(g, v), N.nat_mul(v, g), N.nat_mul_comm(g, v)),
              N.nat_mul_assoc(v, g, K))),
          Equal.cong(Nat, Nat, t => N.nat_mul(v, t), N.nat_mul(g, K), AB, hK)),
        Equal.trans(Nat, N.nat_mul(v, AB), Nat.add(g, N.nat_mul(u, D)), N.nat_mul(g, 1n+N.nat_mul(u, M)),
          hr,
          Equal.trans(Nat, Nat.add(g, N.nat_mul(u, D)), Nat.add(g, N.nat_mul(g, N.nat_mul(u, M))), N.nat_mul(g, 1n+N.nat_mul(u, M)),
            Equal.cong(Nat, Nat, t => Nat.add(g, t), N.nat_mul(u, D), N.nat_mul(g, N.nat_mul(u, M)),
              Equal.trans(Nat, N.nat_mul(u, D), N.nat_mul(u, N.nat_mul(g, M)), N.nat_mul(g, N.nat_mul(u, M)),
                Equal.cong(Nat, Nat, t => N.nat_mul(u, t), D, N.nat_mul(g, M), Equal.sym(Nat, N.nat_mul(g, M), D, hM)),
                Equal.trans(Nat, N.nat_mul(u, N.nat_mul(g, M)), N.nat_mul(N.nat_mul(u, g), M), N.nat_mul(g, N.nat_mul(u, M)),
                  Equal.sym(Nat, N.nat_mul(N.nat_mul(u, g), M), N.nat_mul(u, N.nat_mul(g, M)), N.nat_mul_assoc(u, g, M)),
                  Equal.trans(Nat, N.nat_mul(N.nat_mul(u, g), M), N.nat_mul(N.nat_mul(g, u), M), N.nat_mul(g, N.nat_mul(u, M)),
                    Equal.cong(Nat, Nat, t => N.nat_mul(t, M), N.nat_mul(u, g), N.nat_mul(g, u), N.nat_mul_comm(u, g)),
                    N.nat_mul_assoc(g, u, M))))),
            Equal.sym(Nat, N.nat_mul(g, 1n+N.nat_mul(u, M)), Nat.add(g, N.nat_mul(g, N.nat_mul(u, M))),
              N.nat_mul_succ_r(g, N.nat_mul(u, M))))))
      B.ExIntro{u, B.ExIntro{v, B.OrR{nat_mul_cancel_pos(g, N.nat_mul(v, K), 1n+N.nat_mul(u, M), hg_pos, h1)}}}

def clearing_min_div.step(+D: Nat, +AB: Nat, +g: Nat, +M: Nat, +K: Nat, +C: Nat,
  hg_pos: N.NatLe(1n, g), hM: {N.nat_mul(g, M) == D : Nat}, hK: {N.nat_mul(g, K) == AB : Nat},
  hcop: N.IsBezoutCoprime(M, K), hdiv: N.Divides(D, N.nat_mul(C, AB))) -> N.Divides(M, C):
  match hdiv:
    case B.ExIntro{+q, hq}:
      +h1 = Equal.trans(Nat, N.nat_mul(g, N.nat_mul(M, q)), N.nat_mul(D, q), N.nat_mul(g, N.nat_mul(K, C)),
        Equal.trans(Nat, N.nat_mul(g, N.nat_mul(M, q)), N.nat_mul(N.nat_mul(g, M), q), N.nat_mul(D, q),
          Equal.sym(Nat, N.nat_mul(N.nat_mul(g, M), q), N.nat_mul(g, N.nat_mul(M, q)), N.nat_mul_assoc(g, M, q)),
          Equal.cong(Nat, Nat, t => N.nat_mul(t, q), N.nat_mul(g, M), D, hM)),
        Equal.trans(Nat, N.nat_mul(D, q), N.nat_mul(C, AB), N.nat_mul(g, N.nat_mul(K, C)),
          hq,
          Equal.trans(Nat, N.nat_mul(C, AB), N.nat_mul(AB, C), N.nat_mul(g, N.nat_mul(K, C)),
            N.nat_mul_comm(C, AB),
            Equal.trans(Nat, N.nat_mul(AB, C), N.nat_mul(N.nat_mul(g, K), C), N.nat_mul(g, N.nat_mul(K, C)),
              Equal.cong(Nat, Nat, t => N.nat_mul(t, C), AB, N.nat_mul(g, K), Equal.sym(Nat, N.nat_mul(g, K), AB, hK)),
              N.nat_mul_assoc(g, K, C)))))
      N.coprime_divides_mul(M, K, C, hcop, B.ExIntro{q, nat_mul_cancel_pos(g, N.nat_mul(M, q), N.nat_mul(K, C), hg_pos, h1)})

type TestedClearingExact<-D: Nat, -a: Nat, -b: Nat> is Type:
  MkTestedClearingExact{
    g: Nat,
    M: Nat,
    hM_eq: {M == tested_clearing_multiplier(D, a, b) : Nat},
    hg_pos: N.NatLe(1n, g),
    hM_pos: N.NatLe(1n, M),
    hgM: {N.nat_mul(g, M) == D : Nat},
    hdiv_M: N.Divides(D, N.nat_mul(M, N.nat_mul(a, b))),
    hpadic_M: @+p: Nat -> @+hp: N.IsPrime(p) ->
      B.PosQ.le(posq_padic_norm(p, B.PosQ.mul(posq_of_nat_pos(M), posq_ratio_nat(N.nat_mul(a, b), D))), B.PosQ.one()),
    hmin_div: @+C: Nat -> N.NatLe(1n, C) ->
      N.Divides(D, N.nat_mul(C, N.nat_mul(a, b))) -> N.Divides(M, C),
    hmin_padic: @+C: Nat -> @+hC: N.NatLe(1n, C) ->
      AllPrimesNormLeOne(
        posq_prime_support(posq_ratio_nat(N.nat_mul(C, N.nat_mul(a, b)), D)),
        B.PosQ.mul(posq_of_nat_pos(C), posq_ratio_nat(N.nat_mul(a, b), D))) ->
      N.Divides(M, C)
  }

def tested_clearing_multiplier_exact.go(+D: Nat, +a: Nat, +b: Nat,
  +hD: N.NatLe(1n, D), +ha: N.NatLe(1n, a), +hb: N.NatLe(1n, b),
  bg: N.BezoutGcd<D, N.nat_mul(a, b)>,
  hbg: {bg == N.gcd_bezout(D, N.nat_mul(a, b)) : N.BezoutGcd<D, N.nat_mul(a, b)>}) ->
  TestedClearingExact<D, a, b>:
  match bg hbg:
    case N.BG{+g, +M, +K, +hgM, +hgK, +u, +v, +hbez} hbg:
      +AB = N.nat_mul(a, b)
      +hAB = nat_mul_pos(a, b, ha, hb)
      +hgM_pos = B.Eq.subst(Nat, t => N.NatLe(1n, t), D, N.nat_mul(g, M), Equal.sym(Nat, N.nat_mul(g, M), D, hgM), hD)
      +hg_pos = nat_mul_pos_factor_l(g, M, hgM_pos)
      +hM_pos = nat_mul_pos_factor_r(g, M, hgM_pos)
      +hM_eq = Equal.cong(N.BezoutGcd<D, AB>, Nat, x => bg_ka(D, AB, x),
        N.BG{g, M, K, hgM, hgK, u, v, hbez}, N.gcd_bezout(D, AB), hbg)
      +hdiv_M = {B.ExIntro{K,
        Equal.trans(Nat, N.nat_mul(D, K), N.nat_mul(N.nat_mul(g, M), K), N.nat_mul(M, AB),
          Equal.cong(Nat, Nat, t => N.nat_mul(t, K), D, N.nat_mul(g, M), Equal.sym(Nat, N.nat_mul(g, M), D, hgM)),
          Equal.trans(Nat, N.nat_mul(N.nat_mul(g, M), K), N.nat_mul(M, N.nat_mul(g, K)), N.nat_mul(M, AB),
            Equal.trans(Nat, N.nat_mul(N.nat_mul(g, M), K), N.nat_mul(N.nat_mul(M, g), K), N.nat_mul(M, N.nat_mul(g, K)),
              Equal.cong(Nat, Nat, t => N.nat_mul(t, K), N.nat_mul(g, M), N.nat_mul(M, g), N.nat_mul_comm(g, M)),
              N.nat_mul_assoc(M, g, K)),
            Equal.cong(Nat, Nat, t => N.nat_mul(M, t), N.nat_mul(g, K), AB, hgK)))} : N.Divides(D, N.nat_mul(M, AB))}
      +hcop = bezout_quotients_coprime.go(D, AB, g, M, K, u, v, hg_pos, hgM, hgK, hbez)
      +hMAB = nat_mul_pos(M, AB, hM_pos, hAB)
      MkTestedClearingExact{
        g,
        M,
        hM_eq,
        hg_pos,
        hM_pos,
        hgM,
        hdiv_M,
        +p => +hp => (
          +hvle = nat_padic_val_le_of_div(p, D, N.nat_mul(M, AB), hp, hD, hMAB, hdiv_M)
          +h1 = posq_padic_norm_le_one_of_val_le(p, posq_ratio_nat(N.nat_mul(M, AB), D), hp,
            B.Eq.subst(Nat, t => N.NatLe(t, nat_padic_val(p, pos_to_nat(pos_of_nat_pos(N.nat_mul(M, AB))))),
              nat_padic_val(p, D), nat_padic_val(p, pos_to_nat(pos_of_nat_pos(D))),
              Equal.cong(Nat, Nat, t => nat_padic_val(p, t), D, pos_to_nat(pos_of_nat_pos(D)),
                Equal.sym(Nat, pos_to_nat(pos_of_nat_pos(D)), D, pos_to_nat_of_nat_pos(D, hD))),
              B.Eq.subst(Nat, t => N.NatLe(nat_padic_val(p, D), t),
                nat_padic_val(p, N.nat_mul(M, AB)), nat_padic_val(p, pos_to_nat(pos_of_nat_pos(N.nat_mul(M, AB)))),
                Equal.cong(Nat, Nat, t => nat_padic_val(p, t), N.nat_mul(M, AB), pos_to_nat(pos_of_nat_pos(N.nat_mul(M, AB))),
                  Equal.sym(Nat, pos_to_nat(pos_of_nat_pos(N.nat_mul(M, AB))), N.nat_mul(M, AB), pos_to_nat_of_nat_pos(N.nat_mul(M, AB), hMAB))),
                hvle)))
          W.PosQ.le_rw(posq_padic_norm(p, posq_ratio_nat(N.nat_mul(M, AB), D)),
            posq_padic_norm(p, B.PosQ.mul(posq_of_nat_pos(M), posq_ratio_nat(AB, D))),
            B.PosQ.one(), B.PosQ.one(),
            B.PosQ.eq_sym(posq_padic_norm(p, B.PosQ.mul(posq_of_nat_pos(M), posq_ratio_nat(AB, D))),
              posq_padic_norm(p, posq_ratio_nat(N.nat_mul(M, AB), D)),
              posq_padic_norm_congr(p, B.PosQ.mul(posq_of_nat_pos(M), posq_ratio_nat(AB, D)),
                posq_ratio_nat(N.nat_mul(M, AB), D), hp, posq_mul_nat_ratio_eq(M, AB, D, hM_pos, hAB, hD))),
            B.PosQ.eq_refl(B.PosQ.one()), h1)
        ),
        +C => _ => hdivC => clearing_min_div.step(D, AB, g, M, K, C, hg_pos, hgM, hgK, hcop, hdivC),
        +C => +hC => hnorm => (
          +r = posq_ratio_nat(N.nat_mul(C, AB), D)
          +hnorm_r = all_primes_norm_le_one_congr(posq_prime_support(r),
            B.PosQ.mul(posq_of_nat_pos(C), posq_ratio_nat(AB, D)), r,
            posq_prime_support_all_primes(r), posq_mul_nat_ratio_eq(C, AB, D, hC, hAB, hD), hnorm)
          +hdivC = nat_div_of_all_primes_padic_le_one_list(D, N.nat_mul(C, AB), hD, nat_mul_pos(C, AB, hC, hAB), hnorm_r)
          clearing_min_div.step(D, AB, g, M, K, C, hg_pos, hgM, hgK, hcop, hdivC)
        )
      }

def tested_clearing_multiplier_exact(+D: Nat, +a: Nat, +b: Nat,
  +hD: N.NatLe(1n, D), +ha: N.NatLe(1n, a), +hb: N.NatLe(1n, b)) -> TestedClearingExact<D, a, b>:
  tested_clearing_multiplier_exact.go(D, a, b, hD, ha, hb, N.gcd_bezout(D, N.nat_mul(a, b)), {==})

def tested_clearing_multiplier_min_padic.go(
  ~D: Nat, ~a: Nat, ~b: Nat, ~C: Nat,
  ~hnorm: @+p: Nat -> @+hp: N.IsPrime(p) ->
    B.PosQ.le(posq_padic_norm(p, B.PosQ.mul(posq_of_nat_pos(C), posq_ratio_nat(N.nat_mul(a, b), D))), B.PosQ.one()),
  +hC: N.NatLe(1n, C), tc: TestedClearingExact<D, a, b>) ->
  N.Divides(tested_clearing_multiplier(D, a, b), C):
  match tc:
    case MkTestedClearingExact{_, +M, hM_eq, _, _, _, _, _, _, hmin_padic}:
      +r = posq_ratio_nat(N.nat_mul(C, N.nat_mul(a, b)), D)
      +hlist = all_primes_norm_le_one_of_fn(~B.PosQ.mul(posq_of_nat_pos(C), posq_ratio_nat(N.nat_mul(a, b), D)),
        ~hnorm, posq_prime_support(r), posq_prime_support_all_primes(r))
      N.div_rew_l(M, tested_clearing_multiplier(D, a, b), C, hM_eq, hmin_padic(C, hC, hlist))

def tested_clearing_multiplier_min_padic(
  ~D: Nat, ~a: Nat, ~b: Nat, ~C: Nat,
  ~hnorm: @+p: Nat -> @+hp: N.IsPrime(p) ->
    B.PosQ.le(posq_padic_norm(p, B.PosQ.mul(posq_of_nat_pos(C), posq_ratio_nat(N.nat_mul(a, b), D))), B.PosQ.one()),
  +hD: N.NatLe(1n, D), +ha: N.NatLe(1n, a), +hb: N.NatLe(1n, b), +hC: N.NatLe(1n, C)) ->
  N.Divides(tested_clearing_multiplier(D, a, b), C):
  tested_clearing_multiplier_min_padic.go(~D, ~a, ~b, ~C, ~hnorm, hC,
    tested_clearing_multiplier_exact(D, a, b, hD, ha, hb))

# ----------------------------------------------------------------------------
# 4. Concrete Non-Vacuity Checks (`v_2(12) = 2`, `|3/4|_2 = 4`, `|3/4|_3 = 1/3`,
#    Adelic Product Formula Witness for `12/35`, Tested Clearing Check)
# ----------------------------------------------------------------------------

def check_val_2_12() -> {nat_padic_val(2n, 12n) == 2n : Nat}:
  {==}

def check_norm_2_three_quarters() ->
  B.PosQ.eq(posq_padic_norm(2n, B.PosQ.three_quarters()), B.PosQ.of_pos(B.Pos.four())):
  {==}

def check_q_norm_2_three_quarters() ->
  B.Q.eq(q_padic_norm(2n, B.Q.of_posq(B.PosQ.three_quarters())), B.Q.four()):
  {==}

def check_norm_3_three_quarters() ->
  B.PosQ.eq(posq_padic_norm(3n, B.PosQ.three_quarters()), B.PosQ.third()):
  {==}

def check_q_norm_3_three_quarters() ->
  B.Q.eq(q_padic_norm(3n, B.Q.of_posq(B.PosQ.three_quarters())), B.Q.of_posq(B.PosQ.third())):
  {==}

def pos_35() -> B.Pos:
  B.PI{B.PI{B.P0{B.P0{B.P0{B.P1{}}}}}}

def check_pos_35() -> {pos_to_nat(pos_35()) == 35n : Nat}:
  {==}

def posq_12_35() -> B.PosQ:
  B.PosQ{B.Pos.twelve(), pos_35()}

def check_support_12_35() ->
  {posq_prime_support(posq_12_35()) == Con{2n, Con{3n, Con{5n, Con{7n, Nil{}}}}} : List<&2, Nat>}:
  {==}

def check_factor_entries_12_35() ->
  {posq_to_factor_entries(posq_12_35()) ==
   Con{W.FactorEntry{1n, 2n, 0n},
   Con{W.FactorEntry{2n, 1n, 0n},
   Con{W.FactorEntry{4n, 0n, 1n},
   Con{W.FactorEntry{6n, 0n, 1n}, Nil{}}}}} : List<&2, W.FactorEntry>}:
  {==}

def check_product_formula_12_35() ->
  B.PosQ.eq(
    B.PosQ.mul(posq_12_35(), posq_padic_prod(posq_prime_support(posq_12_35()), posq_12_35())),
    B.PosQ.one()):
  posq_adelic_product_formula(posq_12_35())

def check_factored_product_12_35() ->
  B.PosQ.eq(
    B.PosQ.mul(W.factoredArch(posq_to_factor_entries(posq_12_35())),
               W.factoredPadicProd(posq_to_factor_entries(posq_12_35()))),
    B.PosQ.one()):
  W.factored_product_formula(posq_to_factor_entries(posq_12_35()))

def check_clearing_12_2_3() -> {tested_clearing_multiplier(12n, 2n, 3n) == 2n : Nat}:
  {==}

def check_clearing_exact_12_2_3() -> TestedClearingExact<12n, 2n, 3n>:
  tested_clearing_multiplier_exact(12n, 2n, 3n, B.ExIntro{11n, {==}}, B.ExIntro{1n, {==}}, B.ExIntro{2n, {==}})
