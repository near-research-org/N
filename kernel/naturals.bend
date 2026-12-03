import Base
import ./rationals.bend as B
import ./polynomials.bend as R

# ============================================================================
# Theory of N (`ToN`) - Category Island: Natural Numbers, Euclidean Bezout &
# Constructive Fundamental Theorem of Arithmetic (`categories/naturals.bend`)
#
# Built directly on `n/base.bend` and `n/ring.bend` in 100% pure Bend 2:
# ZERO axioms, ZERO Classical, ZERO `?TODO`, ZERO `@unsafe`, mandatory
# termination.
#
# Shared arithmetic foundation for the unified kernel:
#   1. `Nat` commutative semiring, strict/weak order, and cancellation laws
#      (`nat_add_*`, `nat_mul_*`, `NatLe`, `NatLt`, `nat_le_antisym`,
#      `nat_le_total`, `nat_mul_cancel_l`).
#   2. Constructive divisibility & Euclidean division (`Divides`, `div_*`,
#      `nat_div_rem`, `div_bool`, `div_dec`).
#   3. Constructive Subtractive Euclidean Bezout Algorithm & Euclid's Lemma
#      (`BezoutGcd`, `gcd_bezout`, `nat_coprime_dichotomy`,
#      `coprime_divides_mul`, `coprime_no_proper_multiple`).
#   4. Decidable Copyable (`Data`) Primality & Prime Euclid's Lemma
#      (`is_prime_bool`, `IsPrime`, `prime_ge2`, `prime_divisors`,
#      `prime_divides_or_coprime`, `prime_divides_mul`).
#   5. Full Constructive Fundamental Theorem of Arithmetic for `Nat`
#      (`nat_factorize`, `sorted_prime_factorization_unique`):
#      every `n >= 1` constructively factors into a sorted list of primes,
#      and any two sorted prime lists with equal product are identically equal.
#   6. Exact `Nat -> B.Q` embedding homomorphisms (`q_of_nat_*`,
#      `nat_ne_imp_sq_diff_ge_one`).
# ============================================================================

# ----------------------------------------------------------------------------
# 1. `Nat` Commutative Semiring, Order & Cancellation
# ----------------------------------------------------------------------------

def nat_mul(+a: Nat, +b: Nat) -> Nat:
  match a:
    case 0n: 0n
    case 1n+p: Nat.add(b, nat_mul(p, b))

def nat_add_zero_r(+a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, t => 1n+t, Nat.add(p, 0n), p, nat_add_zero_r(p))

def nat_add_succ_r(+a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, t => 1n+t, Nat.add(p, 1n+b), 1n+Nat.add(p, b), nat_add_succ_r(p, b))

def nat_add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n: Equal.sym(Nat, Nat.add(b, 0n), b, nat_add_zero_r(b))
    case 1n+p:
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, t => 1n+t, Nat.add(p, b), Nat.add(b, p), nat_add_comm(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), nat_add_succ_r(b, p)))

def nat_add_assoc(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, t => 1n+t, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), nat_add_assoc(p, b, c))

def nat_mul_zero_r(+a: Nat) -> {nat_mul(a, 0n) == 0n : Nat}:
  match a:
    case 0n: {==}
    case 1n+p: nat_mul_zero_r(p)

def nat_mul_succ_r(+a: Nat, +b: Nat) -> {nat_mul(a, 1n+b) == Nat.add(a, nat_mul(a, b)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, t => 1n+t, Nat.add(b, nat_mul(p, 1n+b)), Nat.add(p, Nat.add(b, nat_mul(p, b))),
        Equal.trans(Nat, Nat.add(b, nat_mul(p, 1n+b)), Nat.add(b, Nat.add(p, nat_mul(p, b))), Nat.add(p, Nat.add(b, nat_mul(p, b))),
          Equal.cong(Nat, Nat, t => Nat.add(b, t), nat_mul(p, 1n+b), Nat.add(p, nat_mul(p, b)), nat_mul_succ_r(p, b)),
          Equal.trans(Nat, Nat.add(b, Nat.add(p, nat_mul(p, b))), Nat.add(Nat.add(b, p), nat_mul(p, b)), Nat.add(p, Nat.add(b, nat_mul(p, b))),
            Equal.sym(Nat, Nat.add(Nat.add(b, p), nat_mul(p, b)), Nat.add(b, Nat.add(p, nat_mul(p, b))), nat_add_assoc(b, p, nat_mul(p, b))),
            Equal.trans(Nat, Nat.add(Nat.add(b, p), nat_mul(p, b)), Nat.add(Nat.add(p, b), nat_mul(p, b)), Nat.add(p, Nat.add(b, nat_mul(p, b))),
              Equal.cong(Nat, Nat, t => Nat.add(t, nat_mul(p, b)), Nat.add(b, p), Nat.add(p, b), nat_add_comm(b, p)),
              nat_add_assoc(p, b, nat_mul(p, b))))))

def nat_mul_comm(+a: Nat, +b: Nat) -> {nat_mul(a, b) == nat_mul(b, a) : Nat}:
  match a:
    case 0n: Equal.sym(Nat, nat_mul(b, 0n), 0n, nat_mul_zero_r(b))
    case 1n+p:
      Equal.trans(Nat, Nat.add(b, nat_mul(p, b)), Nat.add(b, nat_mul(b, p)), nat_mul(b, 1n+p),
        Equal.cong(Nat, Nat, t => Nat.add(b, t), nat_mul(p, b), nat_mul(b, p), nat_mul_comm(p, b)),
        Equal.sym(Nat, nat_mul(b, 1n+p), Nat.add(b, nat_mul(b, p)), nat_mul_succ_r(b, p)))

def nat_mul_one_r(+a: Nat) -> {nat_mul(a, 1n) == a : Nat}:
  Equal.trans(Nat, nat_mul(a, 1n), nat_mul(1n, a), a, nat_mul_comm(a, 1n), nat_add_zero_r(a))

def nat_mul_add_r(+a: Nat, +b: Nat, +c: Nat) -> {nat_mul(Nat.add(a, b), c) == Nat.add(nat_mul(a, c), nat_mul(b, c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      Equal.trans(Nat, Nat.add(c, nat_mul(Nat.add(p, b), c)), Nat.add(c, Nat.add(nat_mul(p, c), nat_mul(b, c))),
        Nat.add(Nat.add(c, nat_mul(p, c)), nat_mul(b, c)),
        Equal.cong(Nat, Nat, t => Nat.add(c, t), nat_mul(Nat.add(p, b), c), Nat.add(nat_mul(p, c), nat_mul(b, c)), nat_mul_add_r(p, b, c)),
        Equal.sym(Nat, Nat.add(Nat.add(c, nat_mul(p, c)), nat_mul(b, c)), Nat.add(c, Nat.add(nat_mul(p, c), nat_mul(b, c))),
          nat_add_assoc(c, nat_mul(p, c), nat_mul(b, c))))

def nat_mul_add_l(+a: Nat, +b: Nat, +c: Nat) -> {nat_mul(a, Nat.add(b, c)) == Nat.add(nat_mul(a, b), nat_mul(a, c)) : Nat}:
  Equal.trans(Nat, nat_mul(a, Nat.add(b, c)), nat_mul(Nat.add(b, c), a), Nat.add(nat_mul(a, b), nat_mul(a, c)),
    nat_mul_comm(a, Nat.add(b, c)),
    Equal.trans(Nat, nat_mul(Nat.add(b, c), a), Nat.add(nat_mul(b, a), nat_mul(c, a)), Nat.add(nat_mul(a, b), nat_mul(a, c)),
      nat_mul_add_r(b, c, a),
      Equal.trans(Nat, Nat.add(nat_mul(b, a), nat_mul(c, a)), Nat.add(nat_mul(a, b), nat_mul(c, a)), Nat.add(nat_mul(a, b), nat_mul(a, c)),
        Equal.cong(Nat, Nat, t => Nat.add(t, nat_mul(c, a)), nat_mul(b, a), nat_mul(a, b), nat_mul_comm(b, a)),
        Equal.cong(Nat, Nat, t => Nat.add(nat_mul(a, b), t), nat_mul(c, a), nat_mul(a, c), nat_mul_comm(c, a)))))

def nat_mul_assoc(+a: Nat, +b: Nat, +c: Nat) -> {nat_mul(nat_mul(a, b), c) == nat_mul(a, nat_mul(b, c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      Equal.trans(Nat, nat_mul(Nat.add(b, nat_mul(p, b)), c), Nat.add(nat_mul(b, c), nat_mul(nat_mul(p, b), c)),
        Nat.add(nat_mul(b, c), nat_mul(p, nat_mul(b, c))),
        nat_mul_add_r(b, nat_mul(p, b), c),
        Equal.cong(Nat, Nat, t => Nat.add(nat_mul(b, c), t), nat_mul(nat_mul(p, b), c), nat_mul(p, nat_mul(b, c)), nat_mul_assoc(p, b, c)))

def nat_is_zero(n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+_: Empty

def nat_zero_ne_succ(+n: Nat, h: {0n == 1n+n : Nat}) -> Empty:
  %h : nat_is_zero(_)
  Unit{}

def nat_succ_ne_zero(+n: Nat, h: {1n+n == 0n : Nat}) -> Empty:
  nat_zero_ne_succ(n, Equal.sym(Nat, 1n+n, 0n, h))

def bool_is_true(b: Bool) -> Type:
  match b:
    case True{}: Unit
    case False{}: Empty

def bool_false_ne_true(h: {False{} == True{} : Bool}) -> Empty:
  %Equal.sym(Bool, False{}, True{}, h) : bool_is_true(_)
  Unit{}

def nat_pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: p

def nat_succ_inj(+a: Nat, +b: Nat, h: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, nat_pred, 1n+a, 1n+b, h)

def nat_add_cancel_l(+k: Nat, +a: Nat, +b: Nat, h: {Nat.add(k, a) == Nat.add(k, b) : Nat}) -> {a == b : Nat}:
  match k h:
    case 0n h0: h0
    case 1n+k1 h1: nat_add_cancel_l(k1, a, b, nat_succ_inj(Nat.add(k1, a), Nat.add(k1, b), h1))

def nat_add_cancel_r(+k: Nat, +a: Nat, +b: Nat, h: {Nat.add(a, k) == Nat.add(b, k) : Nat}) -> {a == b : Nat}:
  nat_add_cancel_l(k, a, b,
    Equal.trans(Nat, Nat.add(k, a), Nat.add(a, k), Nat.add(k, b),
      nat_add_comm(k, a),
      Equal.trans(Nat, Nat.add(a, k), Nat.add(b, k), Nat.add(k, b), h, nat_add_comm(b, k))))

def nat_add_eq_zero_l(+a: Nat, +b: Nat, h: {Nat.add(a, b) == 0n : Nat}) -> {a == 0n : Nat}:
  match a h:
    case 0n _: {==}
    case 1n+p hp: B.Empty.elim({1n+p == 0n : Nat}, nat_succ_ne_zero(Nat.add(p, b), hp))

def nat_add_eq_zero_r(+a: Nat, +b: Nat, h: {Nat.add(a, b) == 0n : Nat}) -> {b == 0n : Nat}:
  nat_add_eq_zero_l(b, a, Equal.trans(Nat, Nat.add(b, a), Nat.add(a, b), 0n, nat_add_comm(b, a), h))

def nat_mul_eq_zero(+a: Nat, +b: Nat, h: {nat_mul(a, b) == 0n : Nat}) -> B.POr<&2, &2, {a == 0n : Nat}, {b == 0n : Nat}>:
  match a h:
    case 0n _: B.OrL{{==}}
    case 1n+p hp: B.OrR{nat_add_eq_zero_l(b, nat_mul(p, b), hp)}

def nat_mul_cancel_l(+k: Nat, +a: Nat, +b: Nat, h: {nat_mul(1n+k, a) == nat_mul(1n+k, b) : Nat}) -> {a == b : Nat}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+b1 h0:
      B.Empty.elim({0n == 1n+b1 : Nat},
        nat_zero_ne_succ(Nat.add(b1, nat_mul(k, 1n+b1)),
          Equal.trans(Nat, 0n, nat_mul(1n+k, 0n), nat_mul(1n+k, 1n+b1),
            Equal.sym(Nat, nat_mul(1n+k, 0n), 0n, nat_mul_zero_r(1n+k)), h0)))
    case 1n+a1 0n h0:
      B.Empty.elim({1n+a1 == 0n : Nat},
        nat_succ_ne_zero(Nat.add(a1, nat_mul(k, 1n+a1)),
          Equal.trans(Nat, nat_mul(1n+k, 1n+a1), nat_mul(1n+k, 0n), 0n, h0, nat_mul_zero_r(1n+k))))
    case 1n+a1 1n+b1 h1:
      +hstep = Equal.trans(Nat, Nat.add(1n+k, nat_mul(1n+k, a1)), nat_mul(1n+k, 1n+a1), Nat.add(1n+k, nat_mul(1n+k, b1)),
        Equal.sym(Nat, nat_mul(1n+k, 1n+a1), Nat.add(1n+k, nat_mul(1n+k, a1)), nat_mul_succ_r(1n+k, a1)),
        Equal.trans(Nat, nat_mul(1n+k, 1n+a1), nat_mul(1n+k, 1n+b1), Nat.add(1n+k, nat_mul(1n+k, b1)),
          h1, nat_mul_succ_r(1n+k, b1)))
      Equal.cong(Nat, Nat, t => 1n+t, a1, b1,
        nat_mul_cancel_l(k, a1, b1, nat_add_cancel_l(1n+k, nat_mul(1n+k, a1), nat_mul(1n+k, b1), hstep)))

# Constructive weak & strict order on `Nat`
def NatLe(a: Nat, b: Nat) -> Data:
  B.PEx<&2, &2, Nat, d => {Nat.add(a, d) == b : Nat}>

def NatLt(a: Nat, b: Nat) -> Data:
  B.PEx<&2, &2, Nat, d => {1n+Nat.add(a, d) == b : Nat}>

def nat_le_refl(+a: Nat) -> NatLe(a, a):
  B.ExIntro{0n, nat_add_zero_r(a)}

def nat_le_trans(+a: Nat, +b: Nat, +c: Nat, h1: NatLe(a, b), h2: NatLe(b, c)) -> NatLe(a, c):
  match h1 h2:
    case B.ExIntro{+d1, e1} B.ExIntro{+d2, e2}:
      B.ExIntro{Nat.add(d1, d2),
        Equal.trans(Nat, Nat.add(a, Nat.add(d1, d2)), Nat.add(Nat.add(a, d1), d2), c,
          Equal.sym(Nat, Nat.add(Nat.add(a, d1), d2), Nat.add(a, Nat.add(d1, d2)), nat_add_assoc(a, d1, d2)),
          Equal.trans(Nat, Nat.add(Nat.add(a, d1), d2), Nat.add(b, d2), c,
            Equal.cong(Nat, Nat, t => Nat.add(t, d2), Nat.add(a, d1), b, e1), e2))}

def nat_le_antisym(+a: Nat, +b: Nat, h1: NatLe(a, b), h2: NatLe(b, a)) -> {a == b : Nat}:
  match h1 h2:
    case B.ExIntro{+d1, +e1} B.ExIntro{+d2, e2}:
      +hsum = Equal.trans(Nat, Nat.add(a, Nat.add(d1, d2)), Nat.add(Nat.add(a, d1), d2), Nat.add(a, 0n),
        Equal.sym(Nat, Nat.add(Nat.add(a, d1), d2), Nat.add(a, Nat.add(d1, d2)), nat_add_assoc(a, d1, d2)),
        Equal.trans(Nat, Nat.add(Nat.add(a, d1), d2), Nat.add(b, d2), Nat.add(a, 0n),
          Equal.cong(Nat, Nat, t => Nat.add(t, d2), Nat.add(a, d1), b, e1),
          Equal.trans(Nat, Nat.add(b, d2), a, Nat.add(a, 0n), e2, Equal.sym(Nat, Nat.add(a, 0n), a, nat_add_zero_r(a)))))
      +hd1 = nat_add_eq_zero_l(d1, d2, nat_add_cancel_l(a, Nat.add(d1, d2), 0n, hsum))
      Equal.trans(Nat, a, Nat.add(a, 0n), b,
        Equal.sym(Nat, Nat.add(a, 0n), a, nat_add_zero_r(a)),
        Equal.trans(Nat, Nat.add(a, 0n), Nat.add(a, d1), b,
          Equal.cong(Nat, Nat, t => Nat.add(a, t), 0n, d1, Equal.sym(Nat, d1, 0n, hd1)), e1))

def nat_lt_irrefl.go(+a: Nat, +d: Nat, h: {1n+Nat.add(a, d) == a : Nat}) -> Empty:
  match a h:
    case 0n h0: nat_succ_ne_zero(d, h0)
    case 1n+p hp: nat_lt_irrefl.go(p, d, nat_succ_inj(1n+Nat.add(p, d), p, hp))

def nat_lt_irrefl(+a: Nat, h: NatLt(a, a)) -> Empty:
  match h:
    case B.ExIntro{+d, hd}: nat_lt_irrefl.go(a, d, hd)

def nat_lt_not_le(+a: Nat, +b: Nat, hlt: NatLt(a, b), hle: NatLe(b, a)) -> Empty:
  match hlt hle:
    case B.ExIntro{+d1, e1} B.ExIntro{+d2, e2}:
      +h = Equal.trans(Nat, 1n+Nat.add(a, Nat.add(d1, d2)), Nat.add(1n+Nat.add(a, d1), d2), a,
        Equal.sym(Nat, Nat.add(1n+Nat.add(a, d1), d2), 1n+Nat.add(a, Nat.add(d1, d2)),
          Equal.cong(Nat, Nat, t => 1n+t, Nat.add(Nat.add(a, d1), d2), Nat.add(a, Nat.add(d1, d2)), nat_add_assoc(a, d1, d2))),
        Equal.trans(Nat, Nat.add(1n+Nat.add(a, d1), d2), Nat.add(b, d2), a,
          Equal.cong(Nat, Nat, t => Nat.add(t, d2), 1n+Nat.add(a, d1), b, e1), e2))
      nat_lt_irrefl.go(a, Nat.add(d1, d2), h)

def nat_le_of_lt(+a: Nat, +b: Nat, h: NatLt(a, b)) -> NatLe(a, b):
  match h:
    case B.ExIntro{+d, hd}:
      B.ExIntro{1n+d, Equal.trans(Nat, Nat.add(a, 1n+d), 1n+Nat.add(a, d), b, nat_add_succ_r(a, d), hd)}

def nat_trichotomy.lift(+a: Nat, +b: Nat,
  r: B.POr<&2, &2, {a == b : Nat}, B.POr<&2, &2, NatLt(a, b), NatLt(b, a)>>) ->
  B.POr<&2, &2, {1n+a == 1n+b : Nat}, B.POr<&2, &2, NatLt(1n+a, 1n+b), NatLt(1n+b, 1n+a)>>:
  match r:
    case B.OrL{heq}: B.OrL{Equal.cong(Nat, Nat, t => 1n+t, a, b, heq)}
    case B.OrR{B.OrL{B.ExIntro{+d, hd}}}: B.OrR{B.OrL{B.ExIntro{d, Equal.cong(Nat, Nat, t => 1n+t, 1n+Nat.add(a, d), b, hd)}}}
    case B.OrR{B.OrR{B.ExIntro{+d, hd}}}: B.OrR{B.OrR{B.ExIntro{d, Equal.cong(Nat, Nat, t => 1n+t, 1n+Nat.add(b, d), a, hd)}}}

def nat_trichotomy(+a: Nat, +b: Nat) ->
  B.POr<&2, &2, {a == b : Nat}, B.POr<&2, &2, NatLt(a, b), NatLt(b, a)>>:
  match a b:
    case 0n 0n: B.OrL{{==}}
    case 0n 1n+b1: B.OrR{B.OrL{B.ExIntro{b1, {==}}}}
    case 1n+a1 0n: B.OrR{B.OrR{B.ExIntro{a1, {==}}}}
    case 1n+a1 1n+b1: nat_trichotomy.lift(a1, b1, nat_trichotomy(a1, b1))

def nat_le_total.go(+a: Nat, +b: Nat,
  r: B.POr<&2, &2, {a == b : Nat}, B.POr<&2, &2, NatLt(a, b), NatLt(b, a)>>) ->
  B.POr<&2, &2, NatLe(a, b), NatLe(b, a)>:
  match r:
    case B.OrL{heq}: B.OrL{B.ExIntro{0n, Equal.trans(Nat, Nat.add(a, 0n), a, b, nat_add_zero_r(a), heq)}}
    case B.OrR{B.OrL{hlt}}: B.OrL{nat_le_of_lt(a, b, hlt)}
    case B.OrR{B.OrR{hgt}}: B.OrR{nat_le_of_lt(b, a, hgt)}

def nat_le_total(+a: Nat, +b: Nat) -> B.POr<&2, &2, NatLe(a, b), NatLe(b, a)>:
  nat_le_total.go(a, b, nat_trichotomy(a, b))

def nat_mul_eq_one_l(+a: Nat, +b: Nat, h: {nat_mul(a, b) == 1n : Nat}) -> {a == 1n : Nat}:
  match a b h:
    case 0n _ h0: B.Empty.elim({0n == 1n : Nat}, nat_zero_ne_succ(0n, h0))
    case 1n _ _: {==}
    case 2n+a2 0n h0:
      B.Empty.elim({2n+a2 == 1n : Nat},
        nat_zero_ne_succ(0n, Equal.trans(Nat, 0n, nat_mul(2n+a2, 0n), 1n, Equal.sym(Nat, nat_mul(2n+a2, 0n), 0n, nat_mul_zero_r(2n+a2)), h0)))
    case 2n+a2 1n+b1 h1:
      +h2 = nat_succ_inj(Nat.add(b1, nat_mul(1n+a2, 1n+b1)), 0n, h1)
      +h3 = nat_add_eq_zero_r(b1, nat_mul(1n+a2, 1n+b1), h2)
      B.Empty.elim({2n+a2 == 1n : Nat}, nat_succ_ne_zero(Nat.add(b1, nat_mul(a2, 1n+b1)), h3))

# ----------------------------------------------------------------------------
# 2. Constructive Divisibility & Euclidean Division
# ----------------------------------------------------------------------------

def Divides(d: Nat, m: Nat) -> Data:
  B.PEx<&2, &2, Nat, q => {nat_mul(d, q) == m : Nat}>

def div_refl(+a: Nat) -> Divides(a, a):
  B.ExIntro{1n, nat_mul_one_r(a)}

def div_one(+a: Nat) -> Divides(1n, a):
  B.ExIntro{a, nat_add_zero_r(a)}

def div_zero(+a: Nat) -> Divides(a, 0n):
  B.ExIntro{0n, nat_mul_zero_r(a)}

def div_trans(+a: Nat, +b: Nat, +c: Nat, h1: Divides(a, b), h2: Divides(b, c)) -> Divides(a, c):
  match h1 h2:
    case B.ExIntro{+q1, e1} B.ExIntro{+q2, e2}:
      B.ExIntro{nat_mul(q1, q2),
        Equal.trans(Nat, nat_mul(a, nat_mul(q1, q2)), nat_mul(nat_mul(a, q1), q2), c,
          Equal.sym(Nat, nat_mul(nat_mul(a, q1), q2), nat_mul(a, nat_mul(q1, q2)), nat_mul_assoc(a, q1, q2)),
          Equal.trans(Nat, nat_mul(nat_mul(a, q1), q2), nat_mul(b, q2), c,
            Equal.cong(Nat, Nat, t => nat_mul(t, q2), nat_mul(a, q1), b, e1), e2))}

def div_mul_r(+d: Nat, +a: Nat, +b: Nat, h: Divides(d, a)) -> Divides(d, nat_mul(a, b)):
  match h:
    case B.ExIntro{+q, e}:
      B.ExIntro{nat_mul(q, b),
        Equal.trans(Nat, nat_mul(d, nat_mul(q, b)), nat_mul(nat_mul(d, q), b), nat_mul(a, b),
          Equal.sym(Nat, nat_mul(nat_mul(d, q), b), nat_mul(d, nat_mul(q, b)), nat_mul_assoc(d, q, b)),
          Equal.cong(Nat, Nat, t => nat_mul(t, b), nat_mul(d, q), a, e))}

def div_mul_l(+d: Nat, +a: Nat, +b: Nat, h: Divides(d, b)) -> Divides(d, nat_mul(a, b)):
  %nat_mul_comm(b, a) : Divides(d, _)
  div_mul_r(d, b, a, h)

def div_add(+d: Nat, +a: Nat, +b: Nat, ha: Divides(d, a), hb: Divides(d, b)) -> Divides(d, Nat.add(a, b)):
  match ha hb:
    case B.ExIntro{+qa, ea} B.ExIntro{+qb, eb}:
      B.ExIntro{Nat.add(qa, qb),
        Equal.trans(Nat, nat_mul(d, Nat.add(qa, qb)), Nat.add(nat_mul(d, qa), nat_mul(d, qb)), Nat.add(a, b),
          nat_mul_add_l(d, qa, qb),
          Equal.trans(Nat, Nat.add(nat_mul(d, qa), nat_mul(d, qb)), Nat.add(a, nat_mul(d, qb)), Nat.add(a, b),
            Equal.cong(Nat, Nat, t => Nat.add(t, nat_mul(d, qb)), nat_mul(d, qa), a, ea),
            Equal.cong(Nat, Nat, t => Nat.add(a, t), nat_mul(d, qb), b, eb)))}

def div_sub_eq.go(+d: Nat, +a: Nat, +b: Nat, +qa: Nat, +qab: Nat,
  ea: {nat_mul(d, qa) == a : Nat}, eab: {nat_mul(d, qab) == Nat.add(a, b) : Nat},
  cmp: B.POr<&2, &2, NatLe(qa, qab), NatLe(qab, qa)>) -> Divides(d, b):
  match cmp:
    case B.OrL{B.ExIntro{+k, hk}}:
      +heq = Equal.trans(Nat, Nat.add(a, nat_mul(d, k)), Nat.add(nat_mul(d, qa), nat_mul(d, k)), Nat.add(a, b),
        Equal.cong(Nat, Nat, t => Nat.add(t, nat_mul(d, k)), a, nat_mul(d, qa), Equal.sym(Nat, nat_mul(d, qa), a, ea)),
        Equal.trans(Nat, Nat.add(nat_mul(d, qa), nat_mul(d, k)), nat_mul(d, Nat.add(qa, k)), Nat.add(a, b),
          Equal.sym(Nat, nat_mul(d, Nat.add(qa, k)), Nat.add(nat_mul(d, qa), nat_mul(d, k)), nat_mul_add_l(d, qa, k)),
          Equal.trans(Nat, nat_mul(d, Nat.add(qa, k)), nat_mul(d, qab), Nat.add(a, b),
            Equal.cong(Nat, Nat, t => nat_mul(d, t), Nat.add(qa, k), qab, hk), eab)))
      B.ExIntro{k, nat_add_cancel_l(a, nat_mul(d, k), b, heq)}
    case B.OrR{B.ExIntro{+k, hk}}:
      +heq = Equal.trans(Nat, Nat.add(a, Nat.add(b, nat_mul(d, k))), Nat.add(Nat.add(a, b), nat_mul(d, k)), Nat.add(a, 0n),
        Equal.sym(Nat, Nat.add(Nat.add(a, b), nat_mul(d, k)), Nat.add(a, Nat.add(b, nat_mul(d, k))), nat_add_assoc(a, b, nat_mul(d, k))),
        Equal.trans(Nat, Nat.add(Nat.add(a, b), nat_mul(d, k)), Nat.add(nat_mul(d, qab), nat_mul(d, k)), Nat.add(a, 0n),
          Equal.cong(Nat, Nat, t => Nat.add(t, nat_mul(d, k)), Nat.add(a, b), nat_mul(d, qab), Equal.sym(Nat, nat_mul(d, qab), Nat.add(a, b), eab)),
          Equal.trans(Nat, Nat.add(nat_mul(d, qab), nat_mul(d, k)), nat_mul(d, Nat.add(qab, k)), Nat.add(a, 0n),
            Equal.sym(Nat, nat_mul(d, Nat.add(qab, k)), Nat.add(nat_mul(d, qab), nat_mul(d, k)), nat_mul_add_l(d, qab, k)),
            Equal.trans(Nat, nat_mul(d, Nat.add(qab, k)), nat_mul(d, qa), Nat.add(a, 0n),
              Equal.cong(Nat, Nat, t => nat_mul(d, t), Nat.add(qab, k), qa, hk),
              Equal.trans(Nat, nat_mul(d, qa), a, Nat.add(a, 0n), ea, Equal.sym(Nat, Nat.add(a, 0n), a, nat_add_zero_r(a)))))))
      +hb0 = nat_add_eq_zero_l(b, nat_mul(d, k), nat_add_cancel_l(a, Nat.add(b, nat_mul(d, k)), 0n, heq))
      B.ExIntro{0n, Equal.trans(Nat, nat_mul(d, 0n), 0n, b, nat_mul_zero_r(d), Equal.sym(Nat, b, 0n, hb0))}

def div_sub_eq(+d: Nat, +a: Nat, +b: Nat, ha: Divides(d, a), hab: Divides(d, Nat.add(a, b))) -> Divides(d, b):
  match ha hab:
    case B.ExIntro{+qa, ea} B.ExIntro{+qab, eab}:
      div_sub_eq.go(d, a, b, qa, qab, ea, eab, nat_le_total(qa, qab))

def div_le(+d: Nat, +m: Nat, hpos: NatLe(1n, m), hdiv: Divides(d, m)) -> NatLe(d, m):
  match hpos hdiv:
    case B.ExIntro{+k, hk} B.ExIntro{+q, hq}:
      match q hq:
        case 0n h0:
          B.Empty.elim(NatLe(d, m),
            nat_succ_ne_zero(k, Equal.trans(Nat, 1n+k, m, 0n, hk,
              Equal.trans(Nat, m, nat_mul(d, 0n), 0n, Equal.sym(Nat, nat_mul(d, 0n), m, h0), nat_mul_zero_r(d)))))
        case 1n+q1 h1:
          B.ExIntro{nat_mul(d, q1), Equal.trans(Nat, Nat.add(d, nat_mul(d, q1)), nat_mul(d, 1n+q1), m,
            Equal.sym(Nat, nat_mul(d, 1n+q1), Nat.add(d, nat_mul(d, q1)), nat_mul_succ_r(d, q1)), h1)}

def div_one_eq_one(+d: Nat, h: Divides(d, 1n)) -> {d == 1n : Nat}:
  match h:
    case B.ExIntro{+q, hq}: nat_mul_eq_one_l(d, q, hq)

# Constructive Euclidean division: for d = 1+d0 > 0 and any m, m = d*q + r with r < d!
type DivRem<-d: Nat, -m: Nat> is Data:
  DR{q: Nat, r: Nat, hlt: NatLt(r, d), heq: {Nat.add(nat_mul(d, q), r) == m : Nat}}

def nat_div_rem.step(+d0: Nat, +m: Nat, dr: DivRem<1n+d0, m>) -> DivRem<1n+d0, 1n+m>:
  match dr:
    case DR{+q, +r, B.ExIntro{+gap, hgap}, heq}:
      match gap hgap:
        case 0n h0:
          +hr = Equal.trans(Nat, 1n+r, 1n+Nat.add(r, 0n), 1n+d0,
            Equal.cong(Nat, Nat, t => 1n+t, r, Nat.add(r, 0n), Equal.sym(Nat, Nat.add(r, 0n), r, nat_add_zero_r(r))), h0)
          DR{1n+q, 0n, B.ExIntro{d0, {==}},
            Equal.trans(Nat, Nat.add(nat_mul(1n+d0, 1n+q), 0n), nat_mul(1n+d0, 1n+q), 1n+m,
              nat_add_zero_r(nat_mul(1n+d0, 1n+q)),
              Equal.trans(Nat, nat_mul(1n+d0, 1n+q), Nat.add(1n+d0, nat_mul(1n+d0, q)), 1n+m,
                nat_mul_succ_r(1n+d0, q),
                Equal.trans(Nat, Nat.add(1n+d0, nat_mul(1n+d0, q)), Nat.add(nat_mul(1n+d0, q), 1n+d0), 1n+m,
                  nat_add_comm(1n+d0, nat_mul(1n+d0, q)),
                  Equal.trans(Nat, Nat.add(nat_mul(1n+d0, q), 1n+d0), Nat.add(nat_mul(1n+d0, q), 1n+r), 1n+m,
                    Equal.cong(Nat, Nat, t => Nat.add(nat_mul(1n+d0, q), t), 1n+d0, 1n+r, Equal.sym(Nat, 1n+r, 1n+d0, hr)),
                    Equal.trans(Nat, Nat.add(nat_mul(1n+d0, q), 1n+r), 1n+Nat.add(nat_mul(1n+d0, q), r), 1n+m,
                      nat_add_succ_r(nat_mul(1n+d0, q), r),
                      Equal.cong(Nat, Nat, t => 1n+t, Nat.add(nat_mul(1n+d0, q), r), m, heq))))))}
        case 1n+g1 h1:
          DR{q, 1n+r,
            B.ExIntro{g1, Equal.trans(Nat, 1n+Nat.add(1n+r, g1), 1n+Nat.add(r, 1n+g1), 1n+d0,
              Equal.cong(Nat, Nat, t => 1n+t, Nat.add(1n+r, g1), Nat.add(r, 1n+g1),
                Equal.sym(Nat, Nat.add(r, 1n+g1), 1n+Nat.add(r, g1), nat_add_succ_r(r, g1))), h1)},
            Equal.trans(Nat, Nat.add(nat_mul(1n+d0, q), 1n+r), 1n+Nat.add(nat_mul(1n+d0, q), r), 1n+m,
              nat_add_succ_r(nat_mul(1n+d0, q), r),
              Equal.cong(Nat, Nat, t => 1n+t, Nat.add(nat_mul(1n+d0, q), r), m, heq))}

def nat_div_rem(+d0: Nat, +m: Nat) -> DivRem<1n+d0, m>:
  match m:
    case 0n:
      DR{0n, 0n, B.ExIntro{d0, {==}},
        Equal.trans(Nat, Nat.add(nat_mul(1n+d0, 0n), 0n), nat_mul(1n+d0, 0n), 0n,
          nat_add_zero_r(nat_mul(1n+d0, 0n)), nat_mul_zero_r(1n+d0))}
    case 1n+m1: nat_div_rem.step(d0, m1, nat_div_rem(d0, m1))

def div_rem_is_zero(+d0: Nat, +m: Nat, dr: DivRem<1n+d0, m>) -> Bool:
  match dr:
    case DR{_, r, _, _}:
      match r:
        case 0n: True{}
        case 1n+_: False{}

def div_bool(+d0: Nat, +m: Nat) -> Bool:
  div_rem_is_zero(d0, m, nat_div_rem(d0, m))

def div_bool_true_of_dr(+d0: Nat, +m: Nat, dr: DivRem<1n+d0, m>,
  h: {div_rem_is_zero(d0, m, dr) == True{} : Bool}) -> Divides(1n+d0, m):
  match dr h:
    case DR{+q, +r, _, heq} h:
      match r heq h:
        case 0n h0 _:
          B.ExIntro{q, Equal.trans(Nat, nat_mul(1n+d0, q), Nat.add(nat_mul(1n+d0, q), 0n), m,
            Equal.sym(Nat, Nat.add(nat_mul(1n+d0, q), 0n), nat_mul(1n+d0, q), nat_add_zero_r(nat_mul(1n+d0, q))), h0)}
        case 1n+_ _ hf:
          B.Empty.elim(Divides(1n+d0, m), bool_false_ne_true(hf))

def div_rew_l(+d1: Nat, +d2: Nat, +m: Nat, h: {d1 == d2 : Nat}, hd: Divides(d1, m)) -> Divides(d2, m):
  %h : Divides(_, m)
  hd

def div_rew_r(+d: Nat, +m1: Nat, +m2: Nat, h: {m1 == m2 : Nat}, hd: Divides(d, m1)) -> Divides(d, m2):
  %h : Divides(d, _)
  hd

def nat_lt_rew_r(+a: Nat, +b1: Nat, +b2: Nat, h: {b1 == b2 : Nat}, hlt: NatLt(a, b1)) -> NatLt(a, b2):
  %h : NatLt(a, _)
  hlt

def div_bool_false_of_dr(+d0: Nat, +m: Nat, dr: DivRem<1n+d0, m>,
  h: {div_rem_is_zero(d0, m, dr) == False{} : Bool}, hdiv: Divides(1n+d0, m)) -> Empty:
  match dr h:
    case DR{+q, +r, hlt, heq} h:
      match r hlt heq h:
        case 0n _ _ ht: bool_false_ne_true(Equal.sym(Bool, True{}, False{}, ht))
        case 1n+r1 hlt1 heq1 _:
          +hd_r = div_sub_eq(1n+d0, nat_mul(1n+d0, q), 1n+r1, B.ExIntro{q, {==}},
            div_rew_r(1n+d0, m, Nat.add(nat_mul(1n+d0, q), 1n+r1), Equal.sym(Nat, Nat.add(nat_mul(1n+d0, q), 1n+r1), m, heq1), hdiv))
          nat_lt_not_le(1n+r1, 1n+d0, hlt1, div_le(1n+d0, 1n+r1, B.ExIntro{r1, {==}}, hd_r))

def div_bool_sound(+d0: Nat, +m: Nat, h: {div_bool(d0, m) == True{} : Bool}) -> Divides(1n+d0, m):
  div_bool_true_of_dr(d0, m, nat_div_rem(d0, m), h)

def div_bool_false_not_div(+d0: Nat, +m: Nat, h: {div_bool(d0, m) == False{} : Bool}, hdiv: Divides(1n+d0, m)) -> Empty:
  div_bool_false_of_dr(d0, m, nat_div_rem(d0, m), h, hdiv)

def div_bool_complete.go(+d0: Nat, +m: Nat, b: Bool, heq: {div_bool(d0, m) == b : Bool}, hdiv: Divides(1n+d0, m)) ->
  {div_bool(d0, m) == True{} : Bool}:
  match b heq:
    case True{} ht: ht
    case False{} hf: B.Empty.elim({div_bool(d0, m) == True{} : Bool}, div_bool_false_not_div(d0, m, hf, hdiv))

def div_bool_complete(+d0: Nat, +m: Nat, hdiv: Divides(1n+d0, m)) -> {div_bool(d0, m) == True{} : Bool}:
  div_bool_complete.go(d0, m, div_bool(d0, m), {==}, hdiv)

def div_dec.go(+d0: Nat, +m: Nat, dr: DivRem<1n+d0, m>) ->
  B.POr<&2, &0, Divides(1n+d0, m), B.Not(Divides(1n+d0, m))>:
  match dr:
    case DR{+q, +r, hlt, heq}:
      match r hlt heq:
        case 0n _ h0:
          B.OrL{B.ExIntro{q, Equal.trans(Nat, nat_mul(1n+d0, q), Nat.add(nat_mul(1n+d0, q), 0n), m,
            Equal.sym(Nat, Nat.add(nat_mul(1n+d0, q), 0n), nat_mul(1n+d0, q), nat_add_zero_r(nat_mul(1n+d0, q))), h0)}}
        case 1n+r1 hlt1 heq1:
          B.OrR{hdiv =>
            +hd_r = div_sub_eq(1n+d0, nat_mul(1n+d0, q), 1n+r1, B.ExIntro{q, {==}},
              div_rew_r(1n+d0, m, Nat.add(nat_mul(1n+d0, q), 1n+r1), Equal.sym(Nat, Nat.add(nat_mul(1n+d0, q), 1n+r1), m, heq1), hdiv))
            nat_lt_not_le(1n+r1, 1n+d0, hlt1, div_le(1n+d0, 1n+r1, B.ExIntro{r1, {==}}, hd_r))}

def div_dec(+d0: Nat, +m: Nat) -> B.POr<&2, &0, Divides(1n+d0, m), B.Not(Divides(1n+d0, m))>:
  div_dec.go(d0, m, nat_div_rem(d0, m))

# ----------------------------------------------------------------------------
# 3. Constructive Subtractive Euclidean Bezout Algorithm & Euclid's Lemma
# ----------------------------------------------------------------------------

def IsBezoutCoprime(a: Nat, b: Nat) -> Data:
  B.PEx<&2, &2, Nat, u => B.PEx<&2, &2, Nat, v =>
    B.POr<&2, &2, {nat_mul(u, a) == 1n+nat_mul(v, b) : Nat},
                  {nat_mul(v, b) == 1n+nat_mul(u, a) : Nat}>>>

def HasCommonDivisorGe2(a: Nat, b: Nat) -> Data:
  B.PEx<&2, &2, Nat, g =>
    B.PAnd<&2, &2, NatLe(2n, g),
      B.PAnd<&2, &2, Divides(g, a), Divides(g, b)>>>

type BezoutGcd<-a: Nat, -b: Nat> is Data:
  BG{
    g: Nat,
    ka: Nat,
    kb: Nat,
    hka: {nat_mul(g, ka) == a : Nat},
    hkb: {nat_mul(g, kb) == b : Nat},
    u: Nat,
    v: Nat,
    hbez: B.POr<&2, &2, {nat_mul(u, a) == Nat.add(g, nat_mul(v, b)) : Nat},
                        {nat_mul(v, b) == Nat.add(g, nat_mul(u, a)) : Nat}>
  }

def bezout_lift_b(+a: Nat, +b: Nat, +d: Nat, +hbd: {Nat.add(a, d) == b : Nat}, bg: BezoutGcd<a, d>) -> BezoutGcd<a, b>:
  match bg:
    case BG{+g, +ka, +kd, +hka, hkd, +u, +v, B.OrL{hl}}:
      +hkb = Equal.trans(Nat, nat_mul(g, Nat.add(ka, kd)), Nat.add(nat_mul(g, ka), nat_mul(g, kd)), b,
        nat_mul_add_l(g, ka, kd),
        Equal.trans(Nat, Nat.add(nat_mul(g, ka), nat_mul(g, kd)), Nat.add(a, d), b,
          Equal.trans(Nat, Nat.add(nat_mul(g, ka), nat_mul(g, kd)), Nat.add(a, nat_mul(g, kd)), Nat.add(a, d),
            Equal.cong(Nat, Nat, t => Nat.add(t, nat_mul(g, kd)), nat_mul(g, ka), a, hka),
            Equal.cong(Nat, Nat, t => Nat.add(a, t), nat_mul(g, kd), d, hkd)), hbd))
      +hvb = Equal.trans(Nat, nat_mul(v, b), nat_mul(v, Nat.add(a, d)), Nat.add(nat_mul(v, a), nat_mul(v, d)),
        Equal.cong(Nat, Nat, t => nat_mul(v, t), b, Nat.add(a, d), Equal.sym(Nat, Nat.add(a, d), b, hbd)),
        nat_mul_add_l(v, a, d))
      BG{g, ka, Nat.add(ka, kd), hka, hkb, Nat.add(u, v), v,
        B.OrL{Equal.trans(Nat, nat_mul(Nat.add(u, v), a), Nat.add(nat_mul(u, a), nat_mul(v, a)), Nat.add(g, nat_mul(v, b)),
          nat_mul_add_r(u, v, a),
          Equal.trans(Nat, Nat.add(nat_mul(u, a), nat_mul(v, a)), Nat.add(Nat.add(g, nat_mul(v, d)), nat_mul(v, a)), Nat.add(g, nat_mul(v, b)),
            Equal.cong(Nat, Nat, t => Nat.add(t, nat_mul(v, a)), nat_mul(u, a), Nat.add(g, nat_mul(v, d)), hl),
            Equal.trans(Nat, Nat.add(Nat.add(g, nat_mul(v, d)), nat_mul(v, a)), Nat.add(g, Nat.add(nat_mul(v, d), nat_mul(v, a))), Nat.add(g, nat_mul(v, b)),
              nat_add_assoc(g, nat_mul(v, d), nat_mul(v, a)),
              Equal.cong(Nat, Nat, t => Nat.add(g, t), Nat.add(nat_mul(v, d), nat_mul(v, a)), nat_mul(v, b),
                Equal.trans(Nat, Nat.add(nat_mul(v, d), nat_mul(v, a)), Nat.add(nat_mul(v, a), nat_mul(v, d)), nat_mul(v, b),
                  nat_add_comm(nat_mul(v, d), nat_mul(v, a)),
                  Equal.sym(Nat, nat_mul(v, b), Nat.add(nat_mul(v, a), nat_mul(v, d)), hvb))))))}}
    case BG{+g, +ka, +kd, +hka, hkd, +u, +v, B.OrR{hr}}:
      +hkb = Equal.trans(Nat, nat_mul(g, Nat.add(ka, kd)), Nat.add(nat_mul(g, ka), nat_mul(g, kd)), b,
        nat_mul_add_l(g, ka, kd),
        Equal.trans(Nat, Nat.add(nat_mul(g, ka), nat_mul(g, kd)), Nat.add(a, d), b,
          Equal.trans(Nat, Nat.add(nat_mul(g, ka), nat_mul(g, kd)), Nat.add(a, nat_mul(g, kd)), Nat.add(a, d),
            Equal.cong(Nat, Nat, t => Nat.add(t, nat_mul(g, kd)), nat_mul(g, ka), a, hka),
            Equal.cong(Nat, Nat, t => Nat.add(a, t), nat_mul(g, kd), d, hkd)), hbd))
      +hvb = Equal.trans(Nat, nat_mul(v, b), nat_mul(v, Nat.add(a, d)), Nat.add(nat_mul(v, a), nat_mul(v, d)),
        Equal.cong(Nat, Nat, t => nat_mul(v, t), b, Nat.add(a, d), Equal.sym(Nat, Nat.add(a, d), b, hbd)),
        nat_mul_add_l(v, a, d))
      BG{g, ka, Nat.add(ka, kd), hka, hkb, Nat.add(u, v), v,
        B.OrR{Equal.trans(Nat, nat_mul(v, b), Nat.add(nat_mul(v, a), nat_mul(v, d)), Nat.add(g, nat_mul(Nat.add(u, v), a)),
          hvb,
          Equal.trans(Nat, Nat.add(nat_mul(v, a), nat_mul(v, d)), Nat.add(nat_mul(v, a), Nat.add(g, nat_mul(u, a))), Nat.add(g, nat_mul(Nat.add(u, v), a)),
            Equal.cong(Nat, Nat, t => Nat.add(nat_mul(v, a), t), nat_mul(v, d), Nat.add(g, nat_mul(u, a)), hr),
            Equal.trans(Nat, Nat.add(nat_mul(v, a), Nat.add(g, nat_mul(u, a))), Nat.add(Nat.add(g, nat_mul(u, a)), nat_mul(v, a)), Nat.add(g, nat_mul(Nat.add(u, v), a)),
              nat_add_comm(nat_mul(v, a), Nat.add(g, nat_mul(u, a))),
              Equal.trans(Nat, Nat.add(Nat.add(g, nat_mul(u, a)), nat_mul(v, a)), Nat.add(g, Nat.add(nat_mul(u, a), nat_mul(v, a))), Nat.add(g, nat_mul(Nat.add(u, v), a)),
                nat_add_assoc(g, nat_mul(u, a), nat_mul(v, a)),
                Equal.cong(Nat, Nat, t => Nat.add(g, t), Nat.add(nat_mul(u, a), nat_mul(v, a)), nat_mul(Nat.add(u, v), a),
                  Equal.sym(Nat, nat_mul(Nat.add(u, v), a), Nat.add(nat_mul(u, a), nat_mul(v, a)), nat_mul_add_r(u, v, a)))))))}}

def bezout_swap(+a: Nat, +b: Nat, bg: BezoutGcd<b, a>) -> BezoutGcd<a, b>:
  match bg:
    case BG{+g, +kb, +ka, hkb, hka, +u, +v, B.OrL{hl}}: BG{g, ka, kb, hka, hkb, v, u, B.OrR{hl}}
    case BG{+g, +kb, +ka, hkb, hka, +u, +v, B.OrR{hr}}: BG{g, ka, kb, hka, hkb, v, u, B.OrL{hr}}

def nat_gcd_bezout.lt(+fuel: Nat, +a: Nat, +b: Nat, +d0: Nat,
  rec: @+x: Nat -> @+y: Nat -> NatLe(Nat.add(x, y), fuel) -> BezoutGcd<x, y>,
  hle: NatLe(Nat.add(a, b), 1n+fuel), hd0: {1n+Nat.add(a, d0) == b : Nat}) -> BezoutGcd<a, b>:
  match a hle hd0:
    case 0n _ _:
      BG{b, 0n, 1n, nat_mul_zero_r(b), nat_mul_one_r(b), 0n, 1n,
        B.OrR{Equal.trans(Nat, nat_mul(1n, b), b, Nat.add(b, 0n), nat_add_zero_r(b), Equal.sym(Nat, Nat.add(b, 0n), b, nat_add_zero_r(b)))}}
    case 1n+a1 B.ExIntro{+rem, hrem} hd1:
      +hbd = Equal.trans(Nat, Nat.add(1n+a1, 1n+d0), 1n+Nat.add(1n+a1, d0), b, nat_add_succ_r(1n+a1, d0), hd1)
      +hsum = Equal.trans(Nat, 1n+Nat.add(Nat.add(1n+a1, 1n+d0), Nat.add(a1, rem)),
        Nat.add(1n+a1, Nat.add(Nat.add(1n+a1, 1n+d0), rem)), 1n+fuel,
        Equal.trans(Nat, 1n+Nat.add(Nat.add(1n+a1, 1n+d0), Nat.add(a1, rem)),
          Nat.add(Nat.add(1n+a1, 1n+d0), Nat.add(1n+a1, rem)),
          Nat.add(1n+a1, Nat.add(Nat.add(1n+a1, 1n+d0), rem)),
          Equal.sym(Nat, Nat.add(Nat.add(1n+a1, 1n+d0), 1n+Nat.add(a1, rem)),
            1n+Nat.add(Nat.add(1n+a1, 1n+d0), Nat.add(a1, rem)),
            nat_add_succ_r(Nat.add(1n+a1, 1n+d0), Nat.add(a1, rem))),
          Equal.trans(Nat, Nat.add(Nat.add(1n+a1, 1n+d0), Nat.add(1n+a1, rem)),
            Nat.add(Nat.add(1n+a1, rem), Nat.add(1n+a1, 1n+d0)),
            Nat.add(1n+a1, Nat.add(Nat.add(1n+a1, 1n+d0), rem)),
            nat_add_comm(Nat.add(1n+a1, 1n+d0), Nat.add(1n+a1, rem)),
            Equal.trans(Nat, Nat.add(Nat.add(1n+a1, rem), Nat.add(1n+a1, 1n+d0)),
              Nat.add(1n+a1, Nat.add(rem, Nat.add(1n+a1, 1n+d0))),
              Nat.add(1n+a1, Nat.add(Nat.add(1n+a1, 1n+d0), rem)),
              nat_add_assoc(1n+a1, rem, Nat.add(1n+a1, 1n+d0)),
              Equal.cong(Nat, Nat, t => Nat.add(1n+a1, t), Nat.add(rem, Nat.add(1n+a1, 1n+d0)), Nat.add(Nat.add(1n+a1, 1n+d0), rem),
                nat_add_comm(rem, Nat.add(1n+a1, 1n+d0)))))),
        Equal.trans(Nat, Nat.add(1n+a1, Nat.add(Nat.add(1n+a1, 1n+d0), rem)), Nat.add(1n+a1, Nat.add(b, rem)), 1n+fuel,
          Equal.cong(Nat, Nat, t => Nat.add(1n+a1, Nat.add(t, rem)), Nat.add(1n+a1, 1n+d0), b, hbd),
          Equal.trans(Nat, Nat.add(1n+a1, Nat.add(b, rem)), Nat.add(Nat.add(1n+a1, b), rem), 1n+fuel,
            Equal.sym(Nat, Nat.add(Nat.add(1n+a1, b), rem), Nat.add(1n+a1, Nat.add(b, rem)), nat_add_assoc(1n+a1, b, rem)), hrem)))
      bezout_lift_b(1n+a1, b, 1n+d0, hbd,
        rec(1n+a1, 1n+d0, B.ExIntro{Nat.add(a1, rem), nat_succ_inj(Nat.add(Nat.add(1n+a1, 1n+d0), Nat.add(a1, rem)), fuel, hsum)}))

def nat_gcd_bezout.cmp(+fuel: Nat, +a: Nat, +b: Nat,
  rec: @+x: Nat -> @+y: Nat -> NatLe(Nat.add(x, y), fuel) -> BezoutGcd<x, y>,
  hle: NatLe(Nat.add(a, b), 1n+fuel),
  cmp: B.POr<&2, &2, {a == b : Nat}, B.POr<&2, &2, NatLt(a, b), NatLt(b, a)>>) -> BezoutGcd<a, b>:
  match hle cmp:
    case _ B.OrL{heq}:
      BG{a, 1n, 1n, nat_mul_one_r(a), Equal.trans(Nat, nat_mul(a, 1n), a, b, nat_mul_one_r(a), heq), 1n, 0n,
        B.OrL{Equal.trans(Nat, nat_mul(1n, a), a, Nat.add(a, nat_mul(0n, b)), nat_add_zero_r(a), Equal.sym(Nat, Nat.add(a, 0n), a, nat_add_zero_r(a)))}}
    case hleL B.OrR{B.OrL{B.ExIntro{+d0, hd0}}}:
      nat_gcd_bezout.lt(fuel, a, b, d0, rec, hleL, hd0)
    case B.ExIntro{+rem, hrem} B.OrR{B.OrR{B.ExIntro{+d0, hd0}}}:
      +hle_sw = {B.ExIntro{rem, Equal.trans(Nat, Nat.add(Nat.add(b, a), rem), Nat.add(Nat.add(a, b), rem), 1n+fuel,
        Equal.cong(Nat, Nat, t => Nat.add(t, rem), Nat.add(b, a), Nat.add(a, b), nat_add_comm(b, a)), hrem)} : NatLe(Nat.add(b, a), 1n+fuel)}
      bezout_swap(a, b, nat_gcd_bezout.lt(fuel, b, a, d0, rec, hle_sw, hd0))

def nat_gcd_bezout(+fuel: Nat, +a: Nat, +b: Nat, hle: NatLe(Nat.add(a, b), fuel)) -> BezoutGcd<a, b>:
  match fuel hle:
    case 0n hle0:
      match hle0:
        case B.ExIntro{+d, hd}:
          +hab0 = nat_add_eq_zero_l(Nat.add(a, b), d, hd)
          +ha0 = nat_add_eq_zero_l(a, b, hab0)
          +hb0 = nat_add_eq_zero_r(a, b, hab0)
          BG{0n, 0n, 0n, Equal.sym(Nat, a, 0n, ha0), Equal.sym(Nat, b, 0n, hb0), 0n, 0n, B.OrL{{==}}}
    case 1n+f1 hle1:
      nat_gcd_bezout.cmp(f1, a, b, x => y => h => nat_gcd_bezout(f1, x, y, h), hle1, nat_trichotomy(a, b))

def gcd_bezout(+a: Nat, +b: Nat) -> BezoutGcd<a, b>:
  nat_gcd_bezout(Nat.add(a, b), a, b, nat_le_refl(Nat.add(a, b)))

def nat_coprime_dichotomy.go(+a: Nat, +b: Nat, ha_pos: NatLe(1n, a), bg: BezoutGcd<a, b>) ->
  B.POr<&2, &2, IsBezoutCoprime(a, b), HasCommonDivisorGe2(a, b)>:
  match ha_pos bg:
    case B.ExIntro{+d, hd} BG{+g, +ka, +kb, hka, hkb, +u, +v, hbez}:
      match g hka hkb hbez:
        case 0n hka0 _ _:
          B.Empty.elim(B.POr<&2, &2, IsBezoutCoprime(a, b), HasCommonDivisorGe2(a, b)>,
            nat_succ_ne_zero(d, Equal.trans(Nat, 1n+d, a, 0n, hd, Equal.sym(Nat, 0n, a, hka0))))
        case 1n _ _ hbez1:
          B.OrL{B.ExIntro{u, B.ExIntro{v, hbez1}}}
        case 2n+g2 hka2 hkb2 _:
          B.OrR{B.ExIntro{2n+g2, B.AndIntro{B.ExIntro{g2, {==}}, B.AndIntro{B.ExIntro{ka, hka2}, B.ExIntro{kb, hkb2}}}}}

def nat_coprime_dichotomy(+a: Nat, +b: Nat, ha_pos: NatLe(1n, a)) ->
  B.POr<&2, &2, IsBezoutCoprime(a, b), HasCommonDivisorGe2(a, b)>:
  nat_coprime_dichotomy.go(a, b, ha_pos, gcd_bezout(a, b))

# Euclid's Coprime Divisibility Lemma: if gcd(a, b) = 1 and a | (b * c), then a | c!
def coprime_divides_mul(+a: Nat, +b: Nat, +c: Nat,
  hcop: IsBezoutCoprime(a, b), hdiv: Divides(a, nat_mul(b, c))) -> Divides(a, c):
  match hcop:
    case B.ExIntro{+u, B.ExIntro{+v, hbez}}:
      match hbez:
        case B.OrL{hl}:
          +h1 = Equal.trans(Nat, nat_mul(a, nat_mul(u, c)), nat_mul(nat_mul(u, a), c), Nat.add(c, nat_mul(v, nat_mul(b, c))),
            Equal.trans(Nat, nat_mul(a, nat_mul(u, c)), nat_mul(nat_mul(a, u), c), nat_mul(nat_mul(u, a), c),
              Equal.sym(Nat, nat_mul(nat_mul(a, u), c), nat_mul(a, nat_mul(u, c)), nat_mul_assoc(a, u, c)),
              Equal.cong(Nat, Nat, t => nat_mul(t, c), nat_mul(a, u), nat_mul(u, a), nat_mul_comm(a, u))),
            Equal.trans(Nat, nat_mul(nat_mul(u, a), c), nat_mul(1n+nat_mul(v, b), c), Nat.add(c, nat_mul(v, nat_mul(b, c))),
              Equal.cong(Nat, Nat, t => nat_mul(t, c), nat_mul(u, a), 1n+nat_mul(v, b), hl),
              Equal.cong(Nat, Nat, t => Nat.add(c, t), nat_mul(nat_mul(v, b), c), nat_mul(v, nat_mul(b, c)), nat_mul_assoc(v, b, c))))
          div_sub_eq(a, nat_mul(v, nat_mul(b, c)), c,
            div_mul_l(a, v, nat_mul(b, c), hdiv),
            B.ExIntro{nat_mul(u, c),
              Equal.trans(Nat, nat_mul(a, nat_mul(u, c)), Nat.add(c, nat_mul(v, nat_mul(b, c))), Nat.add(nat_mul(v, nat_mul(b, c)), c),
                h1, nat_add_comm(c, nat_mul(v, nat_mul(b, c))))})
        case B.OrR{hr}:
          +h1 = Equal.trans(Nat, nat_mul(v, nat_mul(b, c)), nat_mul(nat_mul(v, b), c), Nat.add(nat_mul(a, nat_mul(u, c)), c),
            Equal.sym(Nat, nat_mul(nat_mul(v, b), c), nat_mul(v, nat_mul(b, c)), nat_mul_assoc(v, b, c)),
            Equal.trans(Nat, nat_mul(nat_mul(v, b), c), nat_mul(1n+nat_mul(u, a), c), Nat.add(nat_mul(a, nat_mul(u, c)), c),
              Equal.cong(Nat, Nat, t => nat_mul(t, c), nat_mul(v, b), 1n+nat_mul(u, a), hr),
              Equal.trans(Nat, Nat.add(c, nat_mul(nat_mul(u, a), c)), Nat.add(nat_mul(nat_mul(u, a), c), c), Nat.add(nat_mul(a, nat_mul(u, c)), c),
                nat_add_comm(c, nat_mul(nat_mul(u, a), c)),
                Equal.cong(Nat, Nat, t => Nat.add(t, c), nat_mul(nat_mul(u, a), c), nat_mul(a, nat_mul(u, c)),
                  Equal.trans(Nat, nat_mul(nat_mul(u, a), c), nat_mul(nat_mul(a, u), c), nat_mul(a, nat_mul(u, c)),
                    Equal.cong(Nat, Nat, t => nat_mul(t, c), nat_mul(u, a), nat_mul(a, u), nat_mul_comm(u, a)),
                    nat_mul_assoc(a, u, c))))))
          div_sub_eq(a, nat_mul(a, nat_mul(u, c)), c,
            B.ExIntro{nat_mul(u, c), {==}},
            div_rew_r(a, nat_mul(v, nat_mul(b, c)), Nat.add(nat_mul(a, nat_mul(u, c)), c), h1, div_mul_l(a, v, nat_mul(b, c), hdiv)))

def coprime_no_proper_multiple(+a: Nat, +b: Nat, +p: Nat, +q: Nat,
  hcop: IsBezoutCoprime(a, b), hp_pos: NatLe(1n, p), hp_lt: NatLt(p, a),
  heq: {nat_mul(p, b) == nat_mul(q, a) : Nat}) -> Empty:
  +hdiv_bp = {B.ExIntro{q, Equal.trans(Nat, nat_mul(a, q), nat_mul(q, a), nat_mul(b, p),
    nat_mul_comm(a, q),
    Equal.trans(Nat, nat_mul(q, a), nat_mul(p, b), nat_mul(b, p),
      Equal.sym(Nat, nat_mul(p, b), nat_mul(q, a), heq), nat_mul_comm(p, b)))} : Divides(a, nat_mul(b, p))}
  nat_lt_not_le(p, a, hp_lt, div_le(a, p, hp_pos, coprime_divides_mul(a, b, p, hcop, hdiv_bp)))

# ----------------------------------------------------------------------------
# 4. Copyable (`Data`) Decidable Primality & Prime Euclid's Lemma
# ----------------------------------------------------------------------------

def bool_and(a: Bool, b: Bool) -> Bool:
  match a:
    case True{}: b
    case False{}: False{}

def bool_and_left(+a: Bool, +b: Bool, h: {bool_and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a h:
    case True{} _: {==}
    case False{} hf: hf

def bool_and_right(+a: Bool, +b: Bool, h: {bool_and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a h:
    case True{} hb: hb
    case False{} hf: B.Empty.elim({b == True{} : Bool}, bool_false_ne_true(hf))

def bool_not_true_imp_false(+b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b h:
    case True{} hf: B.Empty.elim({True{} == False{} : Bool}, bool_false_ne_true(hf))
    case False{} _: {==}

# Checks that NO d in [2+k0, 2+k0+rem) divides n!
def has_no_div_range(+rem: Nat, +k0: Nat, +n: Nat) -> Bool:
  match rem:
    case 0n: True{}
    case 1n+r1: bool_and(Bool.not(div_bool(1n+k0, n)), has_no_div_range(r1, 1n+k0, n))

def is_prime_bool(+n: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n: False{}
    case 2n+n2: has_no_div_range(n2, 0n, 2n+n2)

def IsPrime(p: Nat) -> Data:
  {is_prime_bool(p) == True{} : Bool}

def prime_ge2(+p: Nat, +hp: IsPrime(p)) -> NatLe(2n, p):
  match p hp:
    case 0n hf: B.Empty.elim(NatLe(2n, 0n), bool_false_ne_true(hf))
    case 1n hf: B.Empty.elim(NatLe(2n, 1n), bool_false_ne_true(hf))
    case 2n+p2 _: B.ExIntro{p2, {==}}

# Soundness of `has_no_div_range`: if True, no d in [2+k0, 2+k0+rem) divides n!
def has_no_div_range_sound(+rem: Nat, +k0: Nat, +n: Nat, +d: Nat,
  hr: {has_no_div_range(rem, k0, n) == True{} : Bool},
  hlo: NatLe(2n+k0, d), hhi: NatLt(d, Nat.add(2n+k0, rem)), hdiv: Divides(d, n)) -> Empty:
  match rem hr hlo hhi:
    case 0n _ hlo0 hhi0:
      +hle = {B.ExIntro{0n, Equal.trans(Nat, Nat.add(Nat.add(2n+k0, 0n), 0n), Nat.add(2n+k0, 0n), 2n+k0,
        nat_add_zero_r(Nat.add(2n+k0, 0n)), nat_add_zero_r(2n+k0))} : NatLe(Nat.add(2n+k0, 0n), 2n+k0)}
      nat_lt_not_le(d, Nat.add(2n+k0, 0n), hhi0, nat_le_trans(Nat.add(2n+k0, 0n), 2n+k0, d, hle, hlo0))
    case 1n+r1 +hr1 B.ExIntro{+step, hstep} hhi1:
      match step hstep:
        case 0n h0:
          +hf_cur = bool_not_true_imp_false(div_bool(1n+k0, n),
            bool_and_left(Bool.not(div_bool(1n+k0, n)), has_no_div_range(r1, 1n+k0, n), hr1))
          +heq = Equal.trans(Nat, d, Nat.add(2n+k0, 0n), 2n+k0,
            Equal.sym(Nat, Nat.add(2n+k0, 0n), d, h0), nat_add_zero_r(2n+k0))
          div_bool_false_not_div(1n+k0, n, hf_cur, div_rew_l(d, 2n+k0, n, heq, hdiv))
        case 1n+s1 hs1:
          +hr_rest = bool_and_right(Bool.not(div_bool(1n+k0, n)), has_no_div_range(r1, 1n+k0, n), hr1)
          +hlo2 = {B.ExIntro{s1, Equal.trans(Nat, Nat.add(3n+k0, s1), Nat.add(2n+k0, 1n+s1), d,
            Equal.sym(Nat, Nat.add(2n+k0, 1n+s1), 1n+Nat.add(2n+k0, s1), nat_add_succ_r(2n+k0, s1)), hs1)} : NatLe(3n+k0, d)}
          +hhi2 = nat_lt_rew_r(d, Nat.add(2n+k0, 1n+r1), Nat.add(3n+k0, r1), nat_add_succ_r(2n+k0, r1), hhi1)
          has_no_div_range_sound(r1, 1n+k0, n, d, hr_rest, hlo2, hhi2, hdiv)

# Completeness of `has_no_div_range`: if no d in [2+k0, 2+k0+rem) divides n, it returns True!
def no_div_in_range(k0: Nat, rem: Nat, n: Nat) -> Type:
  @+d: Nat -> NatLe(2n+k0, d) -> NatLt(d, Nat.add(2n+k0, rem)) -> B.Not(Divides(d, n))

def has_no_div_range_complete.step(+r1: Nat, +k0: Nat, +n: Nat,
  rec: no_div_in_range(1n+k0, r1, n) -> {has_no_div_range(r1, 1n+k0, n) == True{} : Bool},
  b: Bool, hb: {div_bool(1n+k0, n) == b : Bool},
  hnone: no_div_in_range(k0, 1n+r1, n)) ->
  {bool_and(Bool.not(div_bool(1n+k0, n)), has_no_div_range(r1, 1n+k0, n)) == True{} : Bool}:
  match b hb:
    case True{} ht:
      +hdiv = div_bool_sound(1n+k0, n, ht)
      +hlt = {B.ExIntro{r1, Equal.sym(Nat, Nat.add(2n+k0, 1n+r1), 1n+Nat.add(2n+k0, r1), nat_add_succ_r(2n+k0, r1))} : NatLt(2n+k0, Nat.add(2n+k0, 1n+r1))}
      B.Empty.elim({bool_and(Bool.not(div_bool(1n+k0, n)), has_no_div_range(r1, 1n+k0, n)) == True{} : Bool},
        hnone(2n+k0, nat_le_refl(2n+k0), hlt, hdiv))
    case False{} hf:
      +hsub = rec(
        d => hlo => hhi => hdiv =>
          hnone(d, nat_le_trans(2n+k0, 3n+k0, d,
            B.ExIntro{1n, Equal.trans(Nat, Nat.add(2n+k0, 1n), 1n+Nat.add(2n+k0, 0n), 3n+k0,
              nat_add_succ_r(2n+k0, 0n), Equal.cong(Nat, Nat, t => 1n+t, Nat.add(2n+k0, 0n), 2n+k0, nat_add_zero_r(2n+k0)))}, hlo),
            nat_lt_rew_r(d, Nat.add(3n+k0, r1), Nat.add(2n+k0, 1n+r1),
              Equal.sym(Nat, Nat.add(2n+k0, 1n+r1), 1n+Nat.add(2n+k0, r1), nat_add_succ_r(2n+k0, r1)), hhi),
            hdiv))
      Equal.trans(Bool, bool_and(Bool.not(div_bool(1n+k0, n)), has_no_div_range(r1, 1n+k0, n)),
        bool_and(Bool.not(False{}), True{}), True{},
        Equal.trans(Bool, bool_and(Bool.not(div_bool(1n+k0, n)), has_no_div_range(r1, 1n+k0, n)),
          bool_and(Bool.not(False{}), has_no_div_range(r1, 1n+k0, n)), bool_and(Bool.not(False{}), True{}),
          Equal.cong(Bool, Bool, t => bool_and(Bool.not(t), has_no_div_range(r1, 1n+k0, n)), div_bool(1n+k0, n), False{}, hf),
          Equal.cong(Bool, Bool, t => bool_and(Bool.not(False{}), t), has_no_div_range(r1, 1n+k0, n), True{}, hsub)),
        {==})

def has_no_div_range_complete(+rem: Nat, +k0: Nat, +n: Nat,
  hnone: no_div_in_range(k0, rem, n)) -> {has_no_div_range(rem, k0, n) == True{} : Bool}:
  match rem hnone:
    case 0n _: {==}
    case 1n+r1 hnone1: has_no_div_range_complete.step(r1, k0, n, h => has_no_div_range_complete(r1, 1n+k0, n, h), div_bool(1n+k0, n), {==}, hnone1)

def prime_divisors.cmp(+p2: Nat, +hp: IsPrime(2n+p2), +d2: Nat, hd: Divides(2n+d2, 2n+p2),
  cmp: B.POr<&2, &2, {2n+d2 == 2n+p2 : Nat}, B.POr<&2, &2, NatLt(2n+d2, 2n+p2), NatLt(2n+p2, 2n+d2)>>) ->
  B.POr<&2, &2, {2n+d2 == 1n : Nat}, {2n+d2 == 2n+p2 : Nat}>:
  match cmp:
    case B.OrL{heq}: B.OrR{heq}
    case B.OrR{B.OrL{hlt}}:
      B.Empty.elim(B.POr<&2, &2, {2n+d2 == 1n : Nat}, {2n+d2 == 2n+p2 : Nat}>,
        has_no_div_range_sound(p2, 0n, 2n+p2, 2n+d2, hp, B.ExIntro{d2, {==}}, hlt, hd))
    case B.OrR{B.OrR{hgt}}:
      B.Empty.elim(B.POr<&2, &2, {2n+d2 == 1n : Nat}, {2n+d2 == 2n+p2 : Nat}>,
        nat_lt_not_le(2n+p2, 2n+d2, hgt, div_le(2n+d2, 2n+p2, B.ExIntro{1n+p2, {==}}, hd)))

def prime_divisors(+p: Nat, +hp: IsPrime(p), +d: Nat, hd: Divides(d, p)) ->
  B.POr<&2, &2, {d == 1n : Nat}, {d == p : Nat}>:
  match p hp d hd:
    case 0n hf _ _: B.Empty.elim(B.POr<&2, &2, {d == 1n : Nat}, {d == 0n : Nat}>, bool_false_ne_true(hf))
    case 1n hf _ _: B.Empty.elim(B.POr<&2, &2, {d == 1n : Nat}, {d == 1n : Nat}>, bool_false_ne_true(hf))
    case 2n+p2 hp2 0n B.ExIntro{_, h0}:
      B.Empty.elim(B.POr<&2, &2, {0n == 1n : Nat}, {0n == 2n+p2 : Nat}>, nat_zero_ne_succ(1n+p2, h0))
    case 2n+p2 _ 1n _: B.OrL{{==}}
    case 2n+p2 hp2 2n+d2 hd2: prime_divisors.cmp(p2, hp2, d2, hd2, nat_trichotomy(2n+d2, 2n+p2))

def bezout_rew_g(+p: Nat, +a: Nat, +u: Nat, +v: Nat, +g: Nat, hg1: {g == 1n : Nat},
  hbez: B.POr<&2, &2, {nat_mul(u, p) == Nat.add(g, nat_mul(v, a)) : Nat},
                      {nat_mul(v, a) == Nat.add(g, nat_mul(u, p)) : Nat}>) ->
  B.POr<&2, &2, {nat_mul(u, p) == 1n+nat_mul(v, a) : Nat},
                {nat_mul(v, a) == 1n+nat_mul(u, p) : Nat}>:
  %hg1 : B.POr<&2, &2, {nat_mul(u, p) == Nat.add(_, nat_mul(v, a)) : Nat}, {nat_mul(v, a) == Nat.add(_, nat_mul(u, p)) : Nat}>
  hbez

def prime_divides_or_coprime.step(+p: Nat, +a: Nat, +g: Nat, +ka: Nat, +u: Nat, +v: Nat,
  hka: {nat_mul(g, ka) == a : Nat},
  hbez: B.POr<&2, &2, {nat_mul(u, p) == Nat.add(g, nat_mul(v, a)) : Nat},
                      {nat_mul(v, a) == Nat.add(g, nat_mul(u, p)) : Nat}>,
  hgp: B.POr<&2, &2, {g == 1n : Nat}, {g == p : Nat}>) ->
  B.POr<&2, &2, Divides(p, a), IsBezoutCoprime(p, a)>:
  match hgp:
    case B.OrL{hg1}:
      B.OrR{B.ExIntro{u, B.ExIntro{v, bezout_rew_g(p, a, u, v, g, hg1, hbez)}}}
    case B.OrR{hg_eq_p}:
      B.OrL{div_rew_l(g, p, a, hg_eq_p, B.ExIntro{ka, hka})}

def prime_divides_or_coprime.go(+p: Nat, +hp: IsPrime(p), +a: Nat, bg: BezoutGcd<p, a>) ->
  B.POr<&2, &2, Divides(p, a), IsBezoutCoprime(p, a)>:
  match bg:
    case BG{+g, +kp, +ka, hkp, hka, +u, +v, hbez}:
      prime_divides_or_coprime.step(p, a, g, ka, u, v, hka, hbez, prime_divisors(p, hp, g, B.ExIntro{kp, hkp}))

def prime_divides_or_coprime(+p: Nat, +hp: IsPrime(p), +a: Nat) ->
  B.POr<&2, &2, Divides(p, a), IsBezoutCoprime(p, a)>:
  prime_divides_or_coprime.go(p, hp, a, gcd_bezout(p, a))

# Prime Euclid's Lemma: if p is prime and p | a * b, then p | a or p | b!
def prime_divides_mul.go(+p: Nat, +a: Nat, +b: Nat, hdiv: Divides(p, nat_mul(a, b)),
  d: B.POr<&2, &2, Divides(p, a), IsBezoutCoprime(p, a)>) ->
  B.POr<&2, &2, Divides(p, a), Divides(p, b)>:
  match d:
    case B.OrL{ha}: B.OrL{ha}
    case B.OrR{hcop}: B.OrR{coprime_divides_mul(p, a, b, hcop, hdiv)}

def prime_divides_mul(+p: Nat, +hp: IsPrime(p), +a: Nat, +b: Nat, hdiv: Divides(p, nat_mul(a, b))) ->
  B.POr<&2, &2, Divides(p, a), Divides(p, b)>:
  prime_divides_mul.go(p, a, b, hdiv, prime_divides_or_coprime(p, hp, a))

def prime_divides_prime_eq.go(+p: Nat, +q: Nat, hge2: NatLe(2n, p),
  h: B.POr<&2, &2, {p == 1n : Nat}, {p == q : Nat}>) -> {p == q : Nat}:
  match hge2 h:
    case B.ExIntro{+d, hd} B.OrL{hp1}:
      B.Empty.elim({p == q : Nat},
        nat_succ_ne_zero(d, nat_succ_inj(1n+d, 0n, Equal.trans(Nat, 2n+d, p, 1n, hd, hp1))))
    case _ B.OrR{hpq}: hpq

def prime_divides_prime_eq(+p: Nat, +q: Nat, +hp: IsPrime(p), +hq: IsPrime(q), hdiv: Divides(p, q)) -> {p == q : Nat}:
  prime_divides_prime_eq.go(p, q, prime_ge2(p, hp), prime_divisors(q, hq, p, hdiv))

# ----------------------------------------------------------------------------
# 5. Full Constructive Fundamental Theorem of Arithmetic for `Nat`
# ----------------------------------------------------------------------------

def list_prod(ps: List<&2, Nat>) -> Nat:
  match ps:
    case Nil{}: 1n
    case Con{+p, rest}: nat_mul(p, list_prod(rest))

def AllPrimes(ps: List<&2, Nat>) -> Data:
  match ps:
    case Nil{}: Unit
    case Con{+p, rest}: B.PAnd<&2, &2, IsPrime(p), AllPrimes(rest)>

def SortedLe(lo: Nat, ps: List<&2, Nat>) -> Data:
  match ps:
    case Nil{}: Unit
    case Con{+p, rest}: B.PAnd<&2, &2, NatLe(lo, p), SortedLe(p, rest)>

def prime_not_one(+p: Nat, hge2: NatLe(2n, p), hp1: {p == 1n : Nat}) -> Empty:
  match hge2:
    case B.ExIntro{+d, hd}:
      nat_succ_ne_zero(d, nat_succ_inj(1n+d, 0n, Equal.trans(Nat, 2n+d, p, 1n, hd, hp1)))

def prime_divides_sorted_primes_ge.step(+p: Nat, +lo: Nat, +q: Nat, +qt: List<&2, Nat>,
  +hp: IsPrime(p), +hq: IsPrime(q), +hlo_q: NatLe(lo, q),
  rec: Divides(p, list_prod(qt)) -> NatLe(q, p),
  split: B.POr<&2, &2, Divides(p, q), Divides(p, list_prod(qt))>) -> NatLe(lo, p):
  match split:
    case B.OrL{hp_q}:
      +heq = prime_divides_prime_eq(p, q, hp, hq, hp_q)
      %Equal.sym(Nat, p, q, heq) : NatLe(lo, _)
      hlo_q
    case B.OrR{hp_t}:
      nat_le_trans(lo, q, p, hlo_q, rec(hp_t))

def prime_divides_sorted_primes_ge(+qs: List<&2, Nat>, +p: Nat, +lo: Nat,
  +hp: IsPrime(p), +hall: AllPrimes(qs), +hsort: SortedLe(lo, qs), hdiv: Divides(p, list_prod(qs))) -> NatLe(lo, p):
  match qs hall hsort hdiv:
    case Nil{} _ _ h1:
      B.Empty.elim(NatLe(lo, p), prime_not_one(p, prime_ge2(p, hp), div_one_eq_one(p, h1)))
    case Con{+q, +qt} B.AndIntro{+hq, +hqt} B.AndIntro{+hlo_q, +hsort_t} hdiv_c:
      prime_divides_sorted_primes_ge.step(p, lo, q, qt, hp, hq, hlo_q,
        hd => prime_divides_sorted_primes_ge(qt, p, q, hp, hqt, hsort_t, hd),
        prime_divides_mul(p, hp, q, list_prod(qt), hdiv_c))

def nat_mul_cancel_ge2(+p: Nat, +a: Nat, +b: Nat, hge2: NatLe(2n, p), h: {nat_mul(p, a) == nat_mul(p, b) : Nat}) -> {a == b : Nat}:
  match hge2:
    case B.ExIntro{+dp, +hdp}:
      nat_mul_cancel_l(1n+dp, a, b,
        Equal.trans(Nat, nat_mul(2n+dp, a), nat_mul(p, a), nat_mul(2n+dp, b),
          Equal.cong(Nat, Nat, t => nat_mul(t, a), 2n+dp, p, hdp),
          Equal.trans(Nat, nat_mul(p, a), nat_mul(p, b), nat_mul(2n+dp, b),
            h, Equal.cong(Nat, Nat, t => nat_mul(t, b), p, 2n+dp, Equal.sym(Nat, 2n+dp, p, hdp)))))

def sorted_le_rew(+a: Nat, +b: Nat, +ps: List<&2, Nat>, h: {a == b : Nat}, hs: SortedLe(b, ps)) -> SortedLe(a, ps):
  %Equal.sym(Nat, a, b, h) : SortedLe(_, ps)
  hs

# UNIQUENESS OF FUNDAMENTAL THEOREM OF ARITHMETIC:
# Any two sorted prime lists with the same product are IDENTICALLY EQUAL!
def sorted_prime_factorization_unique(+ps: List<&2, Nat>, +qs: List<&2, Nat>, +lo: Nat,
  +hps: AllPrimes(ps), +hqs: AllPrimes(qs),
  +sps: SortedLe(lo, ps), +sqs: SortedLe(lo, qs),
  heq: {list_prod(ps) == list_prod(qs) : Nat}) -> {ps == qs : List<&2, Nat>}:
  match ps qs hps hqs sps sqs heq:
    case Nil{} Nil{} _ _ _ _ _: {==}
    case Nil{} Con{+q, +qt} _ B.AndIntro{+hq, _} _ _ h1:
      B.Empty.elim({Nil{} == Con{q, qt} : List<&2, Nat>},
        prime_not_one(q, prime_ge2(q, hq),
          div_one_eq_one(q, B.ExIntro{list_prod(qt), Equal.sym(Nat, 1n, nat_mul(q, list_prod(qt)), h1)})))
    case Con{+p, +pt} Nil{} B.AndIntro{+hp, _} _ _ _ h1:
      B.Empty.elim({Con{p, pt} == Nil{} : List<&2, Nat>},
        prime_not_one(p, prime_ge2(p, hp), div_one_eq_one(p, B.ExIntro{list_prod(pt), h1})))
    case Con{+p, +pt} Con{+q, +qt} B.AndIntro{+hp, +hpt} B.AndIntro{+hq, +hqt} B.AndIntro{_, +spt} B.AndIntro{_, +sqt} +hprod:
      +hp_div_qs = {B.ExIntro{list_prod(pt), hprod} : Divides(p, list_prod(Con{q, qt}))}
      +hq_div_ps = {B.ExIntro{list_prod(qt), Equal.sym(Nat, nat_mul(p, list_prod(pt)), nat_mul(q, list_prod(qt)), hprod)} : Divides(q, list_prod(Con{p, pt}))}
      +hq_le_p = prime_divides_sorted_primes_ge(Con{q, qt}, p, q, hp, B.AndIntro{hq, hqt}, B.AndIntro{nat_le_refl(q), sqt}, hp_div_qs)
      +hp_le_q = prime_divides_sorted_primes_ge(Con{p, pt}, q, p, hq, B.AndIntro{hp, hpt}, B.AndIntro{nat_le_refl(p), spt}, hq_div_ps)
      +hpq = nat_le_antisym(p, q, hp_le_q, hq_le_p)
      +hprod_same = Equal.trans(Nat, nat_mul(p, list_prod(pt)), nat_mul(q, list_prod(qt)), nat_mul(p, list_prod(qt)),
        hprod, Equal.cong(Nat, Nat, t => nat_mul(t, list_prod(qt)), q, p, Equal.sym(Nat, p, q, hpq)))
      +hpt_eq_qt_prod = nat_mul_cancel_ge2(p, list_prod(pt), list_prod(qt), prime_ge2(p, hp), hprod_same)
      +htail = sorted_prime_factorization_unique(pt, qt, p, hpt, hqt, spt, sorted_le_rew(p, q, qt, hpq, sqt), hpt_eq_qt_prod)
      Equal.trans(List<&2, Nat>, Con{p, pt}, Con{q, pt}, Con{q, qt},
        Equal.cong(Nat, List<&2, Nat>, t => Con{t, pt}, p, q, hpq),
        Equal.cong(List<&2, Nat>, List<&2, Nat>, ts => Con{q, ts}, pt, qt, htail))

# EXISTENCE OF FUNDAMENTAL THEOREM OF ARITHMETIC:
# Sorted insertion into a prime list!
def insert_sorted.cmp(+x: Nat, +p: Nat, +rest: List<&2, Nat>, +ins_rest: List<&2, Nat>,
  cmp: B.POr<&2, &2, NatLe(x, p), NatLe(p, x)>) -> List<&2, Nat>:
  match cmp:
    case B.OrL{_}: Con{x, Con{p, rest}}
    case B.OrR{_}: Con{p, ins_rest}

def insert_sorted(+x: Nat, +ps: List<&2, Nat>) -> List<&2, Nat>:
  match ps:
    case Nil{}: Con{x, Nil{}}
    case Con{+p, +rest}: insert_sorted.cmp(x, p, rest, insert_sorted(x, rest), nat_le_total(x, p))

def insert_sorted_prod.cmp(+x: Nat, +p: Nat, +rest: List<&2, Nat>, +ins_rest: List<&2, Nat>,
  rec: {list_prod(ins_rest) == nat_mul(x, list_prod(rest)) : Nat},
  cmp: B.POr<&2, &2, NatLe(x, p), NatLe(p, x)>) ->
  {list_prod(insert_sorted.cmp(x, p, rest, ins_rest, cmp)) == nat_mul(x, nat_mul(p, list_prod(rest))) : Nat}:
  match cmp:
    case B.OrL{_}: {==}
    case B.OrR{_}:
      Equal.trans(Nat, nat_mul(p, list_prod(ins_rest)), nat_mul(p, nat_mul(x, list_prod(rest))),
        nat_mul(x, nat_mul(p, list_prod(rest))),
        Equal.cong(Nat, Nat, t => nat_mul(p, t), list_prod(ins_rest), nat_mul(x, list_prod(rest)), rec),
        Equal.trans(Nat, nat_mul(p, nat_mul(x, list_prod(rest))), nat_mul(nat_mul(p, x), list_prod(rest)),
          nat_mul(x, nat_mul(p, list_prod(rest))),
          Equal.sym(Nat, nat_mul(nat_mul(p, x), list_prod(rest)), nat_mul(p, nat_mul(x, list_prod(rest))), nat_mul_assoc(p, x, list_prod(rest))),
          Equal.trans(Nat, nat_mul(nat_mul(p, x), list_prod(rest)), nat_mul(nat_mul(x, p), list_prod(rest)),
            nat_mul(x, nat_mul(p, list_prod(rest))),
            Equal.cong(Nat, Nat, t => nat_mul(t, list_prod(rest)), nat_mul(p, x), nat_mul(x, p), nat_mul_comm(p, x)),
            nat_mul_assoc(x, p, list_prod(rest)))))

def insert_sorted_prod(+x: Nat, +ps: List<&2, Nat>) -> {list_prod(insert_sorted(x, ps)) == nat_mul(x, list_prod(ps)) : Nat}:
  match ps:
    case Nil{}: {==}
    case Con{+p, +rest}: insert_sorted_prod.cmp(x, p, rest, insert_sorted(x, rest), insert_sorted_prod(x, rest), nat_le_total(x, p))

def insert_sorted_primes.cmp(+x: Nat, +p: Nat, +rest: List<&2, Nat>, +ins_rest: List<&2, Nat>,
  +hx: IsPrime(x), +hp: IsPrime(p), +hrest: AllPrimes(rest), +hins: AllPrimes(ins_rest),
  cmp: B.POr<&2, &2, NatLe(x, p), NatLe(p, x)>) -> AllPrimes(insert_sorted.cmp(x, p, rest, ins_rest, cmp)):
  match cmp:
    case B.OrL{_}: B.AndIntro{hx, B.AndIntro{hp, hrest}}
    case B.OrR{_}: B.AndIntro{hp, hins}

def insert_sorted_primes(+x: Nat, +ps: List<&2, Nat>, +hx: IsPrime(x), +hps: AllPrimes(ps)) -> AllPrimes(insert_sorted(x, ps)):
  match ps hps:
    case Nil{} _: B.AndIntro{hx, Unit{}}
    case Con{+p, +rest} B.AndIntro{+hp, +hrest}:
      insert_sorted_primes.cmp(x, p, rest, insert_sorted(x, rest), hx, hp, hrest, insert_sorted_primes(x, rest, hx, hrest), nat_le_total(x, p))

def insert_sorted_sorted.cmp(+lo: Nat, +x: Nat, +p: Nat, +rest: List<&2, Nat>, +ins_rest: List<&2, Nat>,
  +hlo_x: NatLe(lo, x), +hlo_p: NatLe(lo, p), +hrest: SortedLe(p, rest),
  rec: NatLe(p, x) -> SortedLe(p, ins_rest),
  cmp: B.POr<&2, &2, NatLe(x, p), NatLe(p, x)>) -> SortedLe(lo, insert_sorted.cmp(x, p, rest, ins_rest, cmp)):
  match cmp:
    case B.OrL{hxp}: B.AndIntro{hlo_x, B.AndIntro{hxp, hrest}}
    case B.OrR{hpx}: B.AndIntro{hlo_p, rec(hpx)}

def insert_sorted_sorted(+ps: List<&2, Nat>, +lo: Nat, +x: Nat,
  +hlo_x: NatLe(lo, x), +hs: SortedLe(lo, ps)) -> SortedLe(lo, insert_sorted(x, ps)):
  match ps hs:
    case Nil{} _: B.AndIntro{hlo_x, Unit{}}
    case Con{+p, +rest} B.AndIntro{+hlo_p, +hrest}:
      insert_sorted_sorted.cmp(lo, x, p, rest, insert_sorted(x, rest), hlo_x, hlo_p, hrest,
        hpx => insert_sorted_sorted(rest, p, x, hpx, hrest), nat_le_total(x, p))

# Smallest divisor >= 2 of n >= 2 is prime!
type PrimeDivisor<-n: Nat> is Data:
  PDiv{p: Nat, q: Nat, hp: IsPrime(p), hq_lt: NatLt(q, n), heq: {nat_mul(p, q) == n : Nat}}

def find_prime_divisor.q_lt(+n: Nat, +p: Nat, +q: Nat, hp2: NatLe(2n, p), heq: {nat_mul(p, q) == n : Nat}, hn2: NatLe(2n, n)) -> NatLt(q, n):
  match q hp2 heq hn2:
    case 0n _ h0 B.ExIntro{+dn, hdn}:
      B.Empty.elim(NatLt(0n, n),
        nat_succ_ne_zero(1n+dn, Equal.trans(Nat, 2n+dn, n, 0n, hdn,
          Equal.trans(Nat, n, nat_mul(p, 0n), 0n, Equal.sym(Nat, nat_mul(p, 0n), n, h0), nat_mul_zero_r(p)))))
    case 1n+q1 B.ExIntro{+dp, hdp} h1 _:
      +heq2 = Equal.trans(Nat, Nat.add(1n+q1, Nat.add(1n+q1, nat_mul(dp, 1n+q1))), nat_mul(2n+dp, 1n+q1), n,
        {==},
        Equal.trans(Nat, nat_mul(2n+dp, 1n+q1), nat_mul(p, 1n+q1), n,
          Equal.cong(Nat, Nat, t => nat_mul(t, 1n+q1), 2n+dp, p, hdp), h1))
      B.ExIntro{Nat.add(q1, nat_mul(dp, 1n+q1)),
        Equal.trans(Nat, 1n+Nat.add(1n+q1, Nat.add(q1, nat_mul(dp, 1n+q1))),
          Nat.add(1n+q1, 1n+Nat.add(q1, nat_mul(dp, 1n+q1))), n,
          Equal.sym(Nat, Nat.add(1n+q1, 1n+Nat.add(q1, nat_mul(dp, 1n+q1))),
            1n+Nat.add(1n+q1, Nat.add(q1, nat_mul(dp, 1n+q1))),
            nat_add_succ_r(1n+q1, Nat.add(q1, nat_mul(dp, 1n+q1)))),
          heq2)}

def find_prime_divisor.extend(+k0: Nat, +n: Nat, +d: Nat,
  hmin: no_div_in_range(0n, k0, n), hndiv: B.Not(Divides(2n+k0, n)),
  hd2: NatLe(2n, d), hlt: NatLt(d, 3n+k0), hdiv: Divides(d, n)) -> Empty:
  match hlt:
    case B.ExIntro{+gap, hgap}:
      match gap hgap:
        case 0n h0:
          +hdk = Equal.trans(Nat, d, Nat.add(d, 0n), 2n+k0,
            Equal.sym(Nat, Nat.add(d, 0n), d, nat_add_zero_r(d)),
            nat_succ_inj(Nat.add(d, 0n), 2n+k0, h0))
          hndiv(div_rew_l(d, 2n+k0, n, hdk, hdiv))
        case 1n+g1 h1g:
          hmin(d, hd2,
            B.ExIntro{g1, nat_succ_inj(1n+Nat.add(d, g1), 2n+k0,
              Equal.trans(Nat, 2n+Nat.add(d, g1), 1n+Nat.add(d, 1n+g1), 3n+k0,
                Equal.cong(Nat, Nat, t => 1n+t, 1n+Nat.add(d, g1), Nat.add(d, 1n+g1),
                  Equal.sym(Nat, Nat.add(d, 1n+g1), 1n+Nat.add(d, g1), nat_add_succ_r(d, g1))), h1g))},
            hdiv)

def find_prime_divisor.step0(+k0: Nat, +n: Nat,
  h0: {Nat.add(2n+k0, 0n) == n : Nat},
  hmin: no_div_in_range(0n, k0, n),
  dec: B.POr<&2, &0, Divides(2n+k0, n), B.Not(Divides(2n+k0, n))>) -> PrimeDivisor<n>:
  match dec:
    case B.OrL{B.ExIntro{+q, +hq}}:
      +hn2 = {B.ExIntro{k0, Equal.trans(Nat, 2n+k0, Nat.add(2n+k0, 0n), n, Equal.sym(Nat, Nat.add(2n+k0, 0n), 2n+k0, nat_add_zero_r(2n+k0)), h0)} : NatLe(2n, n)}
      +hp = has_no_div_range_complete(k0, 0n, 2n+k0,
        d => hd2 => hlt => hdk => hmin(d, hd2, hlt, div_trans(d, 2n+k0, n, hdk, B.ExIntro{q, hq})))
      PDiv{2n+k0, q, hp, find_prime_divisor.q_lt(n, 2n+k0, q, B.ExIntro{k0, {==}}, hq, hn2), hq}
    case B.OrR{hndiv}:
      +hnk = Equal.trans(Nat, 2n+k0, Nat.add(2n+k0, 0n), n, Equal.sym(Nat, Nat.add(2n+k0, 0n), 2n+k0, nat_add_zero_r(2n+k0)), h0)
      B.Empty.elim(PrimeDivisor<n>, hndiv(B.ExIntro{1n, Equal.trans(Nat, nat_mul(2n+k0, 1n), 2n+k0, n, nat_mul_one_r(2n+k0), hnk)}))

def find_prime_divisor.stepS(+r1: Nat, +k0: Nat, +n: Nat,
  rec: {Nat.add(3n+k0, r1) == n : Nat} -> no_div_in_range(0n, 1n+k0, n) -> PrimeDivisor<n>,
  h1: {Nat.add(2n+k0, 1n+r1) == n : Nat},
  hmin: no_div_in_range(0n, k0, n),
  dec: B.POr<&2, &0, Divides(2n+k0, n), B.Not(Divides(2n+k0, n))>) -> PrimeDivisor<n>:
  match dec:
    case B.OrL{B.ExIntro{+q, +hq}}:
      +hn2 = {B.ExIntro{Nat.add(k0, 1n+r1), h1} : NatLe(2n, n)}
      +hp = has_no_div_range_complete(k0, 0n, 2n+k0,
        d => hd2 => hlt => hdk => hmin(d, hd2, hlt, div_trans(d, 2n+k0, n, hdk, B.ExIntro{q, hq})))
      PDiv{2n+k0, q, hp, find_prime_divisor.q_lt(n, 2n+k0, q, B.ExIntro{k0, {==}}, hq, hn2), hq}
    case B.OrR{hndiv}:
      +hsum2 = Equal.trans(Nat, Nat.add(3n+k0, r1), Nat.add(2n+k0, 1n+r1), n,
        Equal.sym(Nat, Nat.add(2n+k0, 1n+r1), 1n+Nat.add(2n+k0, r1), nat_add_succ_r(2n+k0, r1)), h1)
      rec(hsum2,
        d => hd2 => hlt => hdiv => find_prime_divisor.extend(k0, n, d, hmin, hndiv, hd2, hlt, hdiv))

def find_prime_divisor.search(+rem: Nat, +k0: Nat, +n: Nat,
  hsum: {Nat.add(2n+k0, rem) == n : Nat},
  hmin: no_div_in_range(0n, k0, n)) -> PrimeDivisor<n>:
  match rem hsum:
    case 0n h0:
      find_prime_divisor.step0(k0, n, h0, hmin, div_dec(1n+k0, n))
    case 1n+r1 h1:
      find_prime_divisor.stepS(r1, k0, n,
        hs => hm => find_prime_divisor.search(r1, 1n+k0, n, hs, hm),
        h1, hmin, div_dec(1n+k0, n))

def find_prime_divisor(+n2: Nat) -> PrimeDivisor<2n+n2>:
  find_prime_divisor.search(n2, 0n, 2n+n2, {==},
    d => hd2 => hlt => _ => nat_lt_not_le(d, 2n, hlt, hd2))

type PrimeFactorization<-n: Nat> is Data:
  PFact{ps: List<&2, Nat>, hprimes: AllPrimes(ps), hsorted: SortedLe(2n, ps), hprod: {list_prod(ps) == n : Nat}}

def nat_factorize.q_pos(+n2: Nat, +p: Nat, +q: Nat, hpq: {nat_mul(p, q) == 2n+n2 : Nat}) -> NatLe(1n, q):
  match q hpq:
    case 0n h0:
      B.Empty.elim(NatLe(1n, 0n),
        nat_succ_ne_zero(1n+n2, Equal.trans(Nat, 2n+n2, nat_mul(p, 0n), 0n,
          Equal.sym(Nat, nat_mul(p, 0n), 2n+n2, h0), nat_mul_zero_r(p))))
    case 1n+q1 _: B.ExIntro{q1, {==}}

def nat_factorize.q_le(+n2: Nat, +f1: Nat, +q: Nat, hq_lt: NatLt(q, 2n+n2), hle_f: NatLe(2n+n2, 1n+f1)) -> NatLe(q, f1):
  match hq_lt hle_f:
    case B.ExIntro{+dq, hdq} B.ExIntro{+df, hdf}:
      +h1 = Equal.trans(Nat, 1n+Nat.add(q, Nat.add(dq, df)), Nat.add(1n+Nat.add(q, dq), df), 1n+f1,
        Equal.cong(Nat, Nat, t => 1n+t, Nat.add(q, Nat.add(dq, df)), Nat.add(Nat.add(q, dq), df),
          Equal.sym(Nat, Nat.add(Nat.add(q, dq), df), Nat.add(q, Nat.add(dq, df)), nat_add_assoc(q, dq, df))),
        Equal.trans(Nat, Nat.add(1n+Nat.add(q, dq), df), Nat.add(2n+n2, df), 1n+f1,
          Equal.cong(Nat, Nat, t => Nat.add(t, df), 1n+Nat.add(q, dq), 2n+n2, hdq), hdf))
      B.ExIntro{Nat.add(dq, df), nat_succ_inj(Nat.add(q, Nat.add(dq, df)), f1, h1)}

def nat_factorize.cons(+n2: Nat, +p: Nat, +q: Nat, +hp: IsPrime(p), hpq: {nat_mul(p, q) == 2n+n2 : Nat},
  pf: PrimeFactorization<q>) -> PrimeFactorization<2n+n2>:
  match pf:
    case PFact{+qs, +hqs, +hsq, hprod_q}:
      PFact{
        insert_sorted(p, qs),
        insert_sorted_primes(p, qs, hp, hqs),
        insert_sorted_sorted(qs, 2n, p, prime_ge2(p, hp), hsq),
        Equal.trans(Nat, list_prod(insert_sorted(p, qs)), nat_mul(p, list_prod(qs)), 2n+n2,
          insert_sorted_prod(p, qs),
          Equal.trans(Nat, nat_mul(p, list_prod(qs)), nat_mul(p, q), 2n+n2,
            Equal.cong(Nat, Nat, t => nat_mul(p, t), list_prod(qs), q, hprod_q), hpq))}

def nat_factorize.step(+f1: Nat, +n2: Nat,
  rec: @+q: Nat -> NatLe(1n, q) -> NatLe(q, f1) -> PrimeFactorization<q>,
  hle_f: NatLe(2n+n2, 1n+f1), pd: PrimeDivisor<2n+n2>) -> PrimeFactorization<2n+n2>:
  match pd:
    case PDiv{+p, +q, +hp, hq_lt, +hpq}:
      nat_factorize.cons(n2, p, q, hp, hpq,
        rec(q, nat_factorize.q_pos(n2, p, q, hpq), nat_factorize.q_le(n2, f1, q, hq_lt, hle_f)))

def nat_factorize.go(+fuel: Nat, +n: Nat, hpos: NatLe(1n, n), hle: NatLe(n, fuel)) -> PrimeFactorization<n>:
  match fuel n hpos hle:
    case _ 0n B.ExIntro{+d, hd} _:
      B.Empty.elim(PrimeFactorization<0n>, nat_succ_ne_zero(d, hd))
    case _ 1n _ _: PFact{Nil{}, Unit{}, Unit{}, {==}}
    case 0n 2n+n2 _ B.ExIntro{+d, hd}:
      B.Empty.elim(PrimeFactorization<2n+n2>, nat_succ_ne_zero(1n+Nat.add(n2, d), hd))
    case 1n+f1 2n+n2 _ hle_f:
      nat_factorize.step(f1, n2, q => hp => hl => nat_factorize.go(f1, q, hp, hl), hle_f, find_prime_divisor(n2))

# EXISTENCE OF FUNDAMENTAL THEOREM OF ARITHMETIC:
# Every n >= 1 constructively factors into a sorted list of primes!
def nat_factorize(+n: Nat, hpos: NatLe(1n, n)) -> PrimeFactorization<n>:
  nat_factorize.go(n, n, hpos, nat_le_refl(n))

# ----------------------------------------------------------------------------
# 6. Exact `Nat -> B.Q` Homomorphisms & Discrete Remainder Gap
# ----------------------------------------------------------------------------

def q_of_nat(n: Nat) -> B.Q:
  match n:
    case 0n: B.Q.zero()
    case 1n+p: B.Q.of_pos(B.Pos.of_nat_succ(p))

def q_of_nat_congr(+a: Nat, +b: Nat, h: {a == b : Nat}) -> B.Q.eq(q_of_nat(a), q_of_nat(b)):
  %h : B.Q.eq(q_of_nat(a), q_of_nat(_))
  B.Q.eq_refl(q_of_nat(a))

def q_of_nat_succ_pos(+p: Nat) -> B.Q.pos(q_of_nat(1n+p)):
  B.PosQ.q_pos(B.PosQ.of_pos(B.Pos.of_nat_succ(p)))

def q_of_nat_nonneg(+n: Nat) -> B.Q.nonneg(q_of_nat(n)):
  match n:
    case 0n: B.Q.nonneg_zero()
    case 1n+p: B.Q.le_of_lt(B.Q.zero(), q_of_nat(1n+p), q_of_nat_succ_pos(p))

def pos_of_nat_succ_add(+a: Nat, +b: Nat) ->
  {B.Pos.of_nat_succ(Nat.add(a, 1n+b)) == B.Pos.add(B.Pos.of_nat_succ(a), B.Pos.of_nat_succ(b)) : B.Pos}:
  match a:
    case 0n:
      Equal.trans(B.Pos, B.Pos.succ(B.Pos.of_nat_succ(b)), B.Pos.add(B.Pos.of_nat_succ(b), B.P1{}),
        B.Pos.add(B.P1{}, B.Pos.of_nat_succ(b)),
        Equal.sym(B.Pos, B.Pos.add(B.Pos.of_nat_succ(b), B.P1{}), B.Pos.succ(B.Pos.of_nat_succ(b)),
          B.Pos.add_one_r(B.Pos.of_nat_succ(b))),
        B.Pos.add_comm(B.Pos.of_nat_succ(b), B.P1{}))
    case 1n+a1:
      Equal.trans(B.Pos, B.Pos.succ(B.Pos.of_nat_succ(Nat.add(a1, 1n+b))),
        B.Pos.succ(B.Pos.add(B.Pos.of_nat_succ(a1), B.Pos.of_nat_succ(b))),
        B.Pos.add(B.Pos.succ(B.Pos.of_nat_succ(a1)), B.Pos.of_nat_succ(b)),
        Equal.cong(B.Pos, B.Pos, B.Pos.succ, B.Pos.of_nat_succ(Nat.add(a1, 1n+b)),
          B.Pos.add(B.Pos.of_nat_succ(a1), B.Pos.of_nat_succ(b)), pos_of_nat_succ_add(a1, b)),
        Equal.sym(B.Pos, B.Pos.add(B.Pos.succ(B.Pos.of_nat_succ(a1)), B.Pos.of_nat_succ(b)),
          B.Pos.succ(B.Pos.add(B.Pos.of_nat_succ(a1), B.Pos.of_nat_succ(b))),
          B.Pos.add_succ_l(B.Pos.of_nat_succ(a1), B.Pos.of_nat_succ(b))))

def q_of_pos_congr(+p: B.Pos, +q: B.Pos, h: {p == q : B.Pos}) -> B.Q.eq(B.Q.of_pos(p), B.Q.of_pos(q)):
  %h : B.Q.eq(B.Q.of_pos(p), B.Q.of_pos(_))
  B.Q.eq_refl(B.Q.of_pos(p))

def q_of_pos_add(+pa: B.Pos, +pb: B.Pos) -> B.Q.eq(B.Q.of_pos(B.Pos.add(pa, pb)), B.Q.add(B.Q.of_pos(pa), B.Q.of_pos(pb))):
  +h1 = Equal.trans(B.Pos, B.Pos.add(B.Pos.mul(pa, B.P1{}), B.Pos.mul(pb, B.P1{})), B.Pos.add(pa, B.Pos.mul(pb, B.P1{})), B.Pos.add(pa, pb),
    Equal.cong(B.Pos, B.Pos, t => B.Pos.add(t, B.Pos.mul(pb, B.P1{})), B.Pos.mul(pa, B.P1{}), pa, B.Pos.mul_one_r(pa)),
    Equal.cong(B.Pos, B.Pos, t => B.Pos.add(pa, t), B.Pos.mul(pb, B.P1{}), pb, B.Pos.mul_one_r(pb)))
  B.Q.eq_trans(B.Q.of_pos(B.Pos.add(pa, pb)),
    B.Q.of_pos(B.Pos.add(B.Pos.mul(pa, B.P1{}), B.Pos.mul(pb, B.P1{}))),
    B.Q.add(B.Q.of_pos(pa), B.Q.of_pos(pb)),
    q_of_pos_congr(B.Pos.add(pa, pb), B.Pos.add(B.Pos.mul(pa, B.P1{}), B.Pos.mul(pb, B.P1{})),
      Equal.sym(B.Pos, B.Pos.add(B.Pos.mul(pa, B.P1{}), B.Pos.mul(pb, B.P1{})), B.Pos.add(pa, pb), h1)),
    B.PosQ.q_add(B.PosQ.of_pos(pa), B.PosQ.of_pos(pb)))

def q_of_nat_add(+a: Nat, +b: Nat) -> B.Q.eq(q_of_nat(Nat.add(a, b)), B.Q.add(q_of_nat(a), q_of_nat(b))):
  match a b:
    case 0n _: B.Q.eq_sym(B.Q.add(B.Q.zero(), q_of_nat(b)), q_of_nat(b), B.Q.add_zero_l(q_of_nat(b)))
    case 1n+a1 0n:
      B.Q.eq_trans(q_of_nat(1n+Nat.add(a1, 0n)), q_of_nat(1n+a1), B.Q.add(q_of_nat(1n+a1), B.Q.zero()),
        q_of_nat_congr(1n+Nat.add(a1, 0n), 1n+a1, Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a1, 0n), a1, nat_add_zero_r(a1))),
        B.Q.eq_sym(B.Q.add(q_of_nat(1n+a1), B.Q.zero()), q_of_nat(1n+a1), B.Q.add_zero_r(q_of_nat(1n+a1))))
    case 1n+a1 1n+b1:
      B.Q.eq_trans(B.Q.of_pos(B.Pos.of_nat_succ(Nat.add(a1, 1n+b1))),
        B.Q.of_pos(B.Pos.add(B.Pos.of_nat_succ(a1), B.Pos.of_nat_succ(b1))),
        B.Q.add(B.Q.of_pos(B.Pos.of_nat_succ(a1)), B.Q.of_pos(B.Pos.of_nat_succ(b1))),
        q_of_pos_congr(B.Pos.of_nat_succ(Nat.add(a1, 1n+b1)),
          B.Pos.add(B.Pos.of_nat_succ(a1), B.Pos.of_nat_succ(b1)), pos_of_nat_succ_add(a1, b1)),
        q_of_pos_add(B.Pos.of_nat_succ(a1), B.Pos.of_nat_succ(b1)))

def q_of_nat_succ_eq(+n: Nat) -> B.Q.eq(q_of_nat(1n+n), B.Q.add(B.Q.one(), q_of_nat(n))):
  q_of_nat_add(1n, n)

def q_of_nat_mul(+a: Nat, +b: Nat) -> B.Q.eq(q_of_nat(nat_mul(a, b)), B.Q.mul(q_of_nat(a), q_of_nat(b))):
  match a:
    case 0n: B.Q.eq_sym(B.Q.mul(B.Q.zero(), q_of_nat(b)), B.Q.zero(), B.Q.mul_zero_l(q_of_nat(b)))
    case 1n+a1:
      B.Q.eq_trans(q_of_nat(Nat.add(b, nat_mul(a1, b))),
        B.Q.add(q_of_nat(b), q_of_nat(nat_mul(a1, b))),
        B.Q.mul(q_of_nat(1n+a1), q_of_nat(b)),
        q_of_nat_add(b, nat_mul(a1, b)),
        B.Q.eq_trans(B.Q.add(q_of_nat(b), q_of_nat(nat_mul(a1, b))),
          B.Q.add(q_of_nat(b), B.Q.mul(q_of_nat(a1), q_of_nat(b))),
          B.Q.mul(q_of_nat(1n+a1), q_of_nat(b)),
          B.Q.add_congr(q_of_nat(b), q_of_nat(b), q_of_nat(nat_mul(a1, b)), B.Q.mul(q_of_nat(a1), q_of_nat(b)),
            B.Q.eq_refl(q_of_nat(b)), q_of_nat_mul(a1, b)),
          B.Q.eq_trans(B.Q.add(q_of_nat(b), B.Q.mul(q_of_nat(a1), q_of_nat(b))),
            B.Q.mul(B.Q.add(B.Q.one(), q_of_nat(a1)), q_of_nat(b)),
            B.Q.mul(q_of_nat(1n+a1), q_of_nat(b)),
            R.Ring.q_eq({Con{q_of_nat(a1), Con{q_of_nat(b), Nil{}}} : R.QEnv()},
              R.QAdd{R.QV{1}, R.QMul{R.QV{0}, R.QV{1}}}, R.QMul{R.QAdd{R.QC{B.Q.one()}, R.QV{0}}, R.QV{1}}, {==}),
            B.Q.mul_congr(B.Q.add(B.Q.one(), q_of_nat(a1)), q_of_nat(1n+a1), q_of_nat(b), q_of_nat(b),
              B.Q.eq_sym(q_of_nat(1n+a1), B.Q.add(B.Q.one(), q_of_nat(a1)), q_of_nat_succ_eq(a1)), B.Q.eq_refl(q_of_nat(b))))))

def nat_ne_imp_sq_diff_ge_one.go(+x: Nat, +y: Nat, hne: B.Not({x == y : Nat}),
  cmp: B.POr<&2, &2, {x == y : Nat}, B.POr<&2, &2, NatLt(x, y), NatLt(y, x)>>) ->
  B.Q.le(B.Q.one(), B.Q.sq(B.Q.sub(q_of_nat(x), q_of_nat(y)))):
  match cmp:
    case B.OrL{heq}: B.Empty.elim(B.Q.le(B.Q.one(), B.Q.sq(B.Q.sub(q_of_nat(x), q_of_nat(y)))), hne(heq))
    case B.OrR{B.OrL{B.ExIntro{+d, hd}}}:
      +qd = q_of_nat(d)
      +hxy = B.Q.eq_trans(q_of_nat(y), q_of_nat(1n+Nat.add(x, d)), B.Q.add(B.Q.one(), B.Q.add(q_of_nat(x), qd)),
        q_of_nat_congr(y, 1n+Nat.add(x, d), Equal.sym(Nat, 1n+Nat.add(x, d), y, hd)),
        B.Q.eq_trans(q_of_nat(1n+Nat.add(x, d)), B.Q.add(B.Q.one(), q_of_nat(Nat.add(x, d))),
          B.Q.add(B.Q.one(), B.Q.add(q_of_nat(x), qd)), q_of_nat_succ_eq(Nat.add(x, d)),
          B.Q.add_congr(B.Q.one(), B.Q.one(), q_of_nat(Nat.add(x, d)), B.Q.add(q_of_nat(x), qd), B.Q.eq_refl(B.Q.one()), q_of_nat_add(x, d))))
      +env = {Con{q_of_nat(x), Con{q_of_nat(y), Con{qd, Nil{}}}} : R.QEnv()}
      +hsub = R.Ring.q_eq_ideal(env,
        R.QSub{R.QExpr.sq(R.QSub{R.QV{0}, R.QV{1}}), R.QC{B.Q.one()}},
        R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QExpr.sq(R.QV{2})},
        Con{R.EqHyp{R.QAdd{R.QSub{R.QV{1}, R.QV{0}}, R.QAdd{R.QC{B.Q.one()}, R.QV{2}}},
          R.QV{1}, R.QAdd{R.QC{B.Q.one()}, R.QAdd{R.QV{0}, R.QV{2}}}, hxy}, Nil{}}, {==})
      +hnn = B.Q.add_nonneg(B.Q.mul(B.Q.two(), qd), B.Q.sq(qd),
        B.Q.mul_nonneg(B.Q.two(), qd, B.Q.le_of_lt(B.Q.zero(), B.Q.two(), B.Q.pos_two()), q_of_nat_nonneg(d)),
        B.Q.sq_nonneg(qd))
      B.Q.le_of_nonneg_sub(B.Q.one(), B.Q.sq(B.Q.sub(q_of_nat(x), q_of_nat(y))),
        B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.add(B.Q.mul(B.Q.two(), qd), B.Q.sq(qd)),
          B.Q.sub(B.Q.sq(B.Q.sub(q_of_nat(x), q_of_nat(y))), B.Q.one()), B.Q.eq_refl(B.Q.zero()),
          B.Q.eq_sym(B.Q.sub(B.Q.sq(B.Q.sub(q_of_nat(x), q_of_nat(y))), B.Q.one()),
            B.Q.add(B.Q.mul(B.Q.two(), qd), B.Q.sq(qd)), hsub), hnn))
    case B.OrR{B.OrR{B.ExIntro{+d, hd}}}:
      +qd = q_of_nat(d)
      +hyx = B.Q.eq_trans(q_of_nat(x), q_of_nat(1n+Nat.add(y, d)), B.Q.add(B.Q.one(), B.Q.add(q_of_nat(y), qd)),
        q_of_nat_congr(x, 1n+Nat.add(y, d), Equal.sym(Nat, 1n+Nat.add(y, d), x, hd)),
        B.Q.eq_trans(q_of_nat(1n+Nat.add(y, d)), B.Q.add(B.Q.one(), q_of_nat(Nat.add(y, d))),
          B.Q.add(B.Q.one(), B.Q.add(q_of_nat(y), qd)), q_of_nat_succ_eq(Nat.add(y, d)),
          B.Q.add_congr(B.Q.one(), B.Q.one(), q_of_nat(Nat.add(y, d)), B.Q.add(q_of_nat(y), qd), B.Q.eq_refl(B.Q.one()), q_of_nat_add(y, d))))
      +env = {Con{q_of_nat(x), Con{q_of_nat(y), Con{qd, Nil{}}}} : R.QEnv()}
      +hsub = R.Ring.q_eq_ideal(env,
        R.QSub{R.QExpr.sq(R.QSub{R.QV{0}, R.QV{1}}), R.QC{B.Q.one()}},
        R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QExpr.sq(R.QV{2})},
        Con{R.EqHyp{R.QAdd{R.QSub{R.QV{0}, R.QV{1}}, R.QAdd{R.QC{B.Q.one()}, R.QV{2}}},
          R.QV{0}, R.QAdd{R.QC{B.Q.one()}, R.QAdd{R.QV{1}, R.QV{2}}}, hyx}, Nil{}}, {==})
      +hnn = B.Q.add_nonneg(B.Q.mul(B.Q.two(), qd), B.Q.sq(qd),
        B.Q.mul_nonneg(B.Q.two(), qd, B.Q.le_of_lt(B.Q.zero(), B.Q.two(), B.Q.pos_two()), q_of_nat_nonneg(d)),
        B.Q.sq_nonneg(qd))
      B.Q.le_of_nonneg_sub(B.Q.one(), B.Q.sq(B.Q.sub(q_of_nat(x), q_of_nat(y))),
        B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.add(B.Q.mul(B.Q.two(), qd), B.Q.sq(qd)),
          B.Q.sub(B.Q.sq(B.Q.sub(q_of_nat(x), q_of_nat(y))), B.Q.one()), B.Q.eq_refl(B.Q.zero()),
          B.Q.eq_sym(B.Q.sub(B.Q.sq(B.Q.sub(q_of_nat(x), q_of_nat(y))), B.Q.one()),
            B.Q.add(B.Q.mul(B.Q.two(), qd), B.Q.sq(qd)), hsub), hnn))

def nat_ne_imp_sq_diff_ge_one(+x: Nat, +y: Nat, hne: B.Not({x == y : Nat})) ->
  B.Q.le(B.Q.one(), B.Q.sq(B.Q.sub(q_of_nat(x), q_of_nat(y)))):
  nat_ne_imp_sq_diff_ge_one.go(x, y, hne, nat_trichotomy(x, y))

# ----------------------------------------------------------------------------
# 7. Canonical `Nat` Decision Procedures, Order, Subtraction, Bits & `Q` Bridges
# ----------------------------------------------------------------------------

def nat_ge1_zero_elim(+h: NatLe(1n, 0n)) -> Empty:
  match h:
    case B.ExIntro{+k, e}: nat_succ_ne_zero(k, e)

def q_of_nat_pos(+d: Nat, hd: NatLe(1n, d)) -> B.Q.pos(q_of_nat(d)):
  match d hd:
    case 0n h0: B.Empty.elim(B.Q.pos(B.Q.zero()), nat_ge1_zero_elim(h0))
    case 1n+m _: q_of_nat_succ_pos(m)

def q_of_nat_mono(+a: Nat, +b: Nat, hle: NatLe(a, b)) -> B.Q.le(q_of_nat(a), q_of_nat(b)):
  match hle:
    case B.ExIntro{+d, hd}:
      +hadd = B.Eq.subst(Nat, t => B.Q.eq(q_of_nat(t), B.Q.add(q_of_nat(a), q_of_nat(d))),
        Nat.add(a, d), b, hd, q_of_nat_add(a, d))
      B.Q.le_rw(B.Q.add(q_of_nat(a), B.Q.zero()), q_of_nat(a), B.Q.add(q_of_nat(a), q_of_nat(d)), q_of_nat(b),
        B.Q.add_zero_r(q_of_nat(a)), B.Q.eq_sym(q_of_nat(b), B.Q.add(q_of_nat(a), q_of_nat(d)), hadd),
        B.Q.le_add_le(q_of_nat(a), q_of_nat(a), B.Q.zero(), q_of_nat(d), B.Q.le_refl(q_of_nat(a)), q_of_nat_nonneg(d)))

def q_inv_nat(n: Nat) -> B.Q:
  match n:
    case 0n: B.Q.zero()
    case 1n+m: B.Q.inv_posq(B.PosQ.of_pos(B.Pos.of_nat_succ(m)))

def q_inv_nat_pos(+d: Nat, hd: NatLe(1n, d)) -> B.Q.pos(q_inv_nat(d)):
  match d hd:
    case 0n h0: B.Empty.elim(B.Q.pos(B.Q.zero()), nat_ge1_zero_elim(h0))
    case 1n+m _: B.PosQ.q_pos(B.PosQ.inv(B.PosQ.of_pos(B.Pos.of_nat_succ(m))))

def q_of_nat_mul_inv(+d: Nat, hd: NatLe(1n, d)) -> B.Q.eq(B.Q.mul(q_of_nat(d), q_inv_nat(d)), B.Q.one()):
  match d hd:
    case 0n h0: B.Empty.elim(B.Q.eq(B.Q.mul(B.Q.zero(), B.Q.zero()), B.Q.one()), nat_ge1_zero_elim(h0))
    case 1n+m _: B.Q.mul_inv_posq(B.PosQ.of_pos(B.Pos.of_nat_succ(m)))

def q_of_nat_succ(+n: Nat) -> B.Q.eq(q_of_nat(1n+n), B.Q.add(B.Q.one(), q_of_nat(n))):
  q_of_nat_succ_eq(n)

def z_of_nat_diff(a: Nat, b: Nat) -> B.Z:
  match a b:
    case 0n 0n: B.Z.zero()
    case 1n+ap 0n: B.Z{B.BP{B.Pos.of_nat_succ(ap)}, B.BZ{}}
    case 0n 1n+bp: B.Z{B.BZ{}, B.BP{B.Pos.of_nat_succ(bp)}}
    case 1n+ap 1n+bp: z_of_nat_diff(ap, bp)

def q_of_nat_diff(a: Nat, b: Nat) -> B.Q:
  B.Q{z_of_nat_diff(a, b), B.P1{}}

def nat_eq_bool(a: Nat, b: Nat) -> Bool:
  match a b:
    case 0n 0n: True{}
    case 1n+a1 1n+b1: nat_eq_bool(a1, b1)
    case _ _: False{}

def nat_eq_bool_refl(+a: Nat) -> {nat_eq_bool(a, a) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+a1: nat_eq_bool_refl(a1)

def nat_eq_bool_sound(+a: Nat, +b: Nat, h: {nat_eq_bool(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+b1 hf: B.Empty.elim({0n == 1n+b1 : Nat}, bool_false_ne_true(hf))
    case 1n+a1 0n hf: B.Empty.elim({1n+a1 == 0n : Nat}, bool_false_ne_true(hf))
    case 1n+a1 1n+b1 h1: Equal.cong(Nat, Nat, t => 1n+t, a1, b1, nat_eq_bool_sound(a1, b1, h1))

def nat_eq_bool_complete(+a: Nat, +b: Nat, h: {a == b : Nat}) -> {nat_eq_bool(a, b) == True{} : Bool}:
  %h : {nat_eq_bool(a, _) == True{} : Bool}
  nat_eq_bool_refl(a)

def nat_eq_bool_false_sound(+a: Nat, +b: Nat, h: {nat_eq_bool(a, b) == False{} : Bool}) -> B.Not({a == b : Nat}):
  heq => B.Bool.true_ne_false(Equal.trans(Bool, True{}, nat_eq_bool(a, b), False{},
    Equal.sym(Bool, nat_eq_bool(a, b), True{}, nat_eq_bool_complete(a, b, heq)), h))

def nat_eq_bool_false_complete.go(+a: Nat, +b: Nat, bv: Bool, hb: {nat_eq_bool(a, b) == bv : Bool},
  hne: B.Not({a == b : Nat})) -> {nat_eq_bool(a, b) == False{} : Bool}:
  match bv hb:
    case True{} ht: B.Empty.elim({nat_eq_bool(a, b) == False{} : Bool}, hne(nat_eq_bool_sound(a, b, ht)))
    case False{} hf: hf

def nat_eq_bool_false_complete(+a: Nat, +b: Nat, hne: B.Not({a == b : Nat})) -> {nat_eq_bool(a, b) == False{} : Bool}:
  nat_eq_bool_false_complete.go(a, b, nat_eq_bool(a, b), {==}, hne)

def nat_eq_bool_sym(+a: Nat, +b: Nat) -> {nat_eq_bool(a, b) == nat_eq_bool(b, a) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+a1 1n+b1: nat_eq_bool_sym(a1, b1)

def nat_eq_bool_true(+a: Nat, +b: Nat, h: {nat_eq_bool(a, b) == True{} : Bool}) -> {a == b : Nat}:
  nat_eq_bool_sound(a, b, h)

def nat_eq_bool_false(+a: Nat, +b: Nat, h: {nat_eq_bool(a, b) == False{} : Bool}, heq: {a == b : Nat}) -> Empty:
  nat_eq_bool_false_sound(a, b, h, heq)

def nat_eq_bool_false_ne(+a: Nat, +b: Nat, hf: {nat_eq_bool(a, b) == False{} : Bool}, heq: {a == b : Nat}) -> Empty:
  nat_eq_bool_false_sound(a, b, hf, heq)

def nat_eq_bool_of_ne(+a: Nat, +b: Nat, hne: B.Not({a == b : Nat})) -> {nat_eq_bool(a, b) == False{} : Bool}:
  nat_eq_bool_false_complete(a, b, hne)

def nat_eq_bool_ne_false(+a: Nat, +b: Nat, hne: B.Not({a == b : Nat})) -> {nat_eq_bool(a, b) == False{} : Bool}:
  nat_eq_bool_false_complete(a, b, hne)

def nat_le_bool(a: Nat, b: Nat) -> Bool:
  match a b:
    case 0n _: True{}
    case 1n+_ 0n: False{}
    case 1n+a1 1n+b1: nat_le_bool(a1, b1)

def nat_le_bool_sound.lift(+a1: Nat, +b1: Nat, h: NatLe(a1, b1)) -> NatLe(1n+a1, 1n+b1):
  match h:
    case B.ExIntro{+d, hd}: B.ExIntro{d, Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a1, d), b1, hd)}

def nat_le_bool_sound(+a: Nat, +b: Nat, h: {nat_le_bool(a, b) == True{} : Bool}) -> NatLe(a, b):
  match a b h:
    case 0n _ _: B.ExIntro{b, {==}}
    case 1n+a1 0n hf: B.Empty.elim(NatLe(1n+a1, 0n), bool_false_ne_true(hf))
    case 1n+a1 1n+b1 h1: nat_le_bool_sound.lift(a1, b1, nat_le_bool_sound(a1, b1, h1))

def nat_le_bool_false_sound.lift(+a1: Nat, +b1: Nat, h: NatLt(b1, a1)) -> NatLt(1n+b1, 1n+a1):
  match h:
    case B.ExIntro{+d, hd}: B.ExIntro{d, Equal.cong(Nat, Nat, t => 1n+t, 1n+Nat.add(b1, d), a1, hd)}

def nat_le_bool_false_sound(+a: Nat, +b: Nat, h: {nat_le_bool(a, b) == False{} : Bool}) -> NatLt(b, a):
  match a b h:
    case 0n _ ht: B.Empty.elim(NatLt(b, 0n), B.Bool.true_ne_false(ht))
    case 1n+a1 0n _: B.ExIntro{a1, {==}}
    case 1n+a1 1n+b1 h1: nat_le_bool_false_sound.lift(a1, b1, nat_le_bool_false_sound(a1, b1, h1))

def nat_le_bool_complete.go(+a: Nat, +b: Nat, bv: Bool, hb: {nat_le_bool(a, b) == bv : Bool},
  hle: NatLe(a, b)) -> {nat_le_bool(a, b) == True{} : Bool}:
  match bv hb:
    case True{} ht: ht
    case False{} hf: B.Empty.elim({nat_le_bool(a, b) == True{} : Bool}, nat_lt_not_le(b, a, nat_le_bool_false_sound(a, b, hf), hle))

def nat_le_bool_complete(+a: Nat, +b: Nat, hle: NatLe(a, b)) -> {nat_le_bool(a, b) == True{} : Bool}:
  nat_le_bool_complete.go(a, b, nat_le_bool(a, b), {==}, hle)

def nat_le_bool_false_complete.go(+a: Nat, +b: Nat, bv: Bool, hb: {nat_le_bool(a, b) == bv : Bool},
  hlt: NatLt(b, a)) -> {nat_le_bool(a, b) == False{} : Bool}:
  match bv hb:
    case True{} ht: B.Empty.elim({nat_le_bool(a, b) == False{} : Bool}, nat_lt_not_le(b, a, hlt, nat_le_bool_sound(a, b, ht)))
    case False{} hf: hf

def nat_le_bool_false_complete(+a: Nat, +b: Nat, hlt: NatLt(b, a)) -> {nat_le_bool(a, b) == False{} : Bool}:
  nat_le_bool_false_complete.go(a, b, nat_le_bool(a, b), {==}, hlt)

def nat_is_eq_refl(+a: Nat) -> {Nat.is_eq(a, a) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: nat_is_eq_refl(p)

def nat_is_eq_sound(+a: Nat, +b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+q h0: B.Empty.elim({0n == 1n+q : Nat}, bool_false_ne_true(h0))
    case 1n+p 0n h0: B.Empty.elim({1n+p == 0n : Nat}, bool_false_ne_true(h0))
    case 1n+p 1n+q h1: Equal.cong(Nat, Nat, t => 1n+t, p, q, nat_is_eq_sound(p, q, h1))

def nat_le_lt_trans(+a: Nat, +b: Nat, +c: Nat, h1: NatLe(a, b), h2: NatLt(b, c)) -> NatLt(a, c):
  match h1 h2:
    case B.ExIntro{+d1, e1} B.ExIntro{+d2, e2}:
      B.ExIntro{Nat.add(d1, d2),
        Equal.trans(Nat, 1n+Nat.add(a, Nat.add(d1, d2)), 1n+Nat.add(b, d2), c,
          Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a, Nat.add(d1, d2)), Nat.add(b, d2),
            Equal.trans(Nat, Nat.add(a, Nat.add(d1, d2)), Nat.add(Nat.add(a, d1), d2), Nat.add(b, d2),
              Equal.sym(Nat, Nat.add(Nat.add(a, d1), d2), Nat.add(a, Nat.add(d1, d2)), nat_add_assoc(a, d1, d2)),
              Equal.cong(Nat, Nat, t => Nat.add(t, d2), Nat.add(a, d1), b, e1))), e2)}

def nat_le_succ_l_r(+a: Nat, +b: Nat, h: NatLe(a, b)) -> NatLe(1n+a, 1n+b):
  match h:
    case B.ExIntro{+d, e}: B.ExIntro{d, Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a, d), b, e)}

def nat_le_succ_r(+a: Nat, +b: Nat, h: NatLe(a, b)) -> NatLe(a, 1n+b):
  match h:
    case B.ExIntro{+d, e}:
      B.ExIntro{1n+d, Equal.trans(Nat, Nat.add(a, 1n+d), 1n+Nat.add(a, d), 1n+b,
        nat_add_succ_r(a, d), Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a, d), b, e))}

def nat_le_of_lt_le_succ(+a: Nat, +b: Nat, +f: Nat, hlt: NatLt(a, b), hle: NatLe(b, 1n+f)) -> NatLe(a, f):
  match hlt hle:
    case B.ExIntro{+d1, e1} B.ExIntro{+d2, e2}:
      +h = Equal.trans(Nat, 1n+Nat.add(a, Nat.add(d1, d2)), Nat.add(1n+Nat.add(a, d1), d2), 1n+f,
        Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a, Nat.add(d1, d2)), Nat.add(Nat.add(a, d1), d2),
          Equal.sym(Nat, Nat.add(Nat.add(a, d1), d2), Nat.add(a, Nat.add(d1, d2)), nat_add_assoc(a, d1, d2))),
        Equal.trans(Nat, Nat.add(1n+Nat.add(a, d1), d2), Nat.add(b, d2), 1n+f,
          Equal.cong(Nat, Nat, t => Nat.add(t, d2), 1n+Nat.add(a, d1), b, e1), e2))
      B.ExIntro{Nat.add(d1, d2), nat_succ_inj(Nat.add(a, Nat.add(d1, d2)), f, h)}

def nat_le_zero_eq(+a: Nat, h: NatLe(a, 0n)) -> {a == 0n : Nat}:
  match h:
    case B.ExIntro{+d, e}: nat_add_eq_zero_l(a, d, e)

def nat_le_add_both(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: NatLe(a, b), h2: NatLe(c, d)) ->
  NatLe(Nat.add(a, c), Nat.add(b, d)):
  match h1 h2:
    case B.ExIntro{+k1, e1} B.ExIntro{+k2, e2}:
      B.ExIntro{Nat.add(k1, k2),
        Equal.trans(Nat,
          Nat.add(Nat.add(a, c), Nat.add(k1, k2)),
          Nat.add(Nat.add(a, k1), Nat.add(c, k2)),
          Nat.add(b, d),
          Equal.trans(Nat,
            Nat.add(Nat.add(a, c), Nat.add(k1, k2)),
            Nat.add(a, Nat.add(c, Nat.add(k1, k2))),
            Nat.add(Nat.add(a, k1), Nat.add(c, k2)),
            nat_add_assoc(a, c, Nat.add(k1, k2)),
            Equal.trans(Nat,
              Nat.add(a, Nat.add(c, Nat.add(k1, k2))),
              Nat.add(a, Nat.add(k1, Nat.add(c, k2))),
              Nat.add(Nat.add(a, k1), Nat.add(c, k2)),
              Equal.cong(Nat, Nat, t => Nat.add(a, t),
                Nat.add(c, Nat.add(k1, k2)), Nat.add(k1, Nat.add(c, k2)),
                Equal.trans(Nat,
                  Nat.add(c, Nat.add(k1, k2)), Nat.add(Nat.add(c, k1), k2), Nat.add(k1, Nat.add(c, k2)),
                  Equal.sym(Nat, Nat.add(Nat.add(c, k1), k2), Nat.add(c, Nat.add(k1, k2)), nat_add_assoc(c, k1, k2)),
                  Equal.trans(Nat, Nat.add(Nat.add(c, k1), k2), Nat.add(Nat.add(k1, c), k2), Nat.add(k1, Nat.add(c, k2)),
                    Equal.cong(Nat, Nat, t => Nat.add(t, k2), Nat.add(c, k1), Nat.add(k1, c), nat_add_comm(c, k1)),
                    nat_add_assoc(k1, c, k2)))),
              Equal.sym(Nat, Nat.add(Nat.add(a, k1), Nat.add(c, k2)), Nat.add(a, Nat.add(k1, Nat.add(c, k2))),
                nat_add_assoc(a, k1, Nat.add(c, k2))))),
          Equal.trans(Nat,
            Nat.add(Nat.add(a, k1), Nat.add(c, k2)),
            Nat.add(b, Nat.add(c, k2)),
            Nat.add(b, d),
            Equal.cong(Nat, Nat, t => Nat.add(t, Nat.add(c, k2)), Nat.add(a, k1), b, e1),
            Equal.cong(Nat, Nat, t => Nat.add(b, t), Nat.add(c, k2), d, e2)))}

def nat_le_add_le(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: NatLe(a, b), h2: NatLe(c, d)) ->
  NatLe(Nat.add(a, c), Nat.add(b, d)):
  nat_le_add_both(a, b, c, d, h1, h2)

def nat_le_rew_l(+a1: Nat, +a2: Nat, +b: Nat, h: {a1 == a2 : Nat}, hle: NatLe(a1, b)) -> NatLe(a2, b):
  %h : NatLe(_, b)
  hle

def nat_le_rew_r(+a: Nat, +b1: Nat, +b2: Nat, h: {b1 == b2 : Nat}, hle: NatLe(a, b1)) -> NatLe(a, b2):
  %h : NatLe(a, _)
  hle

def nat_lt_of_le_succ(+a: Nat, +b: Nat, h: NatLe(a, b)) -> NatLt(a, 1n+b):
  match h:
    case B.ExIntro{+d, e}: B.ExIntro{d, Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a, d), b, e)}

def nat_lt_succ_l_r(+a: Nat, +b: Nat, h: NatLt(a, b)) -> NatLt(1n+a, 1n+b):
  match h:
    case B.ExIntro{+d, e}: B.ExIntro{d, Equal.cong(Nat, Nat, t => 1n+t, 1n+Nat.add(a, d), b, e)}

def nat_lt_succ_mul_ge2(+a: Nat, +b: Nat, +c: Nat, hab: NatLt(a, b), hc: NatLe(2n, c)) -> NatLt(1n+a, nat_mul(b, c)):
  match hab hc:
    case B.ExIntro{+d1, +e1} B.ExIntro{+d2, e2}:
      +r = Nat.add(Nat.add(a, d1), nat_mul(d2, b))
      +h1 = Equal.cong(Nat, Nat, t => 2n+t, Nat.add(a, Nat.add(d1, r)), Nat.add(Nat.add(a, d1), r),
        Equal.sym(Nat, Nat.add(Nat.add(a, d1), r), Nat.add(a, Nat.add(d1, r)), nat_add_assoc(a, d1, r)))
      +h2 = Equal.cong(Nat, Nat, t => 1n+t, 1n+Nat.add(Nat.add(a, d1), r), Nat.add(Nat.add(a, d1), 1n+r),
        Equal.sym(Nat, Nat.add(Nat.add(a, d1), 1n+r), 1n+Nat.add(Nat.add(a, d1), r), nat_add_succ_r(Nat.add(a, d1), r)))
      +h3 = Equal.trans(Nat, Nat.add(1n+Nat.add(a, d1), Nat.add(1n+Nat.add(a, d1), nat_mul(d2, b))),
        Nat.add(b, Nat.add(1n+Nat.add(a, d1), nat_mul(d2, b))), nat_mul(2n+d2, b),
        Equal.cong(Nat, Nat, t => Nat.add(t, Nat.add(1n+Nat.add(a, d1), nat_mul(d2, b))), 1n+Nat.add(a, d1), b, e1),
        Equal.cong(Nat, Nat, t => Nat.add(b, Nat.add(t, nat_mul(d2, b))), 1n+Nat.add(a, d1), b, e1))
      +h4 = Equal.trans(Nat, nat_mul(2n+d2, b), nat_mul(c, b), nat_mul(b, c),
        Equal.cong(Nat, Nat, t => nat_mul(t, b), 2n+d2, c, e2), nat_mul_comm(c, b))
      B.ExIntro{Nat.add(d1, r), Equal.trans(Nat, 2n+Nat.add(a, Nat.add(d1, r)), 1n+Nat.add(Nat.add(a, d1), 1n+r), nat_mul(b, c),
        Equal.trans(Nat, 2n+Nat.add(a, Nat.add(d1, r)), 2n+Nat.add(Nat.add(a, d1), r), 1n+Nat.add(Nat.add(a, d1), 1n+r), h1, h2),
        Equal.trans(Nat, 1n+Nat.add(Nat.add(a, d1), 1n+r), nat_mul(2n+d2, b), nat_mul(b, c), h3, h4))}

def nat_eq_t3(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: {a == b : Nat}, h2: {b == c : Nat}, h3: {c == d : Nat}) -> {a == d : Nat}:
  Equal.trans(Nat, a, b, d, h1, Equal.trans(Nat, b, c, d, h2, h3))

def nat_add_cong(+a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat, ha: {a1 == a2 : Nat}, hb: {b1 == b2 : Nat}) -> {Nat.add(a1, b1) == Nat.add(a2, b2) : Nat}:
  Equal.trans(Nat, Nat.add(a1, b1), Nat.add(a2, b1), Nat.add(a2, b2),
    Equal.cong(Nat, Nat, s => Nat.add(s, b1), a1, a2, ha),
    Equal.cong(Nat, Nat, s => Nat.add(a2, s), b1, b2, hb))

def nat_mul_cong(+a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat, ha: {a1 == a2 : Nat}, hb: {b1 == b2 : Nat}) -> {nat_mul(a1, b1) == nat_mul(a2, b2) : Nat}:
  Equal.trans(Nat, nat_mul(a1, b1), nat_mul(a2, b1), nat_mul(a2, b2),
    Equal.cong(Nat, Nat, t => nat_mul(t, b1), a1, a2, ha),
    Equal.cong(Nat, Nat, t => nat_mul(a2, t), b1, b2, hb))

def nat_mul_ge1(+a: Nat, +b: Nat, ha: NatLe(1n, a), hb: NatLe(1n, b)) -> NatLe(1n, nat_mul(a, b)):
  match ha hb:
    case B.ExIntro{+a1, ea} B.ExIntro{+b1, eb}:
      B.ExIntro{Nat.add(b1, nat_mul(a1, 1n+b1)),
        Equal.trans(Nat, nat_mul(1n+a1, 1n+b1), nat_mul(a, 1n+b1), nat_mul(a, b),
          Equal.cong(Nat, Nat, t => nat_mul(t, 1n+b1), 1n+a1, a, ea),
          Equal.cong(Nat, Nat, t => nat_mul(a, t), 1n+b1, b, eb))}

def nat_mul_ge2(+a: Nat, +b: Nat, ha: NatLe(2n, a), hb: NatLe(2n, b)) -> NatLe(2n, nat_mul(a, b)):
  match ha hb:
    case B.ExIntro{+a2, ea} B.ExIntro{+b2, eb}:
      B.ExIntro{Nat.add(b2, Nat.add(2n+b2, nat_mul(a2, 2n+b2))), nat_mul_cong(2n+a2, a, 2n+b2, b, ea, eb)}

def nat_sub(+a: Nat, +b: Nat) -> Nat:
  match a b:
    case 0n _: 0n
    case 1n+_ 0n: a
    case 1n+a1 1n+b1: nat_sub(a1, b1)

def nat_sub_add_cancel(+a: Nat, +d: Nat) -> {nat_sub(Nat.add(a, d), a) == d : Nat}:
  match a:
    case 0n:
      match d:
        case 0n: {==}
        case 1n+_: {==}
    case 1n+a1: nat_sub_add_cancel(a1, d)

def nat_add_sub_of_le(+a: Nat, +b: Nat, hle: NatLe(a, b)) -> {Nat.add(a, nat_sub(b, a)) == b : Nat}:
  match hle:
    case B.ExIntro{+d, +hd}:
      %hd : {Nat.add(a, nat_sub(_, a)) == _ : Nat}
      %Equal.sym(Nat, nat_sub(Nat.add(a, d), a), d, nat_sub_add_cancel(a, d)) : {Nat.add(a, _) == Nat.add(a, d) : Nat}
      {==}

def nat_half(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p:
      match p:
        case 0n: 0n
        case 1n+q: 1n+nat_half(q)

def nat_is_odd(n: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+p:
      match p:
        case 0n: True{}
        case 1n+q: nat_is_odd(q)

def nat_bit(i: Nat, mask: Nat) -> Bool:
  match i:
    case 0n: nat_is_odd(mask)
    case 1n+ip: nat_bit(ip, nat_half(mask))

def nat_pow2(n: Nat) -> Nat:
  match n:
    case 0n: 1n
    case 1n+p: Nat.double(nat_pow2(p))
