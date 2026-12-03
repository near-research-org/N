import Base
import ../n/base.bend as B
import ../n/ring.bend as R
import ./CategoryMitosis.bend as CM
import ./MitosisAndProperTime.bend as MP
import ./CheegerMitosis.bend as Ch
import ./SpectralFactorization.bend as SF

# ============================================================================
# Theory of N — Coprime Bipartite Condensation & Discrete-Continuous Gap
#               (`omega/CoprimeCondensation.bend`)
#
# ZERO axioms. ZERO Classical. ZERO `?TODO`. ZERO `@unsafe`.
#
# First major theorem on the sub-3 phase diagram and beta = 3 condensation wall
# of cubic spectral prime categories:
#
#   1. Constructive Subtractive Euclidean Bezout Algorithm & Euclid's Lemma
#      (`nat_gcd_bezout`, `nat_coprime_dichotomy`, `bezout_coprime_no_common_div`,
#      `coprime_no_proper_multiple`):
#      For all a, b : Nat, constructively extracts g = gcd(a, b) with exact
#      quotients a = g*ka, b = g*kb and Bezout identity |u*a - v*b| = g.
#      Proves Euclid's proper-multiple impossibility: when gcd(a, b) = 1 and
#      0 < p < a, no q can satisfy p*b = q*a or p*b + q*a = a*b.
#
#   2. Actual Weighted-Graph Formalization of Complete Bipartite K_{a,b}
#      (`kbip_vs`, `kbip_es`, `kbip_exact_laplacian_excess`,
#      `kbip_always_prime_at_three`):
#      For EVERY a, b : Nat and EVERY cut `inA : Nat -> Bool` on the actual
#      weighted graph (kbip_vs(a,b), kbip_es(a,b)) with left count p and right
#      count q:
#        `f_A^T L f_A - f_A^T D f_A == (2*a*b) * (p*b - q*a)^2 >= 0`.
#      Hence EVERY K_{a,b} is 3-prime on EVERY cut.
#
#   3. Exact Continuous Eigenmode Blindness (`kbip_continuous_eigenmode`):
#      Constructs the explicit D-orthogonal test vector f_cont = (+1, -1, 0, ...)
#      on (kbip_vs(2+a1, 2+b1), kbip_es(2+a1, 2+b1)) proving:
#        `f_cont^T D 1 == 0`,  `f_cont^T D f_cont == 2*b > 0`,
#        `f_cont^T L f_cont == f_cont^T D f_cont` (exact Rayleigh quotient 1!).
#      Thus continuous spectral theory (lambda_2 = 1 for ALL a, b >= 2) is
#      completely blind to whether gcd(a, b) = 1.
#
#   4. Coprime Bipartite Condensation Dichotomy (`coprime_condensation_dichotomy`):
#      For EVERY a, b >= 2:
#        * If gcd(a, b) = 1 (coprime), K_{a,b} IS beta-prime strictly below 3,
#          at the explicit threshold `beta_{a,b} = 3*(a^2*b^2 - 1)/(a^2*b^2) < 3`
#          (strictly separating discrete cubic cut spectrum from continuous lambda_2 = 1!).
#        * If gcd(a, b) = g >= 2 (non-coprime), for EVERY beta < 3 the explicit
#          cut `(p, q) = (a/g, b/g)` strictly breaks unified cubic energy;
#          K_{a,b} condenses strictly AT beta = 3.
#
#   5. Exact Sharpness (K_{2,3} == K_{36} at 35/12) & Infinite Fibonacci-Cassini
#      Sub-3 Prime Family (`k23_is_prime_at_35_12`, `k23_exact_birth_breaks_below`,
#      `fib_cassini_nat`, `fibonacci_kbip_prime_below_three`):
#      Proves BOTH directions of K_{2,3}'s exact birth threshold 35/12 = 3*(35/36)
#      (= birth(K_{36}), strictly interlaced between K_{35} and K_{37}), and
#      proves Cassini's identity in Nat yielding an infinite family of coprime
#      Fibonacci bipartite categories K_{F_{k+3}, F_{k+4}} that are all beta-prime
#      strictly below beta = 3 despite having continuous lambda_2 = 1.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Pure Nat Arithmetic, Q Helpers, & Constructive Euclidean Bezout Algorithm
# ----------------------------------------------------------------------------

def nat_mul(+a: Nat, +b: Nat) -> Nat:
  match a:
    case 0n: 0n
    case 1n+a1: Nat.add(b, nat_mul(a1, b))

def nat_is_zero(+n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+_: Empty

def nat_zero_ne_succ(-k: Nat, h: {0n == 1n+k : Nat}) -> Empty:
  %h : nat_is_zero(_)
  Unit{}

def nat_succ_ne_zero(-k: Nat, h: {1n+k == 0n : Nat}) -> Empty:
  nat_zero_ne_succ(k, Equal.sym(Nat, 1n+k, 0n, h))

def nat_pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+k: k

def nat_succ_inj(-a: Nat, -b: Nat, h: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, nat_pred, 1n+a, 1n+b, h)

def nat_add_zero_r(+a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n: {==}
    case 1n+a1:
      Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a1, 0n), a1, nat_add_zero_r(a1))

def nat_add_succ_r(+a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n: {==}
    case 1n+a1:
      Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a1, 1n+b), 1n+Nat.add(a1, b), nat_add_succ_r(a1, b))

def nat_add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, nat_add_zero_r(b))
    case 1n+a1:
      Equal.trans(Nat, 1n+Nat.add(a1, b), 1n+Nat.add(b, a1), Nat.add(b, 1n+a1),
        Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a1, b), Nat.add(b, a1), nat_add_comm(a1, b)),
        Equal.sym(Nat, Nat.add(b, 1n+a1), 1n+Nat.add(b, a1), nat_add_succ_r(b, a1)))

def nat_add_assoc(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+a1:
      Equal.cong(Nat, Nat, t => 1n+t, Nat.add(Nat.add(a1, b), c), Nat.add(a1, Nat.add(b, c)), nat_add_assoc(a1, b, c))

def nat_add_lcomm(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}:
  Equal.trans(Nat, Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(a, b), c), Nat.add(b, Nat.add(a, c)),
    Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), nat_add_assoc(a, b, c)),
    Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(Nat.add(b, a), c), Nat.add(b, Nat.add(a, c)),
      Equal.cong(Nat, Nat, t => Nat.add(t, c), Nat.add(a, b), Nat.add(b, a), nat_add_comm(a, b)),
      nat_add_assoc(b, a, c)))

def nat_add_cancel_l(+c: Nat, +a: Nat, +b: Nat, h: {Nat.add(c, a) == Nat.add(c, b) : Nat}) -> {a == b : Nat}:
  match c h:
    case 0n h0: h0
    case 1n+c1 h1: nat_add_cancel_l(c1, a, b, nat_succ_inj(Nat.add(c1, a), Nat.add(c1, b), h1))

def nat_add_eq_zero_l(+a: Nat, +b: Nat, h: {Nat.add(a, b) == 0n : Nat}) -> {a == 0n : Nat}:
  match a h:
    case 0n _: {==}
    case 1n+a1 h1:
      B.Empty.elim({1n+a1 == 0n : Nat}, nat_succ_ne_zero(Nat.add(a1, b), h1))

def nat_add_eq_zero_r(+a: Nat, +b: Nat, h: {Nat.add(a, b) == 0n : Nat}) -> {b == 0n : Nat}:
  nat_add_eq_zero_l(b, a, Equal.trans(Nat, Nat.add(b, a), Nat.add(a, b), 0n, nat_add_comm(b, a), h))

def nat_mul_zero_r(+a: Nat) -> {nat_mul(a, 0n) == 0n : Nat}:
  match a:
    case 0n: {==}
    case 1n+a1: nat_mul_zero_r(a1)

def nat_mul_succ_r(+a: Nat, +b: Nat) -> {nat_mul(a, 1n+b) == Nat.add(a, nat_mul(a, b)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+a1:
      Equal.cong(Nat, Nat, t => 1n+t, Nat.add(b, nat_mul(a1, 1n+b)), Nat.add(a1, Nat.add(b, nat_mul(a1, b))),
        Equal.trans(Nat, Nat.add(b, nat_mul(a1, 1n+b)), Nat.add(b, Nat.add(a1, nat_mul(a1, b))), Nat.add(a1, Nat.add(b, nat_mul(a1, b))),
          Equal.cong(Nat, Nat, t => Nat.add(b, t), nat_mul(a1, 1n+b), Nat.add(a1, nat_mul(a1, b)), nat_mul_succ_r(a1, b)),
          nat_add_lcomm(b, a1, nat_mul(a1, b))))

def nat_mul_comm(+a: Nat, +b: Nat) -> {nat_mul(a, b) == nat_mul(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, nat_mul(b, 0n), 0n, nat_mul_zero_r(b))
    case 1n+a1:
      Equal.trans(Nat, Nat.add(b, nat_mul(a1, b)), Nat.add(b, nat_mul(b, a1)), nat_mul(b, 1n+a1),
        Equal.cong(Nat, Nat, t => Nat.add(b, t), nat_mul(a1, b), nat_mul(b, a1), nat_mul_comm(a1, b)),
        Equal.sym(Nat, nat_mul(b, 1n+a1), Nat.add(b, nat_mul(b, a1)), nat_mul_succ_r(b, a1)))

def nat_mul_add_r(+a: Nat, +b: Nat, +c: Nat) -> {nat_mul(Nat.add(a, b), c) == Nat.add(nat_mul(a, c), nat_mul(b, c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+a1:
      Equal.trans(Nat, Nat.add(c, nat_mul(Nat.add(a1, b), c)), Nat.add(c, Nat.add(nat_mul(a1, c), nat_mul(b, c))),
        Nat.add(Nat.add(c, nat_mul(a1, c)), nat_mul(b, c)),
        Equal.cong(Nat, Nat, t => Nat.add(c, t), nat_mul(Nat.add(a1, b), c), Nat.add(nat_mul(a1, c), nat_mul(b, c)), nat_mul_add_r(a1, b, c)),
        Equal.sym(Nat, Nat.add(Nat.add(c, nat_mul(a1, c)), nat_mul(b, c)), Nat.add(c, Nat.add(nat_mul(a1, c), nat_mul(b, c))),
          nat_add_assoc(c, nat_mul(a1, c), nat_mul(b, c))))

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
    case 1n+a1:
      Equal.trans(Nat, nat_mul(Nat.add(b, nat_mul(a1, b)), c), Nat.add(nat_mul(b, c), nat_mul(nat_mul(a1, b), c)),
        Nat.add(nat_mul(b, c), nat_mul(a1, nat_mul(b, c))),
        nat_mul_add_r(b, nat_mul(a1, b), c),
        Equal.cong(Nat, Nat, t => Nat.add(nat_mul(b, c), t), nat_mul(nat_mul(a1, b), c), nat_mul(a1, nat_mul(b, c)), nat_mul_assoc(a1, b, c)))

def nat_mul_one_r(+a: Nat) -> {nat_mul(a, 1n) == a : Nat}:
  Equal.trans(Nat, nat_mul(a, 1n), nat_mul(1n, a), a, nat_mul_comm(a, 1n), nat_add_zero_r(a))

def nat_mul_lcomm(+a: Nat, +b: Nat, +c: Nat) -> {nat_mul(a, nat_mul(b, c)) == nat_mul(b, nat_mul(a, c)) : Nat}:
  Equal.trans(Nat, nat_mul(a, nat_mul(b, c)), nat_mul(nat_mul(a, b), c), nat_mul(b, nat_mul(a, c)),
    Equal.sym(Nat, nat_mul(nat_mul(a, b), c), nat_mul(a, nat_mul(b, c)), nat_mul_assoc(a, b, c)),
    Equal.trans(Nat, nat_mul(nat_mul(a, b), c), nat_mul(nat_mul(b, a), c), nat_mul(b, nat_mul(a, c)),
      Equal.cong(Nat, Nat, t => nat_mul(t, c), nat_mul(a, b), nat_mul(b, a), nat_mul_comm(a, b)),
      nat_mul_assoc(b, a, c)))

# Q arithmetic convenience lemmas
def q_pos_three() -> B.Q.pos(B.Q.three()):
  B.Q.lt_of_dec(B.Q.zero(), B.Q.three(), {==})

def q_nonneg_two() -> B.Q.nonneg(B.Q.two()):
  B.Q.le_of_dec(B.Q.zero(), B.Q.two(), {==})

def q_nonneg_three() -> B.Q.nonneg(B.Q.three()):
  B.Q.le_of_dec(B.Q.zero(), B.Q.three(), {==})

def q_nonneg_four() -> B.Q.nonneg(B.Q.four()):
  B.Q.le_of_dec(B.Q.zero(), B.Q.four(), {==})

def q_of_nat_congr(+a: Nat, +b: Nat, h: {a == b : Nat}) -> B.Q.eq(CM.q_of_nat(a), CM.q_of_nat(b)):
  %h : B.Q.eq(CM.q_of_nat(a), CM.q_of_nat(_))
  B.Q.eq_refl(CM.q_of_nat(a))

def q_of_nat_mul(+a: Nat, +b: Nat) -> B.Q.eq(CM.q_of_nat(nat_mul(a, b)), B.Q.mul(CM.q_of_nat(a), CM.q_of_nat(b))):
  match a:
    case 0n:
      +qb = CM.q_of_nat(b)
      R.Ring.q_eq({Con{qb, Nil{}} : R.QEnv()}, R.QC{B.Q.zero()}, R.QMul{R.QC{B.Q.zero()}, R.QV{0}}, {==})
    case 1n+a1:
      +ih = q_of_nat_mul(a1, b)
      +hadd = MP.q_of_nat_add(b, nat_mul(a1, b))
      +hsucc = MP.q_of_nat_succ_eq(a1)
      +qa = CM.q_of_nat(a1)
      +qb = CM.q_of_nat(b)
      +h1 = B.Q.eq_trans(CM.q_of_nat(Nat.add(b, nat_mul(a1, b))),
        B.Q.add(qb, CM.q_of_nat(nat_mul(a1, b))),
        B.Q.add(qb, B.Q.mul(qa, qb)),
        hadd,
        B.Q.add_congr(qb, qb, CM.q_of_nat(nat_mul(a1, b)), B.Q.mul(qa, qb), B.Q.eq_refl(qb), ih))
      +h2 = R.Ring.q_eq({Con{qa, Con{qb, Nil{}}} : R.QEnv()},
        R.QAdd{R.QV{1}, R.QMul{R.QV{0}, R.QV{1}}},
        R.QMul{R.QAdd{R.QC{B.Q.one()}, R.QV{0}}, R.QV{1}}, {==})
      +h3 = B.Q.mul_congr(B.Q.add(B.Q.one(), qa), CM.q_of_nat(1n+a1), qb, qb,
        B.Q.eq_sym(CM.q_of_nat(1n+a1), B.Q.add(B.Q.one(), qa), hsucc), B.Q.eq_refl(qb))
      B.Q.eq_trans(CM.q_of_nat(Nat.add(b, nat_mul(a1, b))), B.Q.add(qb, B.Q.mul(qa, qb)),
        B.Q.mul(CM.q_of_nat(1n+a1), qb), h1,
        B.Q.eq_trans(B.Q.add(qb, B.Q.mul(qa, qb)), B.Q.mul(B.Q.add(B.Q.one(), qa), qb),
          B.Q.mul(CM.q_of_nat(1n+a1), qb), h2, h3))

def q_of_nat_succ_pos(+k: Nat) -> B.Q.pos(CM.q_of_nat(1n+k)):
  +h0 = B.Q.pos_add_nonneg(B.Q.one(), CM.q_of_nat(k), B.Q.pos_one(), MP.q_of_nat_nonneg(k))
  B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.add(B.Q.one(), CM.q_of_nat(k)), CM.q_of_nat(1n+k),
    B.Q.eq_refl(B.Q.zero()),
    B.Q.eq_sym(CM.q_of_nat(1n+k), B.Q.add(B.Q.one(), CM.q_of_nat(k)), MP.q_of_nat_succ_eq(k)), h0)

def q_of_nat_add2(+k: Nat) -> B.Q.eq(CM.q_of_nat(2n+k), B.Q.add(B.Q.two(), CM.q_of_nat(k))):
  +qk = CM.q_of_nat(k)
  B.Q.eq_trans(CM.q_of_nat(2n+k), B.Q.add(B.Q.one(), CM.q_of_nat(1n+k)), B.Q.add(B.Q.two(), qk),
    MP.q_of_nat_succ_eq(1n+k),
    B.Q.eq_trans(B.Q.add(B.Q.one(), CM.q_of_nat(1n+k)), B.Q.add(B.Q.one(), B.Q.add(B.Q.one(), qk)), B.Q.add(B.Q.two(), qk),
      B.Q.add_congr(B.Q.one(), B.Q.one(), CM.q_of_nat(1n+k), B.Q.add(B.Q.one(), qk), B.Q.eq_refl(B.Q.one()), MP.q_of_nat_succ_eq(k)),
      R.Ring.q_eq({Con{qk, Nil{}} : R.QEnv()}, R.QAdd{R.QC{B.Q.one()}, R.QAdd{R.QC{B.Q.one()}, R.QV{0}}}, R.QAdd{R.QC{B.Q.two()}, R.QV{0}}, {==})))

def q_sub_eq_of_add_eq(+x: B.Q, +y: B.Q, +z: B.Q, +h: B.Q.eq(B.Q.add(x, y), z)) -> B.Q.eq(y, B.Q.sub(z, x)):
  +h1 = R.Ring.q_eq({Con{x, Con{y, Nil{}}} : R.QEnv()}, R.QV{1}, R.QSub{R.QAdd{R.QV{0}, R.QV{1}}, R.QV{0}}, {==})
  B.Q.eq_trans(y, B.Q.sub(B.Q.add(x, y), x), B.Q.sub(z, x), h1, B.Q.sub_congr(B.Q.add(x, y), z, x, x, h, B.Q.eq_refl(x)))

# Constructive Nat order: a <= b  <->  exists d, a + d == b
def NatLe(+a: Nat, +b: Nat) -> Data:
  B.PEx<&2, &2, Nat, d => {Nat.add(a, d) == b : Nat}>

def NatLt(+a: Nat, +b: Nat) -> Data:
  NatLe(1n+a, b)

def nat_cmp.succ(+a1: Nat, +b1: Nat, r: B.POr<&2, &2, NatLe(a1, b1), NatLt(b1, a1)>) ->
  B.POr<&2, &2, NatLe(1n+a1, 1n+b1), NatLt(1n+b1, 1n+a1)>:
  match r:
    case B.OrL{B.ExIntro{+d, hd}}:
      B.OrL{B.ExIntro{d, Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a1, d), b1, hd)}}
    case B.OrR{B.ExIntro{+d, hd}}:
      B.OrR{B.ExIntro{d, Equal.cong(Nat, Nat, t => 1n+t, Nat.add(1n+b1, d), a1, hd)}}

def nat_cmp(+a: Nat, +b: Nat) -> B.POr<&2, &2, NatLe(a, b), NatLt(b, a)>:
  match a b:
    case 0n b: B.OrL{B.ExIntro{b, {==}}}
    case 1n+a1 0n: B.OrR{B.ExIntro{a1, {==}}}
    case 1n+a1 1n+b1: nat_cmp.succ(a1, b1, nat_cmp(a1, b1))

def nat_lt_irrefl.go(+a: Nat, +d: Nat, h: {1n+Nat.add(a, d) == a : Nat}) -> Empty:
  match a h:
    case 0n h0: nat_succ_ne_zero(d, h0)
    case 1n+a1 h1: nat_lt_irrefl.go(a1, d, nat_succ_inj(1n+Nat.add(a1, d), a1, h1))

def nat_lt_irrefl(+a: Nat, h: NatLt(a, a)) -> Empty:
  match h:
    case B.ExIntro{+d, hd}:
      nat_lt_irrefl.go(a, d, hd)

def nat_le_trans(+a: Nat, +b: Nat, +c: Nat, hab: NatLe(a, b), hbc: NatLe(b, c)) -> NatLe(a, c):
  match hab hbc:
    case B.ExIntro{+d1, hd1} B.ExIntro{+d2, hd2}:
      B.ExIntro{Nat.add(d1, d2),
        Equal.trans(Nat, Nat.add(a, Nat.add(d1, d2)), Nat.add(Nat.add(a, d1), d2), c,
          Equal.sym(Nat, Nat.add(Nat.add(a, d1), d2), Nat.add(a, Nat.add(d1, d2)), nat_add_assoc(a, d1, d2)),
          Equal.trans(Nat, Nat.add(Nat.add(a, d1), d2), Nat.add(b, d2), c,
            Equal.cong(Nat, Nat, t => Nat.add(t, d2), Nat.add(a, d1), b, hd1), hd2))}

def nat_lt_ge_absurd(+a: Nat, +b: Nat, hlt: NatLt(a, b), hle: NatLe(b, a)) -> Empty:
  match hlt hle:
    case B.ExIntro{+d1, hd1} B.ExIntro{+d2, hd2}:
      nat_lt_irrefl.go(a, Nat.add(d1, d2),
        Equal.trans(Nat, 1n+Nat.add(a, Nat.add(d1, d2)), Nat.add(1n+Nat.add(a, d1), d2), a,
          Equal.sym(Nat, Nat.add(1n+Nat.add(a, d1), d2), 1n+Nat.add(a, Nat.add(d1, d2)), nat_add_assoc(1n+a, d1, d2)),
          Equal.trans(Nat, Nat.add(1n+Nat.add(a, d1), d2), Nat.add(b, d2), a,
            Equal.cong(Nat, Nat, t => Nat.add(t, d2), 1n+Nat.add(a, d1), b, hd1), hd2)))

# Constructive Bezout GCD record
type BezoutGcd<-a: Nat, -b: Nat> is Data:
  BG{
    g: Nat,
    ka: Nat,
    kb: Nat,
    u: Nat,
    v: Nat,
    ha: {a == nat_mul(g, ka) : Nat},
    hb: {b == nat_mul(g, kb) : Nat},
    hbez: B.POr<&2, &2,
      {nat_mul(u, a) == Nat.add(g, nat_mul(v, b)) : Nat},
      {nat_mul(v, b) == Nat.add(g, nat_mul(u, a)) : Nat}>
  }

def bezout_step_le.go(+a: Nat, +b: Nat, +r: Nat, +g: Nat, +ka: Nat, +kr: Nat, +u: Nat, +v: Nat,
  ha: {a == nat_mul(g, ka) : Nat},
  hb: {b == nat_mul(g, Nat.add(ka, kr)) : Nat},
  hvb: {nat_mul(v, b) == Nat.add(nat_mul(v, a), nat_mul(v, r)) : Nat},
  hbez: B.POr<&2, &2, {nat_mul(u, a) == Nat.add(g, nat_mul(v, r)) : Nat}, {nat_mul(v, r) == Nat.add(g, nat_mul(u, a)) : Nat}>) -> BezoutGcd<a, b>:
  match hbez:
    case B.OrL{hl}:
      BG{g, ka, Nat.add(ka, kr), Nat.add(u, v), v, ha, hb, B.OrL{
        Equal.trans(Nat, nat_mul(Nat.add(u, v), a), Nat.add(nat_mul(u, a), nat_mul(v, a)), Nat.add(g, nat_mul(v, b)),
          nat_mul_add_r(u, v, a),
          Equal.trans(Nat, Nat.add(nat_mul(u, a), nat_mul(v, a)), Nat.add(Nat.add(g, nat_mul(v, r)), nat_mul(v, a)),
            Nat.add(g, nat_mul(v, b)),
            Equal.cong(Nat, Nat, t => Nat.add(t, nat_mul(v, a)), nat_mul(u, a), Nat.add(g, nat_mul(v, r)), hl),
            Equal.trans(Nat, Nat.add(Nat.add(g, nat_mul(v, r)), nat_mul(v, a)), Nat.add(g, Nat.add(nat_mul(v, r), nat_mul(v, a))),
              Nat.add(g, nat_mul(v, b)),
              nat_add_assoc(g, nat_mul(v, r), nat_mul(v, a)),
              Equal.cong(Nat, Nat, t => Nat.add(g, t), Nat.add(nat_mul(v, r), nat_mul(v, a)), nat_mul(v, b),
                Equal.trans(Nat, Nat.add(nat_mul(v, r), nat_mul(v, a)), Nat.add(nat_mul(v, a), nat_mul(v, r)), nat_mul(v, b),
                  nat_add_comm(nat_mul(v, r), nat_mul(v, a)),
                  Equal.sym(Nat, nat_mul(v, b), Nat.add(nat_mul(v, a), nat_mul(v, r)), hvb))))))}}
    case B.OrR{hr2}:
      BG{g, ka, Nat.add(ka, kr), Nat.add(u, v), v, ha, hb, B.OrR{
        Equal.trans(Nat, nat_mul(v, b), Nat.add(nat_mul(v, a), nat_mul(v, r)), Nat.add(g, nat_mul(Nat.add(u, v), a)),
          hvb,
          Equal.trans(Nat, Nat.add(nat_mul(v, a), nat_mul(v, r)), Nat.add(nat_mul(v, a), Nat.add(g, nat_mul(u, a))),
            Nat.add(g, nat_mul(Nat.add(u, v), a)),
            Equal.cong(Nat, Nat, t => Nat.add(nat_mul(v, a), t), nat_mul(v, r), Nat.add(g, nat_mul(u, a)), hr2),
            Equal.trans(Nat, Nat.add(nat_mul(v, a), Nat.add(g, nat_mul(u, a))), Nat.add(g, Nat.add(nat_mul(v, a), nat_mul(u, a))),
              Nat.add(g, nat_mul(Nat.add(u, v), a)),
              nat_add_lcomm(nat_mul(v, a), g, nat_mul(u, a)),
              Equal.cong(Nat, Nat, t => Nat.add(g, t), Nat.add(nat_mul(v, a), nat_mul(u, a)), nat_mul(Nat.add(u, v), a),
                Equal.trans(Nat, Nat.add(nat_mul(v, a), nat_mul(u, a)), Nat.add(nat_mul(u, a), nat_mul(v, a)), nat_mul(Nat.add(u, v), a),
                  nat_add_comm(nat_mul(v, a), nat_mul(u, a)),
                  Equal.sym(Nat, nat_mul(Nat.add(u, v), a), Nat.add(nat_mul(u, a), nat_mul(v, a)), nat_mul_add_r(u, v, a)))))))}}

def bezout_step_le(+a: Nat, +b: Nat, +r: Nat, +hbr: {Nat.add(a, r) == b : Nat}, bg: BezoutGcd<a, r>) -> BezoutGcd<a, b>:
  match bg:
    case BG{+g, +ka, +kr, +u, +v, +ha, +hr, hbez}:
      hb = Equal.trans(Nat, b, Nat.add(a, r), nat_mul(g, Nat.add(ka, kr)),
        Equal.sym(Nat, Nat.add(a, r), b, hbr),
        Equal.trans(Nat, Nat.add(a, r), Nat.add(nat_mul(g, ka), nat_mul(g, kr)), nat_mul(g, Nat.add(ka, kr)),
          Equal.trans(Nat, Nat.add(a, r), Nat.add(nat_mul(g, ka), r), Nat.add(nat_mul(g, ka), nat_mul(g, kr)),
            Equal.cong(Nat, Nat, t => Nat.add(t, r), a, nat_mul(g, ka), ha),
            Equal.cong(Nat, Nat, t => Nat.add(nat_mul(g, ka), t), r, nat_mul(g, kr), hr)),
          Equal.sym(Nat, nat_mul(g, Nat.add(ka, kr)), Nat.add(nat_mul(g, ka), nat_mul(g, kr)), nat_mul_add_l(g, ka, kr))))
      hvb = Equal.trans(Nat, nat_mul(v, b), nat_mul(v, Nat.add(a, r)), Nat.add(nat_mul(v, a), nat_mul(v, r)),
        Equal.cong(Nat, Nat, t => nat_mul(v, t), b, Nat.add(a, r), Equal.sym(Nat, Nat.add(a, r), b, hbr)),
        nat_mul_add_l(v, a, r))
      bezout_step_le.go(a, b, r, g, ka, kr, u, v, ha, hb, hvb, hbez)

def bezout_swap(+a: Nat, +b: Nat, bg: BezoutGcd<b, a>) -> BezoutGcd<a, b>:
  match bg:
    case BG{+g, +kb, +ka, +v, +u, +hb, +ha, hbez}:
      match hbez:
        case B.OrL{hl}: BG{g, ka, kb, u, v, ha, hb, B.OrR{hl}}
        case B.OrR{hr}: BG{g, ka, kb, u, v, ha, hb, B.OrL{hr}}

# Subtractive Euclidean Bezout algorithm terminating on fuel >= a + b
def nat_gcd_bezout.cmp(+fuel1: Nat, +a1: Nat, +b1: Nat,
  hle2: NatLe(Nat.add(1n+a1, 1n+b1), 1n+fuel1),
  cmp: B.POr<&2, &2, NatLe(1n+a1, 1n+b1), NatLt(1n+b1, 1n+a1)>,
  rec: @+x: Nat -> @+y: Nat -> NatLe(Nat.add(x, y), fuel1) -> BezoutGcd<x, y>) -> BezoutGcd<1n+a1, 1n+b1>:
  match hle2 cmp:
    case B.ExIntro{+d, hd} B.OrL{B.ExIntro{+r, +hr}}:
      hd_cut = nat_succ_inj(Nat.add(Nat.add(a1, 1n+b1), d), fuel1, hd)
      bezout_step_le(1n+a1, 1n+b1, r, hr, rec(1n+a1, r,
        B.ExIntro{Nat.add(a1, d),
          Equal.trans(Nat, Nat.add(Nat.add(1n+a1, r), Nat.add(a1, d)), Nat.add(1n+b1, Nat.add(a1, d)), fuel1,
            Equal.cong(Nat, Nat, t => Nat.add(t, Nat.add(a1, d)), Nat.add(1n+a1, r), 1n+b1, hr),
            Equal.trans(Nat, Nat.add(1n+b1, Nat.add(a1, d)), Nat.add(Nat.add(1n+b1, a1), d), fuel1,
              Equal.sym(Nat, Nat.add(Nat.add(1n+b1, a1), d), Nat.add(1n+b1, Nat.add(a1, d)), nat_add_assoc(1n+b1, a1, d)),
              Equal.trans(Nat, Nat.add(Nat.add(1n+b1, a1), d), Nat.add(Nat.add(a1, 1n+b1), d), fuel1,
                Equal.cong(Nat, Nat, t => Nat.add(t, d), Nat.add(1n+b1, a1), Nat.add(a1, 1n+b1), nat_add_comm(1n+b1, a1)),
                hd_cut)))}))
    case B.ExIntro{+d, hd} B.OrR{B.ExIntro{+r, hr}}:
      +hr_eq = Equal.trans(Nat, Nat.add(1n+b1, 1n+r), 1n+Nat.add(1n+b1, r), 1n+a1,
        nat_add_succ_r(1n+b1, r), hr)
      hd_shift = Equal.trans(Nat, 1n+Nat.add(Nat.add(1n+a1, b1), d), Nat.add(Nat.add(1n+a1, 1n+b1), d), 1n+fuel1,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(1n+a1, b1), Nat.add(1n+a1, 1n+b1),
          Equal.sym(Nat, Nat.add(1n+a1, 1n+b1), 1n+Nat.add(1n+a1, b1), nat_add_succ_r(1n+a1, b1))),
        hd)
      hd_cut = nat_succ_inj(Nat.add(Nat.add(1n+a1, b1), d), fuel1, hd_shift)
      bezout_swap(1n+a1, 1n+b1,
        bezout_step_le(1n+b1, 1n+a1, 1n+r, hr_eq, rec(1n+b1, 1n+r,
          B.ExIntro{Nat.add(b1, d),
            Equal.trans(Nat, Nat.add(Nat.add(1n+b1, 1n+r), Nat.add(b1, d)), Nat.add(1n+a1, Nat.add(b1, d)), fuel1,
              Equal.cong(Nat, Nat, t => Nat.add(t, Nat.add(b1, d)), Nat.add(1n+b1, 1n+r), 1n+a1, hr_eq),
              Equal.trans(Nat, Nat.add(1n+a1, Nat.add(b1, d)), Nat.add(Nat.add(1n+a1, b1), d), fuel1,
                Equal.sym(Nat, Nat.add(Nat.add(1n+a1, b1), d), Nat.add(1n+a1, Nat.add(b1, d)), nat_add_assoc(1n+a1, b1, d)),
                hd_cut))})))

def nat_gcd_bezout(+fuel: Nat, +a: Nat, +b: Nat, hfuel: NatLe(Nat.add(a, b), fuel)) -> BezoutGcd<a, b>:
  match fuel hfuel:
    case 0n h0:
      match h0:
        case B.ExIntro{+d, hd}:
          +hab0 = nat_add_eq_zero_l(Nat.add(a, b), d, hd)
          ha0 = nat_add_eq_zero_l(a, b, hab0)
          hb0 = nat_add_eq_zero_r(a, b, hab0)
          BG{0n, 0n, 0n, 0n, 0n, ha0, hb0, B.OrL{{==}}}
    case 1n+fuel1 hle:
      match a hle:
        case 0n _:
          BG{b, 0n, 1n, 0n, 1n,
            Equal.sym(Nat, nat_mul(b, 0n), 0n, nat_mul_zero_r(b)),
            Equal.sym(Nat, nat_mul(b, 1n), b, nat_mul_one_r(b)),
            B.OrR{Equal.trans(Nat, Nat.add(b, 0n), b, Nat.add(b, 0n), nat_add_zero_r(b), Equal.sym(Nat, Nat.add(b, 0n), b, nat_add_zero_r(b)))}}
        case 1n+a1 hle1:
          match b hle1:
            case 0n _:
              BG{1n+a1, 1n, 0n, 1n, 0n,
                Equal.sym(Nat, nat_mul(1n+a1, 1n), 1n+a1, nat_mul_one_r(1n+a1)),
                Equal.sym(Nat, nat_mul(1n+a1, 0n), 0n, nat_mul_zero_r(1n+a1)),
                B.OrL{Equal.trans(Nat, Nat.add(1n+a1, 0n), 1n+a1, Nat.add(1n+a1, 0n), nat_add_zero_r(1n+a1),
                  Equal.sym(Nat, Nat.add(1n+a1, 0n), 1n+a1, nat_add_zero_r(1n+a1)))}}
            case 1n+b1 hle2:
              nat_gcd_bezout.cmp(fuel1, a1, b1, hle2, nat_cmp(1n+a1, 1n+b1), (x => y => hf => nat_gcd_bezout(fuel1, x, y, hf)))

def gcd_bezout(+a: Nat, +b: Nat) -> BezoutGcd<a, b>:
  nat_gcd_bezout(Nat.add(a, b), a, b, B.ExIntro{0n, nat_add_zero_r(Nat.add(a, b))})

# Constructive coprimality vs common divisor >= 2
def HasCommonDivisorGe2(+a: Nat, +b: Nat) -> Data:
  B.PEx<&2, &2, Nat, g =>
    B.PAnd<&2, &2, NatLe(2n, g),
      B.PAnd<&2, &2,
        B.PEx<&2, &2, Nat, ka => {a == nat_mul(g, ka) : Nat}>,
        B.PEx<&2, &2, Nat, kb => {b == nat_mul(g, kb) : Nat}>>>>

def IsBezoutCoprime(+a: Nat, +b: Nat) -> Data:
  B.PEx<&2, &2, Nat, u => B.PEx<&2, &2, Nat, v =>
    B.POr<&2, &2,
      {nat_mul(u, a) == 1n+nat_mul(v, b) : Nat},
      {nat_mul(v, b) == 1n+nat_mul(u, a) : Nat}>>>

# DICHOTOMY FOR EVERY a >= 1, b : Nat: EITHER Bezout coprime OR common divisor g >= 2!
def nat_coprime_dichotomy.go(+a: Nat, +b: Nat, ha: NatLe(1n, a), bg: BezoutGcd<a, b>) ->
  B.POr<&2, &2, IsBezoutCoprime(a, b), HasCommonDivisorGe2(a, b)>:
  match ha bg:
    case B.ExIntro{+d, hd} BG{+g, +ka, +kb, +u, +v, +ha_eq, +hb_eq, hbez}:
      match g ha_eq hb_eq hbez:
        case 0n ha0 _ _:
          B.Empty.elim(B.POr<&2, &2, IsBezoutCoprime(a, b), HasCommonDivisorGe2(a, b)>,
            nat_succ_ne_zero(d, Equal.trans(Nat, 1n+d, a, 0n, hd, ha0)))
        case 1n _ _ hbez1:
          B.OrL{B.ExIntro{u, B.ExIntro{v, hbez1}}}
        case 2n+g1 ha2 hb2 _:
          B.OrR{B.ExIntro{2n+g1, B.AndIntro{B.ExIntro{g1, {==}},
            B.AndIntro{B.ExIntro{ka, ha2}, B.ExIntro{kb, hb2}}}}}

def nat_coprime_dichotomy(+a: Nat, +b: Nat, ha: NatLe(1n, a)) ->
  B.POr<&2, &2, IsBezoutCoprime(a, b), HasCommonDivisorGe2(a, b)>:
  nat_coprime_dichotomy.go(a, b, ha, gcd_bezout(a, b))

def bezout_coprime_no_common_div.sub.go(+g: Nat, +m: Nat, +n: Nat,
  h: {nat_mul(2n+g, m) == 1n+nat_mul(2n+g, n) : Nat},
  cmp: B.POr<&2, &2, NatLe(m, n), NatLt(n, m)>) -> Empty:
  match cmp:
    case B.OrL{B.ExIntro{+d, hd}}:
      hsum = Equal.trans(Nat, Nat.add(nat_mul(2n+g, m), nat_mul(2n+g, d)), nat_mul(2n+g, Nat.add(m, d)), nat_mul(2n+g, n),
        Equal.sym(Nat, nat_mul(2n+g, Nat.add(m, d)), Nat.add(nat_mul(2n+g, m), nat_mul(2n+g, d)), nat_mul_add_l(2n+g, m, d)),
        Equal.cong(Nat, Nat, t => nat_mul(2n+g, t), Nat.add(m, d), n, hd))
      nat_lt_irrefl.go(nat_mul(2n+g, m), nat_mul(2n+g, d),
        Equal.trans(Nat, 1n+Nat.add(nat_mul(2n+g, m), nat_mul(2n+g, d)), 1n+nat_mul(2n+g, n), nat_mul(2n+g, m),
          Equal.cong(Nat, Nat, t => 1n+t, Nat.add(nat_mul(2n+g, m), nat_mul(2n+g, d)), nat_mul(2n+g, n), hsum),
          Equal.sym(Nat, nat_mul(2n+g, m), 1n+nat_mul(2n+g, n), h)))
    case B.OrR{B.ExIntro{+d, hd}}:
      hsum = Equal.trans(Nat, Nat.add(n, 1n+d), 1n+Nat.add(n, d), m, nat_add_succ_r(n, d), hd)
      h1 = Equal.trans(Nat, Nat.add(nat_mul(2n+g, n), nat_mul(2n+g, 1n+d)), nat_mul(2n+g, Nat.add(n, 1n+d)), Nat.add(nat_mul(2n+g, n), 1n),
        Equal.sym(Nat, nat_mul(2n+g, Nat.add(n, 1n+d)), Nat.add(nat_mul(2n+g, n), nat_mul(2n+g, 1n+d)), nat_mul_add_l(2n+g, n, 1n+d)),
        Equal.trans(Nat, nat_mul(2n+g, Nat.add(n, 1n+d)), nat_mul(2n+g, m), Nat.add(nat_mul(2n+g, n), 1n),
          Equal.cong(Nat, Nat, t => nat_mul(2n+g, t), Nat.add(n, 1n+d), m, hsum),
          Equal.trans(Nat, nat_mul(2n+g, m), 1n+nat_mul(2n+g, n), Nat.add(nat_mul(2n+g, n), 1n),
            h, nat_add_comm(1n, nat_mul(2n+g, n)))))
      h2 = nat_add_cancel_l(nat_mul(2n+g, n), nat_mul(2n+g, 1n+d), 1n, h1)
      h3 = Equal.trans(Nat, Nat.add(2n+g, nat_mul(2n+g, d)), nat_mul(2n+g, 1n+d), 1n,
        Equal.sym(Nat, nat_mul(2n+g, 1n+d), Nat.add(2n+g, nat_mul(2n+g, d)), nat_mul_succ_r(2n+g, d)), h2)
      nat_succ_ne_zero(Nat.add(g, nat_mul(2n+g, d)), nat_succ_inj(1n+Nat.add(g, nat_mul(2n+g, d)), 0n, h3))

def bezout_coprime_no_common_div.sub(+g: Nat, +m: Nat, +n: Nat, h: {nat_mul(2n+g, m) == 1n+nat_mul(2n+g, n) : Nat}) -> Empty:
  bezout_coprime_no_common_div.sub.go(g, m, n, h, nat_cmp(m, n))

def bezout_coprime_no_common_div.finish(+a: Nat, +b: Nat, +g1: Nat, +u: Nat, +v: Nat, +ka: Nat, +kb: Nat,
  hua2: {nat_mul(2n+g1, nat_mul(u, ka)) == nat_mul(u, a) : Nat},
  hvb2: {nat_mul(2n+g1, nat_mul(v, kb)) == nat_mul(v, b) : Nat},
  hbez: B.POr<&2, &2, {nat_mul(u, a) == 1n+nat_mul(v, b) : Nat}, {nat_mul(v, b) == 1n+nat_mul(u, a) : Nat}>) -> Empty:
  match hbez:
    case B.OrL{hl}:
      bezout_coprime_no_common_div.sub(g1, nat_mul(u, ka), nat_mul(v, kb),
        Equal.trans(Nat, nat_mul(2n+g1, nat_mul(u, ka)), nat_mul(u, a), 1n+nat_mul(2n+g1, nat_mul(v, kb)),
          hua2,
          Equal.trans(Nat, nat_mul(u, a), 1n+nat_mul(v, b), 1n+nat_mul(2n+g1, nat_mul(v, kb)),
            hl, Equal.cong(Nat, Nat, t => 1n+t, nat_mul(v, b), nat_mul(2n+g1, nat_mul(v, kb)),
              Equal.sym(Nat, nat_mul(2n+g1, nat_mul(v, kb)), nat_mul(v, b), hvb2)))))
    case B.OrR{hr}:
      bezout_coprime_no_common_div.sub(g1, nat_mul(v, kb), nat_mul(u, ka),
        Equal.trans(Nat, nat_mul(2n+g1, nat_mul(v, kb)), nat_mul(v, b), 1n+nat_mul(2n+g1, nat_mul(u, ka)),
          hvb2,
          Equal.trans(Nat, nat_mul(v, b), 1n+nat_mul(u, a), 1n+nat_mul(2n+g1, nat_mul(u, ka)),
            hr, Equal.cong(Nat, Nat, t => 1n+t, nat_mul(u, a), nat_mul(2n+g1, nat_mul(u, ka)),
              Equal.sym(Nat, nat_mul(2n+g1, nat_mul(u, ka)), nat_mul(u, a), hua2)))))

def bezout_coprime_no_common_div(+a: Nat, +b: Nat, hcop: IsBezoutCoprime(a, b), hdiv: HasCommonDivisorGe2(a, b)) -> Empty:
  match hcop hdiv:
    case B.ExIntro{+u, B.ExIntro{+v, hbez}} B.ExIntro{+g, B.AndIntro{B.ExIntro{+g1, +hg1}, B.AndIntro{B.ExIntro{+ka, hka}, B.ExIntro{+kb, hkb}}}}:
      hua = Equal.trans(Nat, nat_mul(u, a), nat_mul(u, nat_mul(g, ka)), nat_mul(g, nat_mul(u, ka)),
        Equal.cong(Nat, Nat, t => nat_mul(u, t), a, nat_mul(g, ka), hka),
        nat_mul_lcomm(u, g, ka))
      hvb = Equal.trans(Nat, nat_mul(v, b), nat_mul(v, nat_mul(g, kb)), nat_mul(g, nat_mul(v, kb)),
        Equal.cong(Nat, Nat, t => nat_mul(v, t), b, nat_mul(g, kb), hkb),
        nat_mul_lcomm(v, g, kb))
      hua2 = Equal.trans(Nat, nat_mul(2n+g1, nat_mul(u, ka)), nat_mul(g, nat_mul(u, ka)), nat_mul(u, a),
        Equal.cong(Nat, Nat, t => nat_mul(t, nat_mul(u, ka)), 2n+g1, g, hg1),
        Equal.sym(Nat, nat_mul(u, a), nat_mul(g, nat_mul(u, ka)), hua))
      hvb2 = Equal.trans(Nat, nat_mul(2n+g1, nat_mul(v, kb)), nat_mul(g, nat_mul(v, kb)), nat_mul(v, b),
        Equal.cong(Nat, Nat, t => nat_mul(t, nat_mul(v, kb)), 2n+g1, g, hg1),
        Equal.sym(Nat, nat_mul(v, b), nat_mul(g, nat_mul(v, kb)), hvb))
      bezout_coprime_no_common_div.finish(a, b, g1, u, v, ka, kb, hua2, hvb2, hbez)

# EUCLID'S PROPER-MULTIPLE IMPOSSIBILITY (0 < p < a and gcd(a,b) = 1 => p*b != q*a)
def mul_diff_eq_proper_absurd.go(+a: Nat, +p: Nat, +m: Nat, +n: Nat,
  hp_pos: NatLe(1n, p), hp_lt: NatLt(p, a), h: {nat_mul(m, a) == Nat.add(p, nat_mul(n, a)) : Nat},
  cmp: B.POr<&2, &2, NatLe(m, n), NatLt(n, m)>) -> Empty:
  match hp_pos cmp:
    case B.ExIntro{+r, hr} B.OrL{B.ExIntro{+d, hd}}:
      hna = Equal.trans(Nat, nat_mul(n, a), nat_mul(Nat.add(m, d), a), Nat.add(nat_mul(m, a), nat_mul(d, a)),
        Equal.cong(Nat, Nat, t => nat_mul(t, a), n, Nat.add(m, d), Equal.sym(Nat, Nat.add(m, d), n, hd)),
        nat_mul_add_r(m, d, a))
      h1 = Equal.trans(Nat, Nat.add(nat_mul(m, a), 0n), nat_mul(m, a), Nat.add(nat_mul(m, a), Nat.add(p, nat_mul(d, a))),
        nat_add_zero_r(nat_mul(m, a)),
        Equal.trans(Nat, nat_mul(m, a), Nat.add(p, nat_mul(n, a)), Nat.add(nat_mul(m, a), Nat.add(p, nat_mul(d, a))),
          h,
          Equal.trans(Nat, Nat.add(p, nat_mul(n, a)), Nat.add(p, Nat.add(nat_mul(m, a), nat_mul(d, a))),
            Nat.add(nat_mul(m, a), Nat.add(p, nat_mul(d, a))),
            Equal.cong(Nat, Nat, t => Nat.add(p, t), nat_mul(n, a), Nat.add(nat_mul(m, a), nat_mul(d, a)), hna),
            nat_add_lcomm(p, nat_mul(m, a), nat_mul(d, a)))))
      h2 = nat_add_cancel_l(nat_mul(m, a), 0n, Nat.add(p, nat_mul(d, a)), h1)
      hp0 = nat_add_eq_zero_l(p, nat_mul(d, a), Equal.sym(Nat, 0n, Nat.add(p, nat_mul(d, a)), h2))
      nat_succ_ne_zero(r, Equal.trans(Nat, 1n+r, p, 0n, hr, hp0))
    case _ B.OrR{B.ExIntro{+d, hd}}:
      hsum = Equal.trans(Nat, Nat.add(n, 1n+d), 1n+Nat.add(n, d), m, nat_add_succ_r(n, d), hd)
      h1 = Equal.trans(Nat, Nat.add(nat_mul(n, a), nat_mul(1n+d, a)), nat_mul(Nat.add(n, 1n+d), a), Nat.add(nat_mul(n, a), p),
        Equal.sym(Nat, nat_mul(Nat.add(n, 1n+d), a), Nat.add(nat_mul(n, a), nat_mul(1n+d, a)), nat_mul_add_r(n, 1n+d, a)),
        Equal.trans(Nat, nat_mul(Nat.add(n, 1n+d), a), nat_mul(m, a), Nat.add(nat_mul(n, a), p),
          Equal.cong(Nat, Nat, t => nat_mul(t, a), Nat.add(n, 1n+d), m, hsum),
          Equal.trans(Nat, nat_mul(m, a), Nat.add(p, nat_mul(n, a)), Nat.add(nat_mul(n, a), p),
            h, nat_add_comm(p, nat_mul(n, a)))))
      h2 = nat_add_cancel_l(nat_mul(n, a), nat_mul(1n+d, a), p, h1)
      nat_lt_ge_absurd(p, a, hp_lt, B.ExIntro{nat_mul(d, a), h2})

def mul_diff_eq_proper_absurd(+a: Nat, +p: Nat, +m: Nat, +n: Nat,
  hp_pos: NatLe(1n, p), hp_lt: NatLt(p, a), h: {nat_mul(m, a) == Nat.add(p, nat_mul(n, a)) : Nat}) -> Empty:
  mul_diff_eq_proper_absurd.go(a, p, m, n, hp_pos, hp_lt, h, nat_cmp(m, n))

def coprime_no_proper_multiple.go(+a: Nat, +b: Nat, +p: Nat, +q: Nat, +u: Nat, +v: Nat,
  hp_pos: NatLe(1n, p), hp_lt: NatLt(p, a),
  hpvb: {nat_mul(p, nat_mul(v, b)) == nat_mul(nat_mul(v, q), a) : Nat},
  hbez: B.POr<&2, &2, {nat_mul(u, a) == 1n+nat_mul(v, b) : Nat}, {nat_mul(v, b) == 1n+nat_mul(u, a) : Nat}>) -> Empty:
  match hbez:
    case B.OrL{hl}:
      h1 = Equal.trans(Nat, nat_mul(nat_mul(p, u), a), nat_mul(p, nat_mul(u, a)), Nat.add(p, nat_mul(nat_mul(v, q), a)),
        nat_mul_assoc(p, u, a),
        Equal.trans(Nat, nat_mul(p, nat_mul(u, a)), nat_mul(p, 1n+nat_mul(v, b)), Nat.add(p, nat_mul(nat_mul(v, q), a)),
          Equal.cong(Nat, Nat, t => nat_mul(p, t), nat_mul(u, a), 1n+nat_mul(v, b), hl),
          Equal.trans(Nat, nat_mul(p, 1n+nat_mul(v, b)), Nat.add(p, nat_mul(p, nat_mul(v, b))), Nat.add(p, nat_mul(nat_mul(v, q), a)),
            nat_mul_succ_r(p, nat_mul(v, b)),
            Equal.cong(Nat, Nat, t => Nat.add(p, t), nat_mul(p, nat_mul(v, b)), nat_mul(nat_mul(v, q), a), hpvb))))
      mul_diff_eq_proper_absurd(a, p, nat_mul(p, u), nat_mul(v, q), hp_pos, hp_lt, h1)
    case B.OrR{hr}:
      h1 = Equal.trans(Nat, nat_mul(nat_mul(v, q), a), nat_mul(p, nat_mul(v, b)), Nat.add(p, nat_mul(nat_mul(p, u), a)),
        Equal.sym(Nat, nat_mul(p, nat_mul(v, b)), nat_mul(nat_mul(v, q), a), hpvb),
        Equal.trans(Nat, nat_mul(p, nat_mul(v, b)), nat_mul(p, 1n+nat_mul(u, a)), Nat.add(p, nat_mul(nat_mul(p, u), a)),
          Equal.cong(Nat, Nat, t => nat_mul(p, t), nat_mul(v, b), 1n+nat_mul(u, a), hr),
          Equal.trans(Nat, nat_mul(p, 1n+nat_mul(u, a)), Nat.add(p, nat_mul(p, nat_mul(u, a))), Nat.add(p, nat_mul(nat_mul(p, u), a)),
            nat_mul_succ_r(p, nat_mul(u, a)),
            Equal.cong(Nat, Nat, t => Nat.add(p, t), nat_mul(p, nat_mul(u, a)), nat_mul(nat_mul(p, u), a),
              Equal.sym(Nat, nat_mul(nat_mul(p, u), a), nat_mul(p, nat_mul(u, a)), nat_mul_assoc(p, u, a))))))
      mul_diff_eq_proper_absurd(a, p, nat_mul(v, q), nat_mul(p, u), hp_pos, hp_lt, h1)

def coprime_no_proper_multiple(+a: Nat, +b: Nat, +p: Nat, +q: Nat,
  hcop: IsBezoutCoprime(a, b), hp_pos: NatLe(1n, p), hp_lt: NatLt(p, a),
  heq: {nat_mul(p, b) == nat_mul(q, a) : Nat}) -> Empty:
  match hcop:
    case B.ExIntro{+u, B.ExIntro{+v, hbez}}:
      hpvb = Equal.trans(Nat, nat_mul(p, nat_mul(v, b)), nat_mul(v, nat_mul(p, b)), nat_mul(nat_mul(v, q), a),
        nat_mul_lcomm(p, v, b),
        Equal.trans(Nat, nat_mul(v, nat_mul(p, b)), nat_mul(v, nat_mul(q, a)), nat_mul(nat_mul(v, q), a),
          Equal.cong(Nat, Nat, t => nat_mul(v, t), nat_mul(p, b), nat_mul(q, a), heq),
          Equal.sym(Nat, nat_mul(nat_mul(v, q), a), nat_mul(v, nat_mul(q, a)), nat_mul_assoc(v, q, a))))
      coprime_no_proper_multiple.go(a, b, p, q, u, v, hp_pos, hp_lt, hpvb, hbez)

# Helper: if qy == qx + (1 + qd) with qd >= 0 then (qx - qy)^2 >= 1
def sq_diff_ge_one_of_step(+qx: B.Q, +qy: B.Q, +qd: B.Q,
  +hqd_nn: B.Q.nonneg(qd), +hsum: B.Q.eq(qy, B.Q.add(qx, B.Q.add(B.Q.one(), qd)))) ->
  B.Q.le(B.Q.one(), B.Q.sq(B.Q.sub(qx, qy))):
  +hs1 = B.Q.sub_congr(qx, qx, qy, B.Q.add(qx, B.Q.add(B.Q.one(), qd)), B.Q.eq_refl(qx), hsum)
  +hsq = B.Q.mul_congr(B.Q.sub(qx, qy), B.Q.sub(qx, B.Q.add(qx, B.Q.add(B.Q.one(), qd))),
    B.Q.sub(qx, qy), B.Q.sub(qx, B.Q.add(qx, B.Q.add(B.Q.one(), qd))), hs1, hs1)
  +hsub_eq = B.Q.eq_trans(
    B.Q.sub(B.Q.sq(B.Q.sub(qx, qy)), B.Q.one()),
    B.Q.sub(B.Q.sq(B.Q.sub(qx, B.Q.add(qx, B.Q.add(B.Q.one(), qd)))), B.Q.one()),
    B.Q.mul(qd, B.Q.add(B.Q.two(), qd)),
    B.Q.sub_congr(B.Q.sq(B.Q.sub(qx, qy)), B.Q.sq(B.Q.sub(qx, B.Q.add(qx, B.Q.add(B.Q.one(), qd)))), B.Q.one(), B.Q.one(), hsq, B.Q.eq_refl(B.Q.one())),
    R.Ring.q_eq({Con{qx, Con{qd, Nil{}}} : R.QEnv()},
      R.QSub{R.QExpr.sq(R.QSub{R.QV{0}, R.QAdd{R.QV{0}, R.QAdd{R.QC{B.Q.one()}, R.QV{1}}}}), R.QC{B.Q.one()}},
      R.QMul{R.QV{1}, R.QAdd{R.QC{B.Q.two()}, R.QV{1}}}, {==}))
  +hprod_nn = B.Q.mul_nonneg(qd, B.Q.add(B.Q.two(), qd), hqd_nn, B.Q.add_nonneg(B.Q.two(), qd, q_nonneg_two(), hqd_nn))
  B.Q.le_of_nonneg_sub(B.Q.one(), B.Q.sq(B.Q.sub(qx, qy)),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(qd, B.Q.add(B.Q.two(), qd)), B.Q.sub(B.Q.sq(B.Q.sub(qx, qy)), B.Q.one()),
      B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(B.Q.sub(B.Q.sq(B.Q.sub(qx, qy)), B.Q.one()), B.Q.mul(qd, B.Q.add(B.Q.two(), qd)), hsub_eq), hprod_nn))

# Non-equality in Nat implies squared difference >= 1 in Q!
def nat_ne_imp_sq_diff_ge_one.go(+x: Nat, +y: Nat, hne: {x == y : Nat} -> Empty,
  cmp: B.POr<&2, &2, NatLe(x, y), NatLt(y, x)>) ->
  B.Q.le(B.Q.one(), B.Q.sq(B.Q.sub(CM.q_of_nat(x), CM.q_of_nat(y)))):
  match cmp:
    case B.OrL{B.ExIntro{+d, hd}}:
      match d hd:
        case 0n h0:
          B.Empty.elim(B.Q.le(B.Q.one(), B.Q.sq(B.Q.sub(CM.q_of_nat(x), CM.q_of_nat(y)))),
            hne(Equal.trans(Nat, x, Nat.add(x, 0n), y, Equal.sym(Nat, Nat.add(x, 0n), x, nat_add_zero_r(x)), h0)))
        case 1n+d1 hd1:
          +hsum = B.Q.eq_trans(CM.q_of_nat(y), CM.q_of_nat(Nat.add(x, 1n+d1)),
            B.Q.add(CM.q_of_nat(x), B.Q.add(B.Q.one(), CM.q_of_nat(d1))),
            q_of_nat_congr(y, Nat.add(x, 1n+d1), Equal.sym(Nat, Nat.add(x, 1n+d1), y, hd1)),
            B.Q.eq_trans(CM.q_of_nat(Nat.add(x, 1n+d1)), B.Q.add(CM.q_of_nat(x), CM.q_of_nat(1n+d1)),
              B.Q.add(CM.q_of_nat(x), B.Q.add(B.Q.one(), CM.q_of_nat(d1))),
              MP.q_of_nat_add(x, 1n+d1),
              B.Q.add_congr(CM.q_of_nat(x), CM.q_of_nat(x), CM.q_of_nat(1n+d1), B.Q.add(B.Q.one(), CM.q_of_nat(d1)),
                B.Q.eq_refl(CM.q_of_nat(x)), MP.q_of_nat_succ_eq(d1))))
          sq_diff_ge_one_of_step(CM.q_of_nat(x), CM.q_of_nat(y), CM.q_of_nat(d1), MP.q_of_nat_nonneg(d1), hsum)
    case B.OrR{B.ExIntro{+d1, hd1}}:
      +hx_eq = Equal.trans(Nat, x, 1n+Nat.add(y, d1), Nat.add(y, 1n+d1),
        Equal.sym(Nat, 1n+Nat.add(y, d1), x, hd1),
        Equal.sym(Nat, Nat.add(y, 1n+d1), 1n+Nat.add(y, d1), nat_add_succ_r(y, d1)))
      +hsum = B.Q.eq_trans(CM.q_of_nat(x), CM.q_of_nat(Nat.add(y, 1n+d1)),
        B.Q.add(CM.q_of_nat(y), B.Q.add(B.Q.one(), CM.q_of_nat(d1))),
        q_of_nat_congr(x, Nat.add(y, 1n+d1), hx_eq),
        B.Q.eq_trans(CM.q_of_nat(Nat.add(y, 1n+d1)), B.Q.add(CM.q_of_nat(y), CM.q_of_nat(1n+d1)),
          B.Q.add(CM.q_of_nat(y), B.Q.add(B.Q.one(), CM.q_of_nat(d1))),
          MP.q_of_nat_add(y, 1n+d1),
          B.Q.add_congr(CM.q_of_nat(y), CM.q_of_nat(y), CM.q_of_nat(1n+d1), B.Q.add(B.Q.one(), CM.q_of_nat(d1)),
            B.Q.eq_refl(CM.q_of_nat(y)), MP.q_of_nat_succ_eq(d1))))
      +hge = sq_diff_ge_one_of_step(CM.q_of_nat(y), CM.q_of_nat(x), CM.q_of_nat(d1), MP.q_of_nat_nonneg(d1), hsum)
      B.Q.le_rw(B.Q.one(), B.Q.one(),
        B.Q.sq(B.Q.sub(CM.q_of_nat(y), CM.q_of_nat(x))), B.Q.sq(B.Q.sub(CM.q_of_nat(x), CM.q_of_nat(y))),
        B.Q.eq_refl(B.Q.one()),
        R.Ring.q_eq({Con{CM.q_of_nat(x), Con{CM.q_of_nat(y), Nil{}}} : R.QEnv()},
          R.QExpr.sq(R.QSub{R.QV{1}, R.QV{0}}), R.QExpr.sq(R.QSub{R.QV{0}, R.QV{1}}), {==}),
        hge)

def nat_ne_imp_sq_diff_ge_one(+x: Nat, +y: Nat, hne: {x == y : Nat} -> Empty) ->
  B.Q.le(B.Q.one(), B.Q.sq(B.Q.sub(CM.q_of_nat(x), CM.q_of_nat(y)))):
  nat_ne_imp_sq_diff_ge_one.go(x, y, hne, nat_cmp(x, y))

# ----------------------------------------------------------------------------
# 2. Actual Weighted Graph Construction of Complete Bipartite K_{a,b}
# ----------------------------------------------------------------------------

def list_append_wv(+xs: List<&2, Ch.WVertex>, +ys: List<&2, Ch.WVertex>) -> List<&2, Ch.WVertex>:
  match xs:
    case Nil{}: ys
    case Con{x, rest}: Con{x, list_append_wv(rest, ys)}

def list_append_we(+xs: List<&2, Ch.WEdge>, +ys: List<&2, Ch.WEdge>) -> List<&2, Ch.WEdge>:
  match xs:
    case Nil{}: ys
    case Con{x, rest}: Con{x, list_append_we(rest, ys)}

def range_vs(+len: Nat, +start: Nat, +deg: B.Q) -> List<&2, Ch.WVertex>:
  match len:
    case 0n: Nil{}
    case 1n+k: Con{Ch.WV{start, deg}, range_vs(k, 1n+start, deg)}

def kbip_vs(+a: Nat, +b: Nat) -> List<&2, Ch.WVertex>:
  list_append_wv(range_vs(a, 0n, CM.q_of_nat(b)), range_vs(b, a, CM.q_of_nat(a)))

def star_es(+len: Nat, +u: Nat, +vstart: Nat) -> List<&2, Ch.WEdge>:
  match len:
    case 0n: Nil{}
    case 1n+k: Con{Ch.WE{u, vstart, B.Q.one()}, star_es(k, u, 1n+vstart)}

def kbip_es_go(+lenA: Nat, +uStart: Nat, +vStart: Nat, +b: Nat) -> List<&2, Ch.WEdge>:
  match lenA:
    case 0n: Nil{}
    case 1n+k: list_append_we(star_es(b, uStart, vStart), kbip_es_go(k, 1n+uStart, vStart, b))

def kbip_es(+a: Nat, +b: Nat) -> List<&2, Ch.WEdge>:
  kbip_es_go(a, 0n, a, b)

# Counting vertices selected by `inA` in [start, start + len)
def count_range.step(+hit: Bool, +rest: Nat) -> Nat:
  match hit:
    case True{}: 1n+rest
    case False{}: rest

def count_range(~inA: Nat -> Bool, +len: Nat, +target: Bool, +start: Nat) -> Nat:
  match len:
    case 0n: 0n
    case 1n+k: count_range.step(Bool.not(Bool.xor(inA(start), target)), count_range(~inA, k, target, 1n+start))

def count_range_partition.step(+b: Bool, +ct: Nat, +cf: Nat, +k: Nat, ih: {Nat.add(ct, cf) == k : Nat}) ->
  {Nat.add(count_range.step(Bool.not(Bool.xor(b, True{})), ct), count_range.step(Bool.not(Bool.xor(b, False{})), cf)) == 1n+k : Nat}:
  match b:
    case True{}: Equal.cong(Nat, Nat, t => 1n+t, Nat.add(ct, cf), k, ih)
    case False{}:
      Equal.trans(Nat, Nat.add(ct, 1n+cf), 1n+Nat.add(ct, cf), 1n+k,
        nat_add_succ_r(ct, cf), Equal.cong(Nat, Nat, t => 1n+t, Nat.add(ct, cf), k, ih))

def count_range_partition(~inA: Nat -> Bool, +len: Nat, +start: Nat) ->
  {Nat.add(count_range(~inA, len, True{}, start), count_range(~inA, len, False{}, start)) == len : Nat}:
  match len:
    case 0n: {==}
    case 1n+k:
      count_range_partition.step(inA(start), count_range(~inA, k, True{}, 1n+start),
        count_range(~inA, k, False{}, 1n+start), k, count_range_partition(~inA, k, 1n+start))

def vol_side_append.step(+hit: Bool, +d: B.Q, +vab: B.Q, +va: B.Q, +vb: B.Q,
  +ih: B.Q.eq(vab, B.Q.add(va, vb))) ->
  B.Q.eq(Ch.vol_side.step(hit, d, vab), B.Q.add(Ch.vol_side.step(hit, d, va), vb)):
  match hit:
    case True{}:
      B.Q.eq_trans(B.Q.add(d, vab), B.Q.add(d, B.Q.add(va, vb)), B.Q.add(B.Q.add(d, va), vb),
        B.Q.add_congr(d, d, vab, B.Q.add(va, vb), B.Q.eq_refl(d), ih),
        B.Q.eq_sym(B.Q.add(B.Q.add(d, va), vb), B.Q.add(d, B.Q.add(va, vb)), B.Q.add_assoc(d, va, vb)))
    case False{}: ih

def vol_side_append(~inA: Nat -> Bool, +target: Bool, +xs: List<&2, Ch.WVertex>, +ys: List<&2, Ch.WVertex>) ->
  B.Q.eq(Ch.vol_side(~inA, target, list_append_wv(xs, ys)),
         B.Q.add(Ch.vol_side(~inA, target, xs), Ch.vol_side(~inA, target, ys))):
  match xs:
    case Nil{}:
      B.Q.eq_sym(B.Q.add(B.Q.zero(), Ch.vol_side(~inA, target, ys)), Ch.vol_side(~inA, target, ys),
        B.Q.add_zero_l(Ch.vol_side(~inA, target, ys)))
    case Con{Ch.WV{+u, +d}, +rest}:
      vol_side_append.step(Bool.not(Bool.xor(inA(u), target)), d,
        Ch.vol_side(~inA, target, list_append_wv(rest, ys)),
        Ch.vol_side(~inA, target, rest), Ch.vol_side(~inA, target, ys),
        vol_side_append(~inA, target, rest, ys))

def vol_side_range.step(+hit: Bool, +d: B.Q, +vr: B.Q, +ck: Nat,
  +ih: B.Q.eq(vr, B.Q.mul(CM.q_of_nat(ck), d))) ->
  B.Q.eq(Ch.vol_side.step(hit, d, vr), B.Q.mul(CM.q_of_nat(count_range.step(hit, ck)), d)):
  match hit:
    case True{}:
      +qc = CM.q_of_nat(ck)
      +h1 = B.Q.add_congr(d, d, vr, B.Q.mul(qc, d), B.Q.eq_refl(d), ih)
      +h2 = R.Ring.q_eq({Con{d, Con{qc, Nil{}}} : R.QEnv()},
        R.QAdd{R.QV{0}, R.QMul{R.QV{1}, R.QV{0}}},
        R.QMul{R.QAdd{R.QC{B.Q.one()}, R.QV{1}}, R.QV{0}}, {==})
      +h3 = B.Q.mul_congr(B.Q.add(B.Q.one(), qc), CM.q_of_nat(1n+ck), d, d,
        B.Q.eq_sym(CM.q_of_nat(1n+ck), B.Q.add(B.Q.one(), qc), MP.q_of_nat_succ_eq(ck)), B.Q.eq_refl(d))
      B.Q.eq_trans(B.Q.add(d, vr), B.Q.add(d, B.Q.mul(qc, d)), B.Q.mul(CM.q_of_nat(1n+ck), d),
        h1, B.Q.eq_trans(B.Q.add(d, B.Q.mul(qc, d)), B.Q.mul(B.Q.add(B.Q.one(), qc), d), B.Q.mul(CM.q_of_nat(1n+ck), d), h2, h3))
    case False{}: ih

def vol_side_range(~inA: Nat -> Bool, +len: Nat, +target: Bool, +start: Nat, +d: B.Q) ->
  B.Q.eq(Ch.vol_side(~inA, target, range_vs(len, start, d)),
         B.Q.mul(CM.q_of_nat(count_range(~inA, len, target, start)), d)):
  match len:
    case 0n:
      B.Q.eq_sym(B.Q.mul(B.Q.zero(), d), B.Q.zero(), B.Q.mul_zero_l(d))
    case 1n+k:
      vol_side_range.step(Bool.not(Bool.xor(inA(start), target)), d,
        Ch.vol_side(~inA, target, range_vs(k, 1n+start, d)),
        count_range(~inA, k, target, 1n+start),
        vol_side_range(~inA, k, target, 1n+start, d))

def cut_weight_append.step(+crosses: Bool, +w: B.Q, +cab: B.Q, +ca: B.Q, +cb: B.Q,
  +ih: B.Q.eq(cab, B.Q.add(ca, cb))) ->
  B.Q.eq(Ch.cut_weight.step(crosses, w, cab), B.Q.add(Ch.cut_weight.step(crosses, w, ca), cb)):
  match crosses:
    case True{}:
      B.Q.eq_trans(B.Q.add(w, cab), B.Q.add(w, B.Q.add(ca, cb)), B.Q.add(B.Q.add(w, ca), cb),
        B.Q.add_congr(w, w, cab, B.Q.add(ca, cb), B.Q.eq_refl(w), ih),
        B.Q.eq_sym(B.Q.add(B.Q.add(w, ca), cb), B.Q.add(w, B.Q.add(ca, cb)), B.Q.add_assoc(w, ca, cb)))
    case False{}: ih

def cut_weight_append(~inA: Nat -> Bool, +xs: List<&2, Ch.WEdge>, +ys: List<&2, Ch.WEdge>) ->
  B.Q.eq(Ch.cut_weight(~inA, list_append_we(xs, ys)),
         B.Q.add(Ch.cut_weight(~inA, xs), Ch.cut_weight(~inA, ys))):
  match xs:
    case Nil{}:
      B.Q.eq_sym(B.Q.add(B.Q.zero(), Ch.cut_weight(~inA, ys)), Ch.cut_weight(~inA, ys),
        B.Q.add_zero_l(Ch.cut_weight(~inA, ys)))
    case Con{Ch.WE{+u, +v, +w}, +rest}:
      cut_weight_append.step(Bool.xor(inA(u), inA(v)), w,
        Ch.cut_weight(~inA, list_append_we(rest, ys)),
        Ch.cut_weight(~inA, rest), Ch.cut_weight(~inA, ys),
        cut_weight_append(~inA, rest, ys))

def cut_weight_star.step(+bu: Bool, +bv: Bool, +cr: B.Q, +ck: Nat,
  +ih: B.Q.eq(cr, CM.q_of_nat(ck))) ->
  B.Q.eq(Ch.cut_weight.step(Bool.xor(bu, bv), B.Q.one(), cr),
         CM.q_of_nat(count_range.step(Bool.not(Bool.xor(bv, Bool.not(bu))), ck))):
  match bu bv:
    case True{} True{}: ih
    case False{} False{}: ih
    case True{} False{}:
      B.Q.eq_trans(B.Q.add(B.Q.one(), cr), B.Q.add(B.Q.one(), CM.q_of_nat(ck)), CM.q_of_nat(1n+ck),
        B.Q.add_congr(B.Q.one(), B.Q.one(), cr, CM.q_of_nat(ck), B.Q.eq_refl(B.Q.one()), ih),
        B.Q.eq_sym(CM.q_of_nat(1n+ck), B.Q.add(B.Q.one(), CM.q_of_nat(ck)), MP.q_of_nat_succ_eq(ck)))
    case False{} True{}:
      B.Q.eq_trans(B.Q.add(B.Q.one(), cr), B.Q.add(B.Q.one(), CM.q_of_nat(ck)), CM.q_of_nat(1n+ck),
        B.Q.add_congr(B.Q.one(), B.Q.one(), cr, CM.q_of_nat(ck), B.Q.eq_refl(B.Q.one()), ih),
        B.Q.eq_sym(CM.q_of_nat(1n+ck), B.Q.add(B.Q.one(), CM.q_of_nat(ck)), MP.q_of_nat_succ_eq(ck)))

def cut_weight_star(~inA: Nat -> Bool, +len: Nat, +u: Nat, +vstart: Nat) ->
  B.Q.eq(Ch.cut_weight(~inA, star_es(len, u, vstart)),
         CM.q_of_nat(count_range(~inA, len, Bool.not(inA(u)), vstart))):
  match len:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+k:
      cut_weight_star.step(inA(u), inA(vstart),
        Ch.cut_weight(~inA, star_es(k, u, 1n+vstart)),
        count_range(~inA, k, Bool.not(inA(u)), 1n+vstart),
        cut_weight_star(~inA, k, u, 1n+vstart))

def bool_pick(+b: Bool, +t: B.Q, +f: B.Q) -> B.Q:
  match b:
    case True{}: t
    case False{}: f

def cut_weight_kbip_go.step(+bu: Bool, +call: B.Q, +cs: B.Q, +cr: B.Q,
  +pt: Nat, +pf: Nat, +qt: B.Q, +qf: B.Q,
  +happ: B.Q.eq(call, B.Q.add(cs, cr)),
  +hstar: B.Q.eq(cs, bool_pick(bu, qf, qt)),
  +ih: B.Q.eq(cr, B.Q.add(B.Q.mul(CM.q_of_nat(pt), qf), B.Q.mul(CM.q_of_nat(pf), qt)))) ->
  B.Q.eq(call,
    B.Q.add(
      B.Q.mul(CM.q_of_nat(count_range.step(Bool.not(Bool.xor(bu, True{})), pt)), qf),
      B.Q.mul(CM.q_of_nat(count_range.step(Bool.not(Bool.xor(bu, False{})), pf)), qt))):
  match bu hstar:
    case True{} hst:
      +qpt = CM.q_of_nat(pt)
      +qpf = CM.q_of_nat(pf)
      +h1 = B.Q.eq_trans(call, B.Q.add(cs, cr),
        B.Q.add(qf, B.Q.add(B.Q.mul(qpt, qf), B.Q.mul(qpf, qt))),
        happ, B.Q.add_congr(cs, qf, cr, B.Q.add(B.Q.mul(qpt, qf), B.Q.mul(qpf, qt)), hst, ih))
      +h2 = R.Ring.q_eq({Con{qpt, Con{qpf, Con{qt, Con{qf, Nil{}}}}} : R.QEnv()},
        R.QAdd{R.QV{3}, R.QAdd{R.QMul{R.QV{0}, R.QV{3}}, R.QMul{R.QV{1}, R.QV{2}}}},
        R.QAdd{R.QMul{R.QAdd{R.QC{B.Q.one()}, R.QV{0}}, R.QV{3}}, R.QMul{R.QV{1}, R.QV{2}}}, {==})
      +h3 = B.Q.add_congr(
        B.Q.mul(B.Q.add(B.Q.one(), qpt), qf), B.Q.mul(CM.q_of_nat(1n+pt), qf),
        B.Q.mul(qpf, qt), B.Q.mul(qpf, qt),
        B.Q.mul_congr(B.Q.add(B.Q.one(), qpt), CM.q_of_nat(1n+pt), qf, qf,
          B.Q.eq_sym(CM.q_of_nat(1n+pt), B.Q.add(B.Q.one(), qpt), MP.q_of_nat_succ_eq(pt)), B.Q.eq_refl(qf)),
        B.Q.eq_refl(B.Q.mul(qpf, qt)))
      B.Q.eq_trans(call, B.Q.add(qf, B.Q.add(B.Q.mul(qpt, qf), B.Q.mul(qpf, qt))),
        B.Q.add(B.Q.mul(CM.q_of_nat(1n+pt), qf), B.Q.mul(qpf, qt)), h1,
        B.Q.eq_trans(B.Q.add(qf, B.Q.add(B.Q.mul(qpt, qf), B.Q.mul(qpf, qt))),
          B.Q.add(B.Q.mul(B.Q.add(B.Q.one(), qpt), qf), B.Q.mul(qpf, qt)),
          B.Q.add(B.Q.mul(CM.q_of_nat(1n+pt), qf), B.Q.mul(qpf, qt)), h2, h3))
    case False{} hst:
      +qpt = CM.q_of_nat(pt)
      +qpf = CM.q_of_nat(pf)
      +h1 = B.Q.eq_trans(call, B.Q.add(cs, cr),
        B.Q.add(qt, B.Q.add(B.Q.mul(qpt, qf), B.Q.mul(qpf, qt))),
        happ, B.Q.add_congr(cs, qt, cr, B.Q.add(B.Q.mul(qpt, qf), B.Q.mul(qpf, qt)), hst, ih))
      +h2 = R.Ring.q_eq({Con{qpt, Con{qpf, Con{qt, Con{qf, Nil{}}}}} : R.QEnv()},
        R.QAdd{R.QV{2}, R.QAdd{R.QMul{R.QV{0}, R.QV{3}}, R.QMul{R.QV{1}, R.QV{2}}}},
        R.QAdd{R.QMul{R.QV{0}, R.QV{3}}, R.QMul{R.QAdd{R.QC{B.Q.one()}, R.QV{1}}, R.QV{2}}}, {==})
      +h3 = B.Q.add_congr(
        B.Q.mul(qpt, qf), B.Q.mul(qpt, qf),
        B.Q.mul(B.Q.add(B.Q.one(), qpf), qt), B.Q.mul(CM.q_of_nat(1n+pf), qt),
        B.Q.eq_refl(B.Q.mul(qpt, qf)),
        B.Q.mul_congr(B.Q.add(B.Q.one(), qpf), CM.q_of_nat(1n+pf), qt, qt,
          B.Q.eq_sym(CM.q_of_nat(1n+pf), B.Q.add(B.Q.one(), qpf), MP.q_of_nat_succ_eq(pf)), B.Q.eq_refl(qt)))
      B.Q.eq_trans(call, B.Q.add(qt, B.Q.add(B.Q.mul(qpt, qf), B.Q.mul(qpf, qt))),
        B.Q.add(B.Q.mul(qpt, qf), B.Q.mul(CM.q_of_nat(1n+pf), qt)), h1,
        B.Q.eq_trans(B.Q.add(qt, B.Q.add(B.Q.mul(qpt, qf), B.Q.mul(qpf, qt))),
          B.Q.add(B.Q.mul(qpt, qf), B.Q.mul(B.Q.add(B.Q.one(), qpf), qt)),
          B.Q.add(B.Q.mul(qpt, qf), B.Q.mul(CM.q_of_nat(1n+pf), qt)), h2, h3))

def cut_weight_star_branch.go(~inA: Nat -> Bool, +bu: Bool, +b: Nat, +u: Nat, +vStart: Nat,
  +hs: B.Q.eq(Ch.cut_weight(~inA, star_es(b, u, vStart)), CM.q_of_nat(count_range(~inA, b, Bool.not(bu), vStart)))) ->
  B.Q.eq(Ch.cut_weight(~inA, star_es(b, u, vStart)),
         bool_pick(bu, CM.q_of_nat(count_range(~inA, b, False{}, vStart)), CM.q_of_nat(count_range(~inA, b, True{}, vStart)))):
  match bu hs:
    case True{} h1: h1
    case False{} h1: h1

def cut_weight_star_branch(~inA: Nat -> Bool, +b: Nat, +u: Nat, +vStart: Nat) ->
  B.Q.eq(Ch.cut_weight(~inA, star_es(b, u, vStart)),
         bool_pick(inA(u), CM.q_of_nat(count_range(~inA, b, False{}, vStart)), CM.q_of_nat(count_range(~inA, b, True{}, vStart)))):
  cut_weight_star_branch.go(~inA, inA(u), b, u, vStart, cut_weight_star(~inA, b, u, vStart))

def cut_weight_kbip_go(~inA: Nat -> Bool, +lenA: Nat, +uStart: Nat, +vStart: Nat, +b: Nat) ->
  B.Q.eq(Ch.cut_weight(~inA, kbip_es_go(lenA, uStart, vStart, b)),
         B.Q.add(
           B.Q.mul(CM.q_of_nat(count_range(~inA, lenA, True{}, uStart)), CM.q_of_nat(count_range(~inA, b, False{}, vStart))),
           B.Q.mul(CM.q_of_nat(count_range(~inA, lenA, False{}, uStart)), CM.q_of_nat(count_range(~inA, b, True{}, vStart))))):
  match lenA:
    case 0n:
      +qt = CM.q_of_nat(count_range(~inA, b, True{}, vStart))
      +qf = CM.q_of_nat(count_range(~inA, b, False{}, vStart))
      R.Ring.q_eq({Con{qt, Con{qf, Nil{}}} : R.QEnv()},
        R.QC{B.Q.zero()},
        R.QAdd{R.QMul{R.QC{B.Q.zero()}, R.QV{1}}, R.QMul{R.QC{B.Q.zero()}, R.QV{0}}}, {==})
    case 1n+k:
      cut_weight_kbip_go.step(inA(uStart),
        Ch.cut_weight(~inA, list_append_we(star_es(b, uStart, vStart), kbip_es_go(k, 1n+uStart, vStart, b))),
        Ch.cut_weight(~inA, star_es(b, uStart, vStart)),
        Ch.cut_weight(~inA, kbip_es_go(k, 1n+uStart, vStart, b)),
        count_range(~inA, k, True{}, 1n+uStart),
        count_range(~inA, k, False{}, 1n+uStart),
        CM.q_of_nat(count_range(~inA, b, True{}, vStart)),
        CM.q_of_nat(count_range(~inA, b, False{}, vStart)),
        cut_weight_append(~inA, star_es(b, uStart, vStart), kbip_es_go(k, 1n+uStart, vStart, b)),
        cut_weight_star_branch(~inA, b, uStart, vStart),
        cut_weight_kbip_go(~inA, k, 1n+uStart, vStart, b))

# Helper bundle: exact closed forms for va, vb, cw in terms of (a, b, p, q)
def kbip_vol_a_eq(~inA: Nat -> Bool, +a: Nat, +b: Nat) ->
  B.Q.eq(Ch.vol_side(~inA, True{}, kbip_vs(a, b)),
         B.Q.add(B.Q.mul(CM.q_of_nat(count_range(~inA, a, True{}, 0n)), CM.q_of_nat(b)),
                 B.Q.mul(CM.q_of_nat(count_range(~inA, b, True{}, a)), CM.q_of_nat(a)))):
  +qa = CM.q_of_nat(a)
  +qb = CM.q_of_nat(b)
  +qp = CM.q_of_nat(count_range(~inA, a, True{}, 0n))
  +qq = CM.q_of_nat(count_range(~inA, b, True{}, a))
  B.Q.eq_trans(Ch.vol_side(~inA, True{}, kbip_vs(a, b)),
    B.Q.add(Ch.vol_side(~inA, True{}, range_vs(a, 0n, qb)), Ch.vol_side(~inA, True{}, range_vs(b, a, qa))),
    B.Q.add(B.Q.mul(qp, qb), B.Q.mul(qq, qa)),
    vol_side_append(~inA, True{}, range_vs(a, 0n, qb), range_vs(b, a, qa)),
    B.Q.add_congr(
      Ch.vol_side(~inA, True{}, range_vs(a, 0n, qb)), B.Q.mul(qp, qb),
      Ch.vol_side(~inA, True{}, range_vs(b, a, qa)), B.Q.mul(qq, qa),
      vol_side_range(~inA, a, True{}, 0n, qb), vol_side_range(~inA, b, True{}, a, qa)))

def kbip_vol_b_eq(~inA: Nat -> Bool, +a: Nat, +b: Nat) ->
  B.Q.eq(Ch.vol_side(~inA, False{}, kbip_vs(a, b)),
         B.Q.add(B.Q.mul(CM.q_of_nat(count_range(~inA, a, False{}, 0n)), CM.q_of_nat(b)),
                 B.Q.mul(CM.q_of_nat(count_range(~inA, b, False{}, a)), CM.q_of_nat(a)))):
  +qa = CM.q_of_nat(a)
  +qb = CM.q_of_nat(b)
  +qp1 = CM.q_of_nat(count_range(~inA, a, False{}, 0n))
  +qq1 = CM.q_of_nat(count_range(~inA, b, False{}, a))
  B.Q.eq_trans(Ch.vol_side(~inA, False{}, kbip_vs(a, b)),
    B.Q.add(Ch.vol_side(~inA, False{}, range_vs(a, 0n, qb)), Ch.vol_side(~inA, False{}, range_vs(b, a, qa))),
    B.Q.add(B.Q.mul(qp1, qb), B.Q.mul(qq1, qa)),
    vol_side_append(~inA, False{}, range_vs(a, 0n, qb), range_vs(b, a, qa)),
    B.Q.add_congr(
      Ch.vol_side(~inA, False{}, range_vs(a, 0n, qb)), B.Q.mul(qp1, qb),
      Ch.vol_side(~inA, False{}, range_vs(b, a, qa)), B.Q.mul(qq1, qa),
      vol_side_range(~inA, a, False{}, 0n, qb), vol_side_range(~inA, b, False{}, a, qa)))

def kbip_rem_p_eq(~inA: Nat -> Bool, +a: Nat) ->
  B.Q.eq(CM.q_of_nat(count_range(~inA, a, False{}, 0n)),
         B.Q.sub(CM.q_of_nat(a), CM.q_of_nat(count_range(~inA, a, True{}, 0n)))):
  +p = count_range(~inA, a, True{}, 0n)
  +p1 = count_range(~inA, a, False{}, 0n)
  +hsum = B.Q.eq_trans(B.Q.add(CM.q_of_nat(p), CM.q_of_nat(p1)), CM.q_of_nat(Nat.add(p, p1)), CM.q_of_nat(a),
    B.Q.eq_sym(CM.q_of_nat(Nat.add(p, p1)), B.Q.add(CM.q_of_nat(p), CM.q_of_nat(p1)), MP.q_of_nat_add(p, p1)),
    q_of_nat_congr(Nat.add(p, p1), a, count_range_partition(~inA, a, 0n)))
  q_sub_eq_of_add_eq(CM.q_of_nat(p), CM.q_of_nat(p1), CM.q_of_nat(a), hsum)

def kbip_rem_q_eq(~inA: Nat -> Bool, +a: Nat, +b: Nat) ->
  B.Q.eq(CM.q_of_nat(count_range(~inA, b, False{}, a)),
         B.Q.sub(CM.q_of_nat(b), CM.q_of_nat(count_range(~inA, b, True{}, a)))):
  +q = count_range(~inA, b, True{}, a)
  +q1 = count_range(~inA, b, False{}, a)
  +hsum = B.Q.eq_trans(B.Q.add(CM.q_of_nat(q), CM.q_of_nat(q1)), CM.q_of_nat(Nat.add(q, q1)), CM.q_of_nat(b),
    B.Q.eq_sym(CM.q_of_nat(Nat.add(q, q1)), B.Q.add(CM.q_of_nat(q), CM.q_of_nat(q1)), MP.q_of_nat_add(q, q1)),
    q_of_nat_congr(Nat.add(q, q1), b, count_range_partition(~inA, b, a)))
  q_sub_eq_of_add_eq(CM.q_of_nat(q), CM.q_of_nat(q1), CM.q_of_nat(b), hsum)

# THEOREM 2a (EXACT GRAPH-LEVEL BIPARTITE LAPLACIAN EXCESS IDENTITY):
# On the actual weighted graph (kbip_vs(a,b), kbip_es(a,b)), for EVERY cut `inA : Nat -> Bool`:
#   `f_A^T L f_A - f_A^T D f_A == (2*a*b) * (p*b - q*a)^2`
# where `p = count_range(inA, a, True, 0)` and `q = count_range(inA, b, True, a)`.
def kbip_exact_laplacian_excess(~inA: Nat -> Bool, +a: Nat, +b: Nat) ->
  B.Q.eq(
    B.Q.sub(
      Ch.laplacian_quad(~(u => Ch.cut_vec(~inA, Ch.vol_side(~inA, True{}, kbip_vs(a, b)), Ch.vol_side(~inA, False{}, kbip_vs(a, b)), u)), kbip_es(a, b)),
      Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inA, Ch.vol_side(~inA, True{}, kbip_vs(a, b)), Ch.vol_side(~inA, False{}, kbip_vs(a, b)), u)), kbip_vs(a, b))),
    B.Q.mul(
      B.Q.mul(B.Q.two(), B.Q.mul(CM.q_of_nat(a), CM.q_of_nat(b))),
      B.Q.sq(B.Q.sub(
        B.Q.mul(CM.q_of_nat(count_range(~inA, a, True{}, 0n)), CM.q_of_nat(b)),
        B.Q.mul(CM.q_of_nat(count_range(~inA, b, True{}, a)), CM.q_of_nat(a)))))):
  +vs = kbip_vs(a, b)
  +es = kbip_es(a, b)
  +va = Ch.vol_side(~inA, True{}, vs)
  +vb = Ch.vol_side(~inA, False{}, vs)
  +cw = Ch.cut_weight(~inA, es)
  +lq = Ch.laplacian_quad(~(u => Ch.cut_vec(~inA, va, vb, u)), es)
  +ns = Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inA, va, vb, u)), vs)
  +qa = CM.q_of_nat(a)
  +qb = CM.q_of_nat(b)
  +qp = CM.q_of_nat(count_range(~inA, a, True{}, 0n))
  +qp1 = CM.q_of_nat(count_range(~inA, a, False{}, 0n))
  +qq = CM.q_of_nat(count_range(~inA, b, True{}, a))
  +qq1 = CM.q_of_nat(count_range(~inA, b, False{}, a))
  +hp1 = kbip_rem_p_eq(~inA, a)
  +hq1 = kbip_rem_q_eq(~inA, a, b)
  +va_c = B.Q.add(B.Q.mul(qp, qb), B.Q.mul(qq, qa))
  +vb_c = B.Q.add(B.Q.mul(B.Q.sub(qa, qp), qb), B.Q.mul(B.Q.sub(qb, qq), qa))
  +cw_c = B.Q.add(B.Q.mul(qp, B.Q.sub(qb, qq)), B.Q.mul(B.Q.sub(qa, qp), qq))
  +hva = kbip_vol_a_eq(~inA, a, b)
  +hvb = B.Q.eq_trans(vb, B.Q.add(B.Q.mul(qp1, qb), B.Q.mul(qq1, qa)), vb_c,
    kbip_vol_b_eq(~inA, a, b),
    B.Q.add_congr(B.Q.mul(qp1, qb), B.Q.mul(B.Q.sub(qa, qp), qb), B.Q.mul(qq1, qa), B.Q.mul(B.Q.sub(qb, qq), qa),
      B.Q.mul_congr(qp1, B.Q.sub(qa, qp), qb, qb, hp1, B.Q.eq_refl(qb)),
      B.Q.mul_congr(qq1, B.Q.sub(qb, qq), qa, qa, hq1, B.Q.eq_refl(qa))))
  +hcw = B.Q.eq_trans(cw, B.Q.add(B.Q.mul(qp, qq1), B.Q.mul(qp1, qq)), cw_c,
    cut_weight_kbip_go(~inA, a, 0n, a, b),
    B.Q.add_congr(B.Q.mul(qp, qq1), B.Q.mul(qp, B.Q.sub(qb, qq)), B.Q.mul(qp1, qq), B.Q.mul(B.Q.sub(qa, qp), qq),
      B.Q.mul_congr(qp, qp, qq1, B.Q.sub(qb, qq), B.Q.eq_refl(qp), hq1),
      B.Q.mul_congr(qp1, B.Q.sub(qa, qp), qq, qq, hp1, B.Q.eq_refl(qq))))
  +hvab = B.Q.add_congr(va, va_c, vb, vb_c, hva, hvb)
  +hlq_c = B.Q.eq_trans(lq, B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw), B.Q.mul(B.Q.sq(B.Q.add(va_c, vb_c)), cw_c),
    Ch.cut_vec_laplacian_eq(~inA, va, vb, es),
    B.Q.mul_congr(B.Q.sq(B.Q.add(va, vb)), B.Q.sq(B.Q.add(va_c, vb_c)), cw, cw_c,
      B.Q.mul_congr(B.Q.add(va, vb), B.Q.add(va_c, vb_c), B.Q.add(va, vb), B.Q.add(va_c, vb_c), hvab, hvab), hcw))
  +hns_c = B.Q.eq_trans(ns, B.Q.mul(B.Q.mul(va, vb), B.Q.add(va, vb)), B.Q.mul(B.Q.mul(va_c, vb_c), B.Q.add(va_c, vb_c)),
    Ch.cut_vec_norm_eq(~inA, vs),
    B.Q.mul_congr(B.Q.mul(va, vb), B.Q.mul(va_c, vb_c), B.Q.add(va, vb), B.Q.add(va_c, vb_c),
      B.Q.mul_congr(va, va_c, vb, vb_c, hva, hvb), hvab))
  # Pure 4-variable polynomial identity in (qa, qb, qp, qq) checked by reflection!
  +ea = {R.QV{0} : R.QExpr}
  +eb = {R.QV{1} : R.QExpr}
  +ep = {R.QV{2} : R.QExpr}
  +eq = {R.QV{3} : R.QExpr}
  +eva = {R.QAdd{R.QMul{ep, eb}, R.QMul{eq, ea}} : R.QExpr}
  +evb = {R.QAdd{R.QMul{R.QSub{ea, ep}, eb}, R.QMul{R.QSub{eb, eq}, ea}} : R.QExpr}
  +ecw = {R.QAdd{R.QMul{ep, R.QSub{eb, eq}}, R.QMul{R.QSub{ea, ep}, eq}} : R.QExpr}
  +evab = {R.QAdd{eva, evb} : R.QExpr}
  +hpoly = R.Ring.q_eq({Con{qa, Con{qb, Con{qp, Con{qq, Nil{}}}}} : R.QEnv()},
    R.QSub{R.QMul{R.QExpr.sq(evab), ecw}, R.QMul{R.QMul{eva, evb}, evab}},
    R.QMul{R.QMul{R.QC{B.Q.two()}, R.QMul{ea, eb}}, R.QExpr.sq(R.QSub{R.QMul{ep, eb}, R.QMul{eq, ea}})}, {==})
  B.Q.eq_trans(B.Q.sub(lq, ns),
    B.Q.sub(B.Q.mul(B.Q.sq(B.Q.add(va_c, vb_c)), cw_c), B.Q.mul(B.Q.mul(va_c, vb_c), B.Q.add(va_c, vb_c))),
    B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(qa, qb)), B.Q.sq(B.Q.sub(B.Q.mul(qp, qb), B.Q.mul(qq, qa)))),
    B.Q.sub_congr(lq, B.Q.mul(B.Q.sq(B.Q.add(va_c, vb_c)), cw_c),
      ns, B.Q.mul(B.Q.mul(va_c, vb_c), B.Q.add(va_c, vb_c)), hlq_c, hns_c),
    hpoly)

# COROLLARY 2b: EVERY K_{a,b} is ALWAYS 3-prime on EVERY cut `inA : Nat -> Bool`!
def kbip_always_prime_at_three(~inA: Nat -> Bool, +a: Nat, +b: Nat) ->
  B.Q.le(SF.cubic_unified_cost(kbip_vs(a, b)),
         SF.cubic_mitosis_cost(~inA, kbip_vs(a, b), kbip_es(a, b), B.Q.three())):
  +vs = kbip_vs(a, b)
  +es = kbip_es(a, b)
  +va = Ch.vol_side(~inA, True{}, vs)
  +vb = Ch.vol_side(~inA, False{}, vs)
  +lq = Ch.laplacian_quad(~(u => Ch.cut_vec(~inA, va, vb, u)), es)
  +ns = Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inA, va, vb, u)), vs)
  +hexcess = kbip_exact_laplacian_excess(~inA, a, b)
  +hgap = SF.cubic_mitosis_exact_laplacian(~inA, vs, es, B.Q.three())
  +qa = CM.q_of_nat(a)
  +qb = CM.q_of_nat(b)
  +qp = CM.q_of_nat(count_range(~inA, a, True{}, 0n))
  +qq = CM.q_of_nat(count_range(~inA, b, True{}, a))
  +diff = B.Q.sub(B.Q.mul(qp, qb), B.Q.mul(qq, qa))
  +hab_nn = B.Q.mul_nonneg(B.Q.two(), B.Q.mul(qa, qb), q_nonneg_two(),
    B.Q.mul_nonneg(qa, qb, MP.q_of_nat_nonneg(a), MP.q_of_nat_nonneg(b)))
  +rhs = B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(qa, qb)), B.Q.sq(diff)))
  +hrhs_nn = B.Q.mul_nonneg(B.Q.three(), B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(qa, qb)), B.Q.sq(diff)),
    q_nonneg_three(),
    B.Q.mul_nonneg(B.Q.mul(B.Q.two(), B.Q.mul(qa, qb)), B.Q.sq(diff), hab_nn, B.Q.sq_nonneg(diff)))
  +uc = SF.cubic_unified_cost(vs)
  +mc = SF.cubic_mitosis_cost(~inA, vs, es, B.Q.three())
  # mc - uc == -(uc - mc) == -(3*ns - 3*lq) == 3*(lq - ns) == rhs!
  +h1 = B.Q.eq_trans(B.Q.sub(mc, uc), B.Q.neg(B.Q.sub(uc, mc)), B.Q.neg(B.Q.sub(B.Q.mul(B.Q.three(), ns), B.Q.mul(B.Q.three(), lq))),
    R.Ring.q_eq({Con{uc, Con{mc, Nil{}}} : R.QEnv()}, R.QSub{R.QV{1}, R.QV{0}}, R.QNeg{R.QSub{R.QV{0}, R.QV{1}}}, {==}),
    B.Q.neg_congr(B.Q.sub(uc, mc), B.Q.sub(B.Q.mul(B.Q.three(), ns), B.Q.mul(B.Q.three(), lq)), hgap))
  +h2 = B.Q.eq_trans(B.Q.neg(B.Q.sub(B.Q.mul(B.Q.three(), ns), B.Q.mul(B.Q.three(), lq))),
    B.Q.mul(B.Q.three(), B.Q.sub(lq, ns)), rhs,
    R.Ring.q_eq({Con{lq, Con{ns, Nil{}}} : R.QEnv()},
      R.QNeg{R.QSub{R.QMul{R.QC{B.Q.three()}, R.QV{1}}, R.QMul{R.QC{B.Q.three()}, R.QV{0}}}},
      R.QMul{R.QC{B.Q.three()}, R.QSub{R.QV{0}, R.QV{1}}}, {==}),
    B.Q.mul_congr_r(B.Q.three(), B.Q.sub(lq, ns), B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(qa, qb)), B.Q.sq(diff)), hexcess))
  +heq = B.Q.eq_trans(B.Q.sub(mc, uc), B.Q.neg(B.Q.sub(B.Q.mul(B.Q.three(), ns), B.Q.mul(B.Q.three(), lq))), rhs, h1, h2)
  B.Q.le_of_nonneg_sub(uc, mc,
    B.Q.le_rw(B.Q.zero(), B.Q.zero(), rhs, B.Q.sub(mc, uc),
      B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(B.Q.sub(mc, uc), rhs, heq), hrhs_nn))

# ----------------------------------------------------------------------------
# 3. Exact Continuous Eigenmode Blindness (lambda_2^cont(K_{a,b}) == 1 ALWAYS)
# ----------------------------------------------------------------------------

# Explicit continuous test vector: f(0) = +1, f(1) = -1, f(u) = 0 for all u >= 2
def f_cont(u: Nat) -> B.Q:
  match u:
    case 0n: B.Q.one()
    case 1n: B.Q.neg(B.Q.one())
    case 2n+_: B.Q.zero()

def weighted_sum_append(~f: Nat -> B.Q, +xs: List<&2, Ch.WVertex>, +ys: List<&2, Ch.WVertex>) ->
  B.Q.eq(Ch.weighted_sum(~f, list_append_wv(xs, ys)),
         B.Q.add(Ch.weighted_sum(~f, xs), Ch.weighted_sum(~f, ys))):
  match xs:
    case Nil{}:
      B.Q.eq_sym(B.Q.add(B.Q.zero(), Ch.weighted_sum(~f, ys)), Ch.weighted_sum(~f, ys),
        B.Q.add_zero_l(Ch.weighted_sum(~f, ys)))
    case Con{Ch.WV{+u, +d}, +rest}:
      +ih = weighted_sum_append(~f, rest, ys)
      +df = B.Q.mul(d, f(u))
      B.Q.eq_trans(B.Q.add(df, Ch.weighted_sum(~f, list_append_wv(rest, ys))),
        B.Q.add(df, B.Q.add(Ch.weighted_sum(~f, rest), Ch.weighted_sum(~f, ys))),
        B.Q.add(B.Q.add(df, Ch.weighted_sum(~f, rest)), Ch.weighted_sum(~f, ys)),
        B.Q.add_congr(df, df, Ch.weighted_sum(~f, list_append_wv(rest, ys)),
          B.Q.add(Ch.weighted_sum(~f, rest), Ch.weighted_sum(~f, ys)), B.Q.eq_refl(df), ih),
        B.Q.eq_sym(B.Q.add(B.Q.add(df, Ch.weighted_sum(~f, rest)), Ch.weighted_sum(~f, ys)),
          B.Q.add(df, B.Q.add(Ch.weighted_sum(~f, rest), Ch.weighted_sum(~f, ys))),
          B.Q.add_assoc(df, Ch.weighted_sum(~f, rest), Ch.weighted_sum(~f, ys))))

def weighted_norm_sq_append(~f: Nat -> B.Q, +xs: List<&2, Ch.WVertex>, +ys: List<&2, Ch.WVertex>) ->
  B.Q.eq(Ch.weighted_norm_sq(~f, list_append_wv(xs, ys)),
         B.Q.add(Ch.weighted_norm_sq(~f, xs), Ch.weighted_norm_sq(~f, ys))):
  match xs:
    case Nil{}:
      B.Q.eq_sym(B.Q.add(B.Q.zero(), Ch.weighted_norm_sq(~f, ys)), Ch.weighted_norm_sq(~f, ys),
        B.Q.add_zero_l(Ch.weighted_norm_sq(~f, ys)))
    case Con{Ch.WV{+u, +d}, +rest}:
      +ih = weighted_norm_sq_append(~f, rest, ys)
      +df = B.Q.mul(d, B.Q.sq(f(u)))
      B.Q.eq_trans(B.Q.add(df, Ch.weighted_norm_sq(~f, list_append_wv(rest, ys))),
        B.Q.add(df, B.Q.add(Ch.weighted_norm_sq(~f, rest), Ch.weighted_norm_sq(~f, ys))),
        B.Q.add(B.Q.add(df, Ch.weighted_norm_sq(~f, rest)), Ch.weighted_norm_sq(~f, ys)),
        B.Q.add_congr(df, df, Ch.weighted_norm_sq(~f, list_append_wv(rest, ys)),
          B.Q.add(Ch.weighted_norm_sq(~f, rest), Ch.weighted_norm_sq(~f, ys)), B.Q.eq_refl(df), ih),
        B.Q.eq_sym(B.Q.add(B.Q.add(df, Ch.weighted_norm_sq(~f, rest)), Ch.weighted_norm_sq(~f, ys)),
          B.Q.add(df, B.Q.add(Ch.weighted_norm_sq(~f, rest), Ch.weighted_norm_sq(~f, ys))),
          B.Q.add_assoc(df, Ch.weighted_norm_sq(~f, rest), Ch.weighted_norm_sq(~f, ys))))

def laplacian_quad_append(~f: Nat -> B.Q, +xs: List<&2, Ch.WEdge>, +ys: List<&2, Ch.WEdge>) ->
  B.Q.eq(Ch.laplacian_quad(~f, list_append_we(xs, ys)),
         B.Q.add(Ch.laplacian_quad(~f, xs), Ch.laplacian_quad(~f, ys))):
  match xs:
    case Nil{}:
      B.Q.eq_sym(B.Q.add(B.Q.zero(), Ch.laplacian_quad(~f, ys)), Ch.laplacian_quad(~f, ys),
        B.Q.add_zero_l(Ch.laplacian_quad(~f, ys)))
    case Con{Ch.WE{+u, +v, +w}, +rest}:
      +ih = laplacian_quad_append(~f, rest, ys)
      +term = B.Q.mul(w, B.Q.sq(B.Q.sub(f(u), f(v))))
      B.Q.eq_trans(B.Q.add(term, Ch.laplacian_quad(~f, list_append_we(rest, ys))),
        B.Q.add(term, B.Q.add(Ch.laplacian_quad(~f, rest), Ch.laplacian_quad(~f, ys))),
        B.Q.add(B.Q.add(term, Ch.laplacian_quad(~f, rest)), Ch.laplacian_quad(~f, ys)),
        B.Q.add_congr(term, term, Ch.laplacian_quad(~f, list_append_we(rest, ys)),
          B.Q.add(Ch.laplacian_quad(~f, rest), Ch.laplacian_quad(~f, ys)), B.Q.eq_refl(term), ih),
        B.Q.eq_sym(B.Q.add(B.Q.add(term, Ch.laplacian_quad(~f, rest)), Ch.laplacian_quad(~f, ys)),
          B.Q.add(term, B.Q.add(Ch.laplacian_quad(~f, rest), Ch.laplacian_quad(~f, ys))),
          B.Q.add_assoc(term, Ch.laplacian_quad(~f, rest), Ch.laplacian_quad(~f, ys))))

def f_cont_sum_ge2(+len: Nat, +k: Nat, +d: B.Q) ->
  B.Q.eq(Ch.weighted_sum(~f_cont, range_vs(len, 2n+k, d)), B.Q.zero()):
  match len:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+r:
      +ih = f_cont_sum_ge2(r, 1n+k, d)
      B.Q.eq_trans(B.Q.add(B.Q.mul(d, B.Q.zero()), Ch.weighted_sum(~f_cont, range_vs(r, 3n+k, d))),
        B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
        B.Q.add_congr(B.Q.mul(d, B.Q.zero()), B.Q.zero(), Ch.weighted_sum(~f_cont, range_vs(r, 3n+k, d)), B.Q.zero(),
          B.Q.mul_zero_r(d), ih),
        B.Q.add_zero_l(B.Q.zero()))

def f_cont_norm_ge2(+len: Nat, +k: Nat, +d: B.Q) ->
  B.Q.eq(Ch.weighted_norm_sq(~f_cont, range_vs(len, 2n+k, d)), B.Q.zero()):
  match len:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+r:
      +ih = f_cont_norm_ge2(r, 1n+k, d)
      B.Q.eq_trans(B.Q.add(B.Q.mul(d, B.Q.sq(B.Q.zero())), Ch.weighted_norm_sq(~f_cont, range_vs(r, 3n+k, d))),
        B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
        B.Q.add_congr(B.Q.mul(d, B.Q.sq(B.Q.zero())), B.Q.zero(),
          Ch.weighted_norm_sq(~f_cont, range_vs(r, 3n+k, d)), B.Q.zero(),
          R.Ring.q_eq({Con{d, Nil{}} : R.QEnv()}, R.QMul{R.QV{0}, R.QExpr.sq(R.QC{B.Q.zero()})}, R.QC{B.Q.zero()}, {==}), ih),
        B.Q.add_zero_l(B.Q.zero()))

def f_cont_star_u0(+len: Nat, +k: Nat) ->
  B.Q.eq(Ch.laplacian_quad(~f_cont, star_es(len, 0n, 2n+k)), CM.q_of_nat(len)):
  match len:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+r:
      +ih = f_cont_star_u0(r, 1n+k)
      +h1 = B.Q.add_congr(
        B.Q.mul(B.Q.one(), B.Q.sq(B.Q.sub(B.Q.one(), B.Q.zero()))), B.Q.one(),
        Ch.laplacian_quad(~f_cont, star_es(r, 0n, 3n+k)), CM.q_of_nat(r),
        R.Ring.q_eq({Nil{} : R.QEnv()}, R.QMul{R.QC{B.Q.one()}, R.QExpr.sq(R.QSub{R.QC{B.Q.one()}, R.QC{B.Q.zero()}})}, R.QC{B.Q.one()}, {==}),
        ih)
      B.Q.eq_trans(B.Q.add(B.Q.mul(B.Q.one(), B.Q.sq(B.Q.sub(B.Q.one(), B.Q.zero()))), Ch.laplacian_quad(~f_cont, star_es(r, 0n, 3n+k))),
        B.Q.add(B.Q.one(), CM.q_of_nat(r)), CM.q_of_nat(1n+r), h1,
        B.Q.eq_sym(CM.q_of_nat(1n+r), B.Q.add(B.Q.one(), CM.q_of_nat(r)), MP.q_of_nat_succ_eq(r)))

def f_cont_star_u1(+len: Nat, +k: Nat) ->
  B.Q.eq(Ch.laplacian_quad(~f_cont, star_es(len, 1n, 2n+k)), CM.q_of_nat(len)):
  match len:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+r:
      +ih = f_cont_star_u1(r, 1n+k)
      +h1 = B.Q.add_congr(
        B.Q.mul(B.Q.one(), B.Q.sq(B.Q.sub(B.Q.neg(B.Q.one()), B.Q.zero()))), B.Q.one(),
        Ch.laplacian_quad(~f_cont, star_es(r, 1n, 3n+k)), CM.q_of_nat(r),
        R.Ring.q_eq({Nil{} : R.QEnv()}, R.QMul{R.QC{B.Q.one()}, R.QExpr.sq(R.QSub{R.QNeg{R.QC{B.Q.one()}}, R.QC{B.Q.zero()}})}, R.QC{B.Q.one()}, {==}),
        ih)
      B.Q.eq_trans(B.Q.add(B.Q.mul(B.Q.one(), B.Q.sq(B.Q.sub(B.Q.neg(B.Q.one()), B.Q.zero()))), Ch.laplacian_quad(~f_cont, star_es(r, 1n, 3n+k))),
        B.Q.add(B.Q.one(), CM.q_of_nat(r)), CM.q_of_nat(1n+r), h1,
        B.Q.eq_sym(CM.q_of_nat(1n+r), B.Q.add(B.Q.one(), CM.q_of_nat(r)), MP.q_of_nat_succ_eq(r)))

def f_cont_star_ge2(+len: Nat, +u: Nat, +k: Nat) ->
  B.Q.eq(Ch.laplacian_quad(~f_cont, star_es(len, 2n+u, 2n+k)), B.Q.zero()):
  match len:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+r:
      +ih = f_cont_star_ge2(r, u, 1n+k)
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(B.Q.one(), B.Q.sq(B.Q.sub(B.Q.zero(), B.Q.zero()))), Ch.laplacian_quad(~f_cont, star_es(r, 2n+u, 3n+k))),
        B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
        B.Q.add_congr(B.Q.mul(B.Q.one(), B.Q.sq(B.Q.sub(B.Q.zero(), B.Q.zero()))), B.Q.zero(),
          Ch.laplacian_quad(~f_cont, star_es(r, 2n+u, 3n+k)), B.Q.zero(),
          R.Ring.q_eq({Nil{} : R.QEnv()}, R.QMul{R.QC{B.Q.one()}, R.QExpr.sq(R.QSub{R.QC{B.Q.zero()}, R.QC{B.Q.zero()}})}, R.QC{B.Q.zero()}, {==}), ih),
        B.Q.add_zero_l(B.Q.zero()))

def f_cont_es_ge2(+lenA: Nat, +u: Nat, +k: Nat, +b: Nat) ->
  B.Q.eq(Ch.laplacian_quad(~f_cont, kbip_es_go(lenA, 2n+u, 2n+k, b)), B.Q.zero()):
  match lenA:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+r:
      +happ = laplacian_quad_append(~f_cont, star_es(b, 2n+u, 2n+k), kbip_es_go(r, 3n+u, 2n+k, b))
      +hs0 = f_cont_star_ge2(b, u, k)
      +ih = f_cont_es_ge2(r, 1n+u, k, b)
      B.Q.eq_trans(Ch.laplacian_quad(~f_cont, list_append_we(star_es(b, 2n+u, 2n+k), kbip_es_go(r, 3n+u, 2n+k, b))),
        B.Q.add(Ch.laplacian_quad(~f_cont, star_es(b, 2n+u, 2n+k)), Ch.laplacian_quad(~f_cont, kbip_es_go(r, 3n+u, 2n+k, b))),
        B.Q.zero(),
        happ,
        B.Q.eq_trans(B.Q.add(Ch.laplacian_quad(~f_cont, star_es(b, 2n+u, 2n+k)), Ch.laplacian_quad(~f_cont, kbip_es_go(r, 3n+u, 2n+k, b))),
          B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
          B.Q.add_congr(Ch.laplacian_quad(~f_cont, star_es(b, 2n+u, 2n+k)), B.Q.zero(),
            Ch.laplacian_quad(~f_cont, kbip_es_go(r, 3n+u, 2n+k, b)), B.Q.zero(), hs0, ih),
          B.Q.add_zero_l(B.Q.zero())))

# THEOREM 3 (CONTINUOUS EIGENMODE BLINDNESS):
# For EVERY a = 2 + a1 >= 2, b = 2 + b1 >= 2, on the actual weighted graph K_{a, b}:
#   (1) f_cont^T D 1 == 0  (exact D-orthogonality)
#   (2) f_cont^T D f_cont == 2*b > 0  (nontrivial)
#   (3) f_cont^T L f_cont == f_cont^T D f_cont  (exact Rayleigh quotient == 1!)
def kbip_continuous_eigenmode(+a1: Nat, +b1: Nat) ->
  B.PAnd<&2, &2,
    B.Q.eq(Ch.weighted_sum(~f_cont, kbip_vs(2n+a1, 2n+b1)), B.Q.zero()),
    B.PAnd<&2, &2,
      B.Q.pos(Ch.weighted_norm_sq(~f_cont, kbip_vs(2n+a1, 2n+b1))),
      B.Q.eq(Ch.laplacian_quad(~f_cont, kbip_es(2n+a1, 2n+b1)),
             Ch.weighted_norm_sq(~f_cont, kbip_vs(2n+a1, 2n+b1)))>>:
  +a = {2n+a1 : Nat}
  +b = {2n+b1 : Nat}
  +qa = CM.q_of_nat(a)
  +qb = CM.q_of_nat(b)
  # (1) weighted_sum == (qb*1 + (qb*(-1) + 0)) + 0 == 0
  +hs_app = weighted_sum_append(~f_cont, range_vs(a, 0n, qb), range_vs(b, a, qa))
  +hs_l2 = f_cont_sum_ge2(a1, 0n, qb)
  +hs_r = f_cont_sum_ge2(b, a1, qa)
  +h_orth = B.Q.eq_trans(Ch.weighted_sum(~f_cont, kbip_vs(a, b)),
    B.Q.add(B.Q.add(B.Q.mul(qb, B.Q.one()), B.Q.add(B.Q.mul(qb, B.Q.neg(B.Q.one())), Ch.weighted_sum(~f_cont, range_vs(a1, 2n, qb)))),
            Ch.weighted_sum(~f_cont, range_vs(b, a, qa))),
    B.Q.zero(),
    hs_app,
    B.Q.eq_trans(
      B.Q.add(B.Q.add(B.Q.mul(qb, B.Q.one()), B.Q.add(B.Q.mul(qb, B.Q.neg(B.Q.one())), Ch.weighted_sum(~f_cont, range_vs(a1, 2n, qb)))),
              Ch.weighted_sum(~f_cont, range_vs(b, a, qa))),
      B.Q.add(B.Q.add(B.Q.mul(qb, B.Q.one()), B.Q.add(B.Q.mul(qb, B.Q.neg(B.Q.one())), B.Q.zero())), B.Q.zero()),
      B.Q.zero(),
      B.Q.add_congr(
        B.Q.add(B.Q.mul(qb, B.Q.one()), B.Q.add(B.Q.mul(qb, B.Q.neg(B.Q.one())), Ch.weighted_sum(~f_cont, range_vs(a1, 2n, qb)))),
        B.Q.add(B.Q.mul(qb, B.Q.one()), B.Q.add(B.Q.mul(qb, B.Q.neg(B.Q.one())), B.Q.zero())),
        Ch.weighted_sum(~f_cont, range_vs(b, a, qa)), B.Q.zero(),
        B.Q.add_congr(B.Q.mul(qb, B.Q.one()), B.Q.mul(qb, B.Q.one()),
          B.Q.add(B.Q.mul(qb, B.Q.neg(B.Q.one())), Ch.weighted_sum(~f_cont, range_vs(a1, 2n, qb))),
          B.Q.add(B.Q.mul(qb, B.Q.neg(B.Q.one())), B.Q.zero()),
          B.Q.eq_refl(B.Q.mul(qb, B.Q.one())),
          B.Q.add_congr(B.Q.mul(qb, B.Q.neg(B.Q.one())), B.Q.mul(qb, B.Q.neg(B.Q.one())),
            Ch.weighted_sum(~f_cont, range_vs(a1, 2n, qb)), B.Q.zero(),
            B.Q.eq_refl(B.Q.mul(qb, B.Q.neg(B.Q.one()))), hs_l2)),
        hs_r),
      R.Ring.q_eq({Con{qb, Nil{}} : R.QEnv()},
        R.QAdd{R.QAdd{R.QMul{R.QV{0}, R.QC{B.Q.one()}}, R.QAdd{R.QMul{R.QV{0}, R.QNeg{R.QC{B.Q.one()}}}, R.QC{B.Q.zero()}}}, R.QC{B.Q.zero()}},
        R.QC{B.Q.zero()}, {==})))
  # (2) weighted_norm_sq == 2 * qb > 0
  +hn_app = weighted_norm_sq_append(~f_cont, range_vs(a, 0n, qb), range_vs(b, a, qa))
  +hn_l2 = f_cont_norm_ge2(a1, 0n, qb)
  +hn_r = f_cont_norm_ge2(b, a1, qa)
  +h_norm_eq = B.Q.eq_trans(Ch.weighted_norm_sq(~f_cont, kbip_vs(a, b)),
    B.Q.add(B.Q.add(B.Q.mul(qb, B.Q.sq(B.Q.one())), B.Q.add(B.Q.mul(qb, B.Q.sq(B.Q.neg(B.Q.one()))), Ch.weighted_norm_sq(~f_cont, range_vs(a1, 2n, qb)))),
            Ch.weighted_norm_sq(~f_cont, range_vs(b, a, qa))),
    B.Q.mul(B.Q.two(), qb),
    hn_app,
    B.Q.eq_trans(
      B.Q.add(B.Q.add(B.Q.mul(qb, B.Q.sq(B.Q.one())), B.Q.add(B.Q.mul(qb, B.Q.sq(B.Q.neg(B.Q.one()))), Ch.weighted_norm_sq(~f_cont, range_vs(a1, 2n, qb)))),
              Ch.weighted_norm_sq(~f_cont, range_vs(b, a, qa))),
      B.Q.add(B.Q.add(B.Q.mul(qb, B.Q.sq(B.Q.one())), B.Q.add(B.Q.mul(qb, B.Q.sq(B.Q.neg(B.Q.one()))), B.Q.zero())), B.Q.zero()),
      B.Q.mul(B.Q.two(), qb),
      B.Q.add_congr(
        B.Q.add(B.Q.mul(qb, B.Q.sq(B.Q.one())), B.Q.add(B.Q.mul(qb, B.Q.sq(B.Q.neg(B.Q.one()))), Ch.weighted_norm_sq(~f_cont, range_vs(a1, 2n, qb)))),
        B.Q.add(B.Q.mul(qb, B.Q.sq(B.Q.one())), B.Q.add(B.Q.mul(qb, B.Q.sq(B.Q.neg(B.Q.one()))), B.Q.zero())),
        Ch.weighted_norm_sq(~f_cont, range_vs(b, a, qa)), B.Q.zero(),
        B.Q.add_congr(B.Q.mul(qb, B.Q.sq(B.Q.one())), B.Q.mul(qb, B.Q.sq(B.Q.one())),
          B.Q.add(B.Q.mul(qb, B.Q.sq(B.Q.neg(B.Q.one()))), Ch.weighted_norm_sq(~f_cont, range_vs(a1, 2n, qb))),
          B.Q.add(B.Q.mul(qb, B.Q.sq(B.Q.neg(B.Q.one()))), B.Q.zero()),
          B.Q.eq_refl(B.Q.mul(qb, B.Q.sq(B.Q.one()))),
          B.Q.add_congr(B.Q.mul(qb, B.Q.sq(B.Q.neg(B.Q.one()))), B.Q.mul(qb, B.Q.sq(B.Q.neg(B.Q.one()))),
            Ch.weighted_norm_sq(~f_cont, range_vs(a1, 2n, qb)), B.Q.zero(),
            B.Q.eq_refl(B.Q.mul(qb, B.Q.sq(B.Q.neg(B.Q.one())))), hn_l2)),
        hn_r),
      R.Ring.q_eq({Con{qb, Nil{}} : R.QEnv()},
        R.QAdd{R.QAdd{R.QMul{R.QV{0}, R.QExpr.sq(R.QC{B.Q.one()})},
                      R.QAdd{R.QMul{R.QV{0}, R.QExpr.sq(R.QNeg{R.QC{B.Q.one()}})}, R.QC{B.Q.zero()}}}, R.QC{B.Q.zero()}},
        R.QMul{R.QC{B.Q.two()}, R.QV{0}}, {==})))
  +h_norm_pos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.two(), qb), Ch.weighted_norm_sq(~f_cont, kbip_vs(a, b)),
    B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(Ch.weighted_norm_sq(~f_cont, kbip_vs(a, b)), B.Q.mul(B.Q.two(), qb), h_norm_eq),
    B.Q.pos_mul_pos(B.Q.two(), qb, B.Q.pos_two(), q_of_nat_succ_pos(1n+b1)))
  # (3) laplacian_quad == qb + (qb + 0) == 2*qb == weighted_norm_sq!
  +hl_app1 = laplacian_quad_append(~f_cont, star_es(b, 0n, a), kbip_es_go(1n+a1, 1n, a, b))
  +hl_app2 = laplacian_quad_append(~f_cont, star_es(b, 1n, a), kbip_es_go(a1, 2n, a, b))
  +hl_u0 = f_cont_star_u0(b, a1)
  +hl_u1 = f_cont_star_u1(b, a1)
  +hl_rest = f_cont_es_ge2(a1, 0n, a1, b)
  +hl_tail = B.Q.eq_trans(Ch.laplacian_quad(~f_cont, kbip_es_go(1n+a1, 1n, a, b)),
    B.Q.add(Ch.laplacian_quad(~f_cont, star_es(b, 1n, a)), Ch.laplacian_quad(~f_cont, kbip_es_go(a1, 2n, a, b))),
    B.Q.add(qb, B.Q.zero()),
    hl_app2,
    B.Q.add_congr(Ch.laplacian_quad(~f_cont, star_es(b, 1n, a)), qb,
      Ch.laplacian_quad(~f_cont, kbip_es_go(a1, 2n, a, b)), B.Q.zero(), hl_u1, hl_rest))
  +hl_2qb = B.Q.eq_trans(Ch.laplacian_quad(~f_cont, kbip_es(a, b)),
    B.Q.add(Ch.laplacian_quad(~f_cont, star_es(b, 0n, a)), Ch.laplacian_quad(~f_cont, kbip_es_go(1n+a1, 1n, a, b))),
    B.Q.mul(B.Q.two(), qb),
    hl_app1,
    B.Q.eq_trans(B.Q.add(Ch.laplacian_quad(~f_cont, star_es(b, 0n, a)), Ch.laplacian_quad(~f_cont, kbip_es_go(1n+a1, 1n, a, b))),
      B.Q.add(qb, B.Q.add(qb, B.Q.zero())), B.Q.mul(B.Q.two(), qb),
      B.Q.add_congr(Ch.laplacian_quad(~f_cont, star_es(b, 0n, a)), qb,
        Ch.laplacian_quad(~f_cont, kbip_es_go(1n+a1, 1n, a, b)), B.Q.add(qb, B.Q.zero()), hl_u0, hl_tail),
      R.Ring.q_eq({Con{qb, Nil{}} : R.QEnv()}, R.QAdd{R.QV{0}, R.QAdd{R.QV{0}, R.QC{B.Q.zero()}}}, R.QMul{R.QC{B.Q.two()}, R.QV{0}}, {==})))
  +h_ray = B.Q.eq_trans(Ch.laplacian_quad(~f_cont, kbip_es(a, b)), B.Q.mul(B.Q.two(), qb), Ch.weighted_norm_sq(~f_cont, kbip_vs(a, b)),
    hl_2qb, B.Q.eq_sym(Ch.weighted_norm_sq(~f_cont, kbip_vs(a, b)), B.Q.mul(B.Q.two(), qb), h_norm_eq))
  B.AndIntro{h_orth, B.AndIntro{h_norm_pos, h_ray}}

# ----------------------------------------------------------------------------
# 4. The Coprime Bipartite Condensation Dichotomy (Exact IFF on K_{a,b}!)
# ----------------------------------------------------------------------------

def nat_lt_bool(+a: Nat, +b: Nat) -> Bool:
  match a b:
    case 0n 0n: False{}
    case 0n 1n+_: True{}
    case 1n+_ 0n: False{}
    case 1n+a1 1n+b1: nat_lt_bool(a1, b1)

def nat_le_bool(+a: Nat, +b: Nat) -> Bool:
  match a b:
    case 0n _: True{}
    case 1n+_ 0n: False{}
    case 1n+a1 1n+b1: nat_le_bool(a1, b1)

def in_interval(+lo: Nat, +len: Nat, +u: Nat) -> Bool:
  Bool.and(nat_le_bool(lo, u), nat_lt_bool(u, Nat.add(lo, len)))

def nat_lt_bool_shift(+c: Nat, +a: Nat, +b: Nat) -> {nat_lt_bool(Nat.add(c, a), Nat.add(c, b)) == nat_lt_bool(a, b) : Bool}:
  match c:
    case 0n: {==}
    case 1n+c1: nat_lt_bool_shift(c1, a, b)

def nat_le_bool_add(+a: Nat, +b: Nat) -> {nat_le_bool(a, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+a1: nat_le_bool_add(a1, b)

def nat_lt_bool_add_false(+a: Nat, +b: Nat) -> {nat_lt_bool(Nat.add(a, b), a) == False{} : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+a1 b: nat_lt_bool_add_false(a1, b)

def nat_lt_bool_add_true(+a: Nat, +b: Nat) -> {nat_lt_bool(a, Nat.add(a, 1n+b)) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+a1: nat_lt_bool_add_true(a1, b)

def nat_le_bool_false_of_lt.go(+a: Nat, +d: Nat) -> {nat_le_bool(1n+Nat.add(a, d), a) == False{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+a1: nat_le_bool_false_of_lt.go(a1, d)

def nat_le_bool_false_of_lt(+a: Nat, +b: Nat, h: NatLt(a, b)) -> {nat_le_bool(b, a) == False{} : Bool}:
  match h:
    case B.ExIntro{+d, hd}:
      Equal.trans(Bool, nat_le_bool(b, a), nat_le_bool(1n+Nat.add(a, d), a), False{},
        Equal.cong(Nat, Bool, t => nat_le_bool(t, a), b, 1n+Nat.add(a, d), Equal.sym(Nat, 1n+Nat.add(a, d), b, hd)),
        nat_le_bool_false_of_lt.go(a, d))

def nat_lt_bool_of_lt(+a: Nat, +b: Nat, h: NatLt(a, b)) -> {nat_lt_bool(a, b) == True{} : Bool}:
  match h:
    case B.ExIntro{+d, hd}:
      +hb = Equal.trans(Nat, b, 1n+Nat.add(a, d), Nat.add(a, 1n+d),
        Equal.sym(Nat, 1n+Nat.add(a, d), b, hd),
        Equal.sym(Nat, Nat.add(a, 1n+d), 1n+Nat.add(a, d), nat_add_succ_r(a, d)))
      Equal.trans(Bool, nat_lt_bool(a, b), nat_lt_bool(a, Nat.add(a, 1n+d)), True{},
        Equal.cong(Nat, Bool, t => nat_lt_bool(a, t), b, Nat.add(a, 1n+d), hb),
        nat_lt_bool_add_true(a, d))

def nat_lt_bool_false_of_le(+a: Nat, +b: Nat, h: NatLe(b, a)) -> {nat_lt_bool(a, b) == False{} : Bool}:
  match h:
    case B.ExIntro{+d, hd}:
      Equal.trans(Bool, nat_lt_bool(a, b), nat_lt_bool(Nat.add(b, d), b), False{},
        Equal.cong(Nat, Bool, t => nat_lt_bool(t, b), a, Nat.add(b, d), Equal.sym(Nat, Nat.add(b, d), a, hd)),
        nat_lt_bool_add_false(b, d))

def bool_or_true_r(+x: Bool) -> {Bool.or(x, True{}) == True{} : Bool}:
  match x:
    case True{}: {==}
    case False{}: {==}

def bool_and_false_r(+x: Bool) -> {Bool.and(x, False{}) == False{} : Bool}:
  match x:
    case True{}: {==}
    case False{}: {==}

# Prefix cut for K_{a, b}: takes first p vertices of L (0..p-1) and first q vertices of R (a..a+q-1)
def bip_prefix_cut(+a: Nat, +p: Nat, +q: Nat, +u: Nat) -> Bool:
  Bool.or(nat_lt_bool(u, p), in_interval(a, q, u))

# Runtime cut evaluators for explicit prefix cut `bip_prefix_cut(a, p, q)` on `(vs, es)`
# (avoids comptime `~` template closure capture on runtime Nat parameters a, p, q,
#  while `cubic_mitosis_bip_eq_sf` proves definitional agreement with `SF.cubic_mitosis_cost`!)
def count_range_bip(+a: Nat, +p: Nat, +q: Nat, +len: Nat, +target: Bool, +start: Nat) -> Nat:
  match len:
    case 0n: 0n
    case 1n+k: count_range.step(Bool.not(Bool.xor(bip_prefix_cut(a, p, q, start), target)), count_range_bip(a, p, q, k, target, 1n+start))

def vol_side_bip(+a: Nat, +p: Nat, +q: Nat, +target: Bool, +vs: List<&2, Ch.WVertex>) -> B.Q:
  match vs:
    case Nil{}: B.Q.zero()
    case Con{Ch.WV{+uid, +deg}, +rest}:
      Ch.vol_side.step(Bool.not(Bool.xor(bip_prefix_cut(a, p, q, uid), target)), deg, vol_side_bip(a, p, q, target, rest))

def cut_weight_bip(+a: Nat, +p: Nat, +q: Nat, +es: List<&2, Ch.WEdge>) -> B.Q:
  match es:
    case Nil{}: B.Q.zero()
    case Con{Ch.WE{+u, +v, +w}, +rest}:
      Ch.cut_weight.step(Bool.xor(bip_prefix_cut(a, p, q, u), bip_prefix_cut(a, p, q, v)), w, cut_weight_bip(a, p, q, rest))

def cubic_mitosis_bip(+a: Nat, +p: Nat, +q: Nat, +vs: List<&2, Ch.WVertex>, +es: List<&2, Ch.WEdge>, +beta: B.Q) -> B.Q:
  SF.cubic_energy(vol_side_bip(a, p, q, True{}, vs), vol_side_bip(a, p, q, False{}, vs), cut_weight_bip(a, p, q, es), beta)

def vol_side_bip_eq_ch(~a: Nat, ~p: Nat, ~q: Nat, +target: Bool, +vs: List<&2, Ch.WVertex>) ->
  {vol_side_bip(a, p, q, target, vs) == Ch.vol_side(~(u => bip_prefix_cut(a, p, q, u)), target, vs) : B.Q}:
  match vs:
    case Nil{}: {==}
    case Con{Ch.WV{+uid, +deg}, +rest}:
      Equal.cong(B.Q, B.Q, t => Ch.vol_side.step(Bool.not(Bool.xor(bip_prefix_cut(a, p, q, uid), target)), deg, t),
        vol_side_bip(a, p, q, target, rest), Ch.vol_side(~(u => bip_prefix_cut(a, p, q, u)), target, rest),
        vol_side_bip_eq_ch(~a, ~p, ~q, target, rest))

def cut_weight_bip_eq_ch(~a: Nat, ~p: Nat, ~q: Nat, +es: List<&2, Ch.WEdge>) ->
  {cut_weight_bip(a, p, q, es) == Ch.cut_weight(~(u => bip_prefix_cut(a, p, q, u)), es) : B.Q}:
  match es:
    case Nil{}: {==}
    case Con{Ch.WE{+u, +v, +w}, +rest}:
      Equal.cong(B.Q, B.Q, t => Ch.cut_weight.step(Bool.xor(bip_prefix_cut(a, p, q, u), bip_prefix_cut(a, p, q, v)), w, t),
        cut_weight_bip(a, p, q, rest), Ch.cut_weight(~(u => bip_prefix_cut(a, p, q, u)), rest),
        cut_weight_bip_eq_ch(~a, ~p, ~q, rest))

def cubic_mitosis_bip_eq_sf(~a: Nat, ~p: Nat, ~q: Nat, +vs: List<&2, Ch.WVertex>, +es: List<&2, Ch.WEdge>, +beta: B.Q) ->
  {cubic_mitosis_bip(a, p, q, vs, es, beta) == SF.cubic_mitosis_cost(~(u => bip_prefix_cut(a, p, q, u)), vs, es, beta) : B.Q}:
  +h1 = vol_side_bip_eq_ch(~a, ~p, ~q, True{}, vs)
  +h2 = vol_side_bip_eq_ch(~a, ~p, ~q, False{}, vs)
  +h3 = cut_weight_bip_eq_ch(~a, ~p, ~q, es)
  %h1 : {SF.cubic_energy(vol_side_bip(a, p, q, True{}, vs), vol_side_bip(a, p, q, False{}, vs), cut_weight_bip(a, p, q, es), beta) ==
         SF.cubic_energy(_, Ch.vol_side(~(u => bip_prefix_cut(a, p, q, u)), False{}, vs), Ch.cut_weight(~(u => bip_prefix_cut(a, p, q, u)), es), beta) : B.Q}
  %h2 : {SF.cubic_energy(vol_side_bip(a, p, q, True{}, vs), vol_side_bip(a, p, q, False{}, vs), cut_weight_bip(a, p, q, es), beta) ==
         SF.cubic_energy(vol_side_bip(a, p, q, True{}, vs), _, Ch.cut_weight(~(u => bip_prefix_cut(a, p, q, u)), es), beta) : B.Q}
  %h3 : {SF.cubic_energy(vol_side_bip(a, p, q, True{}, vs), vol_side_bip(a, p, q, False{}, vs), cut_weight_bip(a, p, q, es), beta) ==
         SF.cubic_energy(vol_side_bip(a, p, q, True{}, vs), vol_side_bip(a, p, q, False{}, vs), _, beta) : B.Q}
  {==}

def count_range_bip_partition(+a: Nat, +p: Nat, +q: Nat, +len: Nat, +start: Nat) ->
  {Nat.add(count_range_bip(a, p, q, len, True{}, start), count_range_bip(a, p, q, len, False{}, start)) == len : Nat}:
  match len:
    case 0n: {==}
    case 1n+k:
      count_range_partition.step(bip_prefix_cut(a, p, q, start),
        count_range_bip(a, p, q, k, True{}, 1n+start),
        count_range_bip(a, p, q, k, False{}, 1n+start),
        k, count_range_bip_partition(a, p, q, k, 1n+start))

def vol_side_bip_append(+a: Nat, +p: Nat, +q: Nat, +target: Bool, +xs: List<&2, Ch.WVertex>, +ys: List<&2, Ch.WVertex>) ->
  B.Q.eq(vol_side_bip(a, p, q, target, list_append_wv(xs, ys)),
         B.Q.add(vol_side_bip(a, p, q, target, xs), vol_side_bip(a, p, q, target, ys))):
  match xs:
    case Nil{}:
      B.Q.eq_sym(B.Q.add(B.Q.zero(), vol_side_bip(a, p, q, target, ys)), vol_side_bip(a, p, q, target, ys),
        B.Q.add_zero_l(vol_side_bip(a, p, q, target, ys)))
    case Con{Ch.WV{+u, +d}, +rest}:
      vol_side_append.step(Bool.not(Bool.xor(bip_prefix_cut(a, p, q, u), target)), d,
        vol_side_bip(a, p, q, target, list_append_wv(rest, ys)),
        vol_side_bip(a, p, q, target, rest), vol_side_bip(a, p, q, target, ys),
        vol_side_bip_append(a, p, q, target, rest, ys))

def vol_side_bip_range(+a: Nat, +p: Nat, +q: Nat, +len: Nat, +target: Bool, +start: Nat, +d: B.Q) ->
  B.Q.eq(vol_side_bip(a, p, q, target, range_vs(len, start, d)),
         B.Q.mul(CM.q_of_nat(count_range_bip(a, p, q, len, target, start)), d)):
  match len:
    case 0n:
      B.Q.eq_sym(B.Q.mul(B.Q.zero(), d), B.Q.zero(), B.Q.mul_zero_l(d))
    case 1n+k:
      vol_side_range.step(Bool.not(Bool.xor(bip_prefix_cut(a, p, q, start), target)), d,
        vol_side_bip(a, p, q, target, range_vs(k, 1n+start, d)),
        count_range_bip(a, p, q, k, target, 1n+start),
        vol_side_bip_range(a, p, q, k, target, 1n+start, d))

def cut_weight_bip_append(+a: Nat, +p: Nat, +q: Nat, +xs: List<&2, Ch.WEdge>, +ys: List<&2, Ch.WEdge>) ->
  B.Q.eq(cut_weight_bip(a, p, q, list_append_we(xs, ys)),
         B.Q.add(cut_weight_bip(a, p, q, xs), cut_weight_bip(a, p, q, ys))):
  match xs:
    case Nil{}:
      B.Q.eq_sym(B.Q.add(B.Q.zero(), cut_weight_bip(a, p, q, ys)), cut_weight_bip(a, p, q, ys),
        B.Q.add_zero_l(cut_weight_bip(a, p, q, ys)))
    case Con{Ch.WE{+u, +v, +w}, +rest}:
      cut_weight_append.step(Bool.xor(bip_prefix_cut(a, p, q, u), bip_prefix_cut(a, p, q, v)), w,
        cut_weight_bip(a, p, q, list_append_we(rest, ys)),
        cut_weight_bip(a, p, q, rest), cut_weight_bip(a, p, q, ys),
        cut_weight_bip_append(a, p, q, rest, ys))

def cut_weight_bip_star(+a: Nat, +p: Nat, +q: Nat, +len: Nat, +u: Nat, +vstart: Nat) ->
  B.Q.eq(cut_weight_bip(a, p, q, star_es(len, u, vstart)),
         CM.q_of_nat(count_range_bip(a, p, q, len, Bool.not(bip_prefix_cut(a, p, q, u)), vstart))):
  match len:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+k:
      cut_weight_star.step(bip_prefix_cut(a, p, q, u), bip_prefix_cut(a, p, q, vstart),
        cut_weight_bip(a, p, q, star_es(k, u, 1n+vstart)),
        count_range_bip(a, p, q, k, Bool.not(bip_prefix_cut(a, p, q, u)), 1n+vstart),
        cut_weight_bip_star(a, p, q, k, u, 1n+vstart))

def cut_weight_bip_star_branch.go(+a: Nat, +p: Nat, +q: Nat, +bu: Bool, +b: Nat, +u: Nat, +vStart: Nat,
  hs: B.Q.eq(cut_weight_bip(a, p, q, star_es(b, u, vStart)), CM.q_of_nat(count_range_bip(a, p, q, b, Bool.not(bu), vStart)))) ->
  B.Q.eq(cut_weight_bip(a, p, q, star_es(b, u, vStart)),
         bool_pick(bu, CM.q_of_nat(count_range_bip(a, p, q, b, False{}, vStart)), CM.q_of_nat(count_range_bip(a, p, q, b, True{}, vStart)))):
  match bu hs:
    case True{} h1: h1
    case False{} h1: h1

def cut_weight_bip_kbip_go(+a: Nat, +p: Nat, +q: Nat, +lenA: Nat, +uStart: Nat, +vStart: Nat, +b: Nat) ->
  B.Q.eq(cut_weight_bip(a, p, q, kbip_es_go(lenA, uStart, vStart, b)),
         B.Q.add(
           B.Q.mul(CM.q_of_nat(count_range_bip(a, p, q, lenA, True{}, uStart)), CM.q_of_nat(count_range_bip(a, p, q, b, False{}, vStart))),
           B.Q.mul(CM.q_of_nat(count_range_bip(a, p, q, lenA, False{}, uStart)), CM.q_of_nat(count_range_bip(a, p, q, b, True{}, vStart))))):
  match lenA:
    case 0n:
      +qt = CM.q_of_nat(count_range_bip(a, p, q, b, True{}, vStart))
      +qf = CM.q_of_nat(count_range_bip(a, p, q, b, False{}, vStart))
      R.Ring.q_eq({Con{qt, Con{qf, Nil{}}} : R.QEnv()},
        R.QC{B.Q.zero()},
        R.QAdd{R.QMul{R.QC{B.Q.zero()}, R.QV{1}}, R.QMul{R.QC{B.Q.zero()}, R.QV{0}}}, {==})
    case 1n+k:
      cut_weight_kbip_go.step(bip_prefix_cut(a, p, q, uStart),
        cut_weight_bip(a, p, q, list_append_we(star_es(b, uStart, vStart), kbip_es_go(k, 1n+uStart, vStart, b))),
        cut_weight_bip(a, p, q, star_es(b, uStart, vStart)),
        cut_weight_bip(a, p, q, kbip_es_go(k, 1n+uStart, vStart, b)),
        count_range_bip(a, p, q, k, True{}, 1n+uStart),
        count_range_bip(a, p, q, k, False{}, 1n+uStart),
        CM.q_of_nat(count_range_bip(a, p, q, b, True{}, vStart)),
        CM.q_of_nat(count_range_bip(a, p, q, b, False{}, vStart)),
        cut_weight_bip_append(a, p, q, star_es(b, uStart, vStart), kbip_es_go(k, 1n+uStart, vStart, b)),
        cut_weight_bip_star_branch.go(a, p, q, bip_prefix_cut(a, p, q, uStart), b, uStart, vStart, cut_weight_bip_star(a, p, q, b, uStart, vStart)),
        cut_weight_bip_kbip_go(a, p, q, k, 1n+uStart, vStart, b))

def vol_total_append(+xs: List<&2, Ch.WVertex>, +ys: List<&2, Ch.WVertex>) ->
  B.Q.eq(Ch.vol_total(list_append_wv(xs, ys)), B.Q.add(Ch.vol_total(xs), Ch.vol_total(ys))):
  match xs:
    case Nil{}: B.Q.eq_sym(B.Q.add(B.Q.zero(), Ch.vol_total(ys)), Ch.vol_total(ys), B.Q.add_zero_l(Ch.vol_total(ys)))
    case Con{Ch.WV{_, +d}, +rest}:
      B.Q.eq_trans(B.Q.add(d, Ch.vol_total(list_append_wv(rest, ys))),
        B.Q.add(d, B.Q.add(Ch.vol_total(rest), Ch.vol_total(ys))),
        B.Q.add(B.Q.add(d, Ch.vol_total(rest)), Ch.vol_total(ys)),
        B.Q.add_congr(d, d, Ch.vol_total(list_append_wv(rest, ys)), B.Q.add(Ch.vol_total(rest), Ch.vol_total(ys)),
          B.Q.eq_refl(d), vol_total_append(rest, ys)),
        B.Q.eq_sym(B.Q.add(B.Q.add(d, Ch.vol_total(rest)), Ch.vol_total(ys)), B.Q.add(d, B.Q.add(Ch.vol_total(rest), Ch.vol_total(ys))),
          B.Q.add_assoc(d, Ch.vol_total(rest), Ch.vol_total(ys))))

def vol_total_range(+len: Nat, +start: Nat, +d: B.Q) ->
  B.Q.eq(Ch.vol_total(range_vs(len, start, d)), B.Q.mul(CM.q_of_nat(len), d)):
  match len:
    case 0n: B.Q.eq_sym(B.Q.mul(B.Q.zero(), d), B.Q.zero(), B.Q.mul_zero_l(d))
    case 1n+k:
      +qk = CM.q_of_nat(k)
      +h1 = B.Q.add_congr(d, d, Ch.vol_total(range_vs(k, 1n+start, d)), B.Q.mul(qk, d), B.Q.eq_refl(d), vol_total_range(k, 1n+start, d))
      +h2 = R.Ring.q_eq({Con{d, Con{qk, Nil{}}} : R.QEnv()}, R.QAdd{R.QV{0}, R.QMul{R.QV{1}, R.QV{0}}},
        R.QMul{R.QAdd{R.QC{B.Q.one()}, R.QV{1}}, R.QV{0}}, {==})
      +h3 = B.Q.mul_congr(B.Q.add(B.Q.one(), qk), CM.q_of_nat(1n+k), d, d,
        B.Q.eq_sym(CM.q_of_nat(1n+k), B.Q.add(B.Q.one(), qk), MP.q_of_nat_succ_eq(k)), B.Q.eq_refl(d))
      B.Q.eq_trans(B.Q.add(d, Ch.vol_total(range_vs(k, 1n+start, d))), B.Q.add(d, B.Q.mul(qk, d)), B.Q.mul(CM.q_of_nat(1n+k), d),
        h1, B.Q.eq_trans(B.Q.add(d, B.Q.mul(qk, d)), B.Q.mul(B.Q.add(B.Q.one(), qk), d), B.Q.mul(CM.q_of_nat(1n+k), d), h2, h3))

def kbip_vol_total_eq(+a: Nat, +b: Nat) ->
  B.Q.eq(Ch.vol_total(kbip_vs(a, b)), B.Q.mul(B.Q.two(), B.Q.mul(CM.q_of_nat(a), CM.q_of_nat(b)))):
  +qa = CM.q_of_nat(a)
  +qb = CM.q_of_nat(b)
  B.Q.eq_trans(Ch.vol_total(kbip_vs(a, b)),
    B.Q.add(Ch.vol_total(range_vs(a, 0n, qb)), Ch.vol_total(range_vs(b, a, qa))),
    B.Q.mul(B.Q.two(), B.Q.mul(qa, qb)),
    vol_total_append(range_vs(a, 0n, qb), range_vs(b, a, qa)),
    B.Q.eq_trans(B.Q.add(Ch.vol_total(range_vs(a, 0n, qb)), Ch.vol_total(range_vs(b, a, qa))),
      B.Q.add(B.Q.mul(qa, qb), B.Q.mul(qb, qa)), B.Q.mul(B.Q.two(), B.Q.mul(qa, qb)),
      B.Q.add_congr(Ch.vol_total(range_vs(a, 0n, qb)), B.Q.mul(qa, qb), Ch.vol_total(range_vs(b, a, qa)), B.Q.mul(qb, qa),
        vol_total_range(a, 0n, qb), vol_total_range(b, a, qa)),
      R.Ring.q_eq({Con{qa, Con{qb, Nil{}}} : R.QEnv()},
        R.QAdd{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QV{1}, R.QV{0}}}, R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{0}, R.QV{1}}}, {==})))

def count_range_add.step(+b: Bool, +c1: Nat, +c2: Nat, +c3: Nat, ih: {c1 == Nat.add(c2, c3) : Nat}) ->
  {count_range.step(Bool.not(Bool.xor(b, True{})), c1) == Nat.add(count_range.step(Bool.not(Bool.xor(b, True{})), c2), c3) : Nat}:
  match b:
    case True{}: Equal.cong(Nat, Nat, t => 1n+t, c1, Nat.add(c2, c3), ih)
    case False{}: ih

def count_range_bip_add(+a: Nat, +p: Nat, +q: Nat, +len1: Nat, +len2: Nat, +start: Nat) ->
  {count_range_bip(a, p, q, Nat.add(len1, len2), True{}, start) ==
   Nat.add(count_range_bip(a, p, q, len1, True{}, start), count_range_bip(a, p, q, len2, True{}, Nat.add(start, len1))) : Nat}:
  match len1:
    case 0n:
      Equal.cong(Nat, Nat, t => count_range_bip(a, p, q, len2, True{}, t), start, Nat.add(start, 0n),
        Equal.sym(Nat, Nat.add(start, 0n), start, nat_add_zero_r(start)))
    case 1n+r:
      +ih = Equal.trans(Nat,
        count_range_bip(a, p, q, Nat.add(r, len2), True{}, 1n+start),
        Nat.add(count_range_bip(a, p, q, r, True{}, 1n+start), count_range_bip(a, p, q, len2, True{}, 1n+Nat.add(start, r))),
        Nat.add(count_range_bip(a, p, q, r, True{}, 1n+start), count_range_bip(a, p, q, len2, True{}, Nat.add(start, 1n+r))),
        count_range_bip_add(a, p, q, r, len2, 1n+start),
        Equal.cong(Nat, Nat, t => Nat.add(count_range_bip(a, p, q, r, True{}, 1n+start), count_range_bip(a, p, q, len2, True{}, t)),
          1n+Nat.add(start, r), Nat.add(start, 1n+r),
          Equal.sym(Nat, Nat.add(start, 1n+r), 1n+Nat.add(start, r), nat_add_succ_r(start, r))))
      count_range_add.step(bip_prefix_cut(a, p, q, start), count_range_bip(a, p, q, Nat.add(r, len2), True{}, 1n+start),
        count_range_bip(a, p, q, r, True{}, 1n+start), count_range_bip(a, p, q, len2, True{}, Nat.add(start, 1n+r)), ih)

# 1. On [start, start + len) with start + len <= p: every u < p, so bip_prefix_cut == True
def count_prefix_lt_p(+a: Nat, +p: Nat, +q: Nat, +len: Nat, +start: Nat,
  hle: NatLe(Nat.add(start, len), p)) ->
  {count_range_bip(a, p, q, len, True{}, start) == len : Nat}:
  match len hle:
    case 0n _: {==}
    case 1n+r B.ExIntro{+d, +hd}:
      +h1 = Equal.trans(Nat, 1n+Nat.add(start, Nat.add(r, d)), Nat.add(Nat.add(start, 1n+r), d), p,
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(r, d)), Nat.add(1n+Nat.add(start, r), d), Nat.add(Nat.add(start, 1n+r), d),
          Equal.sym(Nat, Nat.add(1n+Nat.add(start, r), d), 1n+Nat.add(start, Nat.add(r, d)), nat_add_assoc(1n+start, r, d)),
          Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, r), Nat.add(start, 1n+r),
            Equal.sym(Nat, Nat.add(start, 1n+r), 1n+Nat.add(start, r), nat_add_succ_r(start, r)))),
        hd)
      +h_lt = nat_lt_bool_of_lt(start, p, B.ExIntro{Nat.add(r, d), h1})
      +h0 = Equal.cong(Bool, Bool, t => Bool.or(t, in_interval(a, q, start)), nat_lt_bool(start, p), True{}, h_lt)
      +hnext = Equal.trans(Nat, Nat.add(Nat.add(1n+start, r), d), Nat.add(Nat.add(start, 1n+r), d), p,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, r), Nat.add(start, 1n+r),
          Equal.sym(Nat, Nat.add(start, 1n+r), 1n+Nat.add(start, r), nat_add_succ_r(start, r))),
        hd)
      +ih = count_prefix_lt_p(a, p, q, r, 1n+start, B.ExIntro{d, hnext})
      Equal.trans(Nat,
        count_range.step(Bool.not(Bool.xor(bip_prefix_cut(a, p, q, start), True{})), count_range_bip(a, p, q, r, True{}, 1n+start)),
        count_range.step(Bool.not(Bool.xor(True{}, True{})), count_range_bip(a, p, q, r, True{}, 1n+start)),
        1n+r,
        Equal.cong(Bool, Nat, b => count_range.step(Bool.not(Bool.xor(b, True{})), count_range_bip(a, p, q, r, True{}, 1n+start)),
          bip_prefix_cut(a, p, q, start), True{}, h0),
        Equal.cong(Nat, Nat, t => 1n+t, count_range_bip(a, p, q, r, True{}, 1n+start), r, ih))

# 2. On [start, start + len) with p <= start and start + len <= a: bip_prefix_cut == False
def count_prefix_mid_false(+a: Nat, +p: Nat, +q: Nat, +len: Nat, +start: Nat,
  hge_p: NatLe(p, start), hle_a: NatLe(Nat.add(start, len), a)) ->
  {count_range_bip(a, p, q, len, True{}, start) == 0n : Nat}:
  match len hge_p hle_a:
    case 0n _ _: {==}
    case 1n+r B.ExIntro{+dp, +hdp} B.ExIntro{+da, +hda}:
      +h_lt_p = nat_lt_bool_false_of_le(start, p, B.ExIntro{dp, hdp})
      +h_start_lt_a = {B.ExIntro{Nat.add(r, da),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(r, da)), Nat.add(Nat.add(start, 1n+r), da), a,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(r, da)), Nat.add(1n+Nat.add(start, r), da), Nat.add(Nat.add(start, 1n+r), da),
            Equal.sym(Nat, Nat.add(1n+Nat.add(start, r), da), 1n+Nat.add(start, Nat.add(r, da)), nat_add_assoc(1n+start, r, da)),
            Equal.cong(Nat, Nat, t => Nat.add(t, da), 1n+Nat.add(start, r), Nat.add(start, 1n+r),
              Equal.sym(Nat, Nat.add(start, 1n+r), 1n+Nat.add(start, r), nat_add_succ_r(start, r)))),
          hda)} : NatLt(start, a)}
      +h_le_a = nat_le_bool_false_of_lt(start, a, h_start_lt_a)
      +h0 = Equal.trans(Bool,
        Bool.or(nat_lt_bool(start, p), Bool.and(nat_le_bool(a, start), nat_lt_bool(start, Nat.add(a, q)))),
        Bool.or(False{}, Bool.and(nat_le_bool(a, start), nat_lt_bool(start, Nat.add(a, q)))),
        False{},
        Equal.cong(Bool, Bool, t => Bool.or(t, Bool.and(nat_le_bool(a, start), nat_lt_bool(start, Nat.add(a, q)))), nat_lt_bool(start, p), False{}, h_lt_p),
        Equal.cong(Bool, Bool, t => Bool.and(t, nat_lt_bool(start, Nat.add(a, q))), nat_le_bool(a, start), False{}, h_le_a))
      +hge_next = {B.ExIntro{1n+dp, Equal.trans(Nat, Nat.add(p, 1n+dp), 1n+Nat.add(p, dp), 1n+start,
        nat_add_succ_r(p, dp), Equal.cong(Nat, Nat, t => 1n+t, Nat.add(p, dp), start, hdp))} : NatLe(p, 1n+start)}
      +hle_next = {B.ExIntro{da,
        Equal.trans(Nat, Nat.add(Nat.add(1n+start, r), da), Nat.add(Nat.add(start, 1n+r), da), a,
          Equal.cong(Nat, Nat, t => Nat.add(t, da), 1n+Nat.add(start, r), Nat.add(start, 1n+r),
            Equal.sym(Nat, Nat.add(start, 1n+r), 1n+Nat.add(start, r), nat_add_succ_r(start, r))),
          hda)} : NatLe(Nat.add(1n+start, r), a)}
      +ih = count_prefix_mid_false(a, p, q, r, 1n+start, hge_next, hle_next)
      Equal.trans(Nat,
        count_range.step(Bool.not(Bool.xor(bip_prefix_cut(a, p, q, start), True{})), count_range_bip(a, p, q, r, True{}, 1n+start)),
        count_range.step(Bool.not(Bool.xor(False{}, True{})), count_range_bip(a, p, q, r, True{}, 1n+start)),
        0n,
        Equal.cong(Bool, Nat, b => count_range.step(Bool.not(Bool.xor(b, True{})), count_range_bip(a, p, q, r, True{}, 1n+start)),
          bip_prefix_cut(a, p, q, start), False{}, h0),
        ih)

# 3. On [start, start + len) with a <= start and start + len <= a + q: bip_prefix_cut == True
def count_prefix_in_q(+a: Nat, +p: Nat, +q: Nat, +len: Nat, +start: Nat,
  hge_a: NatLe(a, start), hle_aq: NatLe(Nat.add(start, len), Nat.add(a, q))) ->
  {count_range_bip(a, p, q, len, True{}, start) == len : Nat}:
  match len hge_a hle_aq:
    case 0n _ _: {==}
    case 1n+r B.ExIntro{+da, +hda} B.ExIntro{+dq, +hdq}:
      +h_le = Equal.trans(Bool, nat_le_bool(a, start), nat_le_bool(a, Nat.add(a, da)), True{},
        Equal.cong(Nat, Bool, t => nat_le_bool(a, t), start, Nat.add(a, da), Equal.sym(Nat, Nat.add(a, da), start, hda)),
        nat_le_bool_add(a, da))
      +h_lt = nat_lt_bool_of_lt(start, Nat.add(a, q), B.ExIntro{Nat.add(r, dq),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(r, dq)), Nat.add(Nat.add(start, 1n+r), dq), Nat.add(a, q),
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(r, dq)), Nat.add(1n+Nat.add(start, r), dq), Nat.add(Nat.add(start, 1n+r), dq),
            Equal.sym(Nat, Nat.add(1n+Nat.add(start, r), dq), 1n+Nat.add(start, Nat.add(r, dq)), nat_add_assoc(1n+start, r, dq)),
            Equal.cong(Nat, Nat, t => Nat.add(t, dq), 1n+Nat.add(start, r), Nat.add(start, 1n+r),
              Equal.sym(Nat, Nat.add(start, 1n+r), 1n+Nat.add(start, r), nat_add_succ_r(start, r)))),
          hdq)})
      +h_in = Equal.trans(Bool, Bool.and(nat_le_bool(a, start), nat_lt_bool(start, Nat.add(a, q))),
        Bool.and(True{}, nat_lt_bool(start, Nat.add(a, q))), True{},
        Equal.cong(Bool, Bool, t => Bool.and(t, nat_lt_bool(start, Nat.add(a, q))), nat_le_bool(a, start), True{}, h_le),
        h_lt)
      +h0 = Equal.trans(Bool, Bool.or(nat_lt_bool(start, p), in_interval(a, q, start)),
        Bool.or(nat_lt_bool(start, p), True{}), True{},
        Equal.cong(Bool, Bool, t => Bool.or(nat_lt_bool(start, p), t), in_interval(a, q, start), True{}, h_in),
        bool_or_true_r(nat_lt_bool(start, p)))
      +hge_next = {B.ExIntro{1n+da, Equal.trans(Nat, Nat.add(a, 1n+da), 1n+Nat.add(a, da), 1n+start,
        nat_add_succ_r(a, da), Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a, da), start, hda))} : NatLe(a, 1n+start)}
      +hle_next = {B.ExIntro{dq,
        Equal.trans(Nat, Nat.add(Nat.add(1n+start, r), dq), Nat.add(Nat.add(start, 1n+r), dq), Nat.add(a, q),
          Equal.cong(Nat, Nat, t => Nat.add(t, dq), 1n+Nat.add(start, r), Nat.add(start, 1n+r),
            Equal.sym(Nat, Nat.add(start, 1n+r), 1n+Nat.add(start, r), nat_add_succ_r(start, r))),
          hdq)} : NatLe(Nat.add(1n+start, r), Nat.add(a, q))}
      +ih = count_prefix_in_q(a, p, q, r, 1n+start, hge_next, hle_next)
      Equal.trans(Nat,
        count_range.step(Bool.not(Bool.xor(bip_prefix_cut(a, p, q, start), True{})), count_range_bip(a, p, q, r, True{}, 1n+start)),
        count_range.step(Bool.not(Bool.xor(True{}, True{})), count_range_bip(a, p, q, r, True{}, 1n+start)),
        1n+r,
        Equal.cong(Bool, Nat, b => count_range.step(Bool.not(Bool.xor(b, True{})), count_range_bip(a, p, q, r, True{}, 1n+start)),
          bip_prefix_cut(a, p, q, start), True{}, h0),
        Equal.cong(Nat, Nat, t => 1n+t, count_range_bip(a, p, q, r, True{}, 1n+start), r, ih))

# 4. On [start, start + len) with p <= start and a + q <= start: bip_prefix_cut == False
def count_prefix_tail_false(+a: Nat, +p: Nat, +q: Nat, +len: Nat, +start: Nat,
  hge_p: NatLe(p, start), hge_aq: NatLe(Nat.add(a, q), start)) ->
  {count_range_bip(a, p, q, len, True{}, start) == 0n : Nat}:
  match len hge_p hge_aq:
    case 0n _ _: {==}
    case 1n+r B.ExIntro{+dp, +hdp} B.ExIntro{+dq, +hdq}:
      +h_lt_p = nat_lt_bool_false_of_le(start, p, B.ExIntro{dp, hdp})
      +h_lt_aq = nat_lt_bool_false_of_le(start, Nat.add(a, q), B.ExIntro{dq, hdq})
      +h_in = Equal.trans(Bool, Bool.and(nat_le_bool(a, start), nat_lt_bool(start, Nat.add(a, q))),
        Bool.and(nat_le_bool(a, start), False{}), False{},
        Equal.cong(Bool, Bool, t => Bool.and(nat_le_bool(a, start), t), nat_lt_bool(start, Nat.add(a, q)), False{}, h_lt_aq),
        bool_and_false_r(nat_le_bool(a, start)))
      +h0 = Equal.trans(Bool, Bool.or(nat_lt_bool(start, p), in_interval(a, q, start)),
        Bool.or(False{}, in_interval(a, q, start)), False{},
        Equal.cong(Bool, Bool, t => Bool.or(t, in_interval(a, q, start)), nat_lt_bool(start, p), False{}, h_lt_p),
        h_in)
      +hge_p_next = {B.ExIntro{1n+dp, Equal.trans(Nat, Nat.add(p, 1n+dp), 1n+Nat.add(p, dp), 1n+start,
        nat_add_succ_r(p, dp), Equal.cong(Nat, Nat, t => 1n+t, Nat.add(p, dp), start, hdp))} : NatLe(p, 1n+start)}
      +hge_aq_next = {B.ExIntro{1n+dq, Equal.trans(Nat, Nat.add(Nat.add(a, q), 1n+dq), 1n+Nat.add(Nat.add(a, q), dq), 1n+start,
        nat_add_succ_r(Nat.add(a, q), dq), Equal.cong(Nat, Nat, t => 1n+t, Nat.add(Nat.add(a, q), dq), start, hdq))} : NatLe(Nat.add(a, q), 1n+start)}
      +ih = count_prefix_tail_false(a, p, q, r, 1n+start, hge_p_next, hge_aq_next)
      Equal.trans(Nat,
        count_range.step(Bool.not(Bool.xor(bip_prefix_cut(a, p, q, start), True{})), count_range_bip(a, p, q, r, True{}, 1n+start)),
        count_range.step(Bool.not(Bool.xor(False{}, True{})), count_range_bip(a, p, q, r, True{}, 1n+start)),
        0n,
        Equal.cong(Bool, Nat, b => count_range.step(Bool.not(Bool.xor(b, True{})), count_range_bip(a, p, q, r, True{}, 1n+start)),
          bip_prefix_cut(a, p, q, start), False{}, h0),
        ih)

def count_prefix_left(+a: Nat, +p: Nat, +q: Nat, hp: NatLe(p, a)) ->
  {count_range_bip(a, p, q, a, True{}, 0n) == p : Nat}:
  match hp:
    case B.ExIntro{+r, +hr}:
      hsplit = Equal.trans(Nat, count_range_bip(a, p, q, a, True{}, 0n),
        count_range_bip(a, p, q, Nat.add(p, r), True{}, 0n),
        Nat.add(count_range_bip(a, p, q, p, True{}, 0n), count_range_bip(a, p, q, r, True{}, p)),
        Equal.cong(Nat, Nat, t => count_range_bip(a, p, q, t, True{}, 0n), a, Nat.add(p, r), Equal.sym(Nat, Nat.add(p, r), a, hr)),
        count_range_bip_add(a, p, q, p, r, 0n))
      h1 = count_prefix_lt_p(a, p, q, p, 0n, B.ExIntro{0n, nat_add_zero_r(p)})
      h2 = count_prefix_mid_false(a, p, q, r, p, B.ExIntro{0n, nat_add_zero_r(p)},
        B.ExIntro{0n, Equal.trans(Nat, Nat.add(Nat.add(p, r), 0n), Nat.add(p, r), a, nat_add_zero_r(Nat.add(p, r)), hr)})
      Equal.trans(Nat, count_range_bip(a, p, q, a, True{}, 0n),
        Nat.add(count_range_bip(a, p, q, p, True{}, 0n), count_range_bip(a, p, q, r, True{}, p)), p,
        hsplit,
        Equal.trans(Nat,
          Nat.add(count_range_bip(a, p, q, p, True{}, 0n), count_range_bip(a, p, q, r, True{}, p)),
          Nat.add(p, 0n), p,
          Equal.trans(Nat,
            Nat.add(count_range_bip(a, p, q, p, True{}, 0n), count_range_bip(a, p, q, r, True{}, p)),
            Nat.add(p, count_range_bip(a, p, q, r, True{}, p)), Nat.add(p, 0n),
            Equal.cong(Nat, Nat, t => Nat.add(t, count_range_bip(a, p, q, r, True{}, p)),
              count_range_bip(a, p, q, p, True{}, 0n), p, h1),
            Equal.cong(Nat, Nat, t => Nat.add(p, t), count_range_bip(a, p, q, r, True{}, p), 0n, h2)),
          nat_add_zero_r(p)))

def count_prefix_right(+a: Nat, +b: Nat, +p: Nat, +q: Nat, hp: NatLe(p, a), hq: NatLe(q, b)) ->
  {count_range_bip(a, p, q, b, True{}, a) == q : Nat}:
  match hq:
    case B.ExIntro{+r, +hr}:
      hsplit = Equal.trans(Nat, count_range_bip(a, p, q, b, True{}, a),
        count_range_bip(a, p, q, Nat.add(q, r), True{}, a),
        Nat.add(count_range_bip(a, p, q, q, True{}, a), count_range_bip(a, p, q, r, True{}, Nat.add(a, q))),
        Equal.cong(Nat, Nat, t => count_range_bip(a, p, q, t, True{}, a), b, Nat.add(q, r), Equal.sym(Nat, Nat.add(q, r), b, hr)),
        count_range_bip_add(a, p, q, q, r, a))
      h1 = count_prefix_in_q(a, p, q, q, a, B.ExIntro{0n, nat_add_zero_r(a)}, B.ExIntro{0n, nat_add_zero_r(Nat.add(a, q))})
      h2 = count_prefix_tail_false(a, p, q, r, Nat.add(a, q),
        nat_le_trans(p, a, Nat.add(a, q), hp, B.ExIntro{q, {==}}),
        B.ExIntro{0n, nat_add_zero_r(Nat.add(a, q))})
      Equal.trans(Nat, count_range_bip(a, p, q, b, True{}, a),
        Nat.add(count_range_bip(a, p, q, q, True{}, a), count_range_bip(a, p, q, r, True{}, Nat.add(a, q))), q,
        hsplit,
        Equal.trans(Nat,
          Nat.add(count_range_bip(a, p, q, q, True{}, a), count_range_bip(a, p, q, r, True{}, Nat.add(a, q))),
          Nat.add(q, 0n), q,
          Equal.trans(Nat,
            Nat.add(count_range_bip(a, p, q, q, True{}, a), count_range_bip(a, p, q, r, True{}, Nat.add(a, q))),
            Nat.add(q, count_range_bip(a, p, q, r, True{}, Nat.add(a, q))), Nat.add(q, 0n),
            Equal.cong(Nat, Nat, t => Nat.add(t, count_range_bip(a, p, q, r, True{}, Nat.add(a, q))),
              count_range_bip(a, p, q, q, True{}, a), q, h1),
            Equal.cong(Nat, Nat, t => Nat.add(q, t), count_range_bip(a, p, q, r, True{}, Nat.add(a, q)), 0n, h2)),
          nat_add_zero_r(q)))

# THEOREM 4a (NON-COPRIME CONDENSATION AT beta = 3 — BOTH GENERAL CUT & EXPLICIT PREFIX CUT):
# (i) Any cut `~inA` with left count a1 and right count b1 (where a = g*a1, b = g*b1, g >= 2, a1,b1 >= 1)
#     strictly lowers `SF.cubic_mitosis_cost` for EVERY beta < 3!
def non_coprime_kbip_cut_breaks_below_three(~inA: Nat -> Bool, +a: Nat, +b: Nat, +g: Nat, +a1: Nat, +b1: Nat,
  hg: NatLe(2n, g), ha1: NatLe(1n, a1), hb1: NatLe(1n, b1),
  +ha_eq: {a == nat_mul(g, a1) : Nat}, +hb_eq: {b == nat_mul(g, b1) : Nat},
  +hp_eq: {count_range(~inA, a, True{}, 0n) == a1 : Nat},
  +hq_eq: {count_range(~inA, b, True{}, a) == b1 : Nat},
  +beta: B.Q, hbeta: B.Q.lt(beta, B.Q.three())) ->
  B.Q.lt(SF.cubic_mitosis_cost(~inA, kbip_vs(a, b), kbip_es(a, b), beta),
         SF.cubic_unified_cost(kbip_vs(a, b))):
  match hg ha1 hb1:
    case B.ExIntro{+g1, +hg1} B.ExIntro{+rA, +hrA} B.ExIntro{+rB, +hrB}:
      +vs = kbip_vs(a, b)
      +es = kbip_es(a, b)
      +p_cnt = count_range(~inA, a, True{}, 0n)
      +q_cnt = count_range(~inA, b, True{}, a)
      +p_rem = count_range(~inA, a, False{}, 0n)
      +q_rem = count_range(~inA, b, False{}, a)
      +hpb_qa_nat = Equal.trans(Nat, nat_mul(p_cnt, b), nat_mul(a1, nat_mul(g, b1)), nat_mul(q_cnt, a),
        Equal.trans(Nat, nat_mul(p_cnt, b), nat_mul(a1, b), nat_mul(a1, nat_mul(g, b1)),
          Equal.cong(Nat, Nat, t => nat_mul(t, b), p_cnt, a1, hp_eq),
          Equal.cong(Nat, Nat, t => nat_mul(a1, t), b, nat_mul(g, b1), hb_eq)),
        Equal.trans(Nat, nat_mul(a1, nat_mul(g, b1)), nat_mul(b1, nat_mul(g, a1)), nat_mul(q_cnt, a),
          Equal.trans(Nat, nat_mul(a1, nat_mul(g, b1)), nat_mul(g, nat_mul(a1, b1)), nat_mul(b1, nat_mul(g, a1)),
            nat_mul_lcomm(a1, g, b1),
            Equal.trans(Nat, nat_mul(g, nat_mul(a1, b1)), nat_mul(g, nat_mul(b1, a1)), nat_mul(b1, nat_mul(g, a1)),
              Equal.cong(Nat, Nat, t => nat_mul(g, t), nat_mul(a1, b1), nat_mul(b1, a1), nat_mul_comm(a1, b1)),
              nat_mul_lcomm(g, b1, a1))),
          Equal.trans(Nat, nat_mul(b1, nat_mul(g, a1)), nat_mul(b1, a), nat_mul(q_cnt, a),
            Equal.cong(Nat, Nat, t => nat_mul(b1, t), nat_mul(g, a1), a, Equal.sym(Nat, a, nat_mul(g, a1), ha_eq)),
            Equal.cong(Nat, Nat, t => nat_mul(t, a), b1, q_cnt, Equal.sym(Nat, q_cnt, b1, hq_eq)))))
      +va = Ch.vol_side(~inA, True{}, vs)
      +vb = Ch.vol_side(~inA, False{}, vs)
      +lq = Ch.laplacian_quad(~(u => Ch.cut_vec(~inA, va, vb, u)), es)
      +ns = Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inA, va, vb, u)), vs)
      +qa = CM.q_of_nat(a)
      +qb = CM.q_of_nat(b)
      +qp = CM.q_of_nat(p_cnt)
      +qq = CM.q_of_nat(q_cnt)
      +hpb_qa = B.Q.eq_trans(B.Q.mul(qp, qb), CM.q_of_nat(nat_mul(p_cnt, b)), B.Q.mul(qq, qa),
        B.Q.eq_sym(CM.q_of_nat(nat_mul(p_cnt, b)), B.Q.mul(qp, qb), q_of_nat_mul(p_cnt, b)),
        B.Q.eq_trans(CM.q_of_nat(nat_mul(p_cnt, b)), CM.q_of_nat(nat_mul(q_cnt, a)), B.Q.mul(qq, qa),
          q_of_nat_congr(nat_mul(p_cnt, b), nat_mul(q_cnt, a), hpb_qa_nat),
          q_of_nat_mul(q_cnt, a)))
      +hdiff0 = B.Q.sub_eq_zero_of_eq(B.Q.mul(qp, qb), B.Q.mul(qq, qa), hpb_qa)
      +hsq0 = B.Q.eq_trans(B.Q.sq(B.Q.sub(B.Q.mul(qp, qb), B.Q.mul(qq, qa))), B.Q.sq(B.Q.zero()), B.Q.zero(),
        B.Q.mul_congr(B.Q.sub(B.Q.mul(qp, qb), B.Q.mul(qq, qa)), B.Q.zero(),
          B.Q.sub(B.Q.mul(qp, qb), B.Q.mul(qq, qa)), B.Q.zero(), hdiff0, hdiff0),
        B.Q.mul_zero_r(B.Q.zero()))
      +hlq_sub_ns0 = B.Q.eq_trans(B.Q.sub(lq, ns),
        B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(qa, qb)), B.Q.sq(B.Q.sub(B.Q.mul(qp, qb), B.Q.mul(qq, qa)))),
        B.Q.zero(),
        kbip_exact_laplacian_excess(~inA, a, b),
        B.Q.eq_trans(
          B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(qa, qb)), B.Q.sq(B.Q.sub(B.Q.mul(qp, qb), B.Q.mul(qq, qa)))),
          B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(qa, qb)), B.Q.zero()), B.Q.zero(),
          B.Q.mul_congr_r(B.Q.mul(B.Q.two(), B.Q.mul(qa, qb)),
            B.Q.sq(B.Q.sub(B.Q.mul(qp, qb), B.Q.mul(qq, qa))), B.Q.zero(), hsq0),
          B.Q.mul_zero_r(B.Q.mul(B.Q.two(), B.Q.mul(qa, qb)))))
      +hlq_eq_ns = B.Q.eq_of_sub_zero(lq, ns, hlq_sub_ns0)
      +hp_pos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), CM.q_of_nat(1n+rA), qp,
        B.Q.eq_refl(B.Q.zero()), q_of_nat_congr(1n+rA, p_cnt, Equal.trans(Nat, 1n+rA, a1, p_cnt, hrA, Equal.sym(Nat, p_cnt, a1, hp_eq))),
        q_of_nat_succ_pos(rA))
      +hb_succ = Equal.trans(Nat, 1n+Nat.add(rB, nat_mul(1n+g1, b1)), Nat.add(b1, nat_mul(1n+g1, b1)), b,
        Equal.cong(Nat, Nat, t => Nat.add(t, nat_mul(1n+g1, b1)), 1n+rB, b1, hrB),
        Equal.trans(Nat, nat_mul(2n+g1, b1), nat_mul(g, b1), b,
          Equal.cong(Nat, Nat, t => nat_mul(t, b1), 2n+g1, g, hg1), Equal.sym(Nat, b, nat_mul(g, b1), hb_eq)))
      +hb_pos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), CM.q_of_nat(1n+Nat.add(rB, nat_mul(1n+g1, b1))), qb,
        B.Q.eq_refl(B.Q.zero()), q_of_nat_congr(1n+Nat.add(rB, nat_mul(1n+g1, b1)), b, hb_succ),
        q_of_nat_succ_pos(Nat.add(rB, nat_mul(1n+g1, b1))))
      +hp_rem_eq = nat_add_cancel_l(a1, p_rem, nat_mul(1n+g1, a1),
        Equal.trans(Nat, Nat.add(a1, p_rem), Nat.add(p_cnt, p_rem), Nat.add(a1, nat_mul(1n+g1, a1)),
          Equal.cong(Nat, Nat, t => Nat.add(t, p_rem), a1, p_cnt, Equal.sym(Nat, p_cnt, a1, hp_eq)),
          Equal.trans(Nat, Nat.add(p_cnt, p_rem), a, nat_mul(2n+g1, a1),
            count_range_partition(~inA, a, 0n),
            Equal.trans(Nat, a, nat_mul(g, a1), nat_mul(2n+g1, a1),
              ha_eq, Equal.cong(Nat, Nat, t => nat_mul(t, a1), g, 2n+g1, Equal.sym(Nat, 2n+g1, g, hg1))))))
      +hp_rem_succ = Equal.trans(Nat, 1n+Nat.add(rA, nat_mul(g1, a1)), Nat.add(a1, nat_mul(g1, a1)), p_rem,
        Equal.cong(Nat, Nat, t => Nat.add(t, nat_mul(g1, a1)), 1n+rA, a1, hrA),
        Equal.sym(Nat, p_rem, nat_mul(1n+g1, a1), hp_rem_eq))
      +hp_rem_pos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), CM.q_of_nat(1n+Nat.add(rA, nat_mul(g1, a1))), CM.q_of_nat(p_rem),
        B.Q.eq_refl(B.Q.zero()), q_of_nat_congr(1n+Nat.add(rA, nat_mul(g1, a1)), p_rem, hp_rem_succ),
        q_of_nat_succ_pos(Nat.add(rA, nat_mul(g1, a1))))
      +hva_pos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.add(B.Q.mul(qp, qb), B.Q.mul(qq, qa)), va,
        B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(va, B.Q.add(B.Q.mul(qp, qb), B.Q.mul(qq, qa)), kbip_vol_a_eq(~inA, a, b)),
        B.Q.pos_add_nonneg(B.Q.mul(qp, qb), B.Q.mul(qq, qa),
          B.Q.pos_mul_pos(qp, qb, hp_pos, hb_pos),
          B.Q.mul_nonneg(qq, qa, MP.q_of_nat_nonneg(q_cnt), MP.q_of_nat_nonneg(a))))
      +hvb_pos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.add(B.Q.mul(CM.q_of_nat(p_rem), qb), B.Q.mul(CM.q_of_nat(q_rem), qa)), vb,
        B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(vb, B.Q.add(B.Q.mul(CM.q_of_nat(p_rem), qb), B.Q.mul(CM.q_of_nat(q_rem), qa)), kbip_vol_b_eq(~inA, a, b)),
        B.Q.pos_add_nonneg(B.Q.mul(CM.q_of_nat(p_rem), qb), B.Q.mul(CM.q_of_nat(q_rem), qa),
          B.Q.pos_mul_pos(CM.q_of_nat(p_rem), qb, hp_rem_pos, hb_pos),
          B.Q.mul_nonneg(CM.q_of_nat(q_rem), qa, MP.q_of_nat_nonneg(q_rem), MP.q_of_nat_nonneg(a))))
      +hns_pos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.mul(va, vb), B.Q.add(va, vb)), ns,
        B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(ns, B.Q.mul(B.Q.mul(va, vb), B.Q.add(va, vb)), Ch.cut_vec_norm_eq(~inA, vs)),
        B.Q.pos_mul_pos(B.Q.mul(va, vb), B.Q.add(va, vb),
          B.Q.pos_mul_pos(va, vb, hva_pos, hvb_pos), B.Q.pos_add_pos(va, vb, hva_pos, hvb_pos)))
      +uc = SF.cubic_unified_cost(vs)
      +mc = SF.cubic_mitosis_cost(~inA, vs, es, beta)
      +hgap_eq = B.Q.eq_trans(B.Q.sub(uc, mc),
        B.Q.sub(B.Q.mul(B.Q.three(), ns), B.Q.mul(beta, lq)),
        B.Q.mul(B.Q.sub(B.Q.three(), beta), ns),
        SF.cubic_mitosis_exact_laplacian(~inA, vs, es, beta),
        B.Q.eq_trans(B.Q.sub(B.Q.mul(B.Q.three(), ns), B.Q.mul(beta, lq)),
          B.Q.sub(B.Q.mul(B.Q.three(), ns), B.Q.mul(beta, ns)),
          B.Q.mul(B.Q.sub(B.Q.three(), beta), ns),
          B.Q.sub_congr(B.Q.mul(B.Q.three(), ns), B.Q.mul(B.Q.three(), ns), B.Q.mul(beta, lq), B.Q.mul(beta, ns),
            B.Q.eq_refl(B.Q.mul(B.Q.three(), ns)), B.Q.mul_congr_r(beta, lq, ns, hlq_eq_ns)),
          B.Q.eq_sym(B.Q.mul(B.Q.sub(B.Q.three(), beta), ns), B.Q.sub(B.Q.mul(B.Q.three(), ns), B.Q.mul(beta, ns)),
            B.Q.sub_mul_r(B.Q.three(), beta, ns))))
      +hdiff_pos = B.Q.pos_mul_pos(B.Q.sub(B.Q.three(), beta), ns, B.Q.pos_sub_of_lt(beta, B.Q.three(), hbeta), hns_pos)
      B.Q.lt_of_pos_sub(mc, uc,
        B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.sub(B.Q.three(), beta), ns), B.Q.sub(uc, mc),
          B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(B.Q.sub(uc, mc), B.Q.mul(B.Q.sub(B.Q.three(), beta), ns), hgap_eq), hdiff_pos))

# (ii) Explicit runtime prefix cut `bip_prefix_cut(a, a1, b1)` on `(kbip_vs(a, b), kbip_es(a, b))`
#      STRICTLY breaks `SF.cubic_unified_cost(kbip_vs(a, b))` for EVERY beta < 3!
def non_coprime_kbip_breaks_below_three(+a: Nat, +b: Nat, +g: Nat, +a1: Nat, +b1: Nat,
  hg: NatLe(2n, g), ha1: NatLe(1n, a1), hb1: NatLe(1n, b1),
  +ha_eq: {a == nat_mul(g, a1) : Nat}, +hb_eq: {b == nat_mul(g, b1) : Nat},
  +beta: B.Q, hbeta: B.Q.lt(beta, B.Q.three())) ->
  B.Q.lt(cubic_mitosis_bip(a, a1, b1, kbip_vs(a, b), kbip_es(a, b), beta),
         SF.cubic_unified_cost(kbip_vs(a, b))):
  match hg ha1 hb1:
    case B.ExIntro{+g1, +hg1} B.ExIntro{+rA, +hrA} B.ExIntro{+rB, +hrB}:
      +vs = kbip_vs(a, b)
      +es = kbip_es(a, b)
      +hp_le = {B.ExIntro{nat_mul(1n+g1, a1),
        Equal.trans(Nat, nat_mul(2n+g1, a1), nat_mul(g, a1), a,
          Equal.cong(Nat, Nat, t => nat_mul(t, a1), 2n+g1, g, hg1), Equal.sym(Nat, a, nat_mul(g, a1), ha_eq))} : NatLe(a1, a)}
      +hq_le = {B.ExIntro{nat_mul(1n+g1, b1),
        Equal.trans(Nat, nat_mul(2n+g1, b1), nat_mul(g, b1), b,
          Equal.cong(Nat, Nat, t => nat_mul(t, b1), 2n+g1, g, hg1), Equal.sym(Nat, b, nat_mul(g, b1), hb_eq))} : NatLe(b1, b)}
      +p_cnt = count_range_bip(a, a1, b1, a, True{}, 0n)
      +q_cnt = count_range_bip(a, a1, b1, b, True{}, a)
      +p_rem = count_range_bip(a, a1, b1, a, False{}, 0n)
      +q_rem = count_range_bip(a, a1, b1, b, False{}, a)
      +hp_eq = count_prefix_left(a, a1, b1, hp_le)
      +hq_eq = count_prefix_right(a, b, a1, b1, hp_le, hq_le)
      +qa = CM.q_of_nat(a)
      +qb = CM.q_of_nat(b)
      +qg = CM.q_of_nat(g)
      +qa1 = CM.q_of_nat(a1)
      +qb1 = CM.q_of_nat(b1)
      # Exact Nat equalities: p_cnt == a1, q_cnt == b1, p_rem == (1+g1)*a1, q_rem == (1+g1)*b1, a == g*a1, b == g*b1
      +hp_rem_eq = nat_add_cancel_l(a1, p_rem, nat_mul(1n+g1, a1),
        Equal.trans(Nat, Nat.add(a1, p_rem), Nat.add(p_cnt, p_rem), Nat.add(a1, nat_mul(1n+g1, a1)),
          Equal.cong(Nat, Nat, t => Nat.add(t, p_rem), a1, p_cnt, Equal.sym(Nat, p_cnt, a1, hp_eq)),
          Equal.trans(Nat, Nat.add(p_cnt, p_rem), a, nat_mul(2n+g1, a1),
            count_range_bip_partition(a, a1, b1, a, 0n),
            Equal.trans(Nat, a, nat_mul(g, a1), nat_mul(2n+g1, a1),
              ha_eq, Equal.cong(Nat, Nat, t => nat_mul(t, a1), g, 2n+g1, Equal.sym(Nat, 2n+g1, g, hg1))))))
      +hq_rem_eq = nat_add_cancel_l(b1, q_rem, nat_mul(1n+g1, b1),
        Equal.trans(Nat, Nat.add(b1, q_rem), Nat.add(q_cnt, q_rem), Nat.add(b1, nat_mul(1n+g1, b1)),
          Equal.cong(Nat, Nat, t => Nat.add(t, q_rem), b1, q_cnt, Equal.sym(Nat, q_cnt, b1, hq_eq)),
          Equal.trans(Nat, Nat.add(q_cnt, q_rem), b, nat_mul(2n+g1, b1),
            count_range_bip_partition(a, a1, b1, b, a),
            Equal.trans(Nat, b, nat_mul(g, b1), nat_mul(2n+g1, b1),
              hb_eq, Equal.cong(Nat, Nat, t => nat_mul(t, b1), g, 2n+g1, Equal.sym(Nat, 2n+g1, g, hg1))))))
      +qg1 = CM.q_of_nat(1n+g1)
      +hqa_g = B.Q.eq_trans(qa, CM.q_of_nat(nat_mul(g, a1)), B.Q.mul(B.Q.add(B.Q.one(), qg1), qa1),
        q_of_nat_congr(a, nat_mul(g, a1), ha_eq),
        B.Q.eq_trans(CM.q_of_nat(nat_mul(g, a1)), B.Q.mul(qg, qa1), B.Q.mul(B.Q.add(B.Q.one(), qg1), qa1),
          q_of_nat_mul(g, a1),
          B.Q.mul_congr(qg, B.Q.add(B.Q.one(), qg1), qa1, qa1,
            B.Q.eq_trans(qg, CM.q_of_nat(2n+g1), B.Q.add(B.Q.one(), qg1),
              q_of_nat_congr(g, 2n+g1, Equal.sym(Nat, 2n+g1, g, hg1)), MP.q_of_nat_succ_eq(1n+g1)),
            B.Q.eq_refl(qa1))))
      +hqb_g = B.Q.eq_trans(qb, CM.q_of_nat(nat_mul(g, b1)), B.Q.mul(B.Q.add(B.Q.one(), qg1), qb1),
        q_of_nat_congr(b, nat_mul(g, b1), hb_eq),
        B.Q.eq_trans(CM.q_of_nat(nat_mul(g, b1)), B.Q.mul(qg, qb1), B.Q.mul(B.Q.add(B.Q.one(), qg1), qb1),
          q_of_nat_mul(g, b1),
          B.Q.mul_congr(qg, B.Q.add(B.Q.one(), qg1), qb1, qb1,
            B.Q.eq_trans(qg, CM.q_of_nat(2n+g1), B.Q.add(B.Q.one(), qg1),
              q_of_nat_congr(g, 2n+g1, Equal.sym(Nat, 2n+g1, g, hg1)), MP.q_of_nat_succ_eq(1n+g1)),
            B.Q.eq_refl(qb1))))
      +hp_q = q_of_nat_congr(p_cnt, a1, hp_eq)
      +hq_q = q_of_nat_congr(q_cnt, b1, hq_eq)
      +hp_rem_q = B.Q.eq_trans(CM.q_of_nat(p_rem), CM.q_of_nat(nat_mul(1n+g1, a1)), B.Q.mul(qg1, qa1),
        q_of_nat_congr(p_rem, nat_mul(1n+g1, a1), hp_rem_eq), q_of_nat_mul(1n+g1, a1))
      +hq_rem_q = B.Q.eq_trans(CM.q_of_nat(q_rem), CM.q_of_nat(nat_mul(1n+g1, b1)), B.Q.mul(qg1, qb1),
        q_of_nat_congr(q_rem, nat_mul(1n+g1, b1), hq_rem_eq), q_of_nat_mul(1n+g1, b1))
      # Express va, vb, cw, vt purely in terms of (qa1, qb1, qg1)!
      +qa_e = B.Q.mul(B.Q.add(B.Q.one(), qg1), qa1)
      +qb_e = B.Q.mul(B.Q.add(B.Q.one(), qg1), qb1)
      +va = vol_side_bip(a, a1, b1, True{}, vs)
      +vb = vol_side_bip(a, a1, b1, False{}, vs)
      +cw = cut_weight_bip(a, a1, b1, es)
      +vt = Ch.vol_total(vs)
      +va_e = B.Q.add(B.Q.mul(qa1, qb_e), B.Q.mul(qb1, qa_e))
      +vb_e = B.Q.add(B.Q.mul(B.Q.mul(qg1, qa1), qb_e), B.Q.mul(B.Q.mul(qg1, qb1), qa_e))
      +cw_e = B.Q.add(B.Q.mul(qa1, B.Q.mul(qg1, qb1)), B.Q.mul(B.Q.mul(qg1, qa1), qb1))
      +vt_e = B.Q.mul(B.Q.two(), B.Q.mul(qa_e, qb_e))
      +hva = B.Q.eq_trans(va,
        B.Q.add(vol_side_bip(a, a1, b1, True{}, range_vs(a, 0n, qb)), vol_side_bip(a, a1, b1, True{}, range_vs(b, a, qa))),
        va_e,
        vol_side_bip_append(a, a1, b1, True{}, range_vs(a, 0n, qb), range_vs(b, a, qa)),
        B.Q.add_congr(
          vol_side_bip(a, a1, b1, True{}, range_vs(a, 0n, qb)), B.Q.mul(qa1, qb_e),
          vol_side_bip(a, a1, b1, True{}, range_vs(b, a, qa)), B.Q.mul(qb1, qa_e),
          B.Q.eq_trans(vol_side_bip(a, a1, b1, True{}, range_vs(a, 0n, qb)), B.Q.mul(CM.q_of_nat(p_cnt), qb), B.Q.mul(qa1, qb_e),
            vol_side_bip_range(a, a1, b1, a, True{}, 0n, qb), B.Q.mul_congr(CM.q_of_nat(p_cnt), qa1, qb, qb_e, hp_q, hqb_g)),
          B.Q.eq_trans(vol_side_bip(a, a1, b1, True{}, range_vs(b, a, qa)), B.Q.mul(CM.q_of_nat(q_cnt), qa), B.Q.mul(qb1, qa_e),
            vol_side_bip_range(a, a1, b1, b, True{}, a, qa), B.Q.mul_congr(CM.q_of_nat(q_cnt), qb1, qa, qa_e, hq_q, hqa_g))))
      +hvb = B.Q.eq_trans(vb,
        B.Q.add(vol_side_bip(a, a1, b1, False{}, range_vs(a, 0n, qb)), vol_side_bip(a, a1, b1, False{}, range_vs(b, a, qa))),
        vb_e,
        vol_side_bip_append(a, a1, b1, False{}, range_vs(a, 0n, qb), range_vs(b, a, qa)),
        B.Q.add_congr(
          vol_side_bip(a, a1, b1, False{}, range_vs(a, 0n, qb)), B.Q.mul(B.Q.mul(qg1, qa1), qb_e),
          vol_side_bip(a, a1, b1, False{}, range_vs(b, a, qa)), B.Q.mul(B.Q.mul(qg1, qb1), qa_e),
          B.Q.eq_trans(vol_side_bip(a, a1, b1, False{}, range_vs(a, 0n, qb)), B.Q.mul(CM.q_of_nat(p_rem), qb), B.Q.mul(B.Q.mul(qg1, qa1), qb_e),
            vol_side_bip_range(a, a1, b1, a, False{}, 0n, qb), B.Q.mul_congr(CM.q_of_nat(p_rem), B.Q.mul(qg1, qa1), qb, qb_e, hp_rem_q, hqb_g)),
          B.Q.eq_trans(vol_side_bip(a, a1, b1, False{}, range_vs(b, a, qa)), B.Q.mul(CM.q_of_nat(q_rem), qa), B.Q.mul(B.Q.mul(qg1, qb1), qa_e),
            vol_side_bip_range(a, a1, b1, b, False{}, a, qa), B.Q.mul_congr(CM.q_of_nat(q_rem), B.Q.mul(qg1, qb1), qa, qa_e, hq_rem_q, hqa_g))))
      +hcw = B.Q.eq_trans(cw,
        B.Q.add(B.Q.mul(CM.q_of_nat(p_cnt), CM.q_of_nat(q_rem)), B.Q.mul(CM.q_of_nat(p_rem), CM.q_of_nat(q_cnt))),
        cw_e,
        cut_weight_bip_kbip_go(a, a1, b1, a, 0n, a, b),
        B.Q.add_congr(
          B.Q.mul(CM.q_of_nat(p_cnt), CM.q_of_nat(q_rem)), B.Q.mul(qa1, B.Q.mul(qg1, qb1)),
          B.Q.mul(CM.q_of_nat(p_rem), CM.q_of_nat(q_cnt)), B.Q.mul(B.Q.mul(qg1, qa1), qb1),
          B.Q.mul_congr(CM.q_of_nat(p_cnt), qa1, CM.q_of_nat(q_rem), B.Q.mul(qg1, qb1), hp_q, hq_rem_q),
          B.Q.mul_congr(CM.q_of_nat(p_rem), B.Q.mul(qg1, qa1), CM.q_of_nat(q_cnt), qb1, hp_rem_q, hq_q)))
      +hvt = B.Q.eq_trans(vt, B.Q.mul(B.Q.two(), B.Q.mul(qa, qb)), vt_e,
        kbip_vol_total_eq(a, b),
        B.Q.mul_congr_r(B.Q.two(), B.Q.mul(qa, qb), B.Q.mul(qa_e, qb_e), B.Q.mul_congr(qa, qa_e, qb, qb_e, hqa_g, hqb_g)))
      # Pure 4-variable polynomial identity in (qa1, qb1, qg1, beta):
      #   vt_e^3 - (va_e^3 + vb_e^3 + beta*(va_e + vb_e)^2*cw_e) == (3 - beta) * va_e * vb_e * (va_e + vb_e)!
      +uc = SF.cubic_unified_cost(vs)
      +mc = cubic_mitosis_bip(a, a1, b1, vs, es, beta)
      +uc_e = MP.q_cube(vt_e)
      +mc_e = SF.cubic_energy(va_e, vb_e, cw_e, beta)
      +huc = SF.q_cube_congr(vt, vt_e, hvt)
      +hvab = B.Q.add_congr(va, va_e, vb, vb_e, hva, hvb)
      +hmc = B.Q.add_congr(
        B.Q.add(MP.q_cube(va), MP.q_cube(vb)), B.Q.add(MP.q_cube(va_e), MP.q_cube(vb_e)),
        B.Q.mul(beta, B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw)), B.Q.mul(beta, B.Q.mul(B.Q.sq(B.Q.add(va_e, vb_e)), cw_e)),
        B.Q.add_congr(MP.q_cube(va), MP.q_cube(va_e), MP.q_cube(vb), MP.q_cube(vb_e), SF.q_cube_congr(va, va_e, hva), SF.q_cube_congr(vb, vb_e, hvb)),
        B.Q.mul_congr_r(beta, B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw), B.Q.mul(B.Q.sq(B.Q.add(va_e, vb_e)), cw_e),
          B.Q.mul_congr(B.Q.sq(B.Q.add(va, vb)), B.Q.sq(B.Q.add(va_e, vb_e)), cw, cw_e,
            B.Q.mul_congr(B.Q.add(va, vb), B.Q.add(va_e, vb_e), B.Q.add(va, vb), B.Q.add(va_e, vb_e), hvab, hvab), hcw)))
      +ea1 = {R.QV{0} : R.QExpr}
      +eb1 = {R.QV{1} : R.QExpr}
      +eg1 = {R.QV{2} : R.QExpr}
      +ebt = {R.QV{3} : R.QExpr}
      +eae = {R.QMul{R.QAdd{R.QC{B.Q.one()}, eg1}, ea1} : R.QExpr}
      +ebe = {R.QMul{R.QAdd{R.QC{B.Q.one()}, eg1}, eb1} : R.QExpr}
      +evae = {R.QAdd{R.QMul{ea1, ebe}, R.QMul{eb1, eae}} : R.QExpr}
      +evbe = {R.QAdd{R.QMul{R.QMul{eg1, ea1}, ebe}, R.QMul{R.QMul{eg1, eb1}, eae}} : R.QExpr}
      +ecwe = {R.QAdd{R.QMul{ea1, R.QMul{eg1, eb1}}, R.QMul{R.QMul{eg1, ea1}, eb1}} : R.QExpr}
      +evte = {R.QMul{R.QC{B.Q.two()}, R.QMul{eae, ebe}} : R.QExpr}
      +evab_e = {R.QAdd{evae, evbe} : R.QExpr}
      +hpoly = R.Ring.q_eq({Con{qa1, Con{qb1, Con{qg1, Con{beta, Nil{}}}}} : R.QEnv()},
        R.QSub{R.QMul{evte, R.QMul{evte, evte}},
               R.QAdd{R.QAdd{R.QMul{evae, R.QMul{evae, evae}}, R.QMul{evbe, R.QMul{evbe, evbe}}},
                      R.QMul{ebt, R.QMul{R.QExpr.sq(evab_e), ecwe}}}},
        R.QMul{R.QSub{R.QC{B.Q.three()}, ebt}, R.QMul{R.QMul{evae, evbe}, evab_e}}, {==})
      +hgap_eq = B.Q.eq_trans(B.Q.sub(uc, mc), B.Q.sub(uc_e, mc_e),
        B.Q.mul(B.Q.sub(B.Q.three(), beta), B.Q.mul(B.Q.mul(va_e, vb_e), B.Q.add(va_e, vb_e))),
        B.Q.sub_congr(uc, uc_e, mc, mc_e, huc, hmc), hpoly)
      # Positivity of (3 - beta) * va_e * vb_e * (va_e + vb_e):
      +hqa1_pos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), CM.q_of_nat(1n+rA), qa1,
        B.Q.eq_refl(B.Q.zero()), q_of_nat_congr(1n+rA, a1, hrA), q_of_nat_succ_pos(rA))
      +hqb1_pos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), CM.q_of_nat(1n+rB), qb1,
        B.Q.eq_refl(B.Q.zero()), q_of_nat_congr(1n+rB, b1, hrB), q_of_nat_succ_pos(rB))
      +hqg1_pos = q_of_nat_succ_pos(g1)
      +h1g1_pos = B.Q.pos_add_pos(B.Q.one(), qg1, B.Q.pos_one(), hqg1_pos)
      +hqa_e_pos = B.Q.pos_mul_pos(B.Q.add(B.Q.one(), qg1), qa1, h1g1_pos, hqa1_pos)
      +hqb_e_pos = B.Q.pos_mul_pos(B.Q.add(B.Q.one(), qg1), qb1, h1g1_pos, hqb1_pos)
      +hvae_pos = B.Q.pos_add_pos(B.Q.mul(qa1, qb_e), B.Q.mul(qb1, qa_e),
        B.Q.pos_mul_pos(qa1, qb_e, hqa1_pos, hqb_e_pos), B.Q.pos_mul_pos(qb1, qa_e, hqb1_pos, hqa_e_pos))
      +hvbe_pos = B.Q.pos_add_pos(B.Q.mul(B.Q.mul(qg1, qa1), qb_e), B.Q.mul(B.Q.mul(qg1, qb1), qa_e),
        B.Q.pos_mul_pos(B.Q.mul(qg1, qa1), qb_e, B.Q.pos_mul_pos(qg1, qa1, hqg1_pos, hqa1_pos), hqb_e_pos),
        B.Q.pos_mul_pos(B.Q.mul(qg1, qb1), qa_e, B.Q.pos_mul_pos(qg1, qb1, hqg1_pos, hqb1_pos), hqa_e_pos))
      +hns_e_pos = B.Q.pos_mul_pos(B.Q.mul(va_e, vb_e), B.Q.add(va_e, vb_e),
        B.Q.pos_mul_pos(va_e, vb_e, hvae_pos, hvbe_pos), B.Q.pos_add_pos(va_e, vb_e, hvae_pos, hvbe_pos))
      +hdiff_pos = B.Q.pos_mul_pos(B.Q.sub(B.Q.three(), beta), B.Q.mul(B.Q.mul(va_e, vb_e), B.Q.add(va_e, vb_e)),
        B.Q.pos_sub_of_lt(beta, B.Q.three(), hbeta), hns_e_pos)
      B.Q.lt_of_pos_sub(mc, uc,
        B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
          B.Q.mul(B.Q.sub(B.Q.three(), beta), B.Q.mul(B.Q.mul(va_e, vb_e), B.Q.add(va_e, vb_e))),
          B.Q.sub(uc, mc), B.Q.eq_refl(B.Q.zero()),
          B.Q.eq_sym(B.Q.sub(uc, mc), B.Q.mul(B.Q.sub(B.Q.three(), beta), B.Q.mul(B.Q.mul(va_e, vb_e), B.Q.add(va_e, vb_e))), hgap_eq),
          hdiff_pos))

# Unified boundary SOS lemma for p == 0 (or p' == 0 by symmetry!):
# For a = 2+a1, b = 2+b1, q = 1+q0, va_sym = q*a, vb_sym = (2*b - q)*a:
#   (a^2*b^2 - 1)*(q*a)^2 - (q*a)*((2*b - q)*a) == q*a^2*b * (6 + 4*b1 + (4*a1 + a1^2)*b + a^2*b*q0) >= 0!
def kbip_boundary_sos(+a1: Nat, +b1: Nat, +q0: Nat) ->
  B.Q.le(
    B.Q.mul(B.Q.mul(CM.q_of_nat(1n+q0), CM.q_of_nat(2n+a1)),
            B.Q.mul(B.Q.sub(B.Q.mul(B.Q.two(), CM.q_of_nat(2n+b1)), CM.q_of_nat(1n+q0)), CM.q_of_nat(2n+a1))),
    B.Q.mul(B.Q.sub(B.Q.sq(B.Q.mul(CM.q_of_nat(2n+a1), CM.q_of_nat(2n+b1))), B.Q.one()),
            B.Q.sq(B.Q.mul(CM.q_of_nat(1n+q0), CM.q_of_nat(2n+a1))))):
  +qa = CM.q_of_nat(2n+a1)
  +qb = CM.q_of_nat(2n+b1)
  +qq = CM.q_of_nat(1n+q0)
  +qa1 = CM.q_of_nat(a1)
  +qb1 = CM.q_of_nat(b1)
  +qq0 = CM.q_of_nat(q0)
  +qa_c = B.Q.add(B.Q.two(), qa1)
  +qb_c = B.Q.add(B.Q.two(), qb1)
  +qq_c = B.Q.add(B.Q.one(), qq0)
  +ha = q_of_nat_add2(a1)
  +hb = q_of_nat_add2(b1)
  +hq = MP.q_of_nat_succ_eq(q0)
  +qa1_nn = MP.q_of_nat_nonneg(a1)
  +qb1_nn = MP.q_of_nat_nonneg(b1)
  +qq0_nn = MP.q_of_nat_nonneg(q0)
  +qa_c_nn = B.Q.add_nonneg(B.Q.two(), qa1, q_nonneg_two(), qa1_nn)
  +qb_c_nn = B.Q.add_nonneg(B.Q.two(), qb1, q_nonneg_two(), qb1_nn)
  +qq_c_nn = B.Q.add_nonneg(B.Q.one(), qq0, B.Q.nonneg_one(), qq0_nn)
  +s_core = B.Q.add(B.Q.mul(B.Q.two(), B.Q.three()),
    B.Q.add(B.Q.mul(B.Q.four(), qb1),
      B.Q.add(B.Q.mul(B.Q.add(B.Q.mul(B.Q.four(), qa1), B.Q.sq(qa1)), qb_c),
        B.Q.mul(B.Q.mul(B.Q.sq(qa_c), qb_c), qq0))))
  +hs_nn = B.Q.add_nonneg(B.Q.mul(B.Q.two(), B.Q.three()),
    B.Q.add(B.Q.mul(B.Q.four(), qb1),
      B.Q.add(B.Q.mul(B.Q.add(B.Q.mul(B.Q.four(), qa1), B.Q.sq(qa1)), qb_c),
        B.Q.mul(B.Q.mul(B.Q.sq(qa_c), qb_c), qq0))),
    B.Q.mul_nonneg(B.Q.two(), B.Q.three(), q_nonneg_two(), q_nonneg_three()),
    B.Q.add_nonneg(B.Q.mul(B.Q.four(), qb1),
      B.Q.add(B.Q.mul(B.Q.add(B.Q.mul(B.Q.four(), qa1), B.Q.sq(qa1)), qb_c),
        B.Q.mul(B.Q.mul(B.Q.sq(qa_c), qb_c), qq0)),
      B.Q.mul_nonneg(B.Q.four(), qb1, q_nonneg_four(), qb1_nn),
      B.Q.add_nonneg(B.Q.mul(B.Q.add(B.Q.mul(B.Q.four(), qa1), B.Q.sq(qa1)), qb_c),
        B.Q.mul(B.Q.mul(B.Q.sq(qa_c), qb_c), qq0),
        B.Q.mul_nonneg(B.Q.add(B.Q.mul(B.Q.four(), qa1), B.Q.sq(qa1)), qb_c,
          B.Q.add_nonneg(B.Q.mul(B.Q.four(), qa1), B.Q.sq(qa1),
            B.Q.mul_nonneg(B.Q.four(), qa1, q_nonneg_four(), qa1_nn), B.Q.sq_nonneg(qa1)),
          qb_c_nn),
        B.Q.mul_nonneg(B.Q.mul(B.Q.sq(qa_c), qb_c), qq0,
          B.Q.mul_nonneg(B.Q.sq(qa_c), qb_c, B.Q.sq_nonneg(qa_c), qb_c_nn), qq0_nn))))
  +sos = B.Q.mul(B.Q.mul(qq_c, B.Q.mul(B.Q.sq(qa_c), qb_c)), s_core)
  +hsos_nn = B.Q.mul_nonneg(B.Q.mul(qq_c, B.Q.mul(B.Q.sq(qa_c), qb_c)), s_core,
    B.Q.mul_nonneg(qq_c, B.Q.mul(B.Q.sq(qa_c), qb_c), qq_c_nn,
      B.Q.mul_nonneg(B.Q.sq(qa_c), qb_c, B.Q.sq_nonneg(qa_c), qb_c_nn)),
    hs_nn)
  +lhs = B.Q.mul(B.Q.mul(qq, qa), B.Q.mul(B.Q.sub(B.Q.mul(B.Q.two(), qb), qq), qa))
  +rhs = B.Q.mul(B.Q.sub(B.Q.sq(B.Q.mul(qa, qb)), B.Q.one()), B.Q.sq(B.Q.mul(qq, qa)))
  +lhs_c = B.Q.mul(B.Q.mul(qq_c, qa_c), B.Q.mul(B.Q.sub(B.Q.mul(B.Q.two(), qb_c), qq_c), qa_c))
  +rhs_c = B.Q.mul(B.Q.sub(B.Q.sq(B.Q.mul(qa_c, qb_c)), B.Q.one()), B.Q.sq(B.Q.mul(qq_c, qa_c)))
  +hlhs = B.Q.mul_congr(B.Q.mul(qq, qa), B.Q.mul(qq_c, qa_c),
    B.Q.mul(B.Q.sub(B.Q.mul(B.Q.two(), qb), qq), qa), B.Q.mul(B.Q.sub(B.Q.mul(B.Q.two(), qb_c), qq_c), qa_c),
    B.Q.mul_congr(qq, qq_c, qa, qa_c, hq, ha),
    B.Q.mul_congr(B.Q.sub(B.Q.mul(B.Q.two(), qb), qq), B.Q.sub(B.Q.mul(B.Q.two(), qb_c), qq_c), qa, qa_c,
      B.Q.sub_congr(B.Q.mul(B.Q.two(), qb), B.Q.mul(B.Q.two(), qb_c), qq, qq_c, B.Q.mul_congr_r(B.Q.two(), qb, qb_c, hb), hq), ha))
  +hrhs = B.Q.mul_congr(
    B.Q.sub(B.Q.sq(B.Q.mul(qa, qb)), B.Q.one()), B.Q.sub(B.Q.sq(B.Q.mul(qa_c, qb_c)), B.Q.one()),
    B.Q.sq(B.Q.mul(qq, qa)), B.Q.sq(B.Q.mul(qq_c, qa_c)),
    B.Q.sub_congr(B.Q.sq(B.Q.mul(qa, qb)), B.Q.sq(B.Q.mul(qa_c, qb_c)), B.Q.one(), B.Q.one(),
      B.Q.mul_congr(B.Q.mul(qa, qb), B.Q.mul(qa_c, qb_c), B.Q.mul(qa, qb), B.Q.mul(qa_c, qb_c),
        B.Q.mul_congr(qa, qa_c, qb, qb_c, ha, hb), B.Q.mul_congr(qa, qa_c, qb, qb_c, ha, hb)),
      B.Q.eq_refl(B.Q.one())),
    B.Q.mul_congr(B.Q.mul(qq, qa), B.Q.mul(qq_c, qa_c), B.Q.mul(qq, qa), B.Q.mul(qq_c, qa_c),
      B.Q.mul_congr(qq, qq_c, qa, qa_c, hq, ha), B.Q.mul_congr(qq, qq_c, qa, qa_c, hq, ha)))
  +ea1 = {R.QV{0} : R.QExpr}
  +eb1 = {R.QV{1} : R.QExpr}
  +eq0 = {R.QV{2} : R.QExpr}
  +ea = {R.QAdd{R.QC{B.Q.two()}, ea1} : R.QExpr}
  +eb = {R.QAdd{R.QC{B.Q.two()}, eb1} : R.QExpr}
  +eq = {R.QAdd{R.QC{B.Q.one()}, eq0} : R.QExpr}
  +hpoly = R.Ring.q_eq({Con{qa1, Con{qb1, Con{qq0, Nil{}}}} : R.QEnv()},
    R.QSub{
      R.QMul{R.QSub{R.QExpr.sq(R.QMul{ea, eb}), R.QC{B.Q.one()}}, R.QExpr.sq(R.QMul{eq, ea})},
      R.QMul{R.QMul{eq, ea}, R.QMul{R.QSub{R.QMul{R.QC{B.Q.two()}, eb}, eq}, ea}}},
    R.QMul{R.QMul{eq, R.QMul{R.QExpr.sq(ea), eb}},
      R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QC{B.Q.three()}},
        R.QAdd{R.QMul{R.QC{B.Q.four()}, eb1},
          R.QAdd{R.QMul{R.QAdd{R.QMul{R.QC{B.Q.four()}, ea1}, R.QExpr.sq(ea1)}, eb},
            R.QMul{R.QMul{R.QExpr.sq(ea), eb}, eq0}}}}}, {==})
  +hsub_eq = B.Q.eq_trans(B.Q.sub(rhs, lhs), B.Q.sub(rhs_c, lhs_c), sos,
    B.Q.sub_congr(rhs, rhs_c, lhs, lhs_c, hrhs, hlhs), hpoly)
  B.Q.le_of_nonneg_sub(lhs, rhs,
    B.Q.le_rw(B.Q.zero(), B.Q.zero(), sos, B.Q.sub(rhs, lhs),
      B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(B.Q.sub(rhs, lhs), sos, hsub_eq), hsos_nn))

# Helper: (2+a1)^2 * (2+b1)^2 - 1 >= 0 (in fact >= 15)
def ab_sq_sub_one_nonneg(+a1: Nat, +b1: Nat) ->
  B.Q.nonneg(B.Q.sub(B.Q.sq(B.Q.mul(CM.q_of_nat(2n+a1), CM.q_of_nat(2n+b1))), B.Q.one())):
  +qa = CM.q_of_nat(2n+a1)
  +qb = CM.q_of_nat(2n+b1)
  +qa1 = CM.q_of_nat(a1)
  +qb1 = CM.q_of_nat(b1)
  +ha = q_of_nat_add2(a1)
  +hb = q_of_nat_add2(b1)
  +hab_c = B.Q.mul_congr(qa, B.Q.add(B.Q.two(), qa1), qb, B.Q.add(B.Q.two(), qb1), ha, hb)
  +hsq_c = B.Q.sub_congr(B.Q.sq(B.Q.mul(qa, qb)), B.Q.sq(B.Q.mul(B.Q.add(B.Q.two(), qa1), B.Q.add(B.Q.two(), qb1))),
    B.Q.one(), B.Q.one(), B.Q.mul_congr(B.Q.mul(qa, qb), B.Q.mul(B.Q.add(B.Q.two(), qa1), B.Q.add(B.Q.two(), qb1)),
      B.Q.mul(qa, qb), B.Q.mul(B.Q.add(B.Q.two(), qa1), B.Q.add(B.Q.two(), qb1)), hab_c, hab_c), B.Q.eq_refl(B.Q.one()))
  +d = B.Q.add(B.Q.two(), B.Q.add(B.Q.two(), B.Q.add(B.Q.mul(B.Q.two(), qb1), B.Q.add(B.Q.mul(B.Q.two(), qa1), B.Q.mul(qa1, qb1)))))
  # (2+a1)*(2+b1) - 1 = 3 + 2*a1 + 2*b1 + a1*b1 >= 0, and (2+a1)*(2+b1) + 1 >= 0!
  +f1 = B.Q.add(B.Q.three(), B.Q.add(B.Q.mul(B.Q.two(), qa1), B.Q.add(B.Q.mul(B.Q.two(), qb1), B.Q.mul(qa1, qb1))))
  +f2 = B.Q.add(B.Q.one(), B.Q.mul(B.Q.add(B.Q.two(), qa1), B.Q.add(B.Q.two(), qb1)))
  +qa1_nn = MP.q_of_nat_nonneg(a1)
  +qb1_nn = MP.q_of_nat_nonneg(b1)
  +hf1 = B.Q.add_nonneg(B.Q.three(), B.Q.add(B.Q.mul(B.Q.two(), qa1), B.Q.add(B.Q.mul(B.Q.two(), qb1), B.Q.mul(qa1, qb1))),
    q_nonneg_three(),
    B.Q.add_nonneg(B.Q.mul(B.Q.two(), qa1), B.Q.add(B.Q.mul(B.Q.two(), qb1), B.Q.mul(qa1, qb1)),
      B.Q.mul_nonneg(B.Q.two(), qa1, q_nonneg_two(), qa1_nn),
      B.Q.add_nonneg(B.Q.mul(B.Q.two(), qb1), B.Q.mul(qa1, qb1),
        B.Q.mul_nonneg(B.Q.two(), qb1, q_nonneg_two(), qb1_nn),
        B.Q.mul_nonneg(qa1, qb1, qa1_nn, qb1_nn))))
  +hf2 = B.Q.add_nonneg(B.Q.one(), B.Q.mul(B.Q.add(B.Q.two(), qa1), B.Q.add(B.Q.two(), qb1)),
    B.Q.nonneg_one(),
    B.Q.mul_nonneg(B.Q.add(B.Q.two(), qa1), B.Q.add(B.Q.two(), qb1),
      B.Q.add_nonneg(B.Q.two(), qa1, q_nonneg_two(), qa1_nn),
      B.Q.add_nonneg(B.Q.two(), qb1, q_nonneg_two(), qb1_nn)))
  +ea1 = {R.QV{0} : R.QExpr}
  +eb1 = {R.QV{1} : R.QExpr}
  +ea = {R.QAdd{R.QC{B.Q.two()}, ea1} : R.QExpr}
  +eb = {R.QAdd{R.QC{B.Q.two()}, eb1} : R.QExpr}
  +hpoly = R.Ring.q_eq({Con{qa1, Con{qb1, Nil{}}} : R.QEnv()},
    R.QSub{R.QExpr.sq(R.QMul{ea, eb}), R.QC{B.Q.one()}},
    R.QMul{
      R.QAdd{R.QC{B.Q.three()}, R.QAdd{R.QMul{R.QC{B.Q.two()}, ea1}, R.QAdd{R.QMul{R.QC{B.Q.two()}, eb1}, R.QMul{ea1, eb1}}}},
      R.QAdd{R.QC{B.Q.one()}, R.QMul{ea, eb}}}, {==})
  +heq = B.Q.eq_trans(B.Q.sub(B.Q.sq(B.Q.mul(qa, qb)), B.Q.one()),
    B.Q.sub(B.Q.sq(B.Q.mul(B.Q.add(B.Q.two(), qa1), B.Q.add(B.Q.two(), qb1))), B.Q.one()),
    B.Q.mul(f1, f2), hsq_c, hpoly)
  B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(f1, f2), B.Q.sub(B.Q.sq(B.Q.mul(qa, qb)), B.Q.one()),
    B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(B.Q.sub(B.Q.sq(B.Q.mul(qa, qb)), B.Q.one()), B.Q.mul(f1, f2), heq),
    B.Q.mul_nonneg(f1, f2, hf1, hf2))

def nat_lt_eq_absurd(+x: Nat, +y: Nat, hxy: {x == y : Nat}, hlt: NatLt(x, y)) -> Empty:
  match hlt:
    case B.ExIntro{+d, hd}:
      nat_lt_irrefl.go(y, d,
        Equal.trans(Nat, 1n+Nat.add(y, d), 1n+Nat.add(x, d), y,
          Equal.cong(Nat, Nat, t => 1n+Nat.add(t, d), y, x, Equal.sym(Nat, x, y, hxy)), hd))

# Core helper for coprime_kbip_rayleigh_gap taking p, p1, q, q1 as matchable parameters!
def coprime_kbip_rayleigh_gap.core(+a1: Nat, +b1: Nat, +va: B.Q, +vb: B.Q,
  +p: Nat, +p1: Nat, +q: Nat, +q1: Nat,
  +hcop: IsBezoutCoprime(2n+a1, 2n+b1),
  hpa_nat: {Nat.add(p, p1) == 2n+a1 : Nat},
  hqb_nat: {Nat.add(q, q1) == 2n+b1 : Nat},
  hnt_lo: NatLe(1n, Nat.add(p, q)),
  hnt_hi: NatLt(Nat.add(p, q), Nat.add(2n+a1, 2n+b1)),
  +hva: B.Q.eq(va, B.Q.add(B.Q.mul(CM.q_of_nat(p), CM.q_of_nat(2n+b1)), B.Q.mul(CM.q_of_nat(q), CM.q_of_nat(2n+a1)))),
  +hvb: B.Q.eq(vb, B.Q.add(B.Q.mul(CM.q_of_nat(p1), CM.q_of_nat(2n+b1)), B.Q.mul(CM.q_of_nat(q1), CM.q_of_nat(2n+a1)))),
  +hp1_sub: B.Q.eq(CM.q_of_nat(p1), B.Q.sub(CM.q_of_nat(2n+a1), CM.q_of_nat(p))),
  +hq1_sub: B.Q.eq(CM.q_of_nat(q1), B.Q.sub(CM.q_of_nat(2n+b1), CM.q_of_nat(q)))) ->
  B.Q.le(
    B.Q.mul(va, vb),
    B.Q.mul(B.Q.sub(B.Q.sq(B.Q.mul(CM.q_of_nat(2n+a1), CM.q_of_nat(2n+b1))), B.Q.one()),
            B.Q.sq(B.Q.sub(B.Q.mul(CM.q_of_nat(p), CM.q_of_nat(2n+b1)), B.Q.mul(CM.q_of_nat(q), CM.q_of_nat(2n+a1)))))):
  match p p1 hpa_nat hnt_lo hnt_hi hva hvb hp1_sub:
    case 0n _ _ hlo _ hva0 hvb0 hp1_0:
      match q hqb_nat hlo hva0 hvb0 hq1_sub:
        case 0n _ hlo0 _ _ _:
          match hlo0:
            case B.ExIntro{+d, h0}:
              +qa = CM.q_of_nat(2n+a1)
              +qb = CM.q_of_nat(2n+b1)
              +ab_sq = B.Q.sq(B.Q.mul(qa, qb))
              B.Empty.elim(B.Q.le(B.Q.mul(va, vb), B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), B.Q.sq(B.Q.sub(B.Q.mul(B.Q.zero(), qb), B.Q.mul(B.Q.zero(), qa))))),
                nat_succ_ne_zero(d, h0))
        case 1n+q0 _ _ hva0q hvb0q hq1_q:
          +qa = CM.q_of_nat(2n+a1)
          +qb = CM.q_of_nat(2n+b1)
          +ab_sq = B.Q.sq(B.Q.mul(qa, qb))
          +hva_s = B.Q.eq_trans(va, B.Q.add(B.Q.mul(B.Q.zero(), qb), B.Q.mul(CM.q_of_nat(1n+q0), qa)), B.Q.mul(CM.q_of_nat(1n+q0), qa),
            hva0q, R.Ring.q_eq({Con{qa, Con{qb, Con{CM.q_of_nat(1n+q0), Nil{}}}} : R.QEnv()},
              R.QAdd{R.QMul{R.QC{B.Q.zero()}, R.QV{1}}, R.QMul{R.QV{2}, R.QV{0}}}, R.QMul{R.QV{2}, R.QV{0}}, {==}))
          +hvb_s = B.Q.eq_trans(vb,
            B.Q.add(B.Q.mul(CM.q_of_nat(p1), qb), B.Q.mul(CM.q_of_nat(q1), qa)),
            B.Q.mul(B.Q.sub(B.Q.mul(B.Q.two(), qb), CM.q_of_nat(1n+q0)), qa),
            hvb0q,
            B.Q.eq_trans(
              B.Q.add(B.Q.mul(CM.q_of_nat(p1), qb), B.Q.mul(CM.q_of_nat(q1), qa)),
              B.Q.add(B.Q.mul(B.Q.sub(qa, B.Q.zero()), qb), B.Q.mul(B.Q.sub(qb, CM.q_of_nat(1n+q0)), qa)),
              B.Q.mul(B.Q.sub(B.Q.mul(B.Q.two(), qb), CM.q_of_nat(1n+q0)), qa),
              B.Q.add_congr(B.Q.mul(CM.q_of_nat(p1), qb), B.Q.mul(B.Q.sub(qa, B.Q.zero()), qb),
                B.Q.mul(CM.q_of_nat(q1), qa), B.Q.mul(B.Q.sub(qb, CM.q_of_nat(1n+q0)), qa),
                B.Q.mul_congr(CM.q_of_nat(p1), B.Q.sub(qa, B.Q.zero()), qb, qb, hp1_0, B.Q.eq_refl(qb)),
                B.Q.mul_congr(CM.q_of_nat(q1), B.Q.sub(qb, CM.q_of_nat(1n+q0)), qa, qa, hq1_q, B.Q.eq_refl(qa))),
              R.Ring.q_eq({Con{qa, Con{qb, Con{CM.q_of_nat(1n+q0), Nil{}}}} : R.QEnv()},
                R.QAdd{R.QMul{R.QSub{R.QV{0}, R.QC{B.Q.zero()}}, R.QV{1}}, R.QMul{R.QSub{R.QV{1}, R.QV{2}}, R.QV{0}}},
                R.QMul{R.QSub{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{2}}, R.QV{0}}, {==})))
          +hdsq_s = R.Ring.q_eq({Con{qa, Con{qb, Con{CM.q_of_nat(1n+q0), Nil{}}}} : R.QEnv()},
            R.QExpr.sq(R.QMul{R.QV{2}, R.QV{0}}),
            R.QExpr.sq(R.QSub{R.QMul{R.QC{B.Q.zero()}, R.QV{1}}, R.QMul{R.QV{2}, R.QV{0}}}), {==})
          B.Q.le_rw(
            B.Q.mul(B.Q.mul(CM.q_of_nat(1n+q0), qa), B.Q.mul(B.Q.sub(B.Q.mul(B.Q.two(), qb), CM.q_of_nat(1n+q0)), qa)), B.Q.mul(va, vb),
            B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), B.Q.sq(B.Q.mul(CM.q_of_nat(1n+q0), qa))),
            B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), B.Q.sq(B.Q.sub(B.Q.mul(B.Q.zero(), qb), B.Q.mul(CM.q_of_nat(1n+q0), qa)))),
            B.Q.eq_sym(B.Q.mul(va, vb), B.Q.mul(B.Q.mul(CM.q_of_nat(1n+q0), qa), B.Q.mul(B.Q.sub(B.Q.mul(B.Q.two(), qb), CM.q_of_nat(1n+q0)), qa)),
              B.Q.mul_congr(va, B.Q.mul(CM.q_of_nat(1n+q0), qa), vb, B.Q.mul(B.Q.sub(B.Q.mul(B.Q.two(), qb), CM.q_of_nat(1n+q0)), qa), hva_s, hvb_s)),
            B.Q.mul_congr_r(B.Q.sub(ab_sq, B.Q.one()), B.Q.sq(B.Q.mul(CM.q_of_nat(1n+q0), qa)),
              B.Q.sq(B.Q.sub(B.Q.mul(B.Q.zero(), qb), B.Q.mul(CM.q_of_nat(1n+q0), qa))), hdsq_s),
            kbip_boundary_sos(a1, b1, q0))
    case 1n+p0 0n hpa0 _ hhi hvaA hvbA _:
      match q1 hqb_nat hhi hvaA hvbA hq1_sub:
        case 0n hqb0 hhi0 _ _ _:
          +a = {2n+a1 : Nat}
          +b = {2n+b1 : Nat}
          +qa = CM.q_of_nat(a)
          +qb = CM.q_of_nat(b)
          +qq = CM.q_of_nat(q)
          +ab_sq = B.Q.sq(B.Q.mul(qa, qb))
          +hq_eq_b = Equal.trans(Nat, q, Nat.add(q, 0n), b, Equal.sym(Nat, Nat.add(q, 0n), q, nat_add_zero_r(q)), hqb0)
          +hp_eq_a_nat = Equal.trans(Nat, 1n+p0, Nat.add(1n+p0, 0n), a, Equal.sym(Nat, Nat.add(1n+p0, 0n), 1n+p0, nat_add_zero_r(1n+p0)), hpa0)
          +hsum_ab = Equal.trans(Nat, Nat.add(1n+p0, q), Nat.add(a, q), Nat.add(a, b),
            Equal.cong(Nat, Nat, t => Nat.add(t, q), 1n+p0, a, hp_eq_a_nat),
            Equal.cong(Nat, Nat, t => Nat.add(a, t), q, b, hq_eq_b))
          B.Empty.elim(B.Q.le(B.Q.mul(va, vb), B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), B.Q.sq(B.Q.sub(B.Q.mul(CM.q_of_nat(1n+p0), qb), B.Q.mul(qq, qa))))),
            nat_lt_eq_absurd(Nat.add(1n+p0, q), Nat.add(a, b), hsum_ab, hhi0))
        case 1n+q0 _ _ hvaAq hvbAq hq1_q:
          +a = {2n+a1 : Nat}
          +b = {2n+b1 : Nat}
          +qa = CM.q_of_nat(a)
          +qb = CM.q_of_nat(b)
          +qq = CM.q_of_nat(q)
          +ab_sq = B.Q.sq(B.Q.mul(qa, qb))
          +hp_eq_a = q_of_nat_congr(1n+p0, a, Equal.trans(Nat, 1n+p0, Nat.add(1n+p0, 0n), a,
            Equal.sym(Nat, Nat.add(1n+p0, 0n), 1n+p0, nat_add_zero_r(1n+p0)), hpa0))
          +qq1_q = CM.q_of_nat(1n+q0)
          +hq_sub_q1 = q_sub_eq_of_add_eq(qq1_q, qq, qb,
            B.Q.eq_trans(B.Q.add(qq1_q, qq), B.Q.add(qq, qq1_q), qb,
              B.Q.add_comm(qq1_q, qq),
              B.Q.eq_trans(B.Q.add(qq, qq1_q), B.Q.add(qq, B.Q.sub(qb, qq)), qb,
                B.Q.add_congr(qq, qq, qq1_q, B.Q.sub(qb, qq), B.Q.eq_refl(qq), hq1_q),
                R.Ring.q_eq({Con{qb, Con{qq, Nil{}}} : R.QEnv()}, R.QAdd{R.QV{1}, R.QSub{R.QV{0}, R.QV{1}}}, R.QV{0}, {==}))))
          +hvb_s = B.Q.eq_trans(vb, B.Q.add(B.Q.mul(B.Q.zero(), qb), B.Q.mul(qq1_q, qa)), B.Q.mul(qq1_q, qa),
            hvbAq, R.Ring.q_eq({Con{qa, Con{qb, Con{qq1_q, Nil{}}}} : R.QEnv()},
              R.QAdd{R.QMul{R.QC{B.Q.zero()}, R.QV{1}}, R.QMul{R.QV{2}, R.QV{0}}}, R.QMul{R.QV{2}, R.QV{0}}, {==}))
          +hva_s = B.Q.eq_trans(va, B.Q.add(B.Q.mul(CM.q_of_nat(1n+p0), qb), B.Q.mul(qq, qa)),
            B.Q.mul(B.Q.sub(B.Q.mul(B.Q.two(), qb), qq1_q), qa),
            hvaAq,
            B.Q.eq_trans(B.Q.add(B.Q.mul(CM.q_of_nat(1n+p0), qb), B.Q.mul(qq, qa)),
              B.Q.add(B.Q.mul(qa, qb), B.Q.mul(B.Q.sub(qb, qq1_q), qa)),
              B.Q.mul(B.Q.sub(B.Q.mul(B.Q.two(), qb), qq1_q), qa),
              B.Q.add_congr(B.Q.mul(CM.q_of_nat(1n+p0), qb), B.Q.mul(qa, qb), B.Q.mul(qq, qa), B.Q.mul(B.Q.sub(qb, qq1_q), qa),
                B.Q.mul_congr(CM.q_of_nat(1n+p0), qa, qb, qb, hp_eq_a, B.Q.eq_refl(qb)),
                B.Q.mul_congr(qq, B.Q.sub(qb, qq1_q), qa, qa, hq_sub_q1, B.Q.eq_refl(qa))),
              R.Ring.q_eq({Con{qa, Con{qb, Con{qq1_q, Nil{}}}} : R.QEnv()},
                R.QAdd{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QSub{R.QV{1}, R.QV{2}}, R.QV{0}}},
                R.QMul{R.QSub{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{2}}, R.QV{0}}, {==})))
          +hvavb_s = B.Q.eq_trans(B.Q.mul(B.Q.mul(qq1_q, qa), B.Q.mul(B.Q.sub(B.Q.mul(B.Q.two(), qb), qq1_q), qa)),
            B.Q.mul(vb, va), B.Q.mul(va, vb),
            B.Q.mul_congr(B.Q.mul(qq1_q, qa), vb, B.Q.mul(B.Q.sub(B.Q.mul(B.Q.two(), qb), qq1_q), qa), va,
              B.Q.eq_sym(vb, B.Q.mul(qq1_q, qa), hvb_s), B.Q.eq_sym(va, B.Q.mul(B.Q.sub(B.Q.mul(B.Q.two(), qb), qq1_q), qa), hva_s)),
            B.Q.mul_comm(vb, va))
          +hdiff_eq = B.Q.eq_trans(B.Q.sub(B.Q.mul(CM.q_of_nat(1n+p0), qb), B.Q.mul(qq, qa)),
            B.Q.sub(B.Q.mul(qa, qb), B.Q.mul(B.Q.sub(qb, qq1_q), qa)), B.Q.mul(qq1_q, qa),
            B.Q.sub_congr(B.Q.mul(CM.q_of_nat(1n+p0), qb), B.Q.mul(qa, qb), B.Q.mul(qq, qa), B.Q.mul(B.Q.sub(qb, qq1_q), qa),
              B.Q.mul_congr(CM.q_of_nat(1n+p0), qa, qb, qb, hp_eq_a, B.Q.eq_refl(qb)),
              B.Q.mul_congr(qq, B.Q.sub(qb, qq1_q), qa, qa, hq_sub_q1, B.Q.eq_refl(qa))),
            R.Ring.q_eq({Con{qa, Con{qb, Con{qq1_q, Nil{}}}} : R.QEnv()},
              R.QSub{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QSub{R.QV{1}, R.QV{2}}, R.QV{0}}}, R.QMul{R.QV{2}, R.QV{0}}, {==}))
          +hdsq_s = B.Q.eq_sym(B.Q.sq(B.Q.sub(B.Q.mul(CM.q_of_nat(1n+p0), qb), B.Q.mul(qq, qa))), B.Q.sq(B.Q.mul(qq1_q, qa)),
            B.Q.mul_congr(B.Q.sub(B.Q.mul(CM.q_of_nat(1n+p0), qb), B.Q.mul(qq, qa)), B.Q.mul(qq1_q, qa),
              B.Q.sub(B.Q.mul(CM.q_of_nat(1n+p0), qb), B.Q.mul(qq, qa)), B.Q.mul(qq1_q, qa), hdiff_eq, hdiff_eq))
          B.Q.le_rw(
            B.Q.mul(B.Q.mul(qq1_q, qa), B.Q.mul(B.Q.sub(B.Q.mul(B.Q.two(), qb), qq1_q), qa)), B.Q.mul(va, vb),
            B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), B.Q.sq(B.Q.mul(qq1_q, qa))),
            B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), B.Q.sq(B.Q.sub(B.Q.mul(CM.q_of_nat(1n+p0), qb), B.Q.mul(qq, qa)))),
            hvavb_s,
            B.Q.mul_congr_r(B.Q.sub(ab_sq, B.Q.one()), B.Q.sq(B.Q.mul(qq1_q, qa)),
              B.Q.sq(B.Q.sub(B.Q.mul(CM.q_of_nat(1n+p0), qb), B.Q.mul(qq, qa))), hdsq_s),
            kbip_boundary_sos(a1, b1, q0))
    case 1n+p0 1n+p01 hpa_int _ _ hvaI hvbI hp1_I:
      +a = {2n+a1 : Nat}
      +b = {2n+b1 : Nat}
      +qa = CM.q_of_nat(a)
      +qb = CM.q_of_nat(b)
      +ab_sq = B.Q.sq(B.Q.mul(qa, qb))
      +qq = CM.q_of_nat(q)
      +qq1 = CM.q_of_nat(q1)
      +hp_pos = {B.ExIntro{p0, {==}} : NatLe(1n, 1n+p0)}
      +hp_lt = {B.ExIntro{p01, Equal.trans(Nat, 1n+Nat.add(1n+p0, p01), Nat.add(1n+p0, 1n+p01), a,
        Equal.sym(Nat, Nat.add(1n+p0, 1n+p01), 1n+Nat.add(1n+p0, p01), nat_add_succ_r(1n+p0, p01)), hpa_int)} : NatLt(1n+p0, a)}
      +qpI = CM.q_of_nat(1n+p0)
      +diffI_sq = B.Q.sq(B.Q.sub(B.Q.mul(qpI, qb), B.Q.mul(qq, qa)))
      +hdiff_ge1 = B.Q.le_rw(B.Q.one(), B.Q.one(),
        B.Q.sq(B.Q.sub(CM.q_of_nat(nat_mul(1n+p0, b)), CM.q_of_nat(nat_mul(q, a)))), diffI_sq,
        B.Q.eq_refl(B.Q.one()),
        B.Q.mul_congr(
          B.Q.sub(CM.q_of_nat(nat_mul(1n+p0, b)), CM.q_of_nat(nat_mul(q, a))), B.Q.sub(B.Q.mul(qpI, qb), B.Q.mul(qq, qa)),
          B.Q.sub(CM.q_of_nat(nat_mul(1n+p0, b)), CM.q_of_nat(nat_mul(q, a))), B.Q.sub(B.Q.mul(qpI, qb), B.Q.mul(qq, qa)),
          B.Q.sub_congr(CM.q_of_nat(nat_mul(1n+p0, b)), B.Q.mul(qpI, qb), CM.q_of_nat(nat_mul(q, a)), B.Q.mul(qq, qa),
            q_of_nat_mul(1n+p0, b), q_of_nat_mul(q, a)),
          B.Q.sub_congr(CM.q_of_nat(nat_mul(1n+p0, b)), B.Q.mul(qpI, qb), CM.q_of_nat(nat_mul(q, a)), B.Q.mul(qq, qa),
            q_of_nat_mul(1n+p0, b), q_of_nat_mul(q, a))),
        nat_ne_imp_sq_diff_ge_one(nat_mul(1n+p0, b), nat_mul(q, a),
          heq => coprime_no_proper_multiple(a, b, 1n+p0, q, hcop, hp_pos, hp_lt, heq)))
      +hbal_sq_ge1 = nat_ne_imp_sq_diff_ge_one(Nat.add(nat_mul(1n+p0, b), nat_mul(q, a)), nat_mul(a, b),
        heq =>
          hpq1 = nat_add_cancel_l(nat_mul(q, a), nat_mul(1n+p0, b), nat_mul(q1, a),
            Equal.trans(Nat, Nat.add(nat_mul(q, a), nat_mul(1n+p0, b)), Nat.add(nat_mul(1n+p0, b), nat_mul(q, a)), Nat.add(nat_mul(q, a), nat_mul(q1, a)),
              nat_add_comm(nat_mul(q, a), nat_mul(1n+p0, b)),
              Equal.trans(Nat, Nat.add(nat_mul(1n+p0, b), nat_mul(q, a)), nat_mul(a, b), Nat.add(nat_mul(q, a), nat_mul(q1, a)),
                heq,
                Equal.trans(Nat, nat_mul(a, b), nat_mul(b, a), Nat.add(nat_mul(q, a), nat_mul(q1, a)),
                  nat_mul_comm(a, b),
                  Equal.trans(Nat, nat_mul(b, a), nat_mul(Nat.add(q, q1), a), Nat.add(nat_mul(q, a), nat_mul(q1, a)),
                    Equal.cong(Nat, Nat, t => nat_mul(t, a), b, Nat.add(q, q1), Equal.sym(Nat, Nat.add(q, q1), b, hqb_nat)),
                    nat_mul_add_r(q, q1, a))))))
          coprime_no_proper_multiple(a, b, 1n+p0, q1, hcop, hp_pos, hp_lt, hpq1))
      +va_c = B.Q.add(B.Q.mul(qpI, qb), B.Q.mul(qq, qa))
      +vb_c = B.Q.add(B.Q.mul(B.Q.sub(qa, qpI), qb), B.Q.mul(B.Q.sub(qb, qq), qa))
      +hvb_c = B.Q.eq_trans(vb, B.Q.add(B.Q.mul(CM.q_of_nat(1n+p01), qb), B.Q.mul(qq1, qa)), vb_c,
        hvbI,
        B.Q.add_congr(B.Q.mul(CM.q_of_nat(1n+p01), qb), B.Q.mul(B.Q.sub(qa, qpI), qb),
          B.Q.mul(qq1, qa), B.Q.mul(B.Q.sub(qb, qq), qa),
          B.Q.mul_congr(CM.q_of_nat(1n+p01), B.Q.sub(qa, qpI), qb, qb, hp1_I, B.Q.eq_refl(qb)),
          B.Q.mul_congr(qq1, B.Q.sub(qb, qq), qa, qa, hq1_sub, B.Q.eq_refl(qa))))
      +hva_nat_c = B.Q.eq_trans(CM.q_of_nat(Nat.add(nat_mul(1n+p0, b), nat_mul(q, a))),
        B.Q.add(CM.q_of_nat(nat_mul(1n+p0, b)), CM.q_of_nat(nat_mul(q, a))), va_c,
        MP.q_of_nat_add(nat_mul(1n+p0, b), nat_mul(q, a)),
        B.Q.add_congr(CM.q_of_nat(nat_mul(1n+p0, b)), B.Q.mul(qpI, qb),
          CM.q_of_nat(nat_mul(q, a)), B.Q.mul(qq, qa), q_of_nat_mul(1n+p0, b), q_of_nat_mul(q, a)))
      +hbal_diff = B.Q.sub_congr(CM.q_of_nat(Nat.add(nat_mul(1n+p0, b), nat_mul(q, a))), va_c,
        CM.q_of_nat(nat_mul(a, b)), B.Q.mul(qa, qb), hva_nat_c, q_of_nat_mul(a, b))
      +hbal_sq_eq = B.Q.mul_congr(
        B.Q.sub(CM.q_of_nat(Nat.add(nat_mul(1n+p0, b), nat_mul(q, a))), CM.q_of_nat(nat_mul(a, b))), B.Q.sub(va_c, B.Q.mul(qa, qb)),
        B.Q.sub(CM.q_of_nat(Nat.add(nat_mul(1n+p0, b), nat_mul(q, a))), CM.q_of_nat(nat_mul(a, b))), B.Q.sub(va_c, B.Q.mul(qa, qb)),
        hbal_diff, hbal_diff)
      +hvavb_poly = R.Ring.q_eq({Con{qa, Con{qb, Con{qpI, Con{qq, Nil{}}}}} : R.QEnv()},
        R.QSub{R.QExpr.sq(R.QSub{R.QAdd{R.QMul{R.QV{2}, R.QV{1}}, R.QMul{R.QV{3}, R.QV{0}}}, R.QMul{R.QV{0}, R.QV{1}}}), R.QC{B.Q.one()}},
        R.QSub{R.QSub{R.QExpr.sq(R.QMul{R.QV{0}, R.QV{1}}), R.QC{B.Q.one()}},
               R.QMul{R.QAdd{R.QMul{R.QV{2}, R.QV{1}}, R.QMul{R.QV{3}, R.QV{0}}},
                      R.QAdd{R.QMul{R.QSub{R.QV{0}, R.QV{2}}, R.QV{1}}, R.QMul{R.QSub{R.QV{1}, R.QV{3}}, R.QV{0}}}}}, {==})
      +hvavb_sub_eq = B.Q.eq_trans(
        B.Q.sub(B.Q.sq(B.Q.sub(CM.q_of_nat(Nat.add(nat_mul(1n+p0, b), nat_mul(q, a))), CM.q_of_nat(nat_mul(a, b)))), B.Q.one()),
        B.Q.sub(B.Q.sq(B.Q.sub(va_c, B.Q.mul(qa, qb))), B.Q.one()),
        B.Q.sub(B.Q.sub(ab_sq, B.Q.one()), B.Q.mul(va, vb)),
        B.Q.sub_congr(
          B.Q.sq(B.Q.sub(CM.q_of_nat(Nat.add(nat_mul(1n+p0, b), nat_mul(q, a))), CM.q_of_nat(nat_mul(a, b)))),
          B.Q.sq(B.Q.sub(va_c, B.Q.mul(qa, qb))), B.Q.one(), B.Q.one(), hbal_sq_eq, B.Q.eq_refl(B.Q.one())),
        B.Q.eq_trans(B.Q.sub(B.Q.sq(B.Q.sub(va_c, B.Q.mul(qa, qb))), B.Q.one()),
          B.Q.sub(B.Q.sub(ab_sq, B.Q.one()), B.Q.mul(va_c, vb_c)),
          B.Q.sub(B.Q.sub(ab_sq, B.Q.one()), B.Q.mul(va, vb)),
          hvavb_poly,
          B.Q.sub_congr(B.Q.sub(ab_sq, B.Q.one()), B.Q.sub(ab_sq, B.Q.one()), B.Q.mul(va_c, vb_c), B.Q.mul(va, vb),
            B.Q.eq_refl(B.Q.sub(ab_sq, B.Q.one())),
            B.Q.eq_sym(B.Q.mul(va, vb), B.Q.mul(va_c, vb_c), B.Q.mul_congr(va, va_c, vb, vb_c, hvaI, hvb_c)))))
      +hvavb_le = B.Q.le_of_nonneg_sub(B.Q.mul(va, vb), B.Q.sub(ab_sq, B.Q.one()),
        B.Q.le_rw(B.Q.zero(), B.Q.zero(),
          B.Q.sub(B.Q.sq(B.Q.sub(CM.q_of_nat(Nat.add(nat_mul(1n+p0, b), nat_mul(q, a))), CM.q_of_nat(nat_mul(a, b)))), B.Q.one()),
          B.Q.sub(B.Q.sub(ab_sq, B.Q.one()), B.Q.mul(va, vb)),
          B.Q.eq_refl(B.Q.zero()), hvavb_sub_eq,
          B.Q.nonneg_sub_of_le(B.Q.one(), B.Q.sq(B.Q.sub(CM.q_of_nat(Nat.add(nat_mul(1n+p0, b), nat_mul(q, a))), CM.q_of_nat(nat_mul(a, b)))), hbal_sq_ge1)))
      +hab_m1_nn = ab_sq_sub_one_nonneg(a1, b1)
      B.Q.le_trans(B.Q.mul(va, vb), B.Q.sub(ab_sq, B.Q.one()), B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), diffI_sq),
        hvavb_le,
        B.Q.le_rw(B.Q.mul(B.Q.one(), B.Q.sub(ab_sq, B.Q.one())), B.Q.sub(ab_sq, B.Q.one()),
          B.Q.mul(diffI_sq, B.Q.sub(ab_sq, B.Q.one())), B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), diffI_sq),
          B.Q.mul_one_l(B.Q.sub(ab_sq, B.Q.one())), B.Q.mul_comm(diffI_sq, B.Q.sub(ab_sq, B.Q.one())),
          B.Q.le_mul_nonneg(B.Q.one(), diffI_sq, B.Q.sub(ab_sq, B.Q.one()), hdiff_ge1, hab_m1_nn)))

# THEOREM 4b (COPRIME DISCRETE RAYLEIGH GAP STRICTLY ABOVE 1!):
# For EVERY a = 2+a1, b = 2+b1 with gcd(a, b) = 1 and EVERY nontrivial cut `inA`
# on the actual weighted graph K_{a, b}:
#   `(a^2 * b^2) * (f_A^T D f_A) <= (a^2 * b^2 - 1) * (f_A^T L f_A)`!
# i.e. `R(f_A) >= (a^2*b^2)/(a^2*b^2 - 1) > 1 == lambda_2^cont(K_{a,b})`!
def coprime_kbip_rayleigh_gap(~inA: Nat -> Bool, +a1: Nat, +b1: Nat,
  +hcop: IsBezoutCoprime(2n+a1, 2n+b1),
  hnt_lo: NatLe(1n, Nat.add(count_range(~inA, 2n+a1, True{}, 0n), count_range(~inA, 2n+b1, True{}, 2n+a1))),
  hnt_hi: NatLt(Nat.add(count_range(~inA, 2n+a1, True{}, 0n), count_range(~inA, 2n+b1, True{}, 2n+a1)), Nat.add(2n+a1, 2n+b1))) ->
  B.Q.le(
    B.Q.mul(B.Q.sq(B.Q.mul(CM.q_of_nat(2n+a1), CM.q_of_nat(2n+b1))),
            Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inA, Ch.vol_side(~inA, True{}, kbip_vs(2n+a1, 2n+b1)), Ch.vol_side(~inA, False{}, kbip_vs(2n+a1, 2n+b1)), u)), kbip_vs(2n+a1, 2n+b1))),
    B.Q.mul(B.Q.sub(B.Q.sq(B.Q.mul(CM.q_of_nat(2n+a1), CM.q_of_nat(2n+b1))), B.Q.one()),
            Ch.laplacian_quad(~(u => Ch.cut_vec(~inA, Ch.vol_side(~inA, True{}, kbip_vs(2n+a1, 2n+b1)), Ch.vol_side(~inA, False{}, kbip_vs(2n+a1, 2n+b1)), u)), kbip_es(2n+a1, 2n+b1)))):
  +a = {2n+a1 : Nat}
  +b = {2n+b1 : Nat}
  +vs = kbip_vs(a, b)
  +es = kbip_es(a, b)
  +va = Ch.vol_side(~inA, True{}, vs)
  +vb = Ch.vol_side(~inA, False{}, vs)
  +lq = Ch.laplacian_quad(~(u => Ch.cut_vec(~inA, va, vb, u)), es)
  +ns = Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inA, va, vb, u)), vs)
  +p = count_range(~inA, a, True{}, 0n)
  +p1 = count_range(~inA, a, False{}, 0n)
  +q = count_range(~inA, b, True{}, a)
  +q1 = count_range(~inA, b, False{}, a)
  +qa = CM.q_of_nat(a)
  +qb = CM.q_of_nat(b)
  +qp = CM.q_of_nat(p)
  +qp1 = CM.q_of_nat(p1)
  +qq = CM.q_of_nat(q)
  +qq1 = CM.q_of_nat(q1)
  +hva = kbip_vol_a_eq(~inA, a, b)
  +hvb = kbip_vol_b_eq(~inA, a, b)
  +hp1_sub = kbip_rem_p_eq(~inA, a)
  +hq1_sub = kbip_rem_q_eq(~inA, a, b)
  +ab_sq = B.Q.sq(B.Q.mul(qa, qb))
  +diff_sq = B.Q.sq(B.Q.sub(B.Q.mul(qp, qb), B.Q.mul(qq, qa)))
  +hcore = coprime_kbip_rayleigh_gap.core(a1, b1, va, vb, p, p1, q, q1, hcop,
    count_range_partition(~inA, a, 0n), count_range_partition(~inA, b, a),
    hnt_lo, hnt_hi, hva, hvb, hp1_sub, hq1_sub)
  # Now lift va*vb <= (ab_sq - 1)*diff_sq to ab_sq*ns <= (ab_sq - 1)*lq!
  # Identity: (ab_sq - 1)*lq - ab_sq*ns == (ab_sq - 1)*(lq - ns) - ns
  #   == (ab_sq - 1)*(2*a*b*diff_sq) - va*vb*(2*a*b) == (2*a*b)*((ab_sq - 1)*diff_sq - va*vb) >= 0!
  +h2ab_nn = B.Q.mul_nonneg(B.Q.two(), B.Q.mul(qa, qb), q_nonneg_two(),
    B.Q.mul_nonneg(qa, qb, MP.q_of_nat_nonneg(a), MP.q_of_nat_nonneg(b)))
  +hcore_nn = B.Q.nonneg_sub_of_le(B.Q.mul(va, vb), B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), diff_sq), hcore)
  +hscaled_nn = B.Q.mul_nonneg(B.Q.mul(B.Q.two(), B.Q.mul(qa, qb)),
    B.Q.sub(B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), diff_sq), B.Q.mul(va, vb)), h2ab_nn, hcore_nn)
  # Show va + vb == 2*qa*qb
  +va_c = B.Q.add(B.Q.mul(qp, qb), B.Q.mul(qq, qa))
  +vb_c = B.Q.add(B.Q.mul(B.Q.sub(qa, qp), qb), B.Q.mul(B.Q.sub(qb, qq), qa))
  +hvb_c = B.Q.eq_trans(vb, B.Q.add(B.Q.mul(qp1, qb), B.Q.mul(qq1, qa)), vb_c, hvb,
    B.Q.add_congr(B.Q.mul(qp1, qb), B.Q.mul(B.Q.sub(qa, qp), qb), B.Q.mul(qq1, qa), B.Q.mul(B.Q.sub(qb, qq), qa),
      B.Q.mul_congr(qp1, B.Q.sub(qa, qp), qb, qb, hp1_sub, B.Q.eq_refl(qb)),
      B.Q.mul_congr(qq1, B.Q.sub(qb, qq), qa, qa, hq1_sub, B.Q.eq_refl(qa))))
  +hvab_2ab = B.Q.eq_trans(B.Q.add(va, vb), B.Q.add(va_c, vb_c), B.Q.mul(B.Q.two(), B.Q.mul(qa, qb)),
    B.Q.add_congr(va, va_c, vb, vb_c, hva, hvb_c),
    R.Ring.q_eq({Con{qa, Con{qb, Con{qp, Con{qq, Nil{}}}}} : R.QEnv()},
      R.QAdd{R.QAdd{R.QMul{R.QV{2}, R.QV{1}}, R.QMul{R.QV{3}, R.QV{0}}},
             R.QAdd{R.QMul{R.QSub{R.QV{0}, R.QV{2}}, R.QV{1}}, R.QMul{R.QSub{R.QV{1}, R.QV{3}}, R.QV{0}}}},
      R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{0}, R.QV{1}}}, {==}))
  +hns_2ab = B.Q.eq_trans(ns, B.Q.mul(B.Q.mul(va, vb), B.Q.add(va, vb)),
    B.Q.mul(B.Q.mul(va, vb), B.Q.mul(B.Q.two(), B.Q.mul(qa, qb))),
    Ch.cut_vec_norm_eq(~inA, vs),
    B.Q.mul_congr_r(B.Q.mul(va, vb), B.Q.add(va, vb), B.Q.mul(B.Q.two(), B.Q.mul(qa, qb)), hvab_2ab))
  +hlq_sub_ns = kbip_exact_laplacian_excess(~inA, a, b)
  +twoab = B.Q.mul(B.Q.two(), B.Q.mul(qa, qb))
  +envEnd = {Con{lq, Con{ns, Con{B.Q.mul(va, vb), Con{ab_sq, Con{twoab, Con{diff_sq, Nil{}}}}}}} : R.QEnv()}
  +hsEnd = {Con{R.EqHyp{R.QSub{R.QV{3}, R.QC{B.Q.one()}}, R.QSub{R.QV{0}, R.QV{1}}, R.QMul{R.QV{4}, R.QV{5}}, hlq_sub_ns},
            Con{R.EqHyp{R.QC{B.Q.neg(B.Q.one())}, R.QV{1}, R.QMul{R.QV{2}, R.QV{4}}, hns_2ab}, Nil{}}} : List<&2, R.EqHyp<envEnd>>}
  +hfinal_eq = R.Ring.q_eq_ideal(envEnd,
    R.QSub{R.QMul{R.QSub{R.QV{3}, R.QC{B.Q.one()}}, R.QV{0}}, R.QMul{R.QV{3}, R.QV{1}}},
    R.QMul{R.QV{4}, R.QSub{R.QMul{R.QSub{R.QV{3}, R.QC{B.Q.one()}}, R.QV{5}}, R.QV{2}}},
    hsEnd, {==})
  B.Q.le_of_nonneg_sub(B.Q.mul(ab_sq, ns), B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), lq),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(),
      B.Q.mul(twoab, B.Q.sub(B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), diff_sq), B.Q.mul(va, vb))),
      B.Q.sub(B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), lq), B.Q.mul(ab_sq, ns)),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), lq), B.Q.mul(ab_sq, ns)),
        B.Q.mul(twoab, B.Q.sub(B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), diff_sq), B.Q.mul(va, vb))), hfinal_eq),
      hscaled_nn))

# Explicit closed-form sub-3 threshold for coprime K_{2+a1, 2+b1}:
#   `coprime_beta(a1, b1) = 3 * (a^2*b^2 - 1) / (a^2*b^2) < 3`!
def ab_sq_pred(+a1: Nat, +b1: Nat) -> Nat:
  +r = Nat.add(1n+b1, nat_mul(1n+a1, 2n+b1))
  Nat.add(r, nat_mul(r, 1n+r))

def coprime_ab_sq_posq(+a1: Nat, +b1: Nat) -> B.PosQ:
  B.PosQ.of_pos(B.Pos.of_nat_succ(ab_sq_pred(a1, b1)))

def coprime_beta(+a1: Nat, +b1: Nat) -> B.Q:
  B.Q.mul(B.Q.three(), B.Q.mul(CM.q_of_nat(ab_sq_pred(a1, b1)), B.Q.inv_posq(coprime_ab_sq_posq(a1, b1))))

def coprime_ab_sq_eq(+a1: Nat, +b1: Nat) ->
  B.Q.eq(CM.q_of_nat(1n+ab_sq_pred(a1, b1)), B.Q.sq(B.Q.mul(CM.q_of_nat(2n+a1), CM.q_of_nat(2n+b1)))):
  +a = {2n+a1 : Nat}
  +b = {2n+b1 : Nat}
  +ab = nat_mul(a, b)
  B.Q.eq_trans(CM.q_of_nat(nat_mul(ab, ab)), B.Q.mul(CM.q_of_nat(ab), CM.q_of_nat(ab)),
    B.Q.sq(B.Q.mul(CM.q_of_nat(a), CM.q_of_nat(b))),
    q_of_nat_mul(ab, ab),
    B.Q.mul_congr(CM.q_of_nat(ab), B.Q.mul(CM.q_of_nat(a), CM.q_of_nat(b)),
      CM.q_of_nat(ab), B.Q.mul(CM.q_of_nat(a), CM.q_of_nat(b)),
      q_of_nat_mul(a, b), q_of_nat_mul(a, b)))

def coprime_beta_lt_three(+a1: Nat, +b1: Nat) -> B.Q.lt(coprime_beta(a1, b1), B.Q.three()):
  +m = ab_sq_pred(a1, b1)
  +p = coprime_ab_sq_posq(a1, b1)
  +qm = CM.q_of_nat(m)
  +qm1 = CM.q_of_nat(1n+m)
  +qinv = B.Q.inv_posq(p)
  +hinv_pos = B.PosQ.q_pos(B.PosQ.inv(p))
  +hinv_mul = B.Q.mul_inv_posq(p)
  +hsucc = MP.q_of_nat_succ_eq(m)
  # 3 - 3*(qm*qinv) == 3*(1 - qm*qinv) == 3*((1+qm)*qinv - qm*qinv) == 3*qinv > 0!
  +envB = {Con{qm, Con{qm1, Con{qinv, Nil{}}}} : R.QEnv()}
  +hsB = {Con{R.EqHyp{R.QC{B.Q.neg(B.Q.three())}, R.QMul{R.QV{1}, R.QV{2}}, R.QC{B.Q.one()}, hinv_mul},
          Con{R.EqHyp{R.QMul{R.QC{B.Q.three()}, R.QV{2}}, R.QV{1}, R.QAdd{R.QC{B.Q.one()}, R.QV{0}}, hsucc}, Nil{}}} : List<&2, R.EqHyp<envB>>}
  +h3_sub = R.Ring.q_eq_ideal(envB,
    R.QSub{R.QC{B.Q.three()}, R.QMul{R.QC{B.Q.three()}, R.QMul{R.QV{0}, R.QV{2}}}},
    R.QMul{R.QC{B.Q.three()}, R.QV{2}}, hsB, {==})
  B.Q.lt_of_pos_sub(coprime_beta(a1, b1), B.Q.three(),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.three(), qinv), B.Q.sub(B.Q.three(), coprime_beta(a1, b1)),
      B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(B.Q.sub(B.Q.three(), coprime_beta(a1, b1)), B.Q.mul(B.Q.three(), qinv), h3_sub),
      B.Q.pos_mul_pos(B.Q.three(), qinv, q_pos_three(), hinv_pos)))

# THEOREM 4c (COPRIME SUB-3 PRIMALITY AT EXPLICIT beta = 3*(a^2*b^2 - 1)/(a^2*b^2) < 3):
def coprime_kbip_prime_strictly_below_three(~inA: Nat -> Bool, +a1: Nat, +b1: Nat,
  +hcop: IsBezoutCoprime(2n+a1, 2n+b1),
  hlo: NatLe(1n, Nat.add(count_range(~inA, 2n+a1, True{}, 0n), count_range(~inA, 2n+b1, True{}, 2n+a1))),
  hhi: NatLt(Nat.add(count_range(~inA, 2n+a1, True{}, 0n), count_range(~inA, 2n+b1, True{}, 2n+a1)), Nat.add(2n+a1, 2n+b1))) ->
  B.Q.le(SF.cubic_unified_cost(kbip_vs(2n+a1, 2n+b1)),
         SF.cubic_mitosis_cost(~inA, kbip_vs(2n+a1, 2n+b1), kbip_es(2n+a1, 2n+b1), coprime_beta(a1, b1))):
  +a = {2n+a1 : Nat}
  +b = {2n+b1 : Nat}
  +vs = kbip_vs(a, b)
  +es = kbip_es(a, b)
  +va = Ch.vol_side(~inA, True{}, vs)
  +vb = Ch.vol_side(~inA, False{}, vs)
  +lq = Ch.laplacian_quad(~(u => Ch.cut_vec(~inA, va, vb, u)), es)
  +ns = Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inA, va, vb, u)), vs)
  +m = ab_sq_pred(a1, b1)
  +p = coprime_ab_sq_posq(a1, b1)
  +qm = CM.q_of_nat(m)
  +qm1 = CM.q_of_nat(1n+m)
  +qinv = B.Q.inv_posq(p)
  +ab_sq = B.Q.sq(B.Q.mul(CM.q_of_nat(a), CM.q_of_nat(b)))
  +beta = coprime_beta(a1, b1)
  +hinv_pos = B.PosQ.q_pos(B.PosQ.inv(p))
  +hinv_mul = B.Q.mul_inv_posq(p)
  +hsucc = MP.q_of_nat_succ_eq(m)
  +hab_eq = coprime_ab_sq_eq(a1, b1)
  +hray = coprime_kbip_rayleigh_gap(~inA, a1, b1, hcop, hlo, hhi)
  +hgap = SF.cubic_mitosis_exact_laplacian(~inA, vs, es, beta)
  +uc = SF.cubic_unified_cost(vs)
  +mc = SF.cubic_mitosis_cost(~inA, vs, es, beta)
  +hdiff_nn = B.Q.mul_nonneg(B.Q.mul(B.Q.three(), qinv),
    B.Q.sub(B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), lq), B.Q.mul(ab_sq, ns)),
    B.Q.le_of_lt(B.Q.zero(), B.Q.mul(B.Q.three(), qinv), B.Q.pos_mul_pos(B.Q.three(), qinv, q_pos_three(), hinv_pos)),
    B.Q.nonneg_sub_of_le(B.Q.mul(ab_sq, ns), B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), lq), hray))
  # Verify mc - uc == (3*qinv)*((ab_sq - 1)*lq - ab_sq*ns)!
  # Vars: 0:uc, 1:mc, 2:lq, 3:ns, 4:qm, 5:qm1, 6:qinv, 7:ab_sq
  # Hyp 0: uc - mc == 3*ns - (3*(qm*qinv))*lq         (cofactor -1)
  # Hyp 1: qm1*qinv == 1                               (cofactor 3*ns)
  # Hyp 2: qm1 == 1 + qm                               (cofactor -3*qinv*lq)
  # Hyp 3: qm1 == ab_sq                                (cofactor 3*qinv*(lq - ns))
  +envP = {Con{uc, Con{mc, Con{lq, Con{ns, Con{qm, Con{qm1, Con{qinv, Con{ab_sq, Nil{}}}}}}}}} : R.QEnv()}
  +hsP = {Con{R.EqHyp{R.QC{B.Q.neg(B.Q.one())}, R.QSub{R.QV{0}, R.QV{1}},
                R.QSub{R.QMul{R.QC{B.Q.three()}, R.QV{3}}, R.QMul{R.QMul{R.QC{B.Q.three()}, R.QMul{R.QV{4}, R.QV{6}}}, R.QV{2}}}, hgap},
          Con{R.EqHyp{R.QMul{R.QC{B.Q.three()}, R.QV{3}}, R.QMul{R.QV{5}, R.QV{6}}, R.QC{B.Q.one()}, hinv_mul},
          Con{R.EqHyp{R.QMul{R.QMul{R.QC{B.Q.neg(B.Q.three())}, R.QV{6}}, R.QV{2}}, R.QV{5}, R.QAdd{R.QC{B.Q.one()}, R.QV{4}}, hsucc},
          Con{R.EqHyp{R.QMul{R.QMul{R.QC{B.Q.three()}, R.QV{6}}, R.QSub{R.QV{2}, R.QV{3}}}, R.QV{5}, R.QV{7}, hab_eq}, Nil{}}}}} : List<&2, R.EqHyp<envP>>}
  +hmc_eq = R.Ring.q_eq_ideal(envP, R.QSub{R.QV{1}, R.QV{0}},
    R.QMul{R.QMul{R.QC{B.Q.three()}, R.QV{6}},
           R.QSub{R.QMul{R.QSub{R.QV{7}, R.QC{B.Q.one()}}, R.QV{2}}, R.QMul{R.QV{7}, R.QV{3}}}}, hsP, {==})
  B.Q.le_of_nonneg_sub(uc, mc,
    B.Q.le_rw(B.Q.zero(), B.Q.zero(),
      B.Q.mul(B.Q.mul(B.Q.three(), qinv), B.Q.sub(B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), lq), B.Q.mul(ab_sq, ns))),
      B.Q.sub(mc, uc),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(mc, uc),
        B.Q.mul(B.Q.mul(B.Q.three(), qinv), B.Q.sub(B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), lq), B.Q.mul(ab_sq, ns))), hmc_eq),
      hdiff_nn))

# THEOREM 4d (THE FULL COPRIME BIPARTITE CONDENSATION DICHOTOMY):
# For EVERY a = 2+a1 >= 2, b = 2+b1 >= 2, and EVERY nontrivial cut `inA`:
#   EITHER gcd(a,b) = 1 AND `coprime_beta(a1, b1) < 3` AND `K_{a,b}` is prime at `coprime_beta(a1, b1)`
#          (strictly separating discrete cubic cut primality from continuous lambda_2 = 1!),
#   OR     gcd(a,b) = g >= 2 AND for EVERY beta < 3 an explicit cut `(p, q)` strictly breaks `K_{a,b}`
#          (exact condensation at beta = 3)!
def coprime_condensation_dichotomy.div.go(+a1: Nat, +b1: Nat, +beta: B.Q, +hbeta: B.Q.lt(beta, B.Q.three()),
  +g: Nat, +ka: Nat, +kb: Nat, hg2: NatLe(2n, g),
  hka: {2n+a1 == nat_mul(g, ka) : Nat}, hkb: {2n+b1 == nat_mul(g, kb) : Nat}) ->
  B.PEx<&2, &2, Nat, p => B.PEx<&2, &2, Nat, q =>
    B.Q.lt(cubic_mitosis_bip(2n+a1, p, q, kbip_vs(2n+a1, 2n+b1), kbip_es(2n+a1, 2n+b1), beta),
           SF.cubic_unified_cost(kbip_vs(2n+a1, 2n+b1)))>>:
  match ka kb hka hkb:
    case 0n _ hka0 _:
      B.Empty.elim(B.PEx<&2, &2, Nat, p => B.PEx<&2, &2, Nat, q =>
        B.Q.lt(cubic_mitosis_bip(2n+a1, p, q, kbip_vs(2n+a1, 2n+b1), kbip_es(2n+a1, 2n+b1), beta),
               SF.cubic_unified_cost(kbip_vs(2n+a1, 2n+b1)))>>,
        nat_succ_ne_zero(1n+a1, Equal.trans(Nat, 2n+a1, nat_mul(g, 0n), 0n, hka0, nat_mul_zero_r(g))))
    case 1n+_ 0n _ hkb0:
      B.Empty.elim(B.PEx<&2, &2, Nat, p => B.PEx<&2, &2, Nat, q =>
        B.Q.lt(cubic_mitosis_bip(2n+a1, p, q, kbip_vs(2n+a1, 2n+b1), kbip_es(2n+a1, 2n+b1), beta),
               SF.cubic_unified_cost(kbip_vs(2n+a1, 2n+b1)))>>,
        nat_succ_ne_zero(1n+b1, Equal.trans(Nat, 2n+b1, nat_mul(g, 0n), 0n, hkb0, nat_mul_zero_r(g))))
    case 1n+ka1 1n+kb1 hka1 hkb1:
      B.ExIntro{1n+ka1, B.ExIntro{1n+kb1,
        non_coprime_kbip_breaks_below_three(2n+a1, 2n+b1, g, 1n+ka1, 1n+kb1,
          hg2, B.ExIntro{ka1, {==}}, B.ExIntro{kb1, {==}}, hka1, hkb1, beta, hbeta)}}

def coprime_condensation_dichotomy.div(+a1: Nat, +b1: Nat, +beta: B.Q, +hbeta: B.Q.lt(beta, B.Q.three()),
  hdiv: HasCommonDivisorGe2(2n+a1, 2n+b1)) ->
  B.PEx<&2, &2, Nat, p => B.PEx<&2, &2, Nat, q =>
    B.Q.lt(cubic_mitosis_bip(2n+a1, p, q, kbip_vs(2n+a1, 2n+b1), kbip_es(2n+a1, 2n+b1), beta),
           SF.cubic_unified_cost(kbip_vs(2n+a1, 2n+b1)))>>:
  match hdiv:
    case B.ExIntro{+g, B.AndIntro{hg2, B.AndIntro{B.ExIntro{+ka, hka}, B.ExIntro{+kb, hkb}}}}:
      coprime_condensation_dichotomy.div.go(a1, b1, beta, hbeta, g, ka, kb, hg2, hka, hkb)

def coprime_condensation_dichotomy.go(~inA: Nat -> Bool, +a1: Nat, +b1: Nat,
  hlo: NatLe(1n, Nat.add(count_range(~inA, 2n+a1, True{}, 0n), count_range(~inA, 2n+b1, True{}, 2n+a1))),
  hhi: NatLt(Nat.add(count_range(~inA, 2n+a1, True{}, 0n), count_range(~inA, 2n+b1, True{}, 2n+a1)), Nat.add(2n+a1, 2n+b1)),
  dich: B.POr<&2, &2, IsBezoutCoprime(2n+a1, 2n+b1), HasCommonDivisorGe2(2n+a1, 2n+b1)>) ->
  B.POr<&2, &0,
    B.PAnd<&2, &2, IsBezoutCoprime(2n+a1, 2n+b1),
      B.PAnd<&2, &2, B.Q.lt(coprime_beta(a1, b1), B.Q.three()),
        B.Q.le(SF.cubic_unified_cost(kbip_vs(2n+a1, 2n+b1)),
               SF.cubic_mitosis_cost(~inA, kbip_vs(2n+a1, 2n+b1), kbip_es(2n+a1, 2n+b1), coprime_beta(a1, b1)))>>,
    B.PAnd<&2, &0, HasCommonDivisorGe2(2n+a1, 2n+b1),
      @+beta: B.Q -> B.Q.lt(beta, B.Q.three()) ->
      B.PEx<&2, &2, Nat, p => B.PEx<&2, &2, Nat, q =>
        B.Q.lt(cubic_mitosis_bip(2n+a1, p, q, kbip_vs(2n+a1, 2n+b1), kbip_es(2n+a1, 2n+b1), beta),
               SF.cubic_unified_cost(kbip_vs(2n+a1, 2n+b1)))>>>>:
  match dich:
    case B.OrL{+hcop}:
      B.OrL{B.AndIntro{hcop, B.AndIntro{coprime_beta_lt_three(a1, b1),
        coprime_kbip_prime_strictly_below_three(~inA, a1, b1, hcop, hlo, hhi)}}}
    case B.OrR{+hdiv}:
      B.OrR{B.AndIntro{hdiv, beta => hbeta => coprime_condensation_dichotomy.div(a1, b1, beta, hbeta, hdiv)}}

def coprime_condensation_dichotomy(~inA: Nat -> Bool, +a1: Nat, +b1: Nat,
  hlo: NatLe(1n, Nat.add(count_range(~inA, 2n+a1, True{}, 0n), count_range(~inA, 2n+b1, True{}, 2n+a1))),
  hhi: NatLt(Nat.add(count_range(~inA, 2n+a1, True{}, 0n), count_range(~inA, 2n+b1, True{}, 2n+a1)), Nat.add(2n+a1, 2n+b1))) ->
  B.POr<&2, &0,
    B.PAnd<&2, &2, IsBezoutCoprime(2n+a1, 2n+b1),
      B.PAnd<&2, &2, B.Q.lt(coprime_beta(a1, b1), B.Q.three()),
        B.Q.le(SF.cubic_unified_cost(kbip_vs(2n+a1, 2n+b1)),
               SF.cubic_mitosis_cost(~inA, kbip_vs(2n+a1, 2n+b1), kbip_es(2n+a1, 2n+b1), coprime_beta(a1, b1)))>>,
    B.PAnd<&2, &0, HasCommonDivisorGe2(2n+a1, 2n+b1),
      @+beta: B.Q -> B.Q.lt(beta, B.Q.three()) ->
      B.PEx<&2, &2, Nat, p => B.PEx<&2, &2, Nat, q =>
        B.Q.lt(cubic_mitosis_bip(2n+a1, p, q, kbip_vs(2n+a1, 2n+b1), kbip_es(2n+a1, 2n+b1), beta),
               SF.cubic_unified_cost(kbip_vs(2n+a1, 2n+b1)))>>>>:
  coprime_condensation_dichotomy.go(~inA, a1, b1, hlo, hhi, nat_coprime_dichotomy(2n+a1, 2n+b1, B.ExIntro{1n+a1, {==}}))

# ----------------------------------------------------------------------------
# 5. Exact Sharpness (K_{2,3} == K_{36} at 35/12) & Infinite Fibonacci Family
# ----------------------------------------------------------------------------

def q_35_12() -> B.Q:
  B.Q{B.Z.of_pos(B.Pos.of_nat_succ(34n)), B.Pos.of_nat_succ(11n)}

# THEOREM 5a (EXACT UPPER BOUND ON K_{2,3}):
# K_{2,3} (5 vertices) IS 35/12-prime on EVERY nontrivial cut!
# Note 35/12 == 3 * (35/36) == birth(K_{36}), strictly interlaced between K_{35} and K_{37}!
def k23_is_prime_at_35_12(~inA: Nat -> Bool,
  hlo: NatLe(1n, Nat.add(count_range(~inA, 2n, True{}, 0n), count_range(~inA, 3n, True{}, 2n))),
  hhi: NatLt(Nat.add(count_range(~inA, 2n, True{}, 0n), count_range(~inA, 3n, True{}, 2n)), 5n)) ->
  B.Q.le(SF.cubic_unified_cost(kbip_vs(2n, 3n)),
         SF.cubic_mitosis_cost(~inA, kbip_vs(2n, 3n), kbip_es(2n, 3n), q_35_12())):
  +vs = kbip_vs(2n, 3n)
  +es = kbip_es(2n, 3n)
  +va = Ch.vol_side(~inA, True{}, vs)
  +vb = Ch.vol_side(~inA, False{}, vs)
  +lq = Ch.laplacian_quad(~(u => Ch.cut_vec(~inA, va, vb, u)), es)
  +ns = Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inA, va, vb, u)), vs)
  +hcop23 = {B.ExIntro{2n, B.ExIntro{1n, B.OrL{{==}}}} : IsBezoutCoprime(2n, 3n)}
  +hray = coprime_kbip_rayleigh_gap(~inA, 0n, 1n, hcop23, hlo, hhi)
  +hgap = SF.cubic_mitosis_exact_laplacian(~inA, vs, es, q_35_12())
  +uc = SF.cubic_unified_cost(vs)
  +mc = SF.cubic_mitosis_cost(~inA, vs, es, q_35_12())
  +q1_12 = {B.Q{B.Z.one(), B.Pos.of_nat_succ(11n)} : B.Q}
  +ab_sq = B.Q.sq(B.Q.mul(CM.q_of_nat(2n), CM.q_of_nat(3n)))
  +hdiff_nn = B.Q.mul_nonneg(q1_12,
    B.Q.sub(B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), lq), B.Q.mul(ab_sq, ns)),
    B.Q.le_of_dec(B.Q.zero(), q1_12, {==}),
    B.Q.nonneg_sub_of_le(B.Q.mul(ab_sq, ns), B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), lq), hray))
  +env = {Con{uc, Con{mc, Con{lq, Con{ns, Nil{}}}}} : R.QEnv()}
  +hs = {Con{R.EqHyp{R.QC{B.Q.neg(B.Q.one())}, R.QSub{R.QV{0}, R.QV{1}},
               R.QSub{R.QMul{R.QC{B.Q.three()}, R.QV{3}}, R.QMul{R.QC{q_35_12()}, R.QV{2}}}, hgap}, Nil{}} : List<&2, R.EqHyp<env>>}
  +hmc_eq = R.Ring.q_eq_ideal(env, R.QSub{R.QV{1}, R.QV{0}},
    R.QMul{R.QC{q1_12}, R.QSub{R.QMul{R.QC{B.Q.sub(ab_sq, B.Q.one())}, R.QV{2}}, R.QMul{R.QC{ab_sq}, R.QV{3}}}}, hs, {==})
  B.Q.le_of_nonneg_sub(uc, mc,
    B.Q.le_rw(B.Q.zero(), B.Q.zero(),
      B.Q.mul(q1_12, B.Q.sub(B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), lq), B.Q.mul(ab_sq, ns))),
      B.Q.sub(mc, uc),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(mc, uc), B.Q.mul(q1_12, B.Q.sub(B.Q.mul(B.Q.sub(ab_sq, B.Q.one()), lq), B.Q.mul(ab_sq, ns))), hmc_eq),
      hdiff_nn))

# THEOREM 5b (EXACT LOWER BOUND ON K_{2,3}):
# For EVERY beta < 35/12, the explicit Bezout cut (p, q) = (1, 1) STRICTLY breaks K_{2,3}!
# Together with Theorem 5a, birth(K_{2,3}) == 35/12 == birth(K_{36}) EXACTLY!
def k23_exact_birth_breaks_below(+beta: B.Q, +hbeta: B.Q.lt(beta, q_35_12())) ->
  B.Q.lt(SF.cubic_mitosis_cost(~(u => bip_prefix_cut(2n, 1n, 1n, u)), kbip_vs(2n, 3n), kbip_es(2n, 3n), beta),
         SF.cubic_unified_cost(kbip_vs(2n, 3n))):
  +vs = kbip_vs(2n, 3n)
  +es = kbip_es(2n, 3n)
  +va = Ch.vol_side(~(u => bip_prefix_cut(2n, 1n, 1n, u)), True{}, vs)
  +vb = Ch.vol_side(~(u => bip_prefix_cut(2n, 1n, 1n, u)), False{}, vs)
  +cw = Ch.cut_weight(~(u => bip_prefix_cut(2n, 1n, 1n, u)), es)
  +uc = SF.cubic_unified_cost(vs)
  +mc = SF.cubic_mitosis_cost(~(u => bip_prefix_cut(2n, 1n, 1n, u)), vs, es, beta)
  +c432 = CM.q_of_nat(432n)
  +h432_pos = q_of_nat_succ_pos(431n)
  +hgap_eq = R.Ring.q_eq({Con{beta, Nil{}} : R.QEnv()},
    R.QSub{R.QC{uc}, R.QAdd{R.QC{B.Q.add(MP.q_cube(va), MP.q_cube(vb))}, R.QMul{R.QV{0}, R.QMul{R.QC{B.Q.sq(B.Q.add(va, vb))}, R.QC{cw}}}}},
    R.QMul{R.QC{c432}, R.QSub{R.QC{q_35_12()}, R.QV{0}}}, {==})
  +hprod_pos = B.Q.pos_mul_pos(c432, B.Q.sub(q_35_12(), beta), h432_pos, B.Q.pos_sub_of_lt(beta, q_35_12(), hbeta))
  B.Q.lt_of_pos_sub(mc, uc,
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(c432, B.Q.sub(q_35_12(), beta)), B.Q.sub(uc, mc),
      B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(B.Q.sub(uc, mc), B.Q.mul(c432, B.Q.sub(q_35_12(), beta)), hgap_eq), hprod_pos))

# THEOREM 5c (CONSTRUCTIVE CASSINI'S IDENTITY IN NAT & INFINITE FIBONACCI SUB-3 FAMILY):
# For EVERY k : Nat:
#   EITHER F_{k+1}^2 == 1 + F_k * F_{k+2}  OR  F_k * F_{k+2} == 1 + F_{k+1}^2!
# This directly yields IsBezoutCoprime(F_{k+3}, F_{k+4}) and proves that EVERY
# Fibonacci bipartite graph K_{F_{k+3}, F_{k+4}} is beta-prime strictly below 3
# at explicit threshold `fib_beta(k) < 3` (despite having continuous lambda_2^cont == 1)!
def fib(+n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n: 1n
    case 2n+k: Nat.add(fib(1n+k), fib(k))

def fib_cassini_step_nat(+a: Nat, +b: Nat,
  h: B.POr<&2, &2, {nat_mul(b, b) == 1n+nat_mul(a, Nat.add(b, a)) : Nat},
                   {nat_mul(a, Nat.add(b, a)) == 1n+nat_mul(b, b) : Nat}>) ->
  B.POr<&2, &2, {nat_mul(Nat.add(b, a), Nat.add(b, a)) == 1n+nat_mul(b, Nat.add(Nat.add(b, a), b)) : Nat},
                {nat_mul(b, Nat.add(Nat.add(b, a), b)) == 1n+nat_mul(Nat.add(b, a), Nat.add(b, a)) : Nat}>:
  match h:
    case B.OrL{hl}:
      +lhs_exp = nat_mul_add_r(b, a, Nat.add(b, a))
      +rhs_exp = nat_mul_add_l(b, Nat.add(b, a), b)
      B.OrR{
        Equal.trans(Nat, nat_mul(b, Nat.add(Nat.add(b, a), b)), Nat.add(nat_mul(b, Nat.add(b, a)), nat_mul(b, b)),
          1n+nat_mul(Nat.add(b, a), Nat.add(b, a)),
          rhs_exp,
          Equal.trans(Nat, Nat.add(nat_mul(b, Nat.add(b, a)), nat_mul(b, b)),
            Nat.add(nat_mul(b, Nat.add(b, a)), 1n+nat_mul(a, Nat.add(b, a))),
            1n+nat_mul(Nat.add(b, a), Nat.add(b, a)),
            Equal.cong(Nat, Nat, t => Nat.add(nat_mul(b, Nat.add(b, a)), t), nat_mul(b, b), 1n+nat_mul(a, Nat.add(b, a)), hl),
            Equal.trans(Nat, Nat.add(nat_mul(b, Nat.add(b, a)), 1n+nat_mul(a, Nat.add(b, a))),
              1n+Nat.add(nat_mul(b, Nat.add(b, a)), nat_mul(a, Nat.add(b, a))),
              1n+nat_mul(Nat.add(b, a), Nat.add(b, a)),
              nat_add_succ_r(nat_mul(b, Nat.add(b, a)), nat_mul(a, Nat.add(b, a))),
              Equal.cong(Nat, Nat, t => 1n+t, Nat.add(nat_mul(b, Nat.add(b, a)), nat_mul(a, Nat.add(b, a))),
                nat_mul(Nat.add(b, a), Nat.add(b, a)),
                Equal.sym(Nat, nat_mul(Nat.add(b, a), Nat.add(b, a)), Nat.add(nat_mul(b, Nat.add(b, a)), nat_mul(a, Nat.add(b, a))), lhs_exp)))))}
    case B.OrR{hr}:
      +lhs_exp = nat_mul_add_r(b, a, Nat.add(b, a))
      +rhs_exp = nat_mul_add_l(b, Nat.add(b, a), b)
      B.OrL{
        Equal.trans(Nat, nat_mul(Nat.add(b, a), Nat.add(b, a)), Nat.add(nat_mul(b, Nat.add(b, a)), nat_mul(a, Nat.add(b, a))),
          1n+nat_mul(b, Nat.add(Nat.add(b, a), b)),
          lhs_exp,
          Equal.trans(Nat, Nat.add(nat_mul(b, Nat.add(b, a)), nat_mul(a, Nat.add(b, a))),
            Nat.add(nat_mul(b, Nat.add(b, a)), 1n+nat_mul(b, b)),
            1n+nat_mul(b, Nat.add(Nat.add(b, a), b)),
            Equal.cong(Nat, Nat, t => Nat.add(nat_mul(b, Nat.add(b, a)), t), nat_mul(a, Nat.add(b, a)), 1n+nat_mul(b, b), hr),
            Equal.trans(Nat, Nat.add(nat_mul(b, Nat.add(b, a)), 1n+nat_mul(b, b)),
              1n+Nat.add(nat_mul(b, Nat.add(b, a)), nat_mul(b, b)),
              1n+nat_mul(b, Nat.add(Nat.add(b, a), b)),
              nat_add_succ_r(nat_mul(b, Nat.add(b, a)), nat_mul(b, b)),
              Equal.cong(Nat, Nat, t => 1n+t, Nat.add(nat_mul(b, Nat.add(b, a)), nat_mul(b, b)),
                nat_mul(b, Nat.add(Nat.add(b, a), b)),
                Equal.sym(Nat, nat_mul(b, Nat.add(Nat.add(b, a), b)), Nat.add(nat_mul(b, Nat.add(b, a)), nat_mul(b, b)), rhs_exp)))))}

def fib_cassini_nat(+k: Nat) ->
  B.POr<&2, &2,
    {nat_mul(fib(1n+k), fib(1n+k)) == 1n+nat_mul(fib(k), fib(2n+k)) : Nat},
    {nat_mul(fib(k), fib(2n+k)) == 1n+nat_mul(fib(1n+k), fib(1n+k)) : Nat}>:
  match k:
    case 0n: B.OrL{{==}}
    case 1n+k1: fib_cassini_step_nat(fib(k1), fib(1n+k1), fib_cassini_nat(k1))

def fib_consecutive_coprime(+k: Nat) -> IsBezoutCoprime(fib(1n+k), fib(2n+k)):
  B.ExIntro{fib(1n+k), B.ExIntro{fib(k), fib_cassini_nat(k)}}

def fib_sub2(+k: Nat) -> Nat:
  match k:
    case 0n: 0n
    case 1n: 1n
    case 2n+k1: Nat.add(fib_sub2(1n+k1), 2n+fib_sub2(k1))

def fib_ge2_eq(+k: Nat) -> {fib(3n+k) == 2n+fib_sub2(k) : Nat}:
  match k:
    case 0n: {==}
    case 1n: {==}
    case 2n+k1:
      Equal.trans(Nat, Nat.add(fib(4n+k1), fib(3n+k1)), Nat.add(2n+fib_sub2(1n+k1), fib(3n+k1)),
        Nat.add(2n+fib_sub2(1n+k1), 2n+fib_sub2(k1)),
        Equal.cong(Nat, Nat, t => Nat.add(t, fib(3n+k1)), fib(4n+k1), 2n+fib_sub2(1n+k1), fib_ge2_eq(1n+k1)),
        Equal.cong(Nat, Nat, t => Nat.add(2n+fib_sub2(1n+k1), t), fib(3n+k1), 2n+fib_sub2(k1), fib_ge2_eq(k1)))

def fib_beta(+k: Nat) -> B.Q:
  coprime_beta(fib_sub2(k), fib_sub2(1n+k))

def fib_beta_lt_three(+k: Nat) -> B.Q.lt(fib_beta(k), B.Q.three()):
  coprime_beta_lt_three(fib_sub2(k), fib_sub2(1n+k))

# INFINITE FIBONACCI SUB-3 PRIME FAMILY:
# For EVERY k : Nat and EVERY nontrivial cut `inA`, K_{F_{k+3}, F_{k+4}} IS prime
# strictly below beta = 3 (at explicit threshold `fib_beta(k) < 3`), while
# simultaneously having continuous `lambda_2^cont == 1` by `kbip_continuous_eigenmode`!
def fibonacci_kbip_prime_below_three.go(~inA: Nat -> Bool, +k: Nat, +a: Nat, +b: Nat,
  ha: {2n+fib_sub2(k) == a : Nat}, hb: {2n+fib_sub2(1n+k) == b : Nat}) ->
  @hlo: NatLe(1n, Nat.add(count_range(~inA, a, True{}, 0n), count_range(~inA, b, True{}, a))) ->
  @hhi: NatLt(Nat.add(count_range(~inA, a, True{}, 0n), count_range(~inA, b, True{}, a)), Nat.add(a, b)) ->
  @+hcop: IsBezoutCoprime(a, b) ->
  B.Q.le(SF.cubic_unified_cost(kbip_vs(a, b)),
         SF.cubic_mitosis_cost(~inA, kbip_vs(a, b), kbip_es(a, b), fib_beta(k))):
  %ha : (@hlo: NatLe(1n, Nat.add(count_range(~inA, _, True{}, 0n), count_range(~inA, b, True{}, _))) ->
         @hhi: NatLt(Nat.add(count_range(~inA, _, True{}, 0n), count_range(~inA, b, True{}, _)), Nat.add(_, b)) ->
         @+hcop: IsBezoutCoprime(_, b) ->
         B.Q.le(SF.cubic_unified_cost(kbip_vs(_, b)),
                SF.cubic_mitosis_cost(~inA, kbip_vs(_, b), kbip_es(_, b), fib_beta(k))))
  %hb : (@hlo: NatLe(1n, Nat.add(count_range(~inA, 2n+fib_sub2(k), True{}, 0n), count_range(~inA, _, True{}, 2n+fib_sub2(k)))) ->
         @hhi: NatLt(Nat.add(count_range(~inA, 2n+fib_sub2(k), True{}, 0n), count_range(~inA, _, True{}, 2n+fib_sub2(k))), Nat.add(2n+fib_sub2(k), _)) ->
         @+hcop: IsBezoutCoprime(2n+fib_sub2(k), _) ->
         B.Q.le(SF.cubic_unified_cost(kbip_vs(2n+fib_sub2(k), _)),
                SF.cubic_mitosis_cost(~inA, kbip_vs(2n+fib_sub2(k), _), kbip_es(2n+fib_sub2(k), _), fib_beta(k))))
  hlo => hhi => hcop => coprime_kbip_prime_strictly_below_three(~inA, fib_sub2(k), fib_sub2(1n+k), hcop, hlo, hhi)

def fibonacci_kbip_prime_below_three(~inA: Nat -> Bool, +k: Nat,
  hlo: NatLe(1n, Nat.add(count_range(~inA, fib(3n+k), True{}, 0n), count_range(~inA, fib(4n+k), True{}, fib(3n+k)))),
  hhi: NatLt(Nat.add(count_range(~inA, fib(3n+k), True{}, 0n), count_range(~inA, fib(4n+k), True{}, fib(3n+k))), Nat.add(fib(3n+k), fib(4n+k)))) ->
  B.Q.le(SF.cubic_unified_cost(kbip_vs(fib(3n+k), fib(4n+k))),
         SF.cubic_mitosis_cost(~inA, kbip_vs(fib(3n+k), fib(4n+k)), kbip_es(fib(3n+k), fib(4n+k)), fib_beta(k))):
  fibonacci_kbip_prime_below_three.go(~inA, k, fib(3n+k), fib(4n+k),
    Equal.sym(Nat, fib(3n+k), 2n+fib_sub2(k), fib_ge2_eq(k)),
    Equal.sym(Nat, fib(4n+k), 2n+fib_sub2(1n+k), fib_ge2_eq(1n+k)),
    hlo, hhi, fib_consecutive_coprime(2n+k))
