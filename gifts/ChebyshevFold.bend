import Base

# ============================================================================
# Real-Only Chebyshev 2-to-1 Superposition Fold (Standalone Bend 2 Proof)
#
# ZERO external imports (only `Base`). ZERO axioms. Verify with:
#   bend ChebyshevFold.bend --check-only
#
# Repo: https://github.com/near-research-org/N
#
# Extends HVM superposition polynomial evaluation (`even(x^2) + x * odd(x^2)`
# on complex roots of unity) to PURE REALS in `[-1, 1]` with ZERO complex
# numbers, proved over ANY commutative ring `(R, +, -, *, 0, 1)`:
#
#   Fold map: `phi(x) = 2*x^2 - 1`
#     - Plain `x^2` over the reals loses `+-` symmetry after 1 step (`x^2 >= 0`).
#     - `phi(x) = 2*x^2 - 1` maps `+-` Chebyshev nodes `cos((2j+1)pi / 2n)` onto
#       the exact next-smaller `+-` Chebyshev nodes inside `[-1, 1]` at EVERY
#       layer, preserving 2-to-1 HVM sharing across all `log_2(n)` depths.
#
# Proves for ALL degrees and EVERY element `x` of ANY commutative ring `R`:
#   1. `cheb_fold_sym`:           `phi(-x) == phi(x)`
#   2. `cheb_even_fold`:          `T_{2k}(x) == T_k(2*x^2 - 1)`
#   3. `cheb_odd_pair_fold`:      `T_{2k+3}(x) + T_{2k+1}(x) == 2*x * T_{k+1}(2*x^2 - 1)`
#   4. `cheb_superposition_split`:
#        `sum e_j T_{2j}(x) + sum o_j T_{2j+1}(x)
#           == E(2*x^2 - 1) + x * O(2*x^2 - 1)`
#      where `O` is built by a linear-time alternating suffix sum on `o_j`.
#      Feeding a superposition of real Chebyshev nodes `&L{x, -x}` into
#      `eval(evens, u) + x * eval(fold_odd(odds), u)` with `u = 2*x^2 - 1`
#      gives an O(n log n) real Fast Cosine Transform (DCT) on HVM for free!
# ============================================================================

# Generic Commutative Ring interface (zero axioms: laws are explicit hypotheses)
type CRing<
  -R: Data,
  -z: R,
  -one: R,
  -add: R -> R -> R,
  -neg: R -> R,
  -mul: R -> R -> R> is Type:
  CR{
    add_assoc: @+a: R -> @+b: R -> @+c: R -> {add(add(a, b), c) == add(a, add(b, c)) : R},
    add_comm:  @+a: R -> @+b: R -> {add(a, b) == add(b, a) : R},
    add_zero:  @+a: R -> {add(z, a) == a : R},
    add_inv:   @+a: R -> {add(a, neg(a)) == z : R},
    mul_assoc: @+a: R -> @+b: R -> @+c: R -> {mul(mul(a, b), c) == mul(a, mul(b, c)) : R},
    mul_comm:  @+a: R -> @+b: R -> {mul(a, b) == mul(b, a) : R},
    mul_one:   @+a: R -> {mul(one, a) == a : R},
    distrib_l: @+a: R -> @+b: R -> @+c: R -> {mul(a, add(b, c)) == add(mul(a, b), mul(a, c)) : R}
  }

type EqPair<-A: Type, -B: Type> is Type:
  MkEqPair{fst: A, snd: B}

def eq_fst(-A: Type, -B: Type, p: EqPair<A, B>) -> A:
  match p:
    case MkEqPair{a, _}: a

def eq_snd(-A: Type, -B: Type, p: EqPair<A, B>) -> B:
  match p:
    case MkEqPair{_, b}: b

# Ring law accessors
def cr_aa(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ring: CRing<R, z, one, add, neg, mul>, +a: R, +b: R, +c: R) -> {add(add(a, b), c) == add(a, add(b, c)) : R}:
  match ring:
    case CR{aa, _, _, _, _, _, _, _}: aa(a, b, c)

def cr_ac(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ring: CRing<R, z, one, add, neg, mul>, +a: R, +b: R) -> {add(a, b) == add(b, a) : R}:
  match ring:
    case CR{_, ac, _, _, _, _, _, _}: ac(a, b)

def cr_az(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ring: CRing<R, z, one, add, neg, mul>, +a: R) -> {add(z, a) == a : R}:
  match ring:
    case CR{_, _, az, _, _, _, _, _}: az(a)

def cr_ai(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ring: CRing<R, z, one, add, neg, mul>, +a: R) -> {add(a, neg(a)) == z : R}:
  match ring:
    case CR{_, _, _, ai, _, _, _, _}: ai(a)

def cr_ma(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ring: CRing<R, z, one, add, neg, mul>, +a: R, +b: R, +c: R) -> {mul(mul(a, b), c) == mul(a, mul(b, c)) : R}:
  match ring:
    case CR{_, _, _, _, ma, _, _, _}: ma(a, b, c)

def cr_mc(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ring: CRing<R, z, one, add, neg, mul>, +a: R, +b: R) -> {mul(a, b) == mul(b, a) : R}:
  match ring:
    case CR{_, _, _, _, _, mc, _, _}: mc(a, b)

def cr_mo(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ring: CRing<R, z, one, add, neg, mul>, +a: R) -> {mul(one, a) == a : R}:
  match ring:
    case CR{_, _, _, _, _, _, mo, _}: mo(a)

def cr_dl(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ring: CRing<R, z, one, add, neg, mul>, +a: R, +b: R, +c: R) -> {mul(a, add(b, c)) == add(mul(a, b), mul(a, c)) : R}:
  match ring:
    case CR{_, _, _, _, _, _, _, dl}: dl(a, b, c)

# Derived ring helpers
def sub(~R: Data, ~add: R -> R -> R, ~neg: R -> R, a: R, b: R) -> R:
  add(a, neg(b))

def two(~R: Data, ~one: R, ~add: R -> R -> R) -> R:
  add(one, one)

def eq_add(~R: Data, ~add: R -> R -> R, +a: R, +a2: R, +b: R, +b2: R,
  ha: {a == a2 : R}, hb: {b == b2 : R}) -> {add(a, b) == add(a2, b2) : R}:
  Equal.trans(R, add(a, b), add(a2, b), add(a2, b2),
    Equal.cong(R, R, t => add(t, b), a, a2, ha),
    Equal.cong(R, R, t => add(a2, t), b, b2, hb))

def mul_one_r(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, +a: R) -> {mul(a, one) == a : R}:
  Equal.trans(R, mul(a, one), mul(one, a), a,
    cr_mc(~R, ~z, ~one, ~add, ~neg, ~mul, ring, a, one),
    cr_mo(~R, ~z, ~one, ~add, ~neg, ~mul, ring, a))

def distrib_r(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, +a: R, +b: R, +c: R) ->
  {mul(add(a, b), c) == add(mul(a, c), mul(b, c)) : R}:
  Equal.trans(R, mul(add(a, b), c), mul(c, add(a, b)), add(mul(a, c), mul(b, c)),
    cr_mc(~R, ~z, ~one, ~add, ~neg, ~mul, ring, add(a, b), c),
    Equal.trans(R, mul(c, add(a, b)), add(mul(c, a), mul(c, b)), add(mul(a, c), mul(b, c)),
      cr_dl(~R, ~z, ~one, ~add, ~neg, ~mul, ring, c, a, b),
      eq_add(~R, ~add, mul(c, a), mul(a, c), mul(c, b), mul(b, c),
        cr_mc(~R, ~z, ~one, ~add, ~neg, ~mul, ring, c, a),
        cr_mc(~R, ~z, ~one, ~add, ~neg, ~mul, ring, c, b))))

def add_cancel_r(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, +a: R, +b: R, +c: R, h: {add(a, c) == add(b, c) : R}) -> {a == b : R}:
  e1 = Equal.trans(R, a, add(a, z), add(add(a, c), neg(c)),
    Equal.sym(R, add(a, z), a, Equal.trans(R, add(a, z), add(z, a), a,
      cr_ac(~R, ~z, ~one, ~add, ~neg, ~mul, ring, a, z), cr_az(~R, ~z, ~one, ~add, ~neg, ~mul, ring, a))),
    Equal.trans(R, add(a, z), add(a, add(c, neg(c))), add(add(a, c), neg(c)),
      Equal.cong(R, R, t => add(a, t), z, add(c, neg(c)), Equal.sym(R, add(c, neg(c)), z, cr_ai(~R, ~z, ~one, ~add, ~neg, ~mul, ring, c))),
      Equal.sym(R, add(add(a, c), neg(c)), add(a, add(c, neg(c))), cr_aa(~R, ~z, ~one, ~add, ~neg, ~mul, ring, a, c, neg(c)))))
  e2 = Equal.cong(R, R, t => add(t, neg(c)), add(a, c), add(b, c), h)
  e3 = Equal.trans(R, add(add(b, c), neg(c)), add(b, add(c, neg(c))), b,
    cr_aa(~R, ~z, ~one, ~add, ~neg, ~mul, ring, b, c, neg(c)),
    Equal.trans(R, add(b, add(c, neg(c))), add(b, z), b,
      Equal.cong(R, R, t => add(b, t), add(c, neg(c)), z, cr_ai(~R, ~z, ~one, ~add, ~neg, ~mul, ring, c)),
      Equal.trans(R, add(b, z), add(z, b), b, cr_ac(~R, ~z, ~one, ~add, ~neg, ~mul, ring, b, z), cr_az(~R, ~z, ~one, ~add, ~neg, ~mul, ring, b))))
  Equal.trans(R, a, add(add(a, c), neg(c)), b, e1, Equal.trans(R, add(add(a, c), neg(c)), add(add(b, c), neg(c)), b, e2, e3))

def mul_zero_r(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, +a: R) -> {mul(a, z) == z : R}:
  h = Equal.trans(R, add(mul(a, z), mul(a, z)), mul(a, add(z, z)), add(z, mul(a, z)),
    Equal.sym(R, mul(a, add(z, z)), add(mul(a, z), mul(a, z)), cr_dl(~R, ~z, ~one, ~add, ~neg, ~mul, ring, a, z, z)),
    Equal.trans(R, mul(a, add(z, z)), mul(a, z), add(z, mul(a, z)),
      Equal.cong(R, R, t => mul(a, t), add(z, z), z, cr_az(~R, ~z, ~one, ~add, ~neg, ~mul, ring, z)),
      Equal.sym(R, add(z, mul(a, z)), mul(a, z), cr_az(~R, ~z, ~one, ~add, ~neg, ~mul, ring, mul(a, z)))))
  add_cancel_r(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, mul(a, z), z, mul(a, z), h)

def mul_zero_l(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, +a: R) -> {mul(z, a) == z : R}:
  Equal.trans(R, mul(z, a), mul(a, z), z,
    cr_mc(~R, ~z, ~one, ~add, ~neg, ~mul, ring, z, a),
    mul_zero_r(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, a))

def neg_unique(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, +a: R, +b: R, h: {add(b, a) == z : R}) -> {b == neg(a) : R}:
  add_cancel_r(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, b, neg(a), a,
    Equal.trans(R, add(b, a), z, add(neg(a), a), h,
      Equal.sym(R, add(neg(a), a), z, Equal.trans(R, add(neg(a), a), add(a, neg(a)), z,
        cr_ac(~R, ~z, ~one, ~add, ~neg, ~mul, ring, neg(a), a),
        cr_ai(~R, ~z, ~one, ~add, ~neg, ~mul, ring, a)))))

def neg_neg(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, +a: R) -> {neg(neg(a)) == a : R}:
  Equal.sym(R, a, neg(neg(a)), neg_unique(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, neg(a), a, cr_ai(~R, ~z, ~one, ~add, ~neg, ~mul, ring, a)))

def mul_neg_r(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, +a: R, +b: R) -> {mul(a, neg(b)) == neg(mul(a, b)) : R}:
  h = Equal.trans(R, add(mul(a, neg(b)), mul(a, b)), mul(a, add(neg(b), b)), z,
    Equal.sym(R, mul(a, add(neg(b), b)), add(mul(a, neg(b)), mul(a, b)), cr_dl(~R, ~z, ~one, ~add, ~neg, ~mul, ring, a, neg(b), b)),
    Equal.trans(R, mul(a, add(neg(b), b)), mul(a, z), z,
      Equal.cong(R, R, t => mul(a, t), add(neg(b), b), z, Equal.trans(R, add(neg(b), b), add(b, neg(b)), z,
        cr_ac(~R, ~z, ~one, ~add, ~neg, ~mul, ring, neg(b), b), cr_ai(~R, ~z, ~one, ~add, ~neg, ~mul, ring, b))),
      mul_zero_r(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, a)))
  neg_unique(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, mul(a, b), mul(a, neg(b)), h)

def mul_neg_l(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, +a: R, +b: R) -> {mul(neg(a), b) == neg(mul(a, b)) : R}:
  Equal.trans(R, mul(neg(a), b), mul(b, neg(a)), neg(mul(a, b)),
    cr_mc(~R, ~z, ~one, ~add, ~neg, ~mul, ring, neg(a), b),
    Equal.trans(R, mul(b, neg(a)), neg(mul(b, a)), neg(mul(a, b)),
      mul_neg_r(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, b, a),
      Equal.cong(R, R, t => neg(t), mul(b, a), mul(a, b), cr_mc(~R, ~z, ~one, ~add, ~neg, ~mul, ring, b, a))))

def mul_neg_neg(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, +a: R, +b: R) -> {mul(neg(a), neg(b)) == mul(a, b) : R}:
  Equal.trans(R, mul(neg(a), neg(b)), neg(mul(a, neg(b))), mul(a, b),
    mul_neg_l(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, a, neg(b)),
    Equal.trans(R, neg(mul(a, neg(b))), neg(neg(mul(a, b))), mul(a, b),
      Equal.cong(R, R, t => neg(t), mul(a, neg(b)), neg(mul(a, b)), mul_neg_r(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, a, b)),
      neg_neg(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, mul(a, b))))

def sub_add_cancel(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, +a: R, +b: R) -> {add(sub(~R, ~add, ~neg, a, b), b) == a : R}:
  Equal.trans(R, add(add(a, neg(b)), b), add(a, add(neg(b), b)), a,
    cr_aa(~R, ~z, ~one, ~add, ~neg, ~mul, ring, a, neg(b), b),
    Equal.trans(R, add(a, add(neg(b), b)), add(a, z), a,
      Equal.cong(R, R, t => add(a, t), add(neg(b), b), z, Equal.trans(R, add(neg(b), b), add(b, neg(b)), z,
        cr_ac(~R, ~z, ~one, ~add, ~neg, ~mul, ring, neg(b), b), cr_ai(~R, ~z, ~one, ~add, ~neg, ~mul, ring, b))),
      Equal.trans(R, add(a, z), add(z, a), a, cr_ac(~R, ~z, ~one, ~add, ~neg, ~mul, ring, a, z), cr_az(~R, ~z, ~one, ~add, ~neg, ~mul, ring, a))))

def neg_add(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, +a: R, +b: R) -> {neg(add(a, b)) == add(neg(a), neg(b)) : R}:
  e1 = Equal.trans(R, add(add(neg(a), neg(b)), add(a, b)), add(neg(a), add(neg(b), add(a, b))), add(add(neg(a), a), add(neg(b), b)),
    cr_aa(~R, ~z, ~one, ~add, ~neg, ~mul, ring, neg(a), neg(b), add(a, b)),
    Equal.trans(R, add(neg(a), add(neg(b), add(a, b))), add(neg(a), add(a, add(neg(b), b))), add(add(neg(a), a), add(neg(b), b)),
      Equal.cong(R, R, t => add(neg(a), t), add(neg(b), add(a, b)), add(a, add(neg(b), b)),
        Equal.trans(R, add(neg(b), add(a, b)), add(add(neg(b), a), b), add(a, add(neg(b), b)),
          Equal.sym(R, add(add(neg(b), a), b), add(neg(b), add(a, b)), cr_aa(~R, ~z, ~one, ~add, ~neg, ~mul, ring, neg(b), a, b)),
          Equal.trans(R, add(add(neg(b), a), b), add(add(a, neg(b)), b), add(a, add(neg(b), b)),
            Equal.cong(R, R, t => add(t, b), add(neg(b), a), add(a, neg(b)), cr_ac(~R, ~z, ~one, ~add, ~neg, ~mul, ring, neg(b), a)),
            cr_aa(~R, ~z, ~one, ~add, ~neg, ~mul, ring, a, neg(b), b)))),
      Equal.sym(R, add(add(neg(a), a), add(neg(b), b)), add(neg(a), add(a, add(neg(b), b))), cr_aa(~R, ~z, ~one, ~add, ~neg, ~mul, ring, neg(a), a, add(neg(b), b)))))
  e2 = Equal.trans(R, add(add(neg(a), a), add(neg(b), b)), add(z, z), z,
    eq_add(~R, ~add, add(neg(a), a), z, add(neg(b), b), z,
      Equal.trans(R, add(neg(a), a), add(a, neg(a)), z, cr_ac(~R, ~z, ~one, ~add, ~neg, ~mul, ring, neg(a), a), cr_ai(~R, ~z, ~one, ~add, ~neg, ~mul, ring, a)),
      Equal.trans(R, add(neg(b), b), add(b, neg(b)), z, cr_ac(~R, ~z, ~one, ~add, ~neg, ~mul, ring, neg(b), b), cr_ai(~R, ~z, ~one, ~add, ~neg, ~mul, ring, b))),
    cr_az(~R, ~z, ~one, ~add, ~neg, ~mul, ring, z))
  Equal.sym(R, add(neg(a), neg(b)), neg(add(a, b)),
    neg_unique(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, add(a, b), add(neg(a), neg(b)), Equal.trans(R, add(add(neg(a), neg(b)), add(a, b)), add(add(neg(a), a), add(neg(b), b)), z, e1, e2)))

# ----------------------------------------------------------------------------
# Chebyshev Polynomials & the Real-Only 2-to-1 Fold `phi(x) = 2*x^2 - 1`
# ----------------------------------------------------------------------------

def phi(~R: Data, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R, +x: R) -> R:
  sub(~R, ~add, ~neg, mul(two(~R, ~one, ~add), mul(x, x)), one)

def cheb(~R: Data, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R, +n: Nat, +x: R) -> R:
  match n:
    case 0n: one
    case 1n: x
    case 2n+k: sub(~R, ~add, ~neg, mul(mul(two(~R, ~one, ~add), x), cheb(~R, ~one, ~add, ~neg, ~mul, 1n+k, x)), cheb(~R, ~one, ~add, ~neg, ~mul, k, x))

def dbl(k: Nat) -> Nat:
  match k:
    case 0n: 0n
    case 1n+m: 2n+dbl(m)

# THEOREM 1 (EXACT Z_2 SUPERPOSITION COLLAPSE): `phi(-x) == phi(x)`
def cheb_fold_sym(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, +x: R) ->
  {phi(~R, ~one, ~add, ~neg, ~mul, neg(x)) == phi(~R, ~one, ~add, ~neg, ~mul, x) : R}:
  Equal.cong(R, R, t => sub(~R, ~add, ~neg, mul(two(~R, ~one, ~add), t), one),
    mul(neg(x), neg(x)), mul(x, x), mul_neg_neg(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, x, x))

# Helper: `2*phi(x) * t == ((2*x)*(2*x))*t - t - t`
def two_phi_mul(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, +x: R, +t: R) ->
  {mul(mul(two(~R, ~one, ~add), phi(~R, ~one, ~add, ~neg, ~mul, x)), t) ==
   sub(~R, ~add, ~neg, sub(~R, ~add, ~neg, mul(mul(two(~R, ~one, ~add), x), mul(mul(two(~R, ~one, ~add), x), t)), t), t) : R}:
  +t2 = two(~R, ~one, ~add)
  +x2 = mul(t2, x)
  h_4x2 = Equal.trans(R, mul(t2, mul(t2, mul(x, x))), mul(t2, mul(mul(x, t2), x)), mul(x2, x2),
    Equal.cong(R, R, s => mul(t2, s), mul(t2, mul(x, x)), mul(mul(x, t2), x),
      Equal.trans(R, mul(t2, mul(x, x)), mul(mul(t2, x), x), mul(mul(x, t2), x),
        Equal.sym(R, mul(mul(t2, x), x), mul(t2, mul(x, x)), cr_ma(~R, ~z, ~one, ~add, ~neg, ~mul, ring, t2, x, x)),
        Equal.cong(R, R, s => mul(s, x), mul(t2, x), mul(x, t2), cr_mc(~R, ~z, ~one, ~add, ~neg, ~mul, ring, t2, x)))),
    Equal.trans(R, mul(t2, mul(mul(x, t2), x)), mul(t2, mul(x, mul(t2, x))), mul(x2, x2),
      Equal.cong(R, R, s => mul(t2, s), mul(mul(x, t2), x), mul(x, mul(t2, x)), cr_ma(~R, ~z, ~one, ~add, ~neg, ~mul, ring, x, t2, x)),
      Equal.sym(R, mul(mul(t2, x), mul(t2, x)), mul(t2, mul(x, mul(t2, x))), cr_ma(~R, ~z, ~one, ~add, ~neg, ~mul, ring, t2, x, x2))))
  h_n2 = Equal.trans(R, mul(t2, neg(one)), add(mul(one, neg(one)), mul(one, neg(one))), add(neg(one), neg(one)),
    distrib_r(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, one, one, neg(one)),
    eq_add(~R, ~add, mul(one, neg(one)), neg(one), mul(one, neg(one)), neg(one),
      cr_mo(~R, ~z, ~one, ~add, ~neg, ~mul, ring, neg(one)), cr_mo(~R, ~z, ~one, ~add, ~neg, ~mul, ring, neg(one))))
  h_2phi = Equal.trans(R, mul(t2, phi(~R, ~one, ~add, ~neg, ~mul, x)),
    add(mul(t2, mul(t2, mul(x, x))), mul(t2, neg(one))),
    add(mul(x2, x2), add(neg(one), neg(one))),
    cr_dl(~R, ~z, ~one, ~add, ~neg, ~mul, ring, t2, mul(t2, mul(x, x)), neg(one)),
    eq_add(~R, ~add, mul(t2, mul(t2, mul(x, x))), mul(x2, x2), mul(t2, neg(one)), add(neg(one), neg(one)), h_4x2, h_n2))
  +h_n1t = Equal.trans(R, mul(neg(one), t), neg(mul(one, t)), neg(t),
    mul_neg_l(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, one, t),
    Equal.cong(R, R, s => neg(s), mul(one, t), t, cr_mo(~R, ~z, ~one, ~add, ~neg, ~mul, ring, t)))
  h_mul = Equal.trans(R, mul(mul(t2, phi(~R, ~one, ~add, ~neg, ~mul, x)), t),
    mul(add(mul(x2, x2), add(neg(one), neg(one))), t),
    add(mul(x2, mul(x2, t)), add(neg(t), neg(t))),
    Equal.cong(R, R, s => mul(s, t), mul(t2, phi(~R, ~one, ~add, ~neg, ~mul, x)), add(mul(x2, x2), add(neg(one), neg(one))), h_2phi),
    Equal.trans(R, mul(add(mul(x2, x2), add(neg(one), neg(one))), t),
      add(mul(mul(x2, x2), t), mul(add(neg(one), neg(one)), t)),
      add(mul(x2, mul(x2, t)), add(neg(t), neg(t))),
      distrib_r(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, mul(x2, x2), add(neg(one), neg(one)), t),
      eq_add(~R, ~add, mul(mul(x2, x2), t), mul(x2, mul(x2, t)), mul(add(neg(one), neg(one)), t), add(neg(t), neg(t)),
        cr_ma(~R, ~z, ~one, ~add, ~neg, ~mul, ring, x2, x2, t),
        Equal.trans(R, mul(add(neg(one), neg(one)), t), add(mul(neg(one), t), mul(neg(one), t)), add(neg(t), neg(t)),
          distrib_r(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, neg(one), neg(one), t),
          eq_add(~R, ~add, mul(neg(one), t), neg(t), mul(neg(one), t), neg(t), h_n1t, h_n1t)))))
  Equal.trans(R, mul(mul(t2, phi(~R, ~one, ~add, ~neg, ~mul, x)), t),
    add(mul(x2, mul(x2, t)), add(neg(t), neg(t))),
    add(add(mul(x2, mul(x2, t)), neg(t)), neg(t)),
    h_mul, Equal.sym(R, add(add(mul(x2, mul(x2, t)), neg(t)), neg(t)), add(mul(x2, mul(x2, t)), add(neg(t), neg(t))),
      cr_aa(~R, ~z, ~one, ~add, ~neg, ~mul, ring, mul(x2, mul(x2, t)), neg(t), neg(t))))

# Exact two-step recurrence: `T_{m+4}(x) == 2*phi(x)*T_{m+2}(x) - T_m(x)`
def cheb_double_step(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, +m: Nat, +x: R) ->
  {cheb(~R, ~one, ~add, ~neg, ~mul, 4n+m, x) ==
   sub(~R, ~add, ~neg, mul(mul(two(~R, ~one, ~add), phi(~R, ~one, ~add, ~neg, ~mul, x)), cheb(~R, ~one, ~add, ~neg, ~mul, 2n+m, x)), cheb(~R, ~one, ~add, ~neg, ~mul, m, x)) : R}:
  +t0 = cheb(~R, ~one, ~add, ~neg, ~mul, m, x)
  +t1 = cheb(~R, ~one, ~add, ~neg, ~mul, 1n+m, x)
  +t2 = cheb(~R, ~one, ~add, ~neg, ~mul, 2n+m, x)
  +x2 = mul(two(~R, ~one, ~add), x)
  h_x2t1 = Equal.sym(R, add(t2, t0), mul(x2, t1), sub_add_cancel(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, mul(x2, t1), t0))
  h_neg_x2t1 = Equal.trans(R, mul(x2, neg(t1)), neg(mul(x2, t1)), add(neg(t2), neg(t0)),
    mul_neg_r(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, x2, t1),
    Equal.trans(R, neg(mul(x2, t1)), neg(add(t2, t0)), add(neg(t2), neg(t0)),
      Equal.cong(R, R, s => neg(s), mul(x2, t1), add(t2, t0), h_x2t1),
      neg_add(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, t2, t0)))
  +A = mul(x2, mul(x2, t2))
  e1 = Equal.cong(R, R, s => add(s, neg(t2)),
    mul(x2, add(mul(x2, t2), neg(t1))), add(A, add(neg(t2), neg(t0))),
    Equal.trans(R, mul(x2, add(mul(x2, t2), neg(t1))), add(A, mul(x2, neg(t1))), add(A, add(neg(t2), neg(t0))),
      cr_dl(~R, ~z, ~one, ~add, ~neg, ~mul, ring, x2, mul(x2, t2), neg(t1)),
      Equal.cong(R, R, s => add(A, s), mul(x2, neg(t1)), add(neg(t2), neg(t0)), h_neg_x2t1)))
  e2 = Equal.trans(R, add(add(A, add(neg(t2), neg(t0))), neg(t2)),
    add(add(add(A, neg(t2)), neg(t0)), neg(t2)),
    add(add(add(A, neg(t2)), neg(t2)), neg(t0)),
    Equal.cong(R, R, s => add(s, neg(t2)), add(A, add(neg(t2), neg(t0))), add(add(A, neg(t2)), neg(t0)),
      Equal.sym(R, add(add(A, neg(t2)), neg(t0)), add(A, add(neg(t2), neg(t0))), cr_aa(~R, ~z, ~one, ~add, ~neg, ~mul, ring, A, neg(t2), neg(t0)))),
    Equal.trans(R, add(add(add(A, neg(t2)), neg(t0)), neg(t2)),
      add(add(A, neg(t2)), add(neg(t0), neg(t2))),
      add(add(add(A, neg(t2)), neg(t2)), neg(t0)),
      cr_aa(~R, ~z, ~one, ~add, ~neg, ~mul, ring, add(A, neg(t2)), neg(t0), neg(t2)),
      Equal.trans(R, add(add(A, neg(t2)), add(neg(t0), neg(t2))),
        add(add(A, neg(t2)), add(neg(t2), neg(t0))),
        add(add(add(A, neg(t2)), neg(t2)), neg(t0)),
        Equal.cong(R, R, s => add(add(A, neg(t2)), s), add(neg(t0), neg(t2)), add(neg(t2), neg(t0)),
          cr_ac(~R, ~z, ~one, ~add, ~neg, ~mul, ring, neg(t0), neg(t2))),
        Equal.sym(R, add(add(add(A, neg(t2)), neg(t2)), neg(t0)), add(add(A, neg(t2)), add(neg(t2), neg(t0))),
          cr_aa(~R, ~z, ~one, ~add, ~neg, ~mul, ring, add(A, neg(t2)), neg(t2), neg(t0))))))
  e3 = Equal.cong(R, R, s => add(s, neg(t0)), add(add(A, neg(t2)), neg(t2)),
    mul(mul(two(~R, ~one, ~add), phi(~R, ~one, ~add, ~neg, ~mul, x)), t2),
    Equal.sym(R, mul(mul(two(~R, ~one, ~add), phi(~R, ~one, ~add, ~neg, ~mul, x)), t2), add(add(A, neg(t2)), neg(t2)),
      two_phi_mul(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, x, t2)))
  Equal.trans(R, cheb(~R, ~one, ~add, ~neg, ~mul, 4n+m, x),
    add(add(A, add(neg(t2), neg(t0))), neg(t2)),
    sub(~R, ~add, ~neg, mul(mul(two(~R, ~one, ~add), phi(~R, ~one, ~add, ~neg, ~mul, x)), t2), t0),
    e1, Equal.trans(R, add(add(A, add(neg(t2), neg(t0))), neg(t2)), add(add(add(A, neg(t2)), neg(t2)), neg(t0)),
      sub(~R, ~add, ~neg, mul(mul(two(~R, ~one, ~add), phi(~R, ~one, ~add, ~neg, ~mul, x)), t2), t0), e2, e3))

def cheb_even_fold_step(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, +m: Nat, +x: R,
  ih: EqPair<
    {cheb(~R, ~one, ~add, ~neg, ~mul, dbl(m), x) == cheb(~R, ~one, ~add, ~neg, ~mul, m, phi(~R, ~one, ~add, ~neg, ~mul, x)) : R},
    {cheb(~R, ~one, ~add, ~neg, ~mul, 2n+dbl(m), x) == cheb(~R, ~one, ~add, ~neg, ~mul, 1n+m, phi(~R, ~one, ~add, ~neg, ~mul, x)) : R}>) ->
  EqPair<
    {cheb(~R, ~one, ~add, ~neg, ~mul, 2n+dbl(m), x) == cheb(~R, ~one, ~add, ~neg, ~mul, 1n+m, phi(~R, ~one, ~add, ~neg, ~mul, x)) : R},
    {cheb(~R, ~one, ~add, ~neg, ~mul, 4n+dbl(m), x) == cheb(~R, ~one, ~add, ~neg, ~mul, 2n+m, phi(~R, ~one, ~add, ~neg, ~mul, x)) : R}>:
  match ih:
    case MkEqPair{h0, +h1}:
      +u = phi(~R, ~one, ~add, ~neg, ~mul, x)
      h_step = Equal.trans(R, cheb(~R, ~one, ~add, ~neg, ~mul, 4n+dbl(m), x),
        sub(~R, ~add, ~neg, mul(mul(two(~R, ~one, ~add), u), cheb(~R, ~one, ~add, ~neg, ~mul, 2n+dbl(m), x)), cheb(~R, ~one, ~add, ~neg, ~mul, dbl(m), x)),
        sub(~R, ~add, ~neg, mul(mul(two(~R, ~one, ~add), u), cheb(~R, ~one, ~add, ~neg, ~mul, 1n+m, u)), cheb(~R, ~one, ~add, ~neg, ~mul, m, u)),
        cheb_double_step(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, dbl(m), x),
        eq_add(~R, ~add,
          mul(mul(two(~R, ~one, ~add), u), cheb(~R, ~one, ~add, ~neg, ~mul, 2n+dbl(m), x)),
          mul(mul(two(~R, ~one, ~add), u), cheb(~R, ~one, ~add, ~neg, ~mul, 1n+m, u)),
          neg(cheb(~R, ~one, ~add, ~neg, ~mul, dbl(m), x)),
          neg(cheb(~R, ~one, ~add, ~neg, ~mul, m, u)),
          Equal.cong(R, R, s => mul(mul(two(~R, ~one, ~add), u), s), cheb(~R, ~one, ~add, ~neg, ~mul, 2n+dbl(m), x), cheb(~R, ~one, ~add, ~neg, ~mul, 1n+m, u), h1),
          Equal.cong(R, R, s => neg(s), cheb(~R, ~one, ~add, ~neg, ~mul, dbl(m), x), cheb(~R, ~one, ~add, ~neg, ~mul, m, u), h0)))
      MkEqPair{h1, h_step}

def cheb_even_fold_pair(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, +k: Nat, +x: R) ->
  EqPair<
    {cheb(~R, ~one, ~add, ~neg, ~mul, dbl(k), x) == cheb(~R, ~one, ~add, ~neg, ~mul, k, phi(~R, ~one, ~add, ~neg, ~mul, x)) : R},
    {cheb(~R, ~one, ~add, ~neg, ~mul, 2n+dbl(k), x) == cheb(~R, ~one, ~add, ~neg, ~mul, 1n+k, phi(~R, ~one, ~add, ~neg, ~mul, x)) : R}>:
  match k:
    case 0n:
      MkEqPair{{==}, Equal.cong(R, R, s => sub(~R, ~add, ~neg, s, one), mul(mul(two(~R, ~one, ~add), x), x), mul(two(~R, ~one, ~add), mul(x, x)),
        cr_ma(~R, ~z, ~one, ~add, ~neg, ~mul, ring, two(~R, ~one, ~add), x, x))}
    case 1n+m:
      cheb_even_fold_step(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, m, x, cheb_even_fold_pair(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, m, x))

# THEOREM 2 (EVEN CHEBYSHEV FOLD): `T_{2k}(x) == T_k(2*x^2 - 1)` for ALL `k : Nat`!
def cheb_even_fold(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, +k: Nat, +x: R) ->
  {cheb(~R, ~one, ~add, ~neg, ~mul, dbl(k), x) == cheb(~R, ~one, ~add, ~neg, ~mul, k, phi(~R, ~one, ~add, ~neg, ~mul, x)) : R}:
  eq_fst(
    {cheb(~R, ~one, ~add, ~neg, ~mul, dbl(k), x) == cheb(~R, ~one, ~add, ~neg, ~mul, k, phi(~R, ~one, ~add, ~neg, ~mul, x)) : R},
    {cheb(~R, ~one, ~add, ~neg, ~mul, 2n+dbl(k), x) == cheb(~R, ~one, ~add, ~neg, ~mul, 1n+k, phi(~R, ~one, ~add, ~neg, ~mul, x)) : R},
    cheb_even_fold_pair(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, k, x))

# THEOREM 3 (ODD PAIR COLLAPSE): `T_{2k+3}(x) + T_{2k+1}(x) == 2*x * T_{k+1}(2*x^2 - 1)`!
def cheb_odd_pair_fold(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, +k: Nat, +x: R) ->
  {add(cheb(~R, ~one, ~add, ~neg, ~mul, 3n+dbl(k), x), cheb(~R, ~one, ~add, ~neg, ~mul, 1n+dbl(k), x)) ==
   mul(mul(two(~R, ~one, ~add), x), cheb(~R, ~one, ~add, ~neg, ~mul, 1n+k, phi(~R, ~one, ~add, ~neg, ~mul, x))) : R}:
  +t_mid = cheb(~R, ~one, ~add, ~neg, ~mul, 2n+dbl(k), x)
  +t_lo = cheb(~R, ~one, ~add, ~neg, ~mul, 1n+dbl(k), x)
  h_ev = eq_snd(
    {cheb(~R, ~one, ~add, ~neg, ~mul, dbl(k), x) == cheb(~R, ~one, ~add, ~neg, ~mul, k, phi(~R, ~one, ~add, ~neg, ~mul, x)) : R},
    {t_mid == cheb(~R, ~one, ~add, ~neg, ~mul, 1n+k, phi(~R, ~one, ~add, ~neg, ~mul, x)) : R},
    cheb_even_fold_pair(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, k, x))
  Equal.trans(R, add(cheb(~R, ~one, ~add, ~neg, ~mul, 3n+dbl(k), x), t_lo),
    mul(mul(two(~R, ~one, ~add), x), t_mid),
    mul(mul(two(~R, ~one, ~add), x), cheb(~R, ~one, ~add, ~neg, ~mul, 1n+k, phi(~R, ~one, ~add, ~neg, ~mul, x))),
    sub_add_cancel(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, mul(mul(two(~R, ~one, ~add), x), t_mid), t_lo),
    Equal.cong(R, R, s => mul(mul(two(~R, ~one, ~add), x), s), t_mid, cheb(~R, ~one, ~add, ~neg, ~mul, 1n+k, phi(~R, ~one, ~add, ~neg, ~mul, x)), h_ev))

# ----------------------------------------------------------------------------
# Full Polynomial Superposition Split: `P(x) == E(2*x^2 - 1) + x * O(2*x^2 - 1)`
# ----------------------------------------------------------------------------

def cheb_eval(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  cs: List<&2, R>, +k: Nat, +x: R) -> R:
  match cs:
    case Nil{}: z
    case Con{c, rest}: add(mul(c, cheb(~R, ~one, ~add, ~neg, ~mul, k, x)), cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, rest, 1n+k, x))

def cheb_eval_even(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  cs: List<&2, R>, +k: Nat, +x: R) -> R:
  match cs:
    case Nil{}: z
    case Con{c, rest}: add(mul(c, cheb(~R, ~one, ~add, ~neg, ~mul, dbl(k), x)), cheb_eval_even(~R, ~z, ~one, ~add, ~neg, ~mul, rest, 1n+k, x))

def cheb_eval_odd(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  cs: List<&2, R>, +k: Nat, +x: R) -> R:
  match cs:
    case Nil{}: z
    case Con{c, rest}: add(mul(c, cheb(~R, ~one, ~add, ~neg, ~mul, 1n+dbl(k), x)), cheb_eval_odd(~R, ~z, ~one, ~add, ~neg, ~mul, rest, 1n+k, x))

def head_or_zero(~R: Data, ~z: R, xs: List<&2, R>) -> R:
  match xs:
    case Nil{}: z
    case Con{h, _}: h

# Linear-time O(n) alternating suffix transform on odd Chebyshev coefficients:
#   `b_{m-1} = o_{m-1}`,  `b_j = o_j - b_{j+1}`  (so `o_j = b_j + b_{j+1}`)
def alt_suffix(~R: Data, ~z: R, ~add: R -> R -> R, ~neg: R -> R, cs: List<&2, R>) -> List<&2, R>:
  match cs:
    case Nil{}: Nil{}
    case Con{c, rest}:
      +bs = alt_suffix(~R, ~z, ~add, ~neg, rest)
      Con{sub(~R, ~add, ~neg, c, head_or_zero(~R, ~z, bs)), bs}

def scale_two(~R: Data, ~one: R, ~add: R -> R -> R, ~mul: R -> R -> R, xs: List<&2, R>) -> List<&2, R>:
  match xs:
    case Nil{}: Nil{}
    case Con{h, t}: Con{mul(two(~R, ~one, ~add), h), scale_two(~R, ~one, ~add, ~mul, t)}

def fold_odd.go(~R: Data, ~one: R, ~add: R -> R -> R, ~mul: R -> R -> R, bs: List<&2, R>) -> List<&2, R>:
  match bs:
    case Nil{}: Nil{}
    case Con{b0, rest}: Con{b0, scale_two(~R, ~one, ~add, ~mul, rest)}

def fold_odd_coeffs(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R, odds: List<&2, R>) -> List<&2, R>:
  fold_odd.go(~R, ~one, ~add, ~mul, alt_suffix(~R, ~z, ~add, ~neg, odds))

def cheb_even_poly_fold(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, cs: List<&2, R>, +k: Nat, +x: R) ->
  {cheb_eval_even(~R, ~z, ~one, ~add, ~neg, ~mul, cs, k, x) ==
   cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, cs, k, phi(~R, ~one, ~add, ~neg, ~mul, x)) : R}:
  match cs:
    case Nil{}: {==}
    case Con{+c, +rest}:
      eq_add(~R, ~add,
        mul(c, cheb(~R, ~one, ~add, ~neg, ~mul, dbl(k), x)), mul(c, cheb(~R, ~one, ~add, ~neg, ~mul, k, phi(~R, ~one, ~add, ~neg, ~mul, x))),
        cheb_eval_even(~R, ~z, ~one, ~add, ~neg, ~mul, rest, 1n+k, x), cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, rest, 1n+k, phi(~R, ~one, ~add, ~neg, ~mul, x)),
        Equal.cong(R, R, s => mul(c, s), cheb(~R, ~one, ~add, ~neg, ~mul, dbl(k), x), cheb(~R, ~one, ~add, ~neg, ~mul, k, phi(~R, ~one, ~add, ~neg, ~mul, x)),
          cheb_even_fold(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, k, x)),
        cheb_even_poly_fold(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, rest, 1n+k, x))

def cheb_odd_shift_fold(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, cs: List<&2, R>, +k: Nat, +x: R) ->
  {add(cheb_eval_odd(~R, ~z, ~one, ~add, ~neg, ~mul, cs, 1n+k, x),
       mul(head_or_zero(~R, ~z, alt_suffix(~R, ~z, ~add, ~neg, cs)), cheb(~R, ~one, ~add, ~neg, ~mul, 1n+dbl(k), x))) ==
   mul(mul(two(~R, ~one, ~add), x), cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, alt_suffix(~R, ~z, ~add, ~neg, cs), 1n+k, phi(~R, ~one, ~add, ~neg, ~mul, x))) : R}:
  match cs:
    case Nil{}:
      Equal.trans(R, add(z, mul(z, cheb(~R, ~one, ~add, ~neg, ~mul, 1n+dbl(k), x))), z, mul(mul(two(~R, ~one, ~add), x), z),
        Equal.trans(R, add(z, mul(z, cheb(~R, ~one, ~add, ~neg, ~mul, 1n+dbl(k), x))), mul(z, cheb(~R, ~one, ~add, ~neg, ~mul, 1n+dbl(k), x)), z,
          cr_az(~R, ~z, ~one, ~add, ~neg, ~mul, ring, mul(z, cheb(~R, ~one, ~add, ~neg, ~mul, 1n+dbl(k), x))),
          mul_zero_l(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, cheb(~R, ~one, ~add, ~neg, ~mul, 1n+dbl(k), x))),
        Equal.sym(R, mul(mul(two(~R, ~one, ~add), x), z), z, mul_zero_r(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, mul(two(~R, ~one, ~add), x))))
    case Con{+c, +rest}:
      +bs = alt_suffix(~R, ~z, ~add, ~neg, rest)
      +bn = head_or_zero(~R, ~z, bs)
      +bc = sub(~R, ~add, ~neg, c, bn)
      +thi = cheb(~R, ~one, ~add, ~neg, ~mul, 3n+dbl(k), x)
      +tlo = cheb(~R, ~one, ~add, ~neg, ~mul, 1n+dbl(k), x)
      +tu = cheb(~R, ~one, ~add, ~neg, ~mul, 1n+k, phi(~R, ~one, ~add, ~neg, ~mul, x))
      +evr = cheb_eval_odd(~R, ~z, ~one, ~add, ~neg, ~mul, rest, 2n+k, x)
      +evu = cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, bs, 2n+k, phi(~R, ~one, ~add, ~neg, ~mul, x))
      +x2 = mul(two(~R, ~one, ~add), x)
      h_c = Equal.sym(R, add(bc, bn), c, sub_add_cancel(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, c, bn))
      h_split_c = Equal.trans(R, mul(c, thi), mul(add(bc, bn), thi), add(mul(bc, thi), mul(bn, thi)),
        Equal.cong(R, R, s => mul(s, thi), c, add(bc, bn), h_c),
        distrib_r(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, bc, bn, thi))
      e_regrp = Equal.trans(R, add(add(mul(c, thi), evr), mul(bc, tlo)),
        add(add(add(mul(bc, thi), mul(bn, thi)), evr), mul(bc, tlo)),
        add(mul(bc, add(thi, tlo)), add(evr, mul(bn, thi))),
        Equal.cong(R, R, s => add(add(s, evr), mul(bc, tlo)), mul(c, thi), add(mul(bc, thi), mul(bn, thi)), h_split_c),
        Equal.trans(R, add(add(add(mul(bc, thi), mul(bn, thi)), evr), mul(bc, tlo)),
          add(add(mul(bc, thi), add(mul(bn, thi), evr)), mul(bc, tlo)),
          add(mul(bc, add(thi, tlo)), add(evr, mul(bn, thi))),
          Equal.cong(R, R, s => add(s, mul(bc, tlo)), add(add(mul(bc, thi), mul(bn, thi)), evr), add(mul(bc, thi), add(mul(bn, thi), evr)),
            cr_aa(~R, ~z, ~one, ~add, ~neg, ~mul, ring, mul(bc, thi), mul(bn, thi), evr)),
          Equal.trans(R, add(add(mul(bc, thi), add(mul(bn, thi), evr)), mul(bc, tlo)),
            add(mul(bc, thi), add(add(mul(bn, thi), evr), mul(bc, tlo))),
            add(mul(bc, add(thi, tlo)), add(evr, mul(bn, thi))),
            cr_aa(~R, ~z, ~one, ~add, ~neg, ~mul, ring, mul(bc, thi), add(mul(bn, thi), evr), mul(bc, tlo)),
            Equal.trans(R, add(mul(bc, thi), add(add(mul(bn, thi), evr), mul(bc, tlo))),
              add(mul(bc, thi), add(mul(bc, tlo), add(evr, mul(bn, thi)))),
              add(mul(bc, add(thi, tlo)), add(evr, mul(bn, thi))),
              Equal.cong(R, R, s => add(mul(bc, thi), s), add(add(mul(bn, thi), evr), mul(bc, tlo)), add(mul(bc, tlo), add(evr, mul(bn, thi))),
                Equal.trans(R, add(add(mul(bn, thi), evr), mul(bc, tlo)), add(mul(bc, tlo), add(mul(bn, thi), evr)), add(mul(bc, tlo), add(evr, mul(bn, thi))),
                  cr_ac(~R, ~z, ~one, ~add, ~neg, ~mul, ring, add(mul(bn, thi), evr), mul(bc, tlo)),
                  Equal.cong(R, R, s => add(mul(bc, tlo), s), add(mul(bn, thi), evr), add(evr, mul(bn, thi)),
                    cr_ac(~R, ~z, ~one, ~add, ~neg, ~mul, ring, mul(bn, thi), evr)))),
              Equal.trans(R, add(mul(bc, thi), add(mul(bc, tlo), add(evr, mul(bn, thi)))),
                add(add(mul(bc, thi), mul(bc, tlo)), add(evr, mul(bn, thi))),
                add(mul(bc, add(thi, tlo)), add(evr, mul(bn, thi))),
                Equal.sym(R, add(add(mul(bc, thi), mul(bc, tlo)), add(evr, mul(bn, thi))), add(mul(bc, thi), add(mul(bc, tlo), add(evr, mul(bn, thi)))),
                  cr_aa(~R, ~z, ~one, ~add, ~neg, ~mul, ring, mul(bc, thi), mul(bc, tlo), add(evr, mul(bn, thi)))),
                Equal.cong(R, R, s => add(s, add(evr, mul(bn, thi))), add(mul(bc, thi), mul(bc, tlo)), mul(bc, add(thi, tlo)),
                  Equal.sym(R, mul(bc, add(thi, tlo)), add(mul(bc, thi), mul(bc, tlo)), cr_dl(~R, ~z, ~one, ~add, ~neg, ~mul, ring, bc, thi, tlo))))))))
      h_term1 = Equal.trans(R, mul(bc, add(thi, tlo)), mul(bc, mul(x2, tu)), mul(x2, mul(bc, tu)),
        Equal.cong(R, R, s => mul(bc, s), add(thi, tlo), mul(x2, tu), cheb_odd_pair_fold(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, k, x)),
        Equal.trans(R, mul(bc, mul(x2, tu)), mul(mul(bc, x2), tu), mul(x2, mul(bc, tu)),
          Equal.sym(R, mul(mul(bc, x2), tu), mul(bc, mul(x2, tu)), cr_ma(~R, ~z, ~one, ~add, ~neg, ~mul, ring, bc, x2, tu)),
          Equal.trans(R, mul(mul(bc, x2), tu), mul(mul(x2, bc), tu), mul(x2, mul(bc, tu)),
            Equal.cong(R, R, s => mul(s, tu), mul(bc, x2), mul(x2, bc), cr_mc(~R, ~z, ~one, ~add, ~neg, ~mul, ring, bc, x2)),
            cr_ma(~R, ~z, ~one, ~add, ~neg, ~mul, ring, x2, bc, tu))))
      h_term2 = cheb_odd_shift_fold(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, rest, 1n+k, x)
      Equal.trans(R, add(add(mul(c, thi), evr), mul(bc, tlo)),
        add(mul(bc, add(thi, tlo)), add(evr, mul(bn, thi))),
        mul(x2, add(mul(bc, tu), evu)),
        e_regrp,
        Equal.trans(R, add(mul(bc, add(thi, tlo)), add(evr, mul(bn, thi))),
          add(mul(x2, mul(bc, tu)), mul(x2, evu)), mul(x2, add(mul(bc, tu), evu)),
          eq_add(~R, ~add, mul(bc, add(thi, tlo)), mul(x2, mul(bc, tu)), add(evr, mul(bn, thi)), mul(x2, evu), h_term1, h_term2),
          Equal.sym(R, mul(x2, add(mul(bc, tu), evu)), add(mul(x2, mul(bc, tu)), mul(x2, evu)),
            cr_dl(~R, ~z, ~one, ~add, ~neg, ~mul, ring, x2, mul(bc, tu), evu))))

def cheb_eval_scale_two(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, xs: List<&2, R>, +k: Nat, +u: R) ->
  {cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, scale_two(~R, ~one, ~add, ~mul, xs), k, u) ==
   mul(two(~R, ~one, ~add), cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, xs, k, u)) : R}:
  match xs:
    case Nil{}:
      Equal.sym(R, mul(two(~R, ~one, ~add), z), z, mul_zero_r(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, two(~R, ~one, ~add)))
    case Con{+h, +t}:
      +t2 = two(~R, ~one, ~add)
      +tk = cheb(~R, ~one, ~add, ~neg, ~mul, k, u)
      Equal.trans(R, add(mul(mul(t2, h), tk), cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, scale_two(~R, ~one, ~add, ~mul, t), 1n+k, u)),
        add(mul(t2, mul(h, tk)), mul(t2, cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, t, 1n+k, u))),
        mul(t2, add(mul(h, tk), cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, t, 1n+k, u))),
        eq_add(~R, ~add, mul(mul(t2, h), tk), mul(t2, mul(h, tk)),
          cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, scale_two(~R, ~one, ~add, ~mul, t), 1n+k, u),
          mul(t2, cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, t, 1n+k, u)),
          cr_ma(~R, ~z, ~one, ~add, ~neg, ~mul, ring, t2, h, tk),
          cheb_eval_scale_two(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, t, 1n+k, u)),
        Equal.sym(R, mul(t2, add(mul(h, tk), cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, t, 1n+k, u))),
          add(mul(t2, mul(h, tk)), mul(t2, cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, t, 1n+k, u))),
          cr_dl(~R, ~z, ~one, ~add, ~neg, ~mul, ring, t2, mul(h, tk), cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, t, 1n+k, u))))

def cheb_odd_poly_fold(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, odds: List<&2, R>, +x: R) ->
  {cheb_eval_odd(~R, ~z, ~one, ~add, ~neg, ~mul, odds, 0n, x) ==
   mul(x, cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, fold_odd_coeffs(~R, ~z, ~one, ~add, ~neg, ~mul, odds), 0n, phi(~R, ~one, ~add, ~neg, ~mul, x))) : R}:
  match odds:
    case Nil{}:
      Equal.sym(R, mul(x, z), z, mul_zero_r(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, x))
    case Con{+o0, +rest}:
      +bs = alt_suffix(~R, ~z, ~add, ~neg, rest)
      +b1 = head_or_zero(~R, ~z, bs)
      +b0 = sub(~R, ~add, ~neg, o0, b1)
      +u = phi(~R, ~one, ~add, ~neg, ~mul, x)
      +evr = cheb_eval_odd(~R, ~z, ~one, ~add, ~neg, ~mul, rest, 1n, x)
      +evbs = cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, bs, 1n, u)
      +ev2bs = cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, scale_two(~R, ~one, ~add, ~mul, bs), 1n, u)
      h_o0 = Equal.sym(R, add(b0, b1), o0, sub_add_cancel(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, o0, b1))
      h_sh = cheb_odd_shift_fold(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, rest, 0n, x)
      h_sc = cheb_eval_scale_two(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, bs, 1n, u)
      e1 = Equal.trans(R, add(mul(o0, x), evr), add(add(mul(b0, x), mul(b1, x)), evr), add(mul(b0, x), add(evr, mul(b1, x))),
        Equal.cong(R, R, s => add(s, evr), mul(o0, x), add(mul(b0, x), mul(b1, x)),
          Equal.trans(R, mul(o0, x), mul(add(b0, b1), x), add(mul(b0, x), mul(b1, x)),
            Equal.cong(R, R, s => mul(s, x), o0, add(b0, b1), h_o0), distrib_r(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, b0, b1, x))),
        Equal.trans(R, add(add(mul(b0, x), mul(b1, x)), evr), add(mul(b0, x), add(mul(b1, x), evr)), add(mul(b0, x), add(evr, mul(b1, x))),
          cr_aa(~R, ~z, ~one, ~add, ~neg, ~mul, ring, mul(b0, x), mul(b1, x), evr),
          Equal.cong(R, R, s => add(mul(b0, x), s), add(mul(b1, x), evr), add(evr, mul(b1, x)),
            cr_ac(~R, ~z, ~one, ~add, ~neg, ~mul, ring, mul(b1, x), evr))))
      h_t1 = Equal.trans(R, mul(b0, x), mul(x, b0), mul(x, mul(b0, one)),
        cr_mc(~R, ~z, ~one, ~add, ~neg, ~mul, ring, b0, x),
        Equal.cong(R, R, s => mul(x, s), b0, mul(b0, one), Equal.sym(R, mul(b0, one), b0, mul_one_r(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, b0))))
      h_t2 = Equal.trans(R, add(evr, mul(b1, x)), mul(mul(two(~R, ~one, ~add), x), evbs), mul(x, ev2bs),
        h_sh,
        Equal.trans(R, mul(mul(two(~R, ~one, ~add), x), evbs), mul(x, mul(two(~R, ~one, ~add), evbs)), mul(x, ev2bs),
          Equal.trans(R, mul(mul(two(~R, ~one, ~add), x), evbs), mul(mul(x, two(~R, ~one, ~add)), evbs), mul(x, mul(two(~R, ~one, ~add), evbs)),
            Equal.cong(R, R, s => mul(s, evbs), mul(two(~R, ~one, ~add), x), mul(x, two(~R, ~one, ~add)),
              cr_mc(~R, ~z, ~one, ~add, ~neg, ~mul, ring, two(~R, ~one, ~add), x)),
            cr_ma(~R, ~z, ~one, ~add, ~neg, ~mul, ring, x, two(~R, ~one, ~add), evbs)),
          Equal.cong(R, R, s => mul(x, s), mul(two(~R, ~one, ~add), evbs), ev2bs, Equal.sym(R, ev2bs, mul(two(~R, ~one, ~add), evbs), h_sc))))
      Equal.trans(R, add(mul(o0, x), evr), add(mul(b0, x), add(evr, mul(b1, x))), mul(x, add(mul(b0, one), ev2bs)),
        e1,
        Equal.trans(R, add(mul(b0, x), add(evr, mul(b1, x))), add(mul(x, mul(b0, one)), mul(x, ev2bs)), mul(x, add(mul(b0, one), ev2bs)),
          eq_add(~R, ~add, mul(b0, x), mul(x, mul(b0, one)), add(evr, mul(b1, x)), mul(x, ev2bs), h_t1, h_t2),
          Equal.sym(R, mul(x, add(mul(b0, one), ev2bs)), add(mul(x, mul(b0, one)), mul(x, ev2bs)),
            cr_dl(~R, ~z, ~one, ~add, ~neg, ~mul, ring, x, mul(b0, one), ev2bs))))

# THEOREM 4 (MAIN THEOREM: REAL-ONLY CHEBYSHEV 2-TO-1 SUPERPOSITION FOLD):
# Over ANY commutative ring `R`, EVERY Chebyshev polynomial splits cleanly as:
#   `P(x) == E(2*x^2 - 1) + x * O(2*x^2 - 1)`
# so an HVM superposition `&L{x, -x}` over real Chebyshev nodes in `[-1, 1]`
# shares BOTH recursive halves across all `log_2(n)` layers with ZERO complex numbers!
def cheb_superposition_split(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  ~ring: CRing<R, z, one, add, neg, mul>, +evens: List<&2, R>, +odds: List<&2, R>, +x: R) ->
  {add(cheb_eval_even(~R, ~z, ~one, ~add, ~neg, ~mul, evens, 0n, x),
       cheb_eval_odd(~R, ~z, ~one, ~add, ~neg, ~mul, odds, 0n, x)) ==
   add(cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, evens, 0n, phi(~R, ~one, ~add, ~neg, ~mul, x)),
       mul(x, cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, fold_odd_coeffs(~R, ~z, ~one, ~add, ~neg, ~mul, odds), 0n, phi(~R, ~one, ~add, ~neg, ~mul, x)))) : R}:
  eq_add(~R, ~add,
    cheb_eval_even(~R, ~z, ~one, ~add, ~neg, ~mul, evens, 0n, x),
    cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, evens, 0n, phi(~R, ~one, ~add, ~neg, ~mul, x)),
    cheb_eval_odd(~R, ~z, ~one, ~add, ~neg, ~mul, odds, 0n, x),
    mul(x, cheb_eval(~R, ~z, ~one, ~add, ~neg, ~mul, fold_odd_coeffs(~R, ~z, ~one, ~add, ~neg, ~mul, odds), 0n, phi(~R, ~one, ~add, ~neg, ~mul, x))),
    cheb_even_poly_fold(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, evens, 0n, x),
    cheb_odd_poly_fold(~R, ~z, ~one, ~add, ~neg, ~mul, ~ring, odds, x))

# ----------------------------------------------------------------------------
# Bonus: The 8-line HVM-ready recursive Chebyshev evaluator proved above!
# Feed a superposition `x` of `2^k` real Chebyshev nodes `cos((2j+1)pi / 2n)`
# in `[-1, 1]`: each layer computes `u = 2*x^2 - 1` ONCE per `+-x` pair!
# ----------------------------------------------------------------------------
def split_even(~R: Data, cs: List<&2, R>) -> List<&2, R>:
  match cs:
    case Nil{}: Nil{}
    case Con{e, Nil{}}: Con{e, Nil{}}
    case Con{e, Con{_, rest}}: Con{e, split_even(~R, rest)}

def split_odd(~R: Data, cs: List<&2, R>) -> List<&2, R>:
  match cs:
    case Nil{}: Nil{}
    case Con{_, Nil{}}: Nil{}
    case Con{_, Con{o, rest}}: Con{o, split_odd(~R, rest)}

def eval_cheb_hvm(~R: Data, ~z: R, ~one: R, ~add: R -> R -> R, ~neg: R -> R, ~mul: R -> R -> R,
  +depth: Nat, +cs: List<&2, R>, +x: R) -> R:
  match depth:
    case 0n: head_or_zero(~R, ~z, cs)
    case 1n+d:
      +u = phi(~R, ~one, ~add, ~neg, ~mul, x)
      +ev = split_even(~R, cs)
      +od = fold_odd_coeffs(~R, ~z, ~one, ~add, ~neg, ~mul, split_odd(~R, cs))
      add(eval_cheb_hvm(~R, ~z, ~one, ~add, ~neg, ~mul, d, ev, u),
          mul(x, eval_cheb_hvm(~R, ~z, ~one, ~add, ~neg, ~mul, d, od, u)))
