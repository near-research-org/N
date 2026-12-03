import Base
import ../kernel/rationals.bend as B
import ../kernel/polynomials.bend as R
import ../kernel/naturals.bend as N
import ../kernel/scales.bend as Sc

# ============================================================================
# Theory of N (`ToN`) - Category Island: Hurwitz Quaternion Hecke Algebra,
# Universal Quotient Commutativity, Exact X^{5,3} LPS Ramanujan Universe &
# Pure-Rational Ramanujan-to-Continuum-Gap Bridge (`stdlib/ramanujan.bend`)
#
# 100% pure constructive Bend 2: ZERO axioms, ZERO Classical, ZERO `?TODO`,
# ZERO `@unsafe`, mandatory termination.
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Constants, `B.Z -> B.Q` Homomorphism, Zero-Product Law & Generic Sorting
# ----------------------------------------------------------------------------

def z0() -> B.Z: B.Z.zero()
def z1() -> B.Z: B.Z.one()
def z2() -> B.Z: B.Z.of_pos(B.Pos.two())
def z3() -> B.Z: B.Z.of_pos(B.Pos.three())
def z4() -> B.Z: B.Z.of_pos(B.Pos.four())
def z5() -> B.Z: B.Z.of_pos(B.Pos.five())
def z6() -> B.Z: B.Z.of_pos(B.Pos.six())
def z7() -> B.Z: B.Z.of_pos(B.Pos.seven())
def z8() -> B.Z: B.Z.of_pos(B.Pos.eight())
def z13() -> B.Z: B.Z.of_pos(B.Pos.of_nat_succ(12n))
def z25() -> B.Z: B.Z.of_pos(B.Pos.of_nat_succ(24n))
def z36() -> B.Z: B.Z.of_pos(B.Pos.of_nat_succ(35n))
def z65() -> B.Z: B.Z.of_pos(B.Pos.of_nat_succ(64n))

def q6() -> B.Q: B.Q.of_pos(B.Pos.six())
def q12() -> B.Q: B.Q.of_pos(B.Pos.twelve())
def q36() -> B.Q: B.Q.of_pos(B.Pos.of_nat_succ(35n))
def qNineHalves() -> B.Q: B.Q{B.Z.of_pos(B.Pos.nine()), B.Pos.two()}
def qQuarter() -> B.Q: B.Q{B.Z.one(), B.Pos.four()}
def qTwoThirds() -> B.Q: B.Q{B.Z.of_pos(B.Pos.two()), B.Pos.three()}
def pq6() -> B.PosQ: B.PosQ.of_pos(B.Pos.six())

type DPair<-A: Data, -B: Data> is Data:
  DPair{fst: A, snd: B}

def q_eq_cong(~A: Data, ~E: Data, ~f: @+e: E -> @+x: A -> B.Q, +e: E, +a: A, +b: A, h: {a == b : A}) -> B.Q.eq(f(e, a), f(e, b)):
  %h : B.Q.eq(f(e, a), f(e, _))
  B.Q.eq_refl(f(e, a))

def z_mul_pos_one(+x: B.Z) -> {B.Z.mul_pos(B.P1{}, x) == x : B.Z}:
  match x:
    case B.Z{xp, xn}:
      B.Z.mk_cong(B.BNat.mul(xp, B.BP{B.P1{}}), xp, B.BNat.mul(xn, B.BP{B.P1{}}), xn,
        B.BNat.mul_one_r(xp), B.BNat.mul_one_r(xn))

def z_eq_of_q_of_z_eq(+x: B.Z, +y: B.Z, h: B.Q.eq(B.Q.of_z(x), B.Q.of_z(y))) -> B.Z.eq(x, y):
  B.Z.eq_rw(B.Z.mul_pos(B.P1{}, x), x, B.Z.mul_pos(B.P1{}, y), y, z_mul_pos_one(x), z_mul_pos_one(y), h)

def q_of_z_eq_of_z_eq(+x: B.Z, +y: B.Z, h: B.Z.eq(x, y)) -> B.Q.eq(B.Q.of_z(x), B.Q.of_z(y)):
  B.Z.eq_rw(x, B.Z.mul_pos(B.P1{}, x), y, B.Z.mul_pos(B.P1{}, y),
    Equal.sym(B.Z, B.Z.mul_pos(B.P1{}, x), x, z_mul_pos_one(x)),
    Equal.sym(B.Z, B.Z.mul_pos(B.P1{}, y), y, z_mul_pos_one(y)), h)

def q_of_z_norm(+x: B.Z) -> B.Q.eq(B.Q.of_z(B.Z.norm(x)), B.Q.of_z(x)):
  q_of_z_eq_of_z_eq(B.Z.norm(x), x, B.Z.norm_eq(x))

def q_of_z_add(+x: B.Z, +y: B.Z) -> B.Q.eq(B.Q.of_z(B.Z.add(x, y)), B.Q.add(B.Q.of_z(x), B.Q.of_z(y))):
  +ez = Equal.trans(B.Z, B.Z.add(x, y), B.Z.add(B.Z.mul_pos(B.P1{}, x), y),
    B.Z.add(B.Z.mul_pos(B.P1{}, x), B.Z.mul_pos(B.P1{}, y)),
    Equal.cong(B.Z, B.Z, t => B.Z.add(t, y), x, B.Z.mul_pos(B.P1{}, x), Equal.sym(B.Z, B.Z.mul_pos(B.P1{}, x), x, z_mul_pos_one(x))),
    Equal.cong(B.Z, B.Z, t => B.Z.add(B.Z.mul_pos(B.P1{}, x), t), y, B.Z.mul_pos(B.P1{}, y), Equal.sym(B.Z, B.Z.mul_pos(B.P1{}, y), y, z_mul_pos_one(y))))
  q_of_z_eq_of_z_eq(B.Z.add(x, y), B.Z.add(B.Z.mul_pos(B.P1{}, x), B.Z.mul_pos(B.P1{}, y)),
    B.Eq.subst(B.Z, t => B.Z.eq(B.Z.add(x, y), t), B.Z.add(x, y), B.Z.add(B.Z.mul_pos(B.P1{}, x), B.Z.mul_pos(B.P1{}, y)), ez, B.Z.eq_refl(B.Z.add(x, y))))

def q_of_z_sub(+x: B.Z, +y: B.Z) -> B.Q.eq(B.Q.of_z(B.Z.sub(x, y)), B.Q.sub(B.Q.of_z(x), B.Q.of_z(y))):
  q_of_z_add(x, B.Z.neg(y))

def q_of_z_add_c(+a: B.Z, +b: B.Z, +qa: B.Q, +qb: B.Q, ha: B.Q.eq(B.Q.of_z(a), qa), hb: B.Q.eq(B.Q.of_z(b), qb)) ->
  B.Q.eq(B.Q.of_z(B.Z.add(a, b)), B.Q.add(qa, qb)):
  B.Q.eq_trans(B.Q.of_z(B.Z.add(a, b)), B.Q.add(B.Q.of_z(a), B.Q.of_z(b)), B.Q.add(qa, qb),
    q_of_z_add(a, b), B.Q.add_congr(B.Q.of_z(a), qa, B.Q.of_z(b), qb, ha, hb))

def q_of_z_sub_c(+a: B.Z, +b: B.Z, +qa: B.Q, +qb: B.Q, ha: B.Q.eq(B.Q.of_z(a), qa), hb: B.Q.eq(B.Q.of_z(b), qb)) ->
  B.Q.eq(B.Q.of_z(B.Z.sub(a, b)), B.Q.sub(qa, qb)):
  B.Q.eq_trans(B.Q.of_z(B.Z.sub(a, b)), B.Q.sub(B.Q.of_z(a), B.Q.of_z(b)), B.Q.sub(qa, qb),
    q_of_z_sub(a, b), B.Q.sub_congr(B.Q.of_z(a), qa, B.Q.of_z(b), qb, ha, hb))

def q_of_z_norm_c(+a: B.Z, +qa: B.Q, h: B.Q.eq(B.Q.of_z(a), qa)) -> B.Q.eq(B.Q.of_z(B.Z.norm(a)), qa):
  B.Q.eq_trans(B.Q.of_z(B.Z.norm(a)), B.Q.of_z(a), qa, q_of_z_norm(a), h)

def q_mul_eq_zero.go(+a: B.Q, +b: B.Q, h: B.Q.eq(B.Q.mul(a, b), B.Q.zero()),
  t: B.POr<&2, &2, B.Q.lt(a, B.Q.zero()), B.POr<&2, &2, B.Q.eq(a, B.Q.zero()), B.Q.lt(B.Q.zero(), a)>>) ->
  B.POr<&2, &2, B.Q.eq(a, B.Q.zero()), B.Q.eq(b, B.Q.zero())>:
  match t:
    case B.OrL{hlt}:
      +hn = B.Q.eq_trans(B.Q.mul(B.Q.neg(a), b), B.Q.neg(B.Q.mul(a, b)), B.Q.zero(),
        B.Q.mul_neg_l(a, b), B.Q.neg_congr(B.Q.mul(a, b), B.Q.zero(), h))
      B.OrR{B.Q.mul_pos_eq_zero(B.Q.neg(a), b, B.Q.pos_of_neg_lt(a, hlt), hn)}
    case B.OrR{B.OrL{heq}}: B.OrL{heq}
    case B.OrR{B.OrR{hpos}}: B.OrR{B.Q.mul_pos_eq_zero(a, b, hpos, h)}

def q_mul_eq_zero(+a: B.Q, +b: B.Q, h: B.Q.eq(B.Q.mul(a, b), B.Q.zero())) ->
  B.POr<&2, &2, B.Q.eq(a, B.Q.zero()), B.Q.eq(b, B.Q.zero())>:
  q_mul_eq_zero.go(a, b, h, B.Q.tri(a, B.Q.zero()))

# Generic list helpers, deterministic insertion sort & Permutation-Invariance Lemma

def list_len(A: Data, xs: List<&2, A>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{_, rest}: 1n+list_len(A, rest)

def list_append(A: Data, xs: List<&2, A>, ys: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}: ys
    case Con{x, rest}: Con{x, list_append(A, rest, ys)}

def list_map(~A: Data, ~B: Data, ~f: A -> B, xs: List<&2, A>) -> List<&2, B>:
  match xs:
    case Nil{}: Nil{}
    case Con{x, rest}: Con{f(x), list_map(~A, ~B, ~f, rest)}

def list_all(~A: Data, ~E: Data, ~p: @+e: E -> @+a: A -> Bool, +e: E, xs: List<&2, A>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{+x, rest}: Bool.and(p(e, x), list_all(~A, ~E, ~p, e, rest))

def list_all0(~A: Data, ~p: @+a: A -> Bool, xs: List<&2, A>) -> Bool:
  list_all(~A, ~Bool, ~(+_ => +a => p(a)), True{}, xs)

def list_insert_pick(A: Data, x: A, y: A, ys: List<&2, A>, rec: List<&2, A>, le: Bool) -> List<&2, A>:
  match le:
    case True{}: Con{x, Con{y, ys}}
    case False{}: Con{y, rec}

def list_insert(~A: Data, ~le: A -> A -> Bool, +x: A, xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}: Con{x, Nil{}}
    case Con{+y, +ys}: list_insert_pick(A, x, y, ys, list_insert(~A, ~le, x, ys), le(x, y))

def list_sort(~A: Data, ~le: A -> A -> Bool, xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}: Nil{}
    case Con{x, rest}: list_insert(~A, ~le, x, list_sort(~A, ~le, rest))

def sum_val(~A: Data, ~E: Data, ~val: @+e: E -> @+a: A -> B.Q, +e: E, xs: List<&2, A>) -> B.Q:
  match xs:
    case Nil{}: B.Q.zero()
    case Con{+x, rest}: B.Q.add(val(e, x), sum_val(~A, ~E, ~val, e, rest))

def sum_val_append(~A: Data, ~E: Data, ~val: @+e: E -> @+a: A -> B.Q, +e: E, +xs: List<&2, A>, +ys: List<&2, A>) ->
  B.Q.eq(sum_val(~A, ~E, ~val, e, list_append(A, xs, ys)), B.Q.add(sum_val(~A, ~E, ~val, e, xs), sum_val(~A, ~E, ~val, e, ys))):
  match xs:
    case Nil{}: B.Q.eq_sym(B.Q.add(B.Q.zero(), sum_val(~A, ~E, ~val, e, ys)), sum_val(~A, ~E, ~val, e, ys), B.Q.add_zero_l(sum_val(~A, ~E, ~val, e, ys)))
    case Con{x, rest}:
      B.Q.eq_trans(
        B.Q.add(val(e, x), sum_val(~A, ~E, ~val, e, list_append(A, rest, ys))),
        B.Q.add(val(e, x), B.Q.add(sum_val(~A, ~E, ~val, e, rest), sum_val(~A, ~E, ~val, e, ys))),
        B.Q.add(B.Q.add(val(e, x), sum_val(~A, ~E, ~val, e, rest)), sum_val(~A, ~E, ~val, e, ys)),
        B.Q.add_congr(val(e, x), val(e, x), sum_val(~A, ~E, ~val, e, list_append(A, rest, ys)),
          B.Q.add(sum_val(~A, ~E, ~val, e, rest), sum_val(~A, ~E, ~val, e, ys)), B.Q.eq_refl(val(e, x)), sum_val_append(~A, ~E, ~val, e, rest, ys)),
        B.Q.eq_sym(B.Q.add(B.Q.add(val(e, x), sum_val(~A, ~E, ~val, e, rest)), sum_val(~A, ~E, ~val, e, ys)),
          B.Q.add(val(e, x), B.Q.add(sum_val(~A, ~E, ~val, e, rest), sum_val(~A, ~E, ~val, e, ys))),
          B.Q.add_assoc(val(e, x), sum_val(~A, ~E, ~val, e, rest), sum_val(~A, ~E, ~val, e, ys))))

def sum_val_insert_pick(~A: Data, ~E: Data, ~val: @+e: E -> @+a: A -> B.Q, +e: E, +x: A, +y: A, +ys: List<&2, A>, +rec: List<&2, A>,
  ih: B.Q.eq(sum_val(~A, ~E, ~val, e, rec), B.Q.add(val(e, x), sum_val(~A, ~E, ~val, e, ys))), le: Bool) ->
  B.Q.eq(sum_val(~A, ~E, ~val, e, list_insert_pick(A, x, y, ys, rec, le)), B.Q.add(val(e, x), B.Q.add(val(e, y), sum_val(~A, ~E, ~val, e, ys)))):
  match le:
    case True{}: B.Q.eq_refl(B.Q.add(val(e, x), B.Q.add(val(e, y), sum_val(~A, ~E, ~val, e, ys))))
    case False{}:
      +vx = val(e, x)
      +vy = val(e, y)
      +vr = sum_val(~A, ~E, ~val, e, ys)
      s1 = B.Q.add_congr(vy, vy, sum_val(~A, ~E, ~val, e, rec), B.Q.add(vx, vr), B.Q.eq_refl(vy), ih)
      s2 = B.Q.eq_sym(B.Q.add(B.Q.add(vy, vx), vr), B.Q.add(vy, B.Q.add(vx, vr)), B.Q.add_assoc(vy, vx, vr))
      s3 = B.Q.add_congr(B.Q.add(vy, vx), B.Q.add(vx, vy), vr, vr, B.Q.add_comm(vy, vx), B.Q.eq_refl(vr))
      B.Q.eq_trans(B.Q.add(vy, sum_val(~A, ~E, ~val, e, rec)), B.Q.add(vy, B.Q.add(vx, vr)), B.Q.add(vx, B.Q.add(vy, vr)), s1,
        B.Q.eq_trans(B.Q.add(vy, B.Q.add(vx, vr)), B.Q.add(B.Q.add(vy, vx), vr), B.Q.add(vx, B.Q.add(vy, vr)), s2,
          B.Q.eq_trans(B.Q.add(B.Q.add(vy, vx), vr), B.Q.add(B.Q.add(vx, vy), vr), B.Q.add(vx, B.Q.add(vy, vr)), s3, B.Q.add_assoc(vx, vy, vr))))

def sum_val_insert(~A: Data, ~E: Data, ~le: A -> A -> Bool, ~val: @+e: E -> @+a: A -> B.Q, +e: E, +x: A, +xs: List<&2, A>) ->
  B.Q.eq(sum_val(~A, ~E, ~val, e, list_insert(~A, ~le, x, xs)), B.Q.add(val(e, x), sum_val(~A, ~E, ~val, e, xs))):
  match xs:
    case Nil{}: B.Q.eq_refl(B.Q.add(val(e, x), B.Q.zero()))
    case Con{y, ys}:
      sum_val_insert_pick(~A, ~E, ~val, e, x, y, ys, list_insert(~A, ~le, x, ys), sum_val_insert(~A, ~E, ~le, ~val, e, x, ys), le(x, y))

# PERMUTATION-INVARIANCE LEMMA: sorting any `Data` list preserves `sum_val`!
def sum_val_sort(~A: Data, ~E: Data, ~le: A -> A -> Bool, ~val: @+e: E -> @+a: A -> B.Q, +e: E, +xs: List<&2, A>) ->
  B.Q.eq(sum_val(~A, ~E, ~val, e, list_sort(~A, ~le, xs)), sum_val(~A, ~E, ~val, e, xs)):
  match xs:
    case Nil{}: B.Q.eq_refl(B.Q.zero())
    case Con{x, rest}:
      B.Q.eq_trans(
        sum_val(~A, ~E, ~val, e, list_insert(~A, ~le, x, list_sort(~A, ~le, rest))),
        B.Q.add(val(e, x), sum_val(~A, ~E, ~val, e, list_sort(~A, ~le, rest))),
        B.Q.add(val(e, x), sum_val(~A, ~E, ~val, e, rest)),
        sum_val_insert(~A, ~E, ~le, ~val, e, x, list_sort(~A, ~le, rest)),
        B.Q.add_congr(val(e, x), val(e, x), sum_val(~A, ~E, ~val, e, list_sort(~A, ~le, rest)), sum_val(~A, ~E, ~val, e, rest),
          B.Q.eq_refl(val(e, x)), sum_val_sort(~A, ~E, ~le, ~val, e, rest)))

def sum_val_congr(~A: Data, ~E: Data, ~f1: @+e: E -> @+a: A -> B.Q, ~f2: @+e: E -> @+a: A -> B.Q,
  ~hf: @+e: E -> @+a: A -> B.Q.eq(f1(e, a), f2(e, a)), +e: E, +xs: List<&2, A>) ->
  B.Q.eq(sum_val(~A, ~E, ~f1, e, xs), sum_val(~A, ~E, ~f2, e, xs)):
  match xs:
    case Nil{}: B.Q.eq_refl(B.Q.zero())
    case Con{x, rest}:
      B.Q.add_congr(f1(e, x), f2(e, x), sum_val(~A, ~E, ~f1, e, rest), sum_val(~A, ~E, ~f2, e, rest),
        hf(e, x), sum_val_congr(~A, ~E, ~f1, ~f2, ~hf, e, rest))

def sum_val_map(~A: Data, ~B: Data, ~E: Data, ~g: A -> B, ~val: @+e: E -> @+b: B -> B.Q, +e: E, +xs: List<&2, A>) ->
  B.Q.eq(sum_val(~B, ~E, ~val, e, list_map(~A, ~B, ~g, xs)), sum_val(~A, ~E, ~(+e0 => +a => val(e0, g(a))), e, xs)):
  match xs:
    case Nil{}: B.Q.eq_refl(B.Q.zero())
    case Con{x, rest}:
      B.Q.add_congr(val(e, g(x)), val(e, g(x)), sum_val(~B, ~E, ~val, e, list_map(~A, ~B, ~g, rest)),
        sum_val(~A, ~E, ~(+e0 => +a => val(e0, g(a))), e, rest), B.Q.eq_refl(val(e, g(x))), sum_val_map(~A, ~B, ~E, ~g, ~val, e, rest))

# ----------------------------------------------------------------------------
# 1. Integer Lipschitz/Hurwitz Quaternions (`IQuat`) & Canonical LPS Shells
# ----------------------------------------------------------------------------

type IQuat is Data:
  IQ{a0: B.Z, a1: B.Z, a2: B.Z, a3: B.Z}

def iq_neg(q: IQuat) -> IQuat:
  IQ{a0, a1, a2, a3} = q
  IQ{B.Z.neg(a0), B.Z.neg(a1), B.Z.neg(a2), B.Z.neg(a3)}

def iq_mul(+x: IQuat, +y: IQuat) -> IQuat:
  IQ{x0, x1, x2, x3} = x
  IQ{y0, y1, y2, y3} = y
  IQ{
    B.Z.norm(B.Z.sub(B.Z.sub(B.Z.sub(B.Z.mul(x0, y0), B.Z.mul(x1, y1)), B.Z.mul(x2, y2)), B.Z.mul(x3, y3))),
    B.Z.norm(B.Z.sub(B.Z.add(B.Z.add(B.Z.mul(x0, y1), B.Z.mul(x1, y0)), B.Z.mul(x2, y3)), B.Z.mul(x3, y2))),
    B.Z.norm(B.Z.add(B.Z.sub(B.Z.add(B.Z.mul(x0, y2), B.Z.mul(x2, y0)), B.Z.mul(x1, y3)), B.Z.mul(x3, y1))),
    B.Z.norm(B.Z.sub(B.Z.add(B.Z.add(B.Z.mul(x0, y3), B.Z.mul(x3, y0)), B.Z.mul(x1, y2)), B.Z.mul(x2, y1)))
  }

def iq_norm(+q: IQuat) -> B.Z:
  IQ{a0, a1, a2, a3} = q
  B.Z.norm(B.Z.add(B.Z.add(B.Z.mul(a0, a0), B.Z.mul(a1, a1)), B.Z.add(B.Z.mul(a2, a2), B.Z.mul(a3, a3))))

def iq_to_hq(q: IQuat) -> B.HQ:
  IQ{a0, a1, a2, a3} = q
  B.HQ{B.Q.of_z(a0), B.Q.of_z(a1), B.Q.of_z(a2), B.Q.of_z(a3)}

def iq_to_hq_mul(+x: IQuat, +y: IQuat) -> B.HQ.eq(iq_to_hq(iq_mul(x, y)), B.HQ.mul(iq_to_hq(x), iq_to_hq(y))):
  match x y:
    case IQ{+x0, +x1, +x2, +x3} IQ{+y0, +y1, +y2, +y3}:
      +w0 = B.Z.mul(x0, y0)
      +w1 = B.Z.mul(x1, y1)
      +w2 = B.Z.mul(x2, y2)
      +w3 = B.Z.mul(x3, y3)
      +i0 = B.Z.mul(x0, y1)
      +i1 = B.Z.mul(x1, y0)
      +i2 = B.Z.mul(x2, y3)
      +i3 = B.Z.mul(x3, y2)
      +j0 = B.Z.mul(x0, y2)
      +j1 = B.Z.mul(x2, y0)
      +j2 = B.Z.mul(x1, y3)
      +j3 = B.Z.mul(x3, y1)
      +k0 = B.Z.mul(x0, y3)
      +k1 = B.Z.mul(x3, y0)
      +k2 = B.Z.mul(x1, y2)
      +k3 = B.Z.mul(x2, y1)
      B.AndIntro{
        q_of_z_norm_c(B.Z.sub(B.Z.sub(B.Z.sub(w0, w1), w2), w3), B.Q.sub(B.Q.sub(B.Q.sub(B.Q.of_z(w0), B.Q.of_z(w1)), B.Q.of_z(w2)), B.Q.of_z(w3)),
          q_of_z_sub_c(B.Z.sub(B.Z.sub(w0, w1), w2), w3, B.Q.sub(B.Q.sub(B.Q.of_z(w0), B.Q.of_z(w1)), B.Q.of_z(w2)), B.Q.of_z(w3),
            q_of_z_sub_c(B.Z.sub(w0, w1), w2, B.Q.sub(B.Q.of_z(w0), B.Q.of_z(w1)), B.Q.of_z(w2), q_of_z_sub(w0, w1), B.Q.eq_refl(B.Q.of_z(w2))), B.Q.eq_refl(B.Q.of_z(w3)))),
        B.AndIntro{
          q_of_z_norm_c(B.Z.sub(B.Z.add(B.Z.add(i0, i1), i2), i3), B.Q.sub(B.Q.add(B.Q.add(B.Q.of_z(i0), B.Q.of_z(i1)), B.Q.of_z(i2)), B.Q.of_z(i3)),
            q_of_z_sub_c(B.Z.add(B.Z.add(i0, i1), i2), i3, B.Q.add(B.Q.add(B.Q.of_z(i0), B.Q.of_z(i1)), B.Q.of_z(i2)), B.Q.of_z(i3),
              q_of_z_add_c(B.Z.add(i0, i1), i2, B.Q.add(B.Q.of_z(i0), B.Q.of_z(i1)), B.Q.of_z(i2), q_of_z_add(i0, i1), B.Q.eq_refl(B.Q.of_z(i2))), B.Q.eq_refl(B.Q.of_z(i3)))),
          B.AndIntro{
            q_of_z_norm_c(B.Z.add(B.Z.sub(B.Z.add(j0, j1), j2), j3), B.Q.add(B.Q.sub(B.Q.add(B.Q.of_z(j0), B.Q.of_z(j1)), B.Q.of_z(j2)), B.Q.of_z(j3)),
              q_of_z_add_c(B.Z.sub(B.Z.add(j0, j1), j2), j3, B.Q.sub(B.Q.add(B.Q.of_z(j0), B.Q.of_z(j1)), B.Q.of_z(j2)), B.Q.of_z(j3),
                q_of_z_sub_c(B.Z.add(j0, j1), j2, B.Q.add(B.Q.of_z(j0), B.Q.of_z(j1)), B.Q.of_z(j2), q_of_z_add(j0, j1), B.Q.eq_refl(B.Q.of_z(j2))), B.Q.eq_refl(B.Q.of_z(j3)))),
            q_of_z_norm_c(B.Z.sub(B.Z.add(B.Z.add(k0, k1), k2), k3), B.Q.sub(B.Q.add(B.Q.add(B.Q.of_z(k0), B.Q.of_z(k1)), B.Q.of_z(k2)), B.Q.of_z(k3)),
              q_of_z_sub_c(B.Z.add(B.Z.add(k0, k1), k2), k3, B.Q.add(B.Q.add(B.Q.of_z(k0), B.Q.of_z(k1)), B.Q.of_z(k2)), B.Q.of_z(k3),
                q_of_z_add_c(B.Z.add(k0, k1), k2, B.Q.add(B.Q.of_z(k0), B.Q.of_z(k1)), B.Q.of_z(k2), q_of_z_add(k0, k1), B.Q.eq_refl(B.Q.of_z(k2))), B.Q.eq_refl(B.Q.of_z(k3))))}}}

def iq_to_hq_norm(+q: IQuat) -> B.Q.eq(B.Q.of_z(iq_norm(q)), B.HQ.norm_sq(iq_to_hq(q))):
  match q:
    case IQ{+a0, +a1, +a2, +a3}:
      +s0 = B.Z.mul(a0, a0)
      +s1 = B.Z.mul(a1, a1)
      +s2 = B.Z.mul(a2, a2)
      +s3 = B.Z.mul(a3, a3)
      q_of_z_norm_c(B.Z.add(B.Z.add(s0, s1), B.Z.add(s2, s3)),
        B.Q.add(B.Q.add(B.Q.of_z(s0), B.Q.of_z(s1)), B.Q.add(B.Q.of_z(s2), B.Q.of_z(s3))),
        q_of_z_add_c(B.Z.add(s0, s1), B.Z.add(s2, s3), B.Q.add(B.Q.of_z(s0), B.Q.of_z(s1)), B.Q.add(B.Q.of_z(s2), B.Q.of_z(s3)),
          q_of_z_add(s0, s1), q_of_z_add(s2, s3)))

def hq_norm_sq_congr(+a: B.HQ, +b: B.HQ, h: B.HQ.eq(a, b)) -> B.Q.eq(B.HQ.norm_sq(a), B.HQ.norm_sq(b)):
  match a b h:
    case B.HQ{+aw, +ax, +ay, +az} B.HQ{+bw, +bx, +by, +bz} B.AndIntro{+hw, B.AndIntro{+hx, B.AndIntro{+hy, +hz}}}:
      B.Q.add_congr(B.Q.add(B.Q.sq(aw), B.Q.sq(ax)), B.Q.add(B.Q.sq(bw), B.Q.sq(bx)),
        B.Q.add(B.Q.sq(ay), B.Q.sq(az)), B.Q.add(B.Q.sq(by), B.Q.sq(bz)),
        B.Q.add_congr(B.Q.sq(aw), B.Q.sq(bw), B.Q.sq(ax), B.Q.sq(bx), B.Q.mul_congr(aw, bw, aw, bw, hw, hw), B.Q.mul_congr(ax, bx, ax, bx, hx, hx)),
        B.Q.add_congr(B.Q.sq(ay), B.Q.sq(by), B.Q.sq(az), B.Q.sq(bz), B.Q.mul_congr(ay, by, ay, by, hy, hy), B.Q.mul_congr(az, bz, az, bz, hz, hz)))

def hq_norm_sq_mul(+a: B.HQ, +b: B.HQ) -> B.Q.eq(B.HQ.norm_sq(B.HQ.mul(a, b)), B.Q.mul(B.HQ.norm_sq(a), B.HQ.norm_sq(b))):
  match a b:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz}:
      +env = {Con{aw, Con{ax, Con{ay, Con{az, Con{bw, Con{bx, Con{by, Con{bz, Nil{}}}}}}}}} : R.QEnv()}
      R.Ring.q_eq(env, R.HExpr.norm_sq(R.HExpr.mul(R.HExpr.vars(0, 1, 2, 3), R.HExpr.vars(4, 5, 6, 7))),
        R.QMul{R.HExpr.norm_sq(R.HExpr.vars(0, 1, 2, 3)), R.HExpr.norm_sq(R.HExpr.vars(4, 5, 6, 7))}, {==})

# Universal Euler 4-Square Norm Multiplicativity: N(x * y) == N(x) * N(y) for ALL x, y : IQuat!
def iq_norm_mul(+x: IQuat, +y: IQuat) -> B.Z.eq(iq_norm(iq_mul(x, y)), B.Z.mul(iq_norm(x), iq_norm(y))):
  +h4 = B.Q.mul_congr(B.HQ.norm_sq(iq_to_hq(x)), B.Q.of_z(iq_norm(x)), B.HQ.norm_sq(iq_to_hq(y)), B.Q.of_z(iq_norm(y)),
    B.Q.eq_sym(B.Q.of_z(iq_norm(x)), B.HQ.norm_sq(iq_to_hq(x)), iq_to_hq_norm(x)),
    B.Q.eq_sym(B.Q.of_z(iq_norm(y)), B.HQ.norm_sq(iq_to_hq(y)), iq_to_hq_norm(y)))
  z_eq_of_q_of_z_eq(iq_norm(iq_mul(x, y)), B.Z.mul(iq_norm(x), iq_norm(y)),
    B.Q.eq_trans(B.Q.of_z(iq_norm(iq_mul(x, y))), B.HQ.norm_sq(iq_to_hq(iq_mul(x, y))), B.Q.of_z(B.Z.mul(iq_norm(x), iq_norm(y))), iq_to_hq_norm(iq_mul(x, y)),
      B.Q.eq_trans(B.HQ.norm_sq(iq_to_hq(iq_mul(x, y))), B.HQ.norm_sq(B.HQ.mul(iq_to_hq(x), iq_to_hq(y))), B.Q.of_z(B.Z.mul(iq_norm(x), iq_norm(y))),
        hq_norm_sq_congr(iq_to_hq(iq_mul(x, y)), B.HQ.mul(iq_to_hq(x), iq_to_hq(y)), iq_to_hq_mul(x, y)),
        B.Q.eq_trans(B.HQ.norm_sq(B.HQ.mul(iq_to_hq(x), iq_to_hq(y))), B.Q.mul(B.HQ.norm_sq(iq_to_hq(x)), B.HQ.norm_sq(iq_to_hq(y))), B.Q.of_z(B.Z.mul(iq_norm(x), iq_norm(y))),
          hq_norm_sq_mul(iq_to_hq(x), iq_to_hq(y)), h4))))

# Canonicalization mod `+-1`, total lex ordering `iq_le`, and deterministic sort `iq_sort`

def z_sign_norm(z: B.Z) -> Cmp:
  match z:
    case B.Z{B.BZ{}, B.BZ{}}: EQ{}
    case B.Z{B.BP{_}, B.BZ{}}: GT{}
    case B.Z{B.BZ{}, B.BP{_}}: LT{}
    case B.Z{B.BP{_}, B.BP{_}}: EQ{}

def iq_canon_pick(c: Cmp, q: IQuat, fallback: IQuat) -> IQuat:
  match c:
    case LT{}: iq_neg(q)
    case GT{}: q
    case EQ{}: fallback

def iq_canon(+q: IQuat) -> IQuat:
  IQ{a0, a1, a2, a3} = q
  +n0 = B.Z.norm(a0)
  +n1 = B.Z.norm(a1)
  +n2 = B.Z.norm(a2)
  +n3 = B.Z.norm(a3)
  +qn = {IQ{n0, n1, n2, n3} : IQuat}
  iq_canon_pick(z_sign_norm(n0), qn,
    iq_canon_pick(z_sign_norm(n1), qn,
      iq_canon_pick(z_sign_norm(n2), qn,
        iq_canon_pick(z_sign_norm(n3), qn, qn))))

def bnat_cmp(a: B.BNat, b: B.BNat) -> Cmp:
  match a b:
    case B.BZ{} B.BZ{}: EQ{}
    case B.BZ{} B.BP{_}: LT{}
    case B.BP{_} B.BZ{}: GT{}
    case B.BP{p} B.BP{q}: B.Pos.cmp(p, q)

def z_cmp(a: B.Z, b: B.Z) -> Cmp:
  B.Z{ap, an} = a
  B.Z{bp, bn} = b
  bnat_cmp(B.BNat.add(ap, bn), B.BNat.add(bp, an))

def cmp_then(c: Cmp, next: Cmp) -> Cmp:
  match c:
    case LT{}: LT{}
    case EQ{}: next
    case GT{}: GT{}

def iq_cmp(x: IQuat, y: IQuat) -> Cmp:
  IQ{x0, x1, x2, x3} = x
  IQ{y0, y1, y2, y3} = y
  cmp_then(z_cmp(x0, y0), cmp_then(z_cmp(x1, y1), cmp_then(z_cmp(x2, y2), z_cmp(x3, y3))))

def iq_le(x: IQuat, y: IQuat) -> Bool:
  Cmp.is_le(iq_cmp(x, y))

def iq_sort(xs: List<&2, IQuat>) -> List<&2, IQuat>:
  list_sort(~IQuat, ~iq_le, xs)

def z_is_eq(a: B.Z, b: B.Z) -> Bool:
  Cmp.is_eq(z_cmp(a, b))

# Exact LPS Shells (`a0 > 0` odd, `a1, a2, a3` even)

def signed_axis(+a0: B.Z, +v: B.Z) -> List<&2, IQuat>:
  +mv = B.Z.neg(v)
  Con{IQ{a0, v, z0(), z0()}, Con{IQ{a0, mv, z0(), z0()},
  Con{IQ{a0, z0(), v, z0()}, Con{IQ{a0, z0(), mv, z0()},
  Con{IQ{a0, z0(), z0(), v}, Con{IQ{a0, z0(), z0(), mv}, Nil{}}}}}}}

def signed_octant(+a0: B.Z, +x: B.Z, +y: B.Z, +z: B.Z) -> List<&2, IQuat>:
  +mx = B.Z.neg(x)
  +my = B.Z.neg(y)
  +mz = B.Z.neg(z)
  Con{IQ{a0, x, y, z}, Con{IQ{a0, x, y, mz}, Con{IQ{a0, x, my, z}, Con{IQ{a0, x, my, mz},
  Con{IQ{a0, mx, y, z}, Con{IQ{a0, mx, y, mz}, Con{IQ{a0, mx, my, z}, Con{IQ{a0, mx, my, mz}, Nil{}}}}}}}}}

def signed_quad(+a0: B.Z, +x: B.Z, +y: B.Z) -> List<&2, IQuat>:
  +mx = B.Z.neg(x)
  +my = B.Z.neg(y)
  Con{IQ{a0, z0(), x, y}, Con{IQ{a0, z0(), x, my}, Con{IQ{a0, z0(), mx, y}, Con{IQ{a0, z0(), mx, my},
  Con{IQ{a0, x, z0(), y}, Con{IQ{a0, x, z0(), my}, Con{IQ{a0, mx, z0(), y}, Con{IQ{a0, mx, z0(), my},
  Con{IQ{a0, x, y, z0()}, Con{IQ{a0, x, my, z0()}, Con{IQ{a0, mx, y, z0()}, Con{IQ{a0, mx, my, z0()}, Nil{}}}}}}}}}}}}}

def signed_perm2(+a0: B.Z, +x: B.Z, +y: B.Z) -> List<&2, IQuat>:
  list_append(IQuat, signed_quad(a0, x, y), signed_quad(a0, y, x))

def signed_perm_abb(+a0: B.Z, +a: B.Z, +b: B.Z) -> List<&2, IQuat>:
  list_append(IQuat, signed_octant(a0, a, b, b),
    list_append(IQuat, signed_octant(a0, b, a, b), signed_octant(a0, b, b, a)))

def signed_perm3(+a0: B.Z, +x: B.Z, +y: B.Z, +z: B.Z) -> List<&2, IQuat>:
  list_append(IQuat, signed_octant(a0, x, y, z), list_append(IQuat, signed_octant(a0, x, z, y),
  list_append(IQuat, signed_octant(a0, y, x, z), list_append(IQuat, signed_octant(a0, y, z, x),
  list_append(IQuat, signed_octant(a0, z, x, y), signed_octant(a0, z, y, x))))))

def shell_S5() -> List<&2, IQuat>: signed_axis(z1(), z2())
def shell_S13() -> List<&2, IQuat>: list_append(IQuat, signed_octant(z1(), z2(), z2(), z2()), signed_axis(z3(), z2()))
def shell_S25_prim() -> List<&2, IQuat>: list_append(IQuat, signed_perm_abb(z1(), z4(), z2()), signed_axis(z3(), z4()))
def shell_S65() -> List<&2, IQuat>:
  list_append(IQuat, signed_axis(z1(), z8()),
  list_append(IQuat, signed_perm3(z3(), z2(), z4(), z6()),
  list_append(IQuat, signed_perm2(z5(), z2(), z6()), signed_axis(z7(), z4()))))

def shell_mul_one(+x: IQuat, ys: List<&2, IQuat>) -> List<&2, IQuat>:
  match ys:
    case Nil{}: Nil{}
    case Con{y, rest}: Con{iq_canon(iq_mul(x, y)), shell_mul_one(x, rest)}

def shell_mul(xs: List<&2, IQuat>, +ys: List<&2, IQuat>) -> List<&2, IQuat>:
  match xs:
    case Nil{}: Nil{}
    case Con{x, rest}: list_append(IQuat, shell_mul_one(x, ys), shell_mul(rest, ys))

def replicate6(+q: IQuat) -> List<&2, IQuat>:
  Con{q, Con{q, Con{q, Con{q, Con{q, Con{q, Nil{}}}}}}}

def shell_all_norm(+n: B.Z, xs: List<&2, IQuat>) -> Bool:
  list_all(~IQuat, ~B.Z, ~(+m => +q => z_is_eq(iq_norm(q), m)), n, xs)

def thm_shell_counts() ->
  B.PAnd<&2, &2, {list_len(IQuat, shell_S5()) == 6n : Nat},
  B.PAnd<&2, &2, {list_len(IQuat, shell_S13()) == 14n : Nat},
  B.PAnd<&2, &2, {list_len(IQuat, shell_S25_prim()) == 30n : Nat},
  B.PAnd<&2, &2, {list_len(IQuat, shell_S65()) == 84n : Nat},
  B.PAnd<&2, &2, {shell_all_norm(z5(), shell_S5()) == True{} : Bool},
  B.PAnd<&2, &2, {shell_all_norm(z13(), shell_S13()) == True{} : Bool},
  B.PAnd<&2, &2, {shell_all_norm(z25(), shell_S25_prim()) == True{} : Bool},
                 {shell_all_norm(z65(), shell_S65()) == True{} : Bool}>>>>>>>:
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==},
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}}}}}

def thm_hecke_s5_s13_commute() ->
  {iq_sort(shell_mul(shell_S5(), shell_S13())) == iq_sort(shell_mul(shell_S13(), shell_S5())) : List<&2, IQuat>}:
  {==}

def thm_hecke_s5_s13_eq_s65() ->
  {iq_sort(shell_mul(shell_S5(), shell_S13())) == iq_sort(shell_S65()) : List<&2, IQuat>}:
  {==}

def thm_hecke_s5_sq() ->
  {iq_sort(shell_mul(shell_S5(), shell_S5())) == iq_sort(list_append(IQuat, shell_S25_prim(), replicate6(IQ{z5(), z0(), z0(), z0()}))) : List<&2, IQuat>}:
  {==}

# ----------------------------------------------------------------------------
# 2. Universal Quotient Commutativity Descent Theorem (ALL PGL_2(F_q)!)
# ----------------------------------------------------------------------------

type ProjQuot<-G: Data> is Type:
  ProjQuot{
    act: G -> IQuat -> G,
    act_law: @+u: G -> @+x: IQuat -> @+y: IQuat -> {act(act(u, x), y) == act(u, iq_canon(iq_mul(x, y))) : G}
  }

def ProjQuot.act(-G: Data, q: ProjQuot<G>, u: G, s: IQuat) -> G:
  ProjQuot{act, _} = q
  act(u, s)

def ProjQuot.act_law(-G: Data, q: ProjQuot<G>, +u: G, +x: IQuat, +y: IQuat) ->
  {ProjQuot.act(G, q, ProjQuot.act(G, q, u, x), y) == ProjQuot.act(G, q, u, iq_canon(iq_mul(x, y))) : G}:
  ProjQuot{_, act_law} = q
  act_law(u, x, y)

def hecke_op(~G: Data, ~Q: ProjQuot<G>, ~f: @+u: G -> B.Q, S: List<&2, IQuat>, +u: G) -> B.Q:
  sum_val(~IQuat, ~G, ~(+x => +s => f(ProjQuot.act(G, Q, x, s))), u, S)

def hecke_comp_term(~G: Data, ~Q: ProjQuot<G>, ~f: @+u: G -> B.Q, ur: DPair<G, List<&2, IQuat>>, s: IQuat) -> B.Q:
  DPair{x, Rs} = ur
  hecke_op(~G, ~Q, ~f, Rs, ProjQuot.act(G, Q, x, s))

def hecke_comp(~G: Data, ~Q: ProjQuot<G>, ~f: @+u: G -> B.Q, S: List<&2, IQuat>, +R: List<&2, IQuat>, +u: G) -> B.Q:
  sum_val(~IQuat, ~DPair<G, List<&2, IQuat>>, ~(+ur => +s => hecke_comp_term(~G, ~Q, ~f, ur, s)), DPair{u, R}, S)

def hecke_op_mul_one(~G: Data, ~Q: ProjQuot<G>, ~f: @+u: G -> B.Q, +s: IQuat, +R: List<&2, IQuat>, +u: G) ->
  B.Q.eq(hecke_op(~G, ~Q, ~f, R, ProjQuot.act(G, Q, u, s)), hecke_op(~G, ~Q, ~f, shell_mul_one(s, R), u)):
  match R:
    case Nil{}: B.Q.eq_refl(B.Q.zero())
    case Con{+r, rest}:
      B.Q.add_congr(
        f(ProjQuot.act(G, Q, ProjQuot.act(G, Q, u, s), r)), f(ProjQuot.act(G, Q, u, iq_canon(iq_mul(s, r)))),
        hecke_op(~G, ~Q, ~f, rest, ProjQuot.act(G, Q, u, s)), hecke_op(~G, ~Q, ~f, shell_mul_one(s, rest), u),
        q_eq_cong(~G, ~Bool, ~(+_ => +x => f(x)), True{}, ProjQuot.act(G, Q, ProjQuot.act(G, Q, u, s), r),
          ProjQuot.act(G, Q, u, iq_canon(iq_mul(s, r))), ProjQuot.act_law(G, Q, u, s, r)),
        hecke_op_mul_one(~G, ~Q, ~f, s, rest, u))

def hecke_comp_eq_mul(~G: Data, ~Q: ProjQuot<G>, ~f: @+u: G -> B.Q, +S: List<&2, IQuat>, +R: List<&2, IQuat>, +u: G) ->
  B.Q.eq(hecke_comp(~G, ~Q, ~f, S, R, u), hecke_op(~G, ~Q, ~f, shell_mul(S, R), u)):
  match S:
    case Nil{}: B.Q.eq_refl(B.Q.zero())
    case Con{+s, rest}:
      B.Q.eq_trans(
        B.Q.add(hecke_op(~G, ~Q, ~f, R, ProjQuot.act(G, Q, u, s)), hecke_comp(~G, ~Q, ~f, rest, R, u)),
        B.Q.add(hecke_op(~G, ~Q, ~f, shell_mul_one(s, R), u), hecke_op(~G, ~Q, ~f, shell_mul(rest, R), u)),
        hecke_op(~G, ~Q, ~f, list_append(IQuat, shell_mul_one(s, R), shell_mul(rest, R)), u),
        B.Q.add_congr(
          hecke_op(~G, ~Q, ~f, R, ProjQuot.act(G, Q, u, s)), hecke_op(~G, ~Q, ~f, shell_mul_one(s, R), u),
          hecke_comp(~G, ~Q, ~f, rest, R, u), hecke_op(~G, ~Q, ~f, shell_mul(rest, R), u),
          hecke_op_mul_one(~G, ~Q, ~f, s, R, u), hecke_comp_eq_mul(~G, ~Q, ~f, rest, R, u)),
        B.Q.eq_sym(
          hecke_op(~G, ~Q, ~f, list_append(IQuat, shell_mul_one(s, R), shell_mul(rest, R)), u),
          B.Q.add(hecke_op(~G, ~Q, ~f, shell_mul_one(s, R), u), hecke_op(~G, ~Q, ~f, shell_mul(rest, R), u)),
          sum_val_append(~IQuat, ~G, ~(+x => +q => f(ProjQuot.act(G, Q, x, q))), u, shell_mul_one(s, R), shell_mul(rest, R))))

def hecke_op_sort(~G: Data, ~Q: ProjQuot<G>, ~f: @+u: G -> B.Q, +S: List<&2, IQuat>, +u: G) ->
  B.Q.eq(hecke_op(~G, ~Q, ~f, iq_sort(S), u), hecke_op(~G, ~Q, ~f, S, u)):
  sum_val_sort(~IQuat, ~G, ~iq_le, ~(+x => +s => f(ProjQuot.act(G, Q, x, s))), u, S)

def hecke_op_of_sort_eq(~G: Data, ~Q: ProjQuot<G>, ~f: @+u: G -> B.Q, +A: List<&2, IQuat>, +B_sh: List<&2, IQuat>,
  hEq: {iq_sort(A) == iq_sort(B_sh) : List<&2, IQuat>}, +u: G) ->
  B.Q.eq(hecke_op(~G, ~Q, ~f, A, u), hecke_op(~G, ~Q, ~f, B_sh, u)):
  B.Q.eq_trans(hecke_op(~G, ~Q, ~f, A, u), hecke_op(~G, ~Q, ~f, iq_sort(A), u), hecke_op(~G, ~Q, ~f, B_sh, u),
    B.Q.eq_sym(hecke_op(~G, ~Q, ~f, iq_sort(A), u), hecke_op(~G, ~Q, ~f, A, u), hecke_op_sort(~G, ~Q, ~f, A, u)),
    B.Q.eq_trans(hecke_op(~G, ~Q, ~f, iq_sort(A), u), hecke_op(~G, ~Q, ~f, iq_sort(B_sh), u), hecke_op(~G, ~Q, ~f, B_sh, u),
      q_eq_cong(~List<&2, IQuat>, ~G, ~(+x => +L => hecke_op(~G, ~Q, ~f, L, x)), u, iq_sort(A), iq_sort(B_sh), hEq),
      hecke_op_sort(~G, ~Q, ~f, B_sh, u)))

def hecke_comp_commute(~G: Data, ~Q: ProjQuot<G>, ~f: @+u: G -> B.Q, +S: List<&2, IQuat>, +R: List<&2, IQuat>,
  hComm: {iq_sort(shell_mul(S, R)) == iq_sort(shell_mul(R, S)) : List<&2, IQuat>}, +u: G) ->
  B.Q.eq(hecke_comp(~G, ~Q, ~f, S, R, u), hecke_comp(~G, ~Q, ~f, R, S, u)):
  B.Q.eq_trans(hecke_comp(~G, ~Q, ~f, S, R, u), hecke_op(~G, ~Q, ~f, shell_mul(S, R), u), hecke_comp(~G, ~Q, ~f, R, S, u),
    hecke_comp_eq_mul(~G, ~Q, ~f, S, R, u),
    B.Q.eq_trans(hecke_op(~G, ~Q, ~f, shell_mul(S, R), u), hecke_op(~G, ~Q, ~f, shell_mul(R, S), u), hecke_comp(~G, ~Q, ~f, R, S, u),
      hecke_op_of_sort_eq(~G, ~Q, ~f, shell_mul(S, R), shell_mul(R, S), hComm, u),
      B.Q.eq_sym(hecke_comp(~G, ~Q, ~f, R, S, u), hecke_op(~G, ~Q, ~f, shell_mul(R, S), u), hecke_comp_eq_mul(~G, ~Q, ~f, R, S, u))))

def hecke_op_eq_comp(~G: Data, ~Q: ProjQuot<G>, ~f: @+u: G -> B.Q, ~R: List<&2, IQuat>, +S: List<&2, IQuat>, +u: G) ->
  B.Q.eq(hecke_op(~G, ~Q, ~(+x => hecke_op(~G, ~Q, ~f, R, x)), S, u), hecke_comp(~G, ~Q, ~f, S, R, u)):
  match S:
    case Nil{}: B.Q.eq_refl(B.Q.zero())
    case Con{+s, rest}:
      B.Q.add_congr(
        hecke_op(~G, ~Q, ~f, R, ProjQuot.act(G, Q, u, s)), hecke_op(~G, ~Q, ~f, R, ProjQuot.act(G, Q, u, s)),
        hecke_op(~G, ~Q, ~(+x => hecke_op(~G, ~Q, ~f, R, x)), rest, u), hecke_comp(~G, ~Q, ~f, rest, R, u),
        B.Q.eq_refl(hecke_op(~G, ~Q, ~f, R, ProjQuot.act(G, Q, u, s))), hecke_op_eq_comp(~G, ~Q, ~f, ~R, rest, u))

def hecke_op_compose(~G: Data, ~Q: ProjQuot<G>, ~f: @+u: G -> B.Q, ~R: List<&2, IQuat>, +S: List<&2, IQuat>, +u: G) ->
  B.Q.eq(hecke_op(~G, ~Q, ~(+x => hecke_op(~G, ~Q, ~f, R, x)), S, u), hecke_op(~G, ~Q, ~f, shell_mul(S, R), u)):
  B.Q.eq_trans(hecke_op(~G, ~Q, ~(+x => hecke_op(~G, ~Q, ~f, R, x)), S, u), hecke_comp(~G, ~Q, ~f, S, R, u),
    hecke_op(~G, ~Q, ~f, shell_mul(S, R), u), hecke_op_eq_comp(~G, ~Q, ~f, ~R, S, u), hecke_comp_eq_mul(~G, ~Q, ~f, S, R, u))

# UNIVERSAL QUOTIENT COMMUTATIVITY DESCENT THEOREM:
def hecke_quotient_commute(~G: Data, ~Q: ProjQuot<G>, ~f: @+u: G -> B.Q, ~S: List<&2, IQuat>, ~R: List<&2, IQuat>,
  hComm: {iq_sort(shell_mul(S, R)) == iq_sort(shell_mul(R, S)) : List<&2, IQuat>}, +u: G) ->
  B.Q.eq(hecke_op(~G, ~Q, ~(+x => hecke_op(~G, ~Q, ~f, R, x)), S, u), hecke_op(~G, ~Q, ~(+x => hecke_op(~G, ~Q, ~f, S, x)), R, u)):
  B.Q.eq_trans(
    hecke_op(~G, ~Q, ~(+x => hecke_op(~G, ~Q, ~f, R, x)), S, u), hecke_comp(~G, ~Q, ~f, S, R, u),
    hecke_op(~G, ~Q, ~(+x => hecke_op(~G, ~Q, ~f, S, x)), R, u),
    hecke_op_eq_comp(~G, ~Q, ~f, ~R, S, u),
    B.Q.eq_trans(hecke_comp(~G, ~Q, ~f, S, R, u), hecke_comp(~G, ~Q, ~f, R, S, u),
      hecke_op(~G, ~Q, ~(+x => hecke_op(~G, ~Q, ~f, S, x)), R, u),
      hecke_comp_commute(~G, ~Q, ~f, S, R, hComm, u),
      B.Q.eq_sym(hecke_op(~G, ~Q, ~(+x => hecke_op(~G, ~Q, ~f, S, x)), R, u), hecke_comp(~G, ~Q, ~f, R, S, u),
        hecke_op_eq_comp(~G, ~Q, ~f, ~S, R, u))))

# Compass operators T_5 and T_13 commute on EVERY projective quotient PGL_2(F_q)!
def thm_T5_T13_commute_every_quotient(~G: Data, ~Q: ProjQuot<G>, ~f: @+u: G -> B.Q, +u: G) ->
  B.Q.eq(hecke_op(~G, ~Q, ~(+x => hecke_op(~G, ~Q, ~f, shell_S13(), x)), shell_S5(), u),
         hecke_op(~G, ~Q, ~(+x => hecke_op(~G, ~Q, ~f, shell_S5(), x)), shell_S13(), u)):
  hecke_quotient_commute(~G, ~Q, ~f, ~shell_S5(), ~shell_S13(), thm_hecke_s5_s13_commute(), u)

def thm_T5_T13_eq_T65_every_quotient(~G: Data, ~Q: ProjQuot<G>, ~f: @+u: G -> B.Q, +u: G) ->
  B.Q.eq(hecke_op(~G, ~Q, ~(+x => hecke_op(~G, ~Q, ~f, shell_S13(), x)), shell_S5(), u),
         hecke_op(~G, ~Q, ~f, shell_S65(), u)):
  B.Q.eq_trans(hecke_op(~G, ~Q, ~(+x => hecke_op(~G, ~Q, ~f, shell_S13(), x)), shell_S5(), u),
    hecke_op(~G, ~Q, ~f, shell_mul(shell_S5(), shell_S13()), u), hecke_op(~G, ~Q, ~f, shell_S65(), u),
    hecke_op_compose(~G, ~Q, ~f, ~shell_S13(), shell_S5(), u),
    hecke_op_of_sort_eq(~G, ~Q, ~f, shell_mul(shell_S5(), shell_S13()), shell_S65(), thm_hecke_s5_s13_eq_s65(), u))

# ----------------------------------------------------------------------------
# 3. Exact 24-Vertex LPS Universe X^{5,3} (PGL_2(F_3) ~= S_4) Spectrum
# ----------------------------------------------------------------------------

type F3 is Data:
  F0{}
  F1{}
  F2{}

type B8 is Data:
  E0{}
  E1{}
  E2{}
  E3{}
  E4{}
  E5{}
  E6{}
  E7{}

type V24 is Data:
  V24{blk: F3, off: B8}

def f3_add(a: F3, b: F3) -> F3:
  match a b:
    case F0{} b: b
    case F1{} F0{}: F1{}
    case F1{} F1{}: F2{}
    case F1{} F2{}: F0{}
    case F2{} F0{}: F2{}
    case F2{} F1{}: F0{}
    case F2{} F2{}: F1{}

def f3_neg(a: F3) -> F3:
  match a:
    case F0{}: F0{}
    case F1{}: F2{}
    case F2{}: F1{}

def f3_sub(a: F3, b: F3) -> F3: f3_add(a, f3_neg(b))

def f3_mul(a: F3, b: F3) -> F3:
  match a b:
    case F0{} _: F0{}
    case _ F0{}: F0{}
    case F1{} b: b
    case F2{} F1{}: F2{}
    case F2{} F2{}: F1{}

def f3_cmp(a: F3, b: F3) -> Cmp:
  match a b:
    case F0{} F0{}: EQ{}
    case F0{} _: LT{}
    case F1{} F0{}: GT{}
    case F1{} F1{}: EQ{}
    case F1{} F2{}: LT{}
    case F2{} F2{}: EQ{}
    case F2{} _: GT{}

def f3_eq(a: F3, b: F3) -> Bool: Cmp.is_eq(f3_cmp(a, b))

def f3_eq_sound(+a: F3, +b: F3, h: {f3_eq(a, b) == True{} : Bool}) -> {a == b : F3}:
  match a b h:
    case F0{} F0{} _: {==}
    case F1{} F1{} _: {==}
    case F2{} F2{} _: {==}
    case F0{} F1{} hf: B.Empty.elim({F0{} == F1{} : F3}, B.Bool.false_ne_true(hf))
    case F0{} F2{} hf: B.Empty.elim({F0{} == F2{} : F3}, B.Bool.false_ne_true(hf))
    case F1{} F0{} hf: B.Empty.elim({F1{} == F0{} : F3}, B.Bool.false_ne_true(hf))
    case F1{} F2{} hf: B.Empty.elim({F1{} == F2{} : F3}, B.Bool.false_ne_true(hf))
    case F2{} F0{} hf: B.Empty.elim({F2{} == F0{} : F3}, B.Bool.false_ne_true(hf))
    case F2{} F1{} hf: B.Empty.elim({F2{} == F1{} : F3}, B.Bool.false_ne_true(hf))

def b8_idx(o: B8) -> Nat:
  match o:
    case E0{}: 0n
    case E1{}: 1n
    case E2{}: 2n
    case E3{}: 3n
    case E4{}: 4n
    case E5{}: 5n
    case E6{}: 6n
    case E7{}: 7n

def b8_of_idx(n: Nat) -> B8:
  match n:
    case 0n: E0{}
    case 1n: E1{}
    case 2n: E2{}
    case 3n: E3{}
    case 4n: E4{}
    case 5n: E5{}
    case 6n: E6{}
    case _: E7{}

def b8_of_idx_left(+o: B8) -> {b8_of_idx(b8_idx(o)) == o : B8}:
  match o:
    case E0{}: {==}
    case E1{}: {==}
    case E2{}: {==}
    case E3{}: {==}
    case E4{}: {==}
    case E5{}: {==}
    case E6{}: {==}
    case E7{}: {==}

def nat_cmp_b(a: Nat, b: Nat) -> Cmp:
  match a b:
    case 0n 0n: EQ{}
    case 0n 1n+_: LT{}
    case 1n+_ 0n: GT{}
    case 1n+p 1n+q: nat_cmp_b(p, q)

def nat_eq_sound(+a: Nat, +b: Nat, h: {Cmp.is_eq(nat_cmp_b(a, b)) == True{} : Bool}) -> {a == b : Nat}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+q hf: B.Empty.elim({0n == 1n+q : Nat}, B.Bool.false_ne_true(hf))
    case 1n+p 0n hf: B.Empty.elim({1n+p == 0n : Nat}, B.Bool.false_ne_true(hf))
    case 1n+p 1n+q h: Equal.cong(Nat, Nat, t => 1n+t, p, q, nat_eq_sound(p, q, h))

def b8_eq(a: B8, b: B8) -> Bool: Cmp.is_eq(nat_cmp_b(b8_idx(a), b8_idx(b)))

def b8_eq_sound(+a: B8, +b: B8, h: {b8_eq(a, b) == True{} : Bool}) -> {a == b : B8}:
  Equal.trans(B8, a, b8_of_idx(b8_idx(a)), b,
    Equal.sym(B8, b8_of_idx(b8_idx(a)), a, b8_of_idx_left(a)),
    Equal.trans(B8, b8_of_idx(b8_idx(a)), b8_of_idx(b8_idx(b)), b,
      Equal.cong(Nat, B8, n => b8_of_idx(n), b8_idx(a), b8_idx(b), nat_eq_sound(b8_idx(a), b8_idx(b), h)),
      b8_of_idx_left(b)))

def v24_le(u: V24, v: V24) -> Bool:
  V24{b1, o1} = u
  V24{b2, o2} = v
  Cmp.is_le(cmp_then(f3_cmp(b1, b2), nat_cmp_b(b8_idx(o1), b8_idx(o2))))

def v24_eq_bool(u: V24, v: V24) -> Bool:
  V24{b1, o1} = u
  V24{b2, o2} = v
  Bool.and(f3_eq(b1, b2), b8_eq(o1, o2))

def v24_cong(-b1: F3, -b2: F3, -o1: B8, -o2: B8, hb: {b1 == b2 : F3}, ho: {o1 == o2 : B8}) -> {V24{b1, o1} == V24{b2, o2} : V24}:
  %hb : {V24{b1, o1} == V24{_, o2} : V24}
  %ho : {V24{b1, o1} == V24{b1, _} : V24}
  {==}

def v24_eq_sound(+u: V24, +v: V24, h: {v24_eq_bool(u, v) == True{} : Bool}) -> {u == v : V24}:
  match u v h:
    case V24{+b1, +o1} V24{+b2, +o2} +h:
      v24_cong(b1, b2, o1, o2,
        f3_eq_sound(b1, b2, B.Bool.and_left(f3_eq(b1, b2), b8_eq(o1, o2), h)),
        b8_eq_sound(o1, o2, B.Bool.and_right(f3_eq(b1, b2), b8_eq(o1, o2), h)))

def pos_mod3(p: B.Pos) -> F3:
  match p:
    case B.P1{}: F1{}
    case B.P0{q}: f3_mul(F2{}, pos_mod3(q))
    case B.PI{q}: f3_add(f3_mul(F2{}, pos_mod3(q)), F1{})

def bnat_mod3(n: B.BNat) -> F3:
  match n:
    case B.BZ{}: F0{}
    case B.BP{p}: pos_mod3(p)

def z_mod3(z: B.Z) -> F3:
  B.Z{p, n} = z
  f3_sub(bnat_mod3(p), bnat_mod3(n))

type Mat3 is Data:
  M3{m00: F3, m01: F3, m10: F3, m11: F3}

def mat3_neg(m: Mat3) -> Mat3:
  M3{a, b, c, d} = m
  M3{f3_neg(a), f3_neg(b), f3_neg(c), f3_neg(d)}

def mat3_mul(+x: Mat3, +y: Mat3) -> Mat3:
  M3{a, b, c, d} = x
  M3{e, f, g, h} = y
  M3{f3_add(f3_mul(a, e), f3_mul(b, g)), f3_add(f3_mul(a, f), f3_mul(b, h)),
     f3_add(f3_mul(c, e), f3_mul(d, g)), f3_add(f3_mul(c, f), f3_mul(d, h))}

def mat3_det(+m: Mat3) -> F3:
  M3{a, b, c, d} = m
  f3_sub(f3_mul(a, d), f3_mul(b, c))

def mat3_canon_pick(entry: F3, m: Mat3, next: Mat3) -> Mat3:
  match entry:
    case F0{}: next
    case F1{}: m
    case F2{}: mat3_neg(m)

def mat3_canon(+m: Mat3) -> Mat3:
  M3{a, b, c, d} = m
  mat3_canon_pick(a, m, mat3_canon_pick(b, m, mat3_canon_pick(c, m, mat3_canon_pick(d, m, m))))

def mat3_eq(+x: Mat3, +y: Mat3) -> Bool:
  M3{a, b, c, d} = x
  M3{e, f, g, h} = y
  Bool.and(f3_eq(a, e), Bool.and(f3_eq(b, f), Bool.and(f3_eq(c, g), f3_eq(d, h))))

# LPS homomorphism H(Z) -> M_2(F_3) with x = 1, y = 1 (x^2 + y^2 = -1 mod 3)
def q_to_mat3(+q: IQuat) -> Mat3:
  IQ{a0, a1, a2, a3} = q
  +r0 = z_mod3(a0)
  +r1 = z_mod3(a1)
  +r2 = z_mod3(a2)
  +r3 = z_mod3(a3)
  M3{f3_add(f3_add(r0, r1), r3), f3_add(f3_add(f3_neg(r1), r2), r3),
     f3_add(f3_sub(f3_neg(r1), r2), r3), f3_sub(f3_sub(r0, r1), r3)}

def blk_V24(+b: F3, rest: List<&2, V24>) -> List<&2, V24>:
  Con{V24{b, E0{}}, Con{V24{b, E1{}}, Con{V24{b, E2{}}, Con{V24{b, E3{}},
  Con{V24{b, E4{}}, Con{V24{b, E5{}}, Con{V24{b, E6{}}, Con{V24{b, E7{}}, rest}}}}}}}}

def all_V24() -> List<&2, V24>:
  blk_V24(F0{}, blk_V24(F1{}, blk_V24(F2{}, Nil{})))

def list_all_blk_pick(~p: @+u: V24 -> Bool, +b: F3, +o: B8,
  +h0: {p(V24{b, E0{}}) == True{} : Bool}, +h1: {p(V24{b, E1{}}) == True{} : Bool},
  +h2: {p(V24{b, E2{}}) == True{} : Bool}, +h3: {p(V24{b, E3{}}) == True{} : Bool},
  +h4: {p(V24{b, E4{}}) == True{} : Bool}, +h5: {p(V24{b, E5{}}) == True{} : Bool},
  +h6: {p(V24{b, E6{}}) == True{} : Bool}, +h7: {p(V24{b, E7{}}) == True{} : Bool}) -> {p(V24{b, o}) == True{} : Bool}:
  match o:
    case E0{}: h0
    case E1{}: h1
    case E2{}: h2
    case E3{}: h3
    case E4{}: h4
    case E5{}: h5
    case E6{}: h6
    case E7{}: h7

def list_all_blk_at(~p: @+u: V24 -> Bool, +b: F3, +rest: List<&2, V24>, +o: B8,
  +h: {list_all0(~V24, ~p, blk_V24(b, rest)) == True{} : Bool}) -> {p(V24{b, o}) == True{} : Bool}:
  +t7 = {Con{V24{b, E7{}}, rest} : List<&2, V24>}
  +t6 = {Con{V24{b, E6{}}, t7} : List<&2, V24>}
  +t5 = {Con{V24{b, E5{}}, t6} : List<&2, V24>}
  +t4 = {Con{V24{b, E4{}}, t5} : List<&2, V24>}
  +t3 = {Con{V24{b, E3{}}, t4} : List<&2, V24>}
  +t2 = {Con{V24{b, E2{}}, t3} : List<&2, V24>}
  +t1 = {Con{V24{b, E1{}}, t2} : List<&2, V24>}
  +r1 = B.Bool.and_right(p(V24{b, E0{}}), list_all0(~V24, ~p, t1), h)
  +r2 = B.Bool.and_right(p(V24{b, E1{}}), list_all0(~V24, ~p, t2), r1)
  +r3 = B.Bool.and_right(p(V24{b, E2{}}), list_all0(~V24, ~p, t3), r2)
  +r4 = B.Bool.and_right(p(V24{b, E3{}}), list_all0(~V24, ~p, t4), r3)
  +r5 = B.Bool.and_right(p(V24{b, E4{}}), list_all0(~V24, ~p, t5), r4)
  +r6 = B.Bool.and_right(p(V24{b, E5{}}), list_all0(~V24, ~p, t6), r5)
  +r7 = B.Bool.and_right(p(V24{b, E6{}}), list_all0(~V24, ~p, t7), r6)
  list_all_blk_pick(~p, b, o,
    B.Bool.and_left(p(V24{b, E0{}}), list_all0(~V24, ~p, t1), h),
    B.Bool.and_left(p(V24{b, E1{}}), list_all0(~V24, ~p, t2), r1),
    B.Bool.and_left(p(V24{b, E2{}}), list_all0(~V24, ~p, t3), r2),
    B.Bool.and_left(p(V24{b, E3{}}), list_all0(~V24, ~p, t4), r3),
    B.Bool.and_left(p(V24{b, E4{}}), list_all0(~V24, ~p, t5), r4),
    B.Bool.and_left(p(V24{b, E5{}}), list_all0(~V24, ~p, t6), r5),
    B.Bool.and_left(p(V24{b, E6{}}), list_all0(~V24, ~p, t7), r6),
    B.Bool.and_left(p(V24{b, E7{}}), list_all0(~V24, ~p, rest), r7))

def list_all_blk_tail(~p: @+u: V24 -> Bool, +b: F3, +rest: List<&2, V24>,
  h: {list_all0(~V24, ~p, blk_V24(b, rest)) == True{} : Bool}) -> {list_all0(~V24, ~p, rest) == True{} : Bool}:
  +t7 = {Con{V24{b, E7{}}, rest} : List<&2, V24>}
  +t6 = {Con{V24{b, E6{}}, t7} : List<&2, V24>}
  +t5 = {Con{V24{b, E5{}}, t6} : List<&2, V24>}
  +t4 = {Con{V24{b, E4{}}, t5} : List<&2, V24>}
  +t3 = {Con{V24{b, E3{}}, t4} : List<&2, V24>}
  +t2 = {Con{V24{b, E2{}}, t3} : List<&2, V24>}
  +t1 = {Con{V24{b, E1{}}, t2} : List<&2, V24>}
  +r1 = B.Bool.and_right(p(V24{b, E0{}}), list_all0(~V24, ~p, t1), h)
  +r2 = B.Bool.and_right(p(V24{b, E1{}}), list_all0(~V24, ~p, t2), r1)
  +r3 = B.Bool.and_right(p(V24{b, E2{}}), list_all0(~V24, ~p, t3), r2)
  +r4 = B.Bool.and_right(p(V24{b, E3{}}), list_all0(~V24, ~p, t4), r3)
  +r5 = B.Bool.and_right(p(V24{b, E4{}}), list_all0(~V24, ~p, t5), r4)
  +r6 = B.Bool.and_right(p(V24{b, E5{}}), list_all0(~V24, ~p, t6), r5)
  +r7 = B.Bool.and_right(p(V24{b, E6{}}), list_all0(~V24, ~p, t7), r6)
  B.Bool.and_right(p(V24{b, E7{}}), list_all0(~V24, ~p, rest), r7)

def list_all_v24_at(~p: @+u: V24 -> Bool, h: {list_all0(~V24, ~p, all_V24()) == True{} : Bool}, +u: V24) -> {p(u) == True{} : Bool}:
  match u:
    case V24{F0{}, o}: list_all_blk_at(~p, F0{}, blk_V24(F1{}, blk_V24(F2{}, Nil{})), o, h)
    case V24{F1{}, o}: list_all_blk_at(~p, F1{}, blk_V24(F2{}, Nil{}), o, list_all_blk_tail(~p, F0{}, blk_V24(F1{}, blk_V24(F2{}, Nil{})), h))
    case V24{F2{}, o}: list_all_blk_at(~p, F2{}, Nil{}, o, list_all_blk_tail(~p, F1{}, blk_V24(F2{}, Nil{}), list_all_blk_tail(~p, F0{}, blk_V24(F1{}, blk_V24(F2{}, Nil{})), h)))

def v24_to_mat3(u: V24) -> Mat3:
  match u:
    case V24{F0{}, E0{}}: M3{F0{}, F1{}, F1{}, F0{}}
    case V24{F0{}, E1{}}: M3{F0{}, F1{}, F1{}, F1{}}
    case V24{F0{}, E2{}}: M3{F0{}, F1{}, F1{}, F2{}}
    case V24{F0{}, E3{}}: M3{F0{}, F1{}, F2{}, F0{}}
    case V24{F0{}, E4{}}: M3{F0{}, F1{}, F2{}, F1{}}
    case V24{F0{}, E5{}}: M3{F0{}, F1{}, F2{}, F2{}}
    case V24{F0{}, E6{}}: M3{F1{}, F0{}, F0{}, F1{}}
    case V24{F0{}, E7{}}: M3{F1{}, F0{}, F0{}, F2{}}
    case V24{F1{}, E0{}}: M3{F1{}, F0{}, F1{}, F1{}}
    case V24{F1{}, E1{}}: M3{F1{}, F0{}, F1{}, F2{}}
    case V24{F1{}, E2{}}: M3{F1{}, F0{}, F2{}, F1{}}
    case V24{F1{}, E3{}}: M3{F1{}, F0{}, F2{}, F2{}}
    case V24{F1{}, E4{}}: M3{F1{}, F1{}, F0{}, F1{}}
    case V24{F1{}, E5{}}: M3{F1{}, F1{}, F0{}, F2{}}
    case V24{F1{}, E6{}}: M3{F1{}, F1{}, F1{}, F0{}}
    case V24{F1{}, E7{}}: M3{F1{}, F1{}, F1{}, F2{}}
    case V24{F2{}, E0{}}: M3{F1{}, F1{}, F2{}, F0{}}
    case V24{F2{}, E1{}}: M3{F1{}, F1{}, F2{}, F1{}}
    case V24{F2{}, E2{}}: M3{F1{}, F2{}, F0{}, F1{}}
    case V24{F2{}, E3{}}: M3{F1{}, F2{}, F0{}, F2{}}
    case V24{F2{}, E4{}}: M3{F1{}, F2{}, F1{}, F0{}}
    case V24{F2{}, E5{}}: M3{F1{}, F2{}, F1{}, F1{}}
    case V24{F2{}, E6{}}: M3{F1{}, F2{}, F2{}, F0{}}
    case V24{F2{}, E7{}}: M3{F1{}, F2{}, F2{}, F2{}}

def bip_X53(u: V24) -> Bool: f3_eq(mat3_det(v24_to_mat3(u)), F1{})

type Nbs6 is Data:
  N6{n0: V24, n1: V24, n2: V24, n3: V24, n4: V24, n5: V24}

def adj_X53(u: V24) -> Nbs6:
  match u:
    case V24{F0{}, E0{}}: N6{V24{F2{}, E2{}}, V24{F1{}, E0{}}, V24{F1{}, E7{}}, V24{F2{}, E7{}}, V24{F1{}, E4{}}, V24{F1{}, E2{}}}
    case V24{F0{}, E1{}}: N6{V24{F2{}, E4{}}, V24{F1{}, E2{}}, V24{F2{}, E0{}}, V24{F2{}, E2{}}, V24{F1{}, E7{}}, V24{F0{}, E6{}}}
    case V24{F0{}, E2{}}: N6{V24{F2{}, E7{}}, V24{F0{}, E6{}}, V24{F1{}, E4{}}, V24{F2{}, E4{}}, V24{F2{}, E0{}}, V24{F1{}, E0{}}}
    case V24{F0{}, E3{}}: N6{V24{F2{}, E3{}}, V24{F1{}, E3{}}, V24{F2{}, E1{}}, V24{F2{}, E5{}}, V24{F1{}, E5{}}, V24{F1{}, E1{}}}
    case V24{F0{}, E4{}}: N6{V24{F2{}, E5{}}, V24{F0{}, E7{}}, V24{F1{}, E5{}}, V24{F2{}, E6{}}, V24{F1{}, E6{}}, V24{F1{}, E3{}}}
    case V24{F0{}, E5{}}: N6{V24{F2{}, E6{}}, V24{F1{}, E1{}}, V24{F1{}, E6{}}, V24{F2{}, E3{}}, V24{F2{}, E1{}}, V24{F0{}, E7{}}}
    case V24{F0{}, E6{}}: N6{V24{F0{}, E2{}}, V24{F1{}, E6{}}, V24{F2{}, E5{}}, V24{F2{}, E1{}}, V24{F0{}, E1{}}, V24{F2{}, E6{}}}
    case V24{F0{}, E7{}}: N6{V24{F0{}, E4{}}, V24{F2{}, E0{}}, V24{F2{}, E7{}}, V24{F1{}, E7{}}, V24{F0{}, E5{}}, V24{F2{}, E4{}}}
    case V24{F1{}, E0{}}: N6{V24{F0{}, E0{}}, V24{F2{}, E1{}}, V24{F2{}, E6{}}, V24{F1{}, E5{}}, V24{F0{}, E2{}}, V24{F2{}, E3{}}}
    case V24{F1{}, E1{}}: N6{V24{F0{}, E5{}}, V24{F1{}, E4{}}, V24{F2{}, E2{}}, V24{F2{}, E0{}}, V24{F0{}, E3{}}, V24{F2{}, E7{}}}
    case V24{F1{}, E2{}}: N6{V24{F0{}, E1{}}, V24{F1{}, E5{}}, V24{F2{}, E3{}}, V24{F1{}, E6{}}, V24{F0{}, E0{}}, V24{F2{}, E5{}}}
    case V24{F1{}, E3{}}: N6{V24{F0{}, E3{}}, V24{F1{}, E7{}}, V24{F2{}, E4{}}, V24{F1{}, E4{}}, V24{F0{}, E4{}}, V24{F2{}, E2{}}}
    case V24{F1{}, E4{}}: N6{V24{F1{}, E1{}}, V24{F2{}, E6{}}, V24{F1{}, E3{}}, V24{F0{}, E2{}}, V24{F2{}, E5{}}, V24{F0{}, E0{}}}
    case V24{F1{}, E5{}}: N6{V24{F1{}, E2{}}, V24{F2{}, E4{}}, V24{F1{}, E0{}}, V24{F0{}, E4{}}, V24{F2{}, E7{}}, V24{F0{}, E3{}}}
    case V24{F1{}, E6{}}: N6{V24{F0{}, E6{}}, V24{F2{}, E7{}}, V24{F1{}, E2{}}, V24{F0{}, E5{}}, V24{F2{}, E2{}}, V24{F0{}, E4{}}}
    case V24{F1{}, E7{}}: N6{V24{F1{}, E3{}}, V24{F2{}, E3{}}, V24{F0{}, E7{}}, V24{F0{}, E0{}}, V24{F2{}, E6{}}, V24{F0{}, E1{}}}
    case V24{F2{}, E0{}}: N6{V24{F0{}, E7{}}, V24{F2{}, E5{}}, V24{F1{}, E1{}}, V24{F0{}, E1{}}, V24{F2{}, E3{}}, V24{F0{}, E2{}}}
    case V24{F2{}, E1{}}: N6{V24{F1{}, E0{}}, V24{F2{}, E2{}}, V24{F0{}, E6{}}, V24{F0{}, E3{}}, V24{F2{}, E4{}}, V24{F0{}, E5{}}}
    case V24{F2{}, E2{}}: N6{V24{F2{}, E1{}}, V24{F0{}, E0{}}, V24{F0{}, E1{}}, V24{F1{}, E1{}}, V24{F1{}, E3{}}, V24{F1{}, E6{}}}
    case V24{F2{}, E3{}}: N6{V24{F1{}, E7{}}, V24{F0{}, E3{}}, V24{F0{}, E5{}}, V24{F1{}, E2{}}, V24{F1{}, E0{}}, V24{F2{}, E0{}}}
    case V24{F2{}, E4{}}: N6{V24{F1{}, E5{}}, V24{F0{}, E1{}}, V24{F0{}, E2{}}, V24{F1{}, E3{}}, V24{F0{}, E7{}}, V24{F2{}, E1{}}}
    case V24{F2{}, E5{}}: N6{V24{F2{}, E0{}}, V24{F0{}, E4{}}, V24{F0{}, E3{}}, V24{F0{}, E6{}}, V24{F1{}, E2{}}, V24{F1{}, E4{}}}
    case V24{F2{}, E6{}}: N6{V24{F1{}, E4{}}, V24{F0{}, E5{}}, V24{F0{}, E4{}}, V24{F1{}, E0{}}, V24{F0{}, E6{}}, V24{F1{}, E7{}}}
    case V24{F2{}, E7{}}: N6{V24{F1{}, E6{}}, V24{F0{}, E2{}}, V24{F0{}, E0{}}, V24{F0{}, E7{}}, V24{F1{}, E1{}}, V24{F1{}, E5{}}}

def nbs_at(n: Nbs6, k: Nat) -> V24:
  N6{n0, n1, n2, n3, n4, n5} = n
  match k:
    case 0n: n0
    case 1n: n1
    case 2n: n2
    case 3n: n3
    case 4n: n4
    case _: n5
def step0(u: V24) -> V24: nbs_at(adj_X53(u), 0n)
def step1(u: V24) -> V24: nbs_at(adj_X53(u), 1n)
def step2(u: V24) -> V24: nbs_at(adj_X53(u), 2n)
def step3(u: V24) -> V24: nbs_at(adj_X53(u), 3n)
def step4(u: V24) -> V24: nbs_at(adj_X53(u), 4n)
def step5(u: V24) -> V24: nbs_at(adj_X53(u), 5n)

def nbs_to_list(n: Nbs6) -> List<&2, V24>:
  N6{n0, n1, n2, n3, n4, n5} = n
  Con{n0, Con{n1, Con{n2, Con{n3, Con{n4, Con{n5, Nil{}}}}}}}

def nbs_list(u: V24) -> List<&2, V24>: nbs_to_list(adj_X53(u))

def bool_ne(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} False{}: True{}
    case False{} True{}: True{}
    case _ _: False{}

def count_true(xs: List<&2, Bool>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{True{}, rest}: 1n+count_true(rest)
    case Con{False{}, rest}: count_true(rest)

def list_distinct_v24(xs: List<&2, V24>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{+x, +rest}: Bool.and(list_all(~V24, ~V24, ~(+a => +y => Bool.not(v24_eq_bool(a, y))), x, rest), list_distinct_v24(rest))

def check_mod3_row(+u: V24, nbs: List<&2, V24>, gens: List<&2, IQuat>) -> Bool:
  match nbs gens:
    case Nil{} Nil{}: True{}
    case Con{v, r1} Con{g, r2}:
      Bool.and(mat3_eq(v24_to_mat3(v), mat3_canon(mat3_mul(v24_to_mat3(u), q_to_mat3(g)))), check_mod3_row(u, r1, r2))
    case _ _: False{}

def thm_X53_from_S5_mod3() ->
  B.PAnd<&2, &2,
    {list_all0(~V24, ~(+u => check_mod3_row(u, nbs_list(u), shell_S5())), all_V24()) == True{} : Bool},
    {list_all0(~V24, ~(+u => Bool.not(f3_eq(mat3_det(v24_to_mat3(u)), F0{}))), all_V24()) == True{} : Bool}>:
  B.AndIntro{{==}, {==}}

def thm_X53_6_regular() ->
  B.PAnd<&2, &2, {list_all0(~V24, ~(+u => Bool.and(list_distinct_v24(nbs_list(u)), list_all(~V24, ~V24, ~(+a => +v => Bool.not(v24_eq_bool(a, v))), u, nbs_list(u)))), all_V24()) == True{} : Bool},
  B.PAnd<&2, &2, {list_all0(~V24, ~(+u => Bool.and(v24_eq_bool(step1(step0(u)), u), Bool.and(v24_eq_bool(step3(step2(u)), u), v24_eq_bool(step5(step4(u)), u)))), all_V24()) == True{} : Bool},
  B.PAnd<&2, &2, {list_all0(~V24, ~(+u => list_all(~V24, ~V24, ~(+a => +v => bool_ne(bip_X53(a), bip_X53(v))), u, nbs_list(u))), all_V24()) == True{} : Bool},
                 {count_true(list_map(~V24, ~Bool, ~bip_X53, all_V24())) == 12n : Nat}>>>:
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

# O(1)-indexed 24-element integer vectors for exact minimal polynomial certification
type Vec8Z is Data:
  V8Z{x0: B.Z, x1: B.Z, x2: B.Z, x3: B.Z, x4: B.Z, x5: B.Z, x6: B.Z, x7: B.Z}

type Vec24Z is Data:
  V24Z{b0: Vec8Z, b1: Vec8Z, b2: Vec8Z}

type SubZEnv is Data:
  SubZEnv{k: B.Z, x: Vec24Z, y: Vec24Z}

def v8z_get(v: Vec8Z, o: B8) -> B.Z:
  V8Z{x0, x1, x2, x3, x4, x5, x6, x7} = v
  match o:
    case E0{}: x0
    case E1{}: x1
    case E2{}: x2
    case E3{}: x3
    case E4{}: x4
    case E5{}: x5
    case E6{}: x6
    case E7{}: x7

def v24z_blk(v: Vec24Z, b: F3) -> Vec8Z:
  V24Z{b0, b1, b2} = v
  match b:
    case F0{}: b0
    case F1{}: b1
    case F2{}: b2

def v24z_get(+v: Vec24Z, u: V24) -> B.Z:
  V24{b, o} = u
  v8z_get(v24z_blk(v, b), o)

def v8z_tab(~E: Data, ~f: @+e: E -> @+o: B8 -> B.Z, +e: E) -> Vec8Z:
  V8Z{f(e, E0{}), f(e, E1{}), f(e, E2{}), f(e, E3{}), f(e, E4{}), f(e, E5{}), f(e, E6{}), f(e, E7{})}

def v24z_tab(~E: Data, ~f: @+e: E -> @+u: V24 -> B.Z, +e: E) -> Vec24Z:
  V24Z{v8z_tab(~E, ~(+e0 => +o => f(e0, V24{F0{}, o})), e),
       v8z_tab(~E, ~(+e0 => +o => f(e0, V24{F1{}, o})), e),
       v8z_tab(~E, ~(+e0 => +o => f(e0, V24{F2{}, o})), e)}

def v8z_get_tab(~E: Data, ~f: @+e: E -> @+o: B8 -> B.Z, +e: E, +o: B8) -> {v8z_get(v8z_tab(~E, ~f, e), o) == f(e, o) : B.Z}:
  match o:
    case E0{}: {==}
    case E1{}: {==}
    case E2{}: {==}
    case E3{}: {==}
    case E4{}: {==}
    case E5{}: {==}
    case E6{}: {==}
    case E7{}: {==}

def v24z_get_tab(~E: Data, ~f: @+e: E -> @+u: V24 -> B.Z, +e: E, +u: V24) -> {v24z_get(v24z_tab(~E, ~f, e), u) == f(e, u) : B.Z}:
  match u:
    case V24{F0{}, o}: v8z_get_tab(~E, ~(+e0 => +x => f(e0, V24{F0{}, x})), e, o)
    case V24{F1{}, o}: v8z_get_tab(~E, ~(+e0 => +x => f(e0, V24{F1{}, x})), e, o)
    case V24{F2{}, o}: v8z_get_tab(~E, ~(+e0 => +x => f(e0, V24{F2{}, x})), e, o)

def kron_z(b: Bool) -> B.Z:
  match b:
    case True{}: z1()
    case False{}: z0()

def sub_z_at(env: SubZEnv, +u: V24) -> B.Z:
  SubZEnv{k, x, y} = env
  B.Z.norm(B.Z.sub(v24z_get(x, u), B.Z.mul(k, v24z_get(y, u))))

def sub_env_tab(+env: SubZEnv) -> Vec24Z:
  match env:
    case SubZEnv{k, V24Z{b0, b1, b2}, y}: v24z_tab(~SubZEnv, ~(+e0 => +w => sub_z_at(e0, w)), SubZEnv{k, V24Z{b0, b1, b2}, y})

def v24z_get_sub_env_tab(+env: SubZEnv, +u: V24) -> {v24z_get(sub_env_tab(env), u) == sub_z_at(env, u) : B.Z}:
  match env:
    case SubZEnv{k, V24Z{b0, b1, b2}, y}: v24z_get_tab(~SubZEnv, ~(+e0 => +w => sub_z_at(e0, w)), SubZEnv{k, V24Z{b0, b1, b2}, y}, u)

def v24z_zero() -> Vec24Z: v24z_tab(~Bool, ~(+_ => +_ => z0()), True{})

def v24z_basis(+i: V24) -> Vec24Z:
  match i:
    case V24{b, o}: v24z_tab(~V24, ~(+i0 => +u => kron_z(v24_eq_bool(u, i0))), V24{b, o})

def v24z_get_basis(+i: V24, +u: V24) -> {v24z_get(v24z_basis(i), u) == kron_z(v24_eq_bool(u, i)) : B.Z}:
  match i:
    case V24{b, o}: v24z_get_tab(~V24, ~(+j => +w => kron_z(v24_eq_bool(w, j))), V24{b, o}, u)

def v24z_sub_scale(+k: B.Z, +x: Vec24Z, +y: Vec24Z) -> Vec24Z:
  sub_env_tab(SubZEnv{k, x, y})

def sum6_z_nbs(+v: Vec24Z, nbs: Nbs6) -> B.Z:
  match nbs:
    case N6{n0, n1, n2, n3, n4, n5}:
      B.Z.norm(B.Z.add(B.Z.add(v24z_get(v, n0), v24z_get(v, n1)),
        B.Z.add(B.Z.add(v24z_get(v, n2), v24z_get(v, n3)), B.Z.add(v24z_get(v, n4), v24z_get(v, n5)))))

def sum6_z(+v: Vec24Z, u: V24) -> B.Z: sum6_z_nbs(v, adj_X53(u))

def apply_X53_Z(+v: Vec24Z) -> Vec24Z:
  match v:
    case V24Z{b0, b1, b2}: v24z_tab(~Vec24Z, ~(+w => +u => sum6_z(w, u)), V24Z{b0, b1, b2})

def apply_X53(+v: Vec24Z) -> Vec24Z: apply_X53_Z(v)

def v24z_get_apply_X53(+w: Vec24Z, +u: V24) -> {v24z_get(apply_X53_Z(w), u) == sum6_z(w, u) : B.Z}:
  match w:
    case V24Z{b0, b1, b2}: v24z_get_tab(~Vec24Z, ~(+w0 => +u0 => sum6_z(w0, u0)), V24Z{b0, b1, b2}, u)

# Exact polynomial operator P(A) = A * (A^2 - 4*I) * (A^2 - 36*I)
def poly_X53_Z(+v: Vec24Z) -> Vec24Z:
  +v1 = v24z_sub_scale(z36(), apply_X53_Z(apply_X53_Z(v)), v)
  +v2 = v24z_sub_scale(z4(), apply_X53_Z(apply_X53_Z(v1)), v1)
  apply_X53_Z(v2)

# EXACT MINIMAL POLYNOMIAL CERTIFICATE ON ALL 24 BASIS VECTORS e_0 .. e_23!
def thm_X53_min_poly(+i: V24) -> {poly_X53_Z(v24z_basis(i)) == v24z_zero() : Vec24Z}:
  match i:
    case V24{F0{}, E0{}}: {==}
    case V24{F0{}, E1{}}: {==}
    case V24{F0{}, E2{}}: {==}
    case V24{F0{}, E3{}}: {==}
    case V24{F0{}, E4{}}: {==}
    case V24{F0{}, E5{}}: {==}
    case V24{F0{}, E6{}}: {==}
    case V24{F0{}, E7{}}: {==}
    case V24{F1{}, E0{}}: {==}
    case V24{F1{}, E1{}}: {==}
    case V24{F1{}, E2{}}: {==}
    case V24{F1{}, E3{}}: {==}
    case V24{F1{}, E4{}}: {==}
    case V24{F1{}, E5{}}: {==}
    case V24{F1{}, E6{}}: {==}
    case V24{F1{}, E7{}}: {==}
    case V24{F2{}, E0{}}: {==}
    case V24{F2{}, E1{}}: {==}
    case V24{F2{}, E2{}}: {==}
    case V24{F2{}, E3{}}: {==}
    case V24{F2{}, E4{}}: {==}
    case V24{F2{}, E5{}}: {==}
    case V24{F2{}, E6{}}: {==}
    case V24{F2{}, E7{}}: {==}

# Exact rational adjacency operator `apply_X53_Q` and self-adjointness `<A c, v> == <c, A v>`
def apply_X53_Q_nbs(~E: Data, ~v: @+e: E -> @+u: V24 -> B.Q, +e: E, nbs: Nbs6) -> B.Q:
  match nbs:
    case N6{n0, n1, n2, n3, n4, n5}:
      B.Q.add(B.Q.add(v(e, n0), v(e, n1)), B.Q.add(B.Q.add(v(e, n2), v(e, n3)), B.Q.add(v(e, n4), v(e, n5))))

def apply_X53_Q_env(~E: Data, ~v: @+e: E -> @+u: V24 -> B.Q, +e: E, u: V24) -> B.Q:
  apply_X53_Q_nbs(~E, ~v, e, adj_X53(u))

def apply_X53_Q(~v: @+u: V24 -> B.Q, u: V24) -> B.Q:
  apply_X53_Q_env(~Bool, ~(+_ => +x => v(x)), True{}, u)

def dot24_list(~E: Data, ~c: @+e: E -> @+u: V24 -> B.Q, ~v: @+u: V24 -> B.Q, +e: E, vs: List<&2, V24>) -> B.Q:
  sum_val(~V24, ~E, ~(+e0 => +u => B.Q.mul(c(e0, u), v(u))), e, vs)

def dot24(~E: Data, ~c: @+e: E -> @+u: V24 -> B.Q, ~v: @+u: V24 -> B.Q, +e: E) -> B.Q:
  dot24_list(~E, ~c, ~v, e, all_V24())

def dot24_reidx(~E1: Data, ~E2: Data, ~f: @+e: E1 -> E2, ~c: @+e: E2 -> @+u: V24 -> B.Q, ~v: @+u: V24 -> B.Q,
  +e1: E1, +vs: List<&2, V24>) ->
  B.Q.eq(dot24_list(~E2, ~c, ~v, f(e1), vs), dot24_list(~E1, ~(+e => +u => c(f(e), u)), ~v, e1, vs)):
  match vs:
    case Nil{}: B.Q.eq_refl(B.Q.zero())
    case Con{+u, rest}:
      B.Q.add_congr(B.Q.mul(c(f(e1), u), v(u)), B.Q.mul(c(f(e1), u), v(u)),
        dot24_list(~E2, ~c, ~v, f(e1), rest), dot24_list(~E1, ~(+e => +x => c(f(e), x)), ~v, e1, rest),
        B.Q.eq_refl(B.Q.mul(c(f(e1), u), v(u))), dot24_reidx(~E1, ~E2, ~f, ~c, ~v, e1, rest))

def dot24_add_l(~E: Data, ~c1: @+e: E -> @+u: V24 -> B.Q, ~c2: @+e: E -> @+u: V24 -> B.Q, ~v: @+u: V24 -> B.Q, +e: E, +vs: List<&2, V24>) ->
  B.Q.eq(dot24_list(~E, ~(+e0 => +u => B.Q.add(c1(e0, u), c2(e0, u))), ~v, e, vs), B.Q.add(dot24_list(~E, ~c1, ~v, e, vs), dot24_list(~E, ~c2, ~v, e, vs))):
  match vs:
    case Nil{}: B.Q.eq_sym(B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(), B.Q.add_zero_r(B.Q.zero()))
    case Con{+u, rest}:
      B.Q.eq_trans(B.Q.add(B.Q.mul(B.Q.add(c1(e, u), c2(e, u)), v(u)), dot24_list(~E, ~(+e0 => +x => B.Q.add(c1(e0, x), c2(e0, x))), ~v, e, rest)),
        B.Q.add(B.Q.add(B.Q.mul(c1(e, u), v(u)), B.Q.mul(c2(e, u), v(u))), B.Q.add(dot24_list(~E, ~c1, ~v, e, rest), dot24_list(~E, ~c2, ~v, e, rest))),
        B.Q.add(B.Q.add(B.Q.mul(c1(e, u), v(u)), dot24_list(~E, ~c1, ~v, e, rest)), B.Q.add(B.Q.mul(c2(e, u), v(u)), dot24_list(~E, ~c2, ~v, e, rest))),
        B.Q.add_congr(B.Q.mul(B.Q.add(c1(e, u), c2(e, u)), v(u)), B.Q.add(B.Q.mul(c1(e, u), v(u)), B.Q.mul(c2(e, u), v(u))),
          dot24_list(~E, ~(+e0 => +x => B.Q.add(c1(e0, x), c2(e0, x))), ~v, e, rest), B.Q.add(dot24_list(~E, ~c1, ~v, e, rest), dot24_list(~E, ~c2, ~v, e, rest)),
          B.Q.add_mul_r(c1(e, u), c2(e, u), v(u)), dot24_add_l(~E, ~c1, ~c2, ~v, e, rest)),
        B.Q.add4(B.Q.mul(c1(e, u), v(u)), B.Q.mul(c2(e, u), v(u)), dot24_list(~E, ~c1, ~v, e, rest), dot24_list(~E, ~c2, ~v, e, rest)))

def dot24_add_r(~E: Data, ~c: @+e: E -> @+u: V24 -> B.Q, ~v1: @+u: V24 -> B.Q, ~v2: @+u: V24 -> B.Q, +e: E, +vs: List<&2, V24>) ->
  B.Q.eq(dot24_list(~E, ~c, ~(+u => B.Q.add(v1(u), v2(u))), e, vs), B.Q.add(dot24_list(~E, ~c, ~v1, e, vs), dot24_list(~E, ~c, ~v2, e, vs))):
  match vs:
    case Nil{}: B.Q.eq_sym(B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(), B.Q.add_zero_r(B.Q.zero()))
    case Con{+u, rest}:
      B.Q.eq_trans(B.Q.add(B.Q.mul(c(e, u), B.Q.add(v1(u), v2(u))), dot24_list(~E, ~c, ~(+x => B.Q.add(v1(x), v2(x))), e, rest)),
        B.Q.add(B.Q.add(B.Q.mul(c(e, u), v1(u)), B.Q.mul(c(e, u), v2(u))), B.Q.add(dot24_list(~E, ~c, ~v1, e, rest), dot24_list(~E, ~c, ~v2, e, rest))),
        B.Q.add(B.Q.add(B.Q.mul(c(e, u), v1(u)), dot24_list(~E, ~c, ~v1, e, rest)), B.Q.add(B.Q.mul(c(e, u), v2(u)), dot24_list(~E, ~c, ~v2, e, rest))),
        B.Q.add_congr(B.Q.mul(c(e, u), B.Q.add(v1(u), v2(u))), B.Q.add(B.Q.mul(c(e, u), v1(u)), B.Q.mul(c(e, u), v2(u))),
          dot24_list(~E, ~c, ~(+x => B.Q.add(v1(x), v2(x))), e, rest), B.Q.add(dot24_list(~E, ~c, ~v1, e, rest), dot24_list(~E, ~c, ~v2, e, rest)),
          B.Q.mul_add(c(e, u), v1(u), v2(u)), dot24_add_r(~E, ~c, ~v1, ~v2, e, rest)),
        B.Q.add4(B.Q.mul(c(e, u), v1(u)), B.Q.mul(c(e, u), v2(u)), dot24_list(~E, ~c, ~v1, e, rest), dot24_list(~E, ~c, ~v2, e, rest)))

def dot24_scale_r(~E: Data, ~c: @+e: E -> @+u: V24 -> B.Q, ~v: @+u: V24 -> B.Q, ~k: B.Q, +e: E, +vs: List<&2, V24>) ->
  B.Q.eq(dot24_list(~E, ~c, ~(+u => B.Q.mul(k, v(u))), e, vs), B.Q.mul(k, dot24_list(~E, ~c, ~v, e, vs))):
  match vs:
    case Nil{}: B.Q.eq_sym(B.Q.mul(k, B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(k))
    case Con{+u, rest}:
      +cu = c(e, u)
      +vu = v(u)
      +s = dot24_list(~E, ~c, ~v, e, rest)
      +env = {Con{cu, Con{k, Con{vu, Con{s, Nil{}}}}} : R.QEnv()}
      B.Q.eq_trans(B.Q.add(B.Q.mul(cu, B.Q.mul(k, vu)), dot24_list(~E, ~c, ~(+x => B.Q.mul(k, v(x))), e, rest)),
        B.Q.add(B.Q.mul(cu, B.Q.mul(k, vu)), B.Q.mul(k, s)), B.Q.mul(k, B.Q.add(B.Q.mul(cu, vu), s)),
        B.Q.add_congr(B.Q.mul(cu, B.Q.mul(k, vu)), B.Q.mul(cu, B.Q.mul(k, vu)),
          dot24_list(~E, ~c, ~(+x => B.Q.mul(k, v(x))), e, rest), B.Q.mul(k, s),
          B.Q.eq_refl(B.Q.mul(cu, B.Q.mul(k, vu))), dot24_scale_r(~E, ~c, ~v, ~k, e, rest)),
        R.Ring.q_eq(env, R.QAdd{R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}}, R.QMul{R.QV{1}, R.QV{3}}},
          R.QMul{R.QV{1}, R.QAdd{R.QMul{R.QV{0}, R.QV{2}}, R.QV{3}}}, {==}))

def dot24_perm_pt(~E: Data, ~f: V24 -> V24, ~g: V24 -> V24, ~c: @+e: E -> @+u: V24 -> B.Q, ~v: @+u: V24 -> B.Q,
  eu: DPair<E, V24>, +t: V24) -> B.Q:
  DPair{e, u} = eu
  B.Q.mul(c(e, t), v(f(u)))

def dot24_perm_step(~E: Data, ~f: V24 -> V24, ~g: V24 -> V24, ~c: @+e: E -> @+u: V24 -> B.Q, ~v: @+u: V24 -> B.Q,
  ~hInv: {list_all0(~V24, ~(+u => v24_eq_bool(g(f(u)), u)), all_V24()) == True{} : Bool},
  +e: E, hPerm: {list_sort(~V24, ~v24_le, list_map(~V24, ~V24, ~f, all_V24())) == all_V24() : List<&2, V24>}) ->
  B.Q.eq(dot24(~E, ~(+e0 => +u => c(e0, g(u))), ~v, e), dot24(~E, ~c, ~(+u => v(f(u))), e)):
  +h1 = B.Q.eq_sym(sum_val(~V24, ~E, ~(+e0 => +w => B.Q.mul(c(e0, g(w)), v(w))), e, list_sort(~V24, ~v24_le, list_map(~V24, ~V24, ~f, all_V24()))),
    sum_val(~V24, ~E, ~(+e0 => +w => B.Q.mul(c(e0, g(w)), v(w))), e, all_V24()),
    q_eq_cong(~List<&2, V24>, ~E, ~(+e0 => +L => sum_val(~V24, ~E, ~(+e1 => +w => B.Q.mul(c(e1, g(w)), v(w))), e0, L)),
      e, list_sort(~V24, ~v24_le, list_map(~V24, ~V24, ~f, all_V24())), all_V24(), hPerm))
  +h4 = sum_val_congr(~V24, ~E, ~(+e0 => +u => B.Q.mul(c(e0, g(f(u))), v(f(u)))), ~(+e0 => +u => B.Q.mul(c(e0, u), v(f(u)))),
    ~(+e0 => +u => q_eq_cong(~V24, ~DPair<E, V24>, ~(+eu => +t => dot24_perm_pt(~E, ~f, ~g, ~c, ~v, eu, t)), DPair{e0, u}, g(f(u)), u,
      v24_eq_sound(g(f(u)), u, list_all_v24_at(~(+w => v24_eq_bool(g(f(w)), w)), hInv, u)))), e, all_V24())
  B.Q.eq_trans(dot24(~E, ~(+e0 => +u => c(e0, g(u))), ~v, e),
    sum_val(~V24, ~E, ~(+e0 => +w => B.Q.mul(c(e0, g(w)), v(w))), e, list_sort(~V24, ~v24_le, list_map(~V24, ~V24, ~f, all_V24()))),
    dot24(~E, ~c, ~(+u => v(f(u))), e), h1,
    B.Q.eq_trans(sum_val(~V24, ~E, ~(+e0 => +w => B.Q.mul(c(e0, g(w)), v(w))), e, list_sort(~V24, ~v24_le, list_map(~V24, ~V24, ~f, all_V24()))),
      sum_val(~V24, ~E, ~(+e0 => +w => B.Q.mul(c(e0, g(w)), v(w))), e, list_map(~V24, ~V24, ~f, all_V24())), dot24(~E, ~c, ~(+u => v(f(u))), e),
      sum_val_sort(~V24, ~E, ~v24_le, ~(+e0 => +w => B.Q.mul(c(e0, g(w)), v(w))), e, list_map(~V24, ~V24, ~f, all_V24())),
      B.Q.eq_trans(sum_val(~V24, ~E, ~(+e0 => +w => B.Q.mul(c(e0, g(w)), v(w))), e, list_map(~V24, ~V24, ~f, all_V24())),
        sum_val(~V24, ~E, ~(+e0 => +u => B.Q.mul(c(e0, g(f(u))), v(f(u)))), e, all_V24()), dot24(~E, ~c, ~(+u => v(f(u))), e),
        sum_val_map(~V24, ~V24, ~E, ~f, ~(+e0 => +w => B.Q.mul(c(e0, g(w)), v(w))), e, all_V24()), h4)))

def dot24_pair(~E: Data, ~f: V24 -> V24, ~g: V24 -> V24, ~c: @+e: E -> @+u: V24 -> B.Q, ~v: @+u: V24 -> B.Q,
  ~hI1: {list_all0(~V24, ~(+u => v24_eq_bool(g(f(u)), u)), all_V24()) == True{} : Bool},
  ~hI2: {list_all0(~V24, ~(+u => v24_eq_bool(f(g(u)), u)), all_V24()) == True{} : Bool}, +e: E,
  hP1: {list_sort(~V24, ~v24_le, list_map(~V24, ~V24, ~f, all_V24())) == all_V24() : List<&2, V24>},
  hP2: {list_sort(~V24, ~v24_le, list_map(~V24, ~V24, ~g, all_V24())) == all_V24() : List<&2, V24>}) ->
  B.Q.eq(dot24(~E, ~(+e0 => +u => B.Q.add(c(e0, f(u)), c(e0, g(u)))), ~v, e), dot24(~E, ~c, ~(+u => B.Q.add(v(f(u)), v(g(u)))), e)):
  B.Q.eq_trans(dot24(~E, ~(+e0 => +u => B.Q.add(c(e0, f(u)), c(e0, g(u)))), ~v, e),
    B.Q.add(dot24(~E, ~(+e0 => +u => c(e0, f(u))), ~v, e), dot24(~E, ~(+e0 => +u => c(e0, g(u))), ~v, e)),
    dot24(~E, ~c, ~(+u => B.Q.add(v(f(u)), v(g(u)))), e),
    dot24_add_l(~E, ~(+e0 => +u => c(e0, f(u))), ~(+e0 => +u => c(e0, g(u))), ~v, e, all_V24()),
    B.Q.eq_trans(B.Q.add(dot24(~E, ~(+e0 => +u => c(e0, f(u))), ~v, e), dot24(~E, ~(+e0 => +u => c(e0, g(u))), ~v, e)),
      B.Q.add(dot24(~E, ~c, ~(+u => v(g(u))), e), dot24(~E, ~c, ~(+u => v(f(u))), e)),
      dot24(~E, ~c, ~(+u => B.Q.add(v(f(u)), v(g(u)))), e),
      B.Q.add_congr(dot24(~E, ~(+e0 => +u => c(e0, f(u))), ~v, e), dot24(~E, ~c, ~(+u => v(g(u))), e),
        dot24(~E, ~(+e0 => +u => c(e0, g(u))), ~v, e), dot24(~E, ~c, ~(+u => v(f(u))), e),
        dot24_perm_step(~E, ~g, ~f, ~c, ~v, ~hI2, e, hP2), dot24_perm_step(~E, ~f, ~g, ~c, ~v, ~hI1, e, hP1)),
      B.Q.eq_trans(B.Q.add(dot24(~E, ~c, ~(+u => v(g(u))), e), dot24(~E, ~c, ~(+u => v(f(u))), e)),
        B.Q.add(dot24(~E, ~c, ~(+u => v(f(u))), e), dot24(~E, ~c, ~(+u => v(g(u))), e)),
        dot24(~E, ~c, ~(+u => B.Q.add(v(f(u)), v(g(u)))), e), B.Q.add_comm(dot24(~E, ~c, ~(+u => v(g(u))), e), dot24(~E, ~c, ~(+u => v(f(u))), e)),
        B.Q.eq_sym(dot24(~E, ~c, ~(+u => B.Q.add(v(f(u)), v(g(u)))), e), B.Q.add(dot24(~E, ~c, ~(+u => v(f(u))), e), dot24(~E, ~c, ~(+u => v(g(u))), e)),
          dot24_add_r(~E, ~c, ~(+u => v(f(u))), ~(+u => v(g(u))), e, all_V24())))))

def dot24_add_adj(~E: Data, ~c1: @+e: E -> @+u: V24 -> B.Q, ~c2: @+e: E -> @+u: V24 -> B.Q,
  ~v1: @+u: V24 -> B.Q, ~v2: @+u: V24 -> B.Q, ~c: @+e: E -> @+u: V24 -> B.Q, ~v: @+u: V24 -> B.Q, +e: E,
  h1: B.Q.eq(dot24(~E, ~c1, ~v, e), dot24(~E, ~c, ~v1, e)), h2: B.Q.eq(dot24(~E, ~c2, ~v, e), dot24(~E, ~c, ~v2, e))) ->
  B.Q.eq(dot24(~E, ~(+e0 => +u => B.Q.add(c1(e0, u), c2(e0, u))), ~v, e), dot24(~E, ~c, ~(+u => B.Q.add(v1(u), v2(u))), e)):
  B.Q.eq_trans(dot24(~E, ~(+e0 => +u => B.Q.add(c1(e0, u), c2(e0, u))), ~v, e), B.Q.add(dot24(~E, ~c1, ~v, e), dot24(~E, ~c2, ~v, e)),
    dot24(~E, ~c, ~(+u => B.Q.add(v1(u), v2(u))), e), dot24_add_l(~E, ~c1, ~c2, ~v, e, all_V24()),
    B.Q.eq_trans(B.Q.add(dot24(~E, ~c1, ~v, e), dot24(~E, ~c2, ~v, e)), B.Q.add(dot24(~E, ~c, ~v1, e), dot24(~E, ~c, ~v2, e)),
      dot24(~E, ~c, ~(+u => B.Q.add(v1(u), v2(u))), e),
      B.Q.add_congr(dot24(~E, ~c1, ~v, e), dot24(~E, ~c, ~v1, e), dot24(~E, ~c2, ~v, e), dot24(~E, ~c, ~v2, e), h1, h2),
      B.Q.eq_sym(dot24(~E, ~c, ~(+u => B.Q.add(v1(u), v2(u))), e), B.Q.add(dot24(~E, ~c, ~v1, e), dot24(~E, ~c, ~v2, e)),
        dot24_add_r(~E, ~c, ~v1, ~v2, e, all_V24()))))

# Self-Adjointness of X^{5,3}: `<A_5 (c e), v> == <c e, A_5 v>`!
def dot24_adjoint(~E: Data, ~c: @+e: E -> @+u: V24 -> B.Q, ~v: @+u: V24 -> B.Q, +e: E) ->
  B.Q.eq(dot24(~E, ~(+e0 => +u => apply_X53_Q_env(~E, ~c, e0, u)), ~v, e), dot24(~E, ~c, ~(+u => apply_X53_Q(~v, u)), e)):
  dot24_add_adj(~E,
    ~(+e0 => +u => B.Q.add(c(e0, step0(u)), c(e0, step1(u)))),
    ~(+e0 => +u => B.Q.add(B.Q.add(c(e0, step2(u)), c(e0, step3(u))), B.Q.add(c(e0, step4(u)), c(e0, step5(u))))),
    ~(+u => B.Q.add(v(step0(u)), v(step1(u)))),
    ~(+u => B.Q.add(B.Q.add(v(step2(u)), v(step3(u))), B.Q.add(v(step4(u)), v(step5(u))))),
    ~c, ~v, e,
    dot24_pair(~E, ~step0, ~step1, ~c, ~v, ~{==}, ~{==}, e, {==}, {==}),
    dot24_add_adj(~E,
      ~(+e0 => +u => B.Q.add(c(e0, step2(u)), c(e0, step3(u)))), ~(+e0 => +u => B.Q.add(c(e0, step4(u)), c(e0, step5(u)))),
      ~(+u => B.Q.add(v(step2(u)), v(step3(u)))), ~(+u => B.Q.add(v(step4(u)), v(step5(u)))),
      ~c, ~v, e,
      dot24_pair(~E, ~step2, ~step3, ~c, ~v, ~{==}, ~{==}, e, {==}, {==}),
      dot24_pair(~E, ~step4, ~step5, ~c, ~v, ~{==}, ~{==}, e, {==}, {==})))

def v24z_q(+v: Vec24Z, +u: V24) -> B.Q: B.Q.of_z(v24z_get(v, u))

def q_of_z_sum6_nbs(+cZ: Vec24Z, nbs: Nbs6) ->
  B.Q.eq(B.Q.of_z(sum6_z_nbs(cZ, nbs)), apply_X53_Q_nbs(~Vec24Z, ~v24z_q, cZ, nbs)):
  match nbs:
    case N6{n0, n1, n2, n3, n4, n5}:
      +a = v24z_get(cZ, n0)
      +b = v24z_get(cZ, n1)
      +c = v24z_get(cZ, n2)
      +d = v24z_get(cZ, n3)
      +e = v24z_get(cZ, n4)
      +f = v24z_get(cZ, n5)
      q_of_z_norm_c(B.Z.add(B.Z.add(a, b), B.Z.add(B.Z.add(c, d), B.Z.add(e, f))),
        B.Q.add(B.Q.add(B.Q.of_z(a), B.Q.of_z(b)), B.Q.add(B.Q.add(B.Q.of_z(c), B.Q.of_z(d)), B.Q.add(B.Q.of_z(e), B.Q.of_z(f)))),
        q_of_z_add_c(B.Z.add(a, b), B.Z.add(B.Z.add(c, d), B.Z.add(e, f)),
          B.Q.add(B.Q.of_z(a), B.Q.of_z(b)), B.Q.add(B.Q.add(B.Q.of_z(c), B.Q.of_z(d)), B.Q.add(B.Q.of_z(e), B.Q.of_z(f))),
          q_of_z_add(a, b),
          q_of_z_add_c(B.Z.add(c, d), B.Z.add(e, f), B.Q.add(B.Q.of_z(c), B.Q.of_z(d)), B.Q.add(B.Q.of_z(e), B.Q.of_z(f)),
            q_of_z_add(c, d), q_of_z_add(e, f))))

def dot24_apply_eig(~v: @+u: V24 -> B.Q, ~lam: B.Q,
  ~hEig: @+u: V24 -> B.Q.eq(apply_X53_Q(~v, u), B.Q.mul(lam, v(u))),
  ~vs: List<&2, V24>,
  ~hAdj: @+cZ: Vec24Z -> B.Q.eq(dot24_list(~Vec24Z, ~(+w => +u => apply_X53_Q_env(~Vec24Z, ~v24z_q, w, u)), ~v, cZ, vs),
                                dot24_list(~Vec24Z, ~v24z_q, ~(+u => apply_X53_Q(~v, u)), cZ, vs)),
  +cZ: Vec24Z) ->
  B.Q.eq(dot24_list(~Vec24Z, ~v24z_q, ~v, apply_X53_Z(cZ), vs), B.Q.mul(lam, dot24_list(~Vec24Z, ~v24z_q, ~v, cZ, vs))):
  +hZ = sum_val_congr(~V24, ~Vec24Z, ~(+w => +u => B.Q.mul(v24z_q(apply_X53_Z(w), u), v(u))),
    ~(+w => +u => B.Q.mul(apply_X53_Q_env(~Vec24Z, ~v24z_q, w, u), v(u))),
    ~(+w => +u => B.Q.mul_congr(v24z_q(apply_X53_Z(w), u), apply_X53_Q_env(~Vec24Z, ~v24z_q, w, u), v(u), v(u),
      B.Q.eq_trans(v24z_q(apply_X53_Z(w), u), B.Q.of_z(sum6_z(w, u)), apply_X53_Q_env(~Vec24Z, ~v24z_q, w, u),
        q_eq_cong(~B.Z, ~Bool, ~(+_ => +z => B.Q.of_z(z)), True{}, v24z_get(apply_X53_Z(w), u), sum6_z(w, u),
          v24z_get_apply_X53(w, u)),
        q_of_z_sum6_nbs(w, adj_X53(u))), B.Q.eq_refl(v(u)))), cZ, vs)
  +hE = sum_val_congr(~V24, ~Vec24Z, ~(+w => +u => B.Q.mul(v24z_q(w, u), apply_X53_Q(~v, u))),
    ~(+w => +u => B.Q.mul(v24z_q(w, u), B.Q.mul(lam, v(u)))),
    ~(+w => +u => B.Q.mul_congr_r(v24z_q(w, u), apply_X53_Q(~v, u), B.Q.mul(lam, v(u)), hEig(u))), cZ, vs)
  B.Q.eq_trans(dot24_list(~Vec24Z, ~v24z_q, ~v, apply_X53_Z(cZ), vs),
    dot24_list(~Vec24Z, ~(+w => +u => apply_X53_Q_env(~Vec24Z, ~v24z_q, w, u)), ~v, cZ, vs),
    B.Q.mul(lam, dot24_list(~Vec24Z, ~v24z_q, ~v, cZ, vs)),
    B.Q.eq_trans(dot24_list(~Vec24Z, ~v24z_q, ~v, apply_X53_Z(cZ), vs),
      dot24_list(~Vec24Z, ~(+w => +u => v24z_q(apply_X53_Z(w), u)), ~v, cZ, vs),
      dot24_list(~Vec24Z, ~(+w => +u => apply_X53_Q_env(~Vec24Z, ~v24z_q, w, u)), ~v, cZ, vs),
      dot24_reidx(~Vec24Z, ~Vec24Z, ~apply_X53_Z, ~v24z_q, ~v, cZ, vs), hZ),
    B.Q.eq_trans(dot24_list(~Vec24Z, ~(+w => +u => apply_X53_Q_env(~Vec24Z, ~v24z_q, w, u)), ~v, cZ, vs),
      dot24_list(~Vec24Z, ~v24z_q, ~(+u => apply_X53_Q(~v, u)), cZ, vs), B.Q.mul(lam, dot24_list(~Vec24Z, ~v24z_q, ~v, cZ, vs)),
      hAdj(cZ),
      B.Q.eq_trans(dot24_list(~Vec24Z, ~v24z_q, ~(+u => apply_X53_Q(~v, u)), cZ, vs),
        dot24_list(~Vec24Z, ~v24z_q, ~(+u => B.Q.mul(lam, v(u))), cZ, vs),
        B.Q.mul(lam, dot24_list(~Vec24Z, ~v24z_q, ~v, cZ, vs)), hE, dot24_scale_r(~Vec24Z, ~v24z_q, ~v, ~lam, cZ, vs))))

def dot24_zero_z(~v: @+u: V24 -> B.Q, +vs: List<&2, V24>) -> B.Q.eq(dot24_list(~Vec24Z, ~v24z_q, ~v, v24z_zero(), vs), B.Q.zero()):
  match vs:
    case Nil{}: B.Q.eq_refl(B.Q.zero())
    case Con{+u, rest}:
      B.Q.eq_trans(B.Q.add(B.Q.mul(v24z_q(v24z_zero(), u), v(u)), dot24_list(~Vec24Z, ~v24z_q, ~v, v24z_zero(), rest)),
        B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
        B.Q.add_congr(B.Q.mul(v24z_q(v24z_zero(), u), v(u)), B.Q.zero(),
          dot24_list(~Vec24Z, ~v24z_q, ~v, v24z_zero(), rest), B.Q.zero(),
          B.Q.eq_trans(B.Q.mul(v24z_q(v24z_zero(), u), v(u)), B.Q.mul(B.Q.zero(), v(u)), B.Q.zero(),
            q_eq_cong(~B.Z, ~V24, ~(+u0 => +z => B.Q.mul(B.Q.of_z(z), v(u0))), u,
              v24z_get(v24z_zero(), u), z0(), v24z_get_tab(~Bool, ~(+_ => +_ => z0()), True{}, u)),
            B.Q.mul_zero_l(v(u))),
          dot24_zero_z(~v, rest)), B.Q.add_zero_r(B.Q.zero()))

def dot24_sub_scale_z(~v: @+u: V24 -> B.Q, +k: B.Z, +xZ: Vec24Z, +yZ: Vec24Z, +vs: List<&2, V24>) ->
  B.Q.eq(dot24_list(~Vec24Z, ~v24z_q, ~v, v24z_sub_scale(k, xZ, yZ), vs),
    B.Q.sub(dot24_list(~Vec24Z, ~v24z_q, ~v, xZ, vs), B.Q.mul(B.Q.of_z(k), dot24_list(~Vec24Z, ~v24z_q, ~v, yZ, vs)))):
  match vs:
    case Nil{}:
      R.Ring.q_eq({Con{B.Q.of_z(k), Nil{}} : R.QEnv()}, R.QC{B.Q.zero()}, R.QSub{R.QC{B.Q.zero()}, R.QMul{R.QV{0}, R.QC{B.Q.zero()}}}, {==})
    case Con{+u, rest}:
      +a = v24z_q(xZ, u)
      +b = v24z_q(yZ, u)
      +qk = B.Q.of_z(k)
      +vu = v(u)
      +sx = dot24_list(~Vec24Z, ~v24z_q, ~v, xZ, rest)
      +sy = dot24_list(~Vec24Z, ~v24z_q, ~v, yZ, rest)
      +hU = B.Q.eq_trans(v24z_q(v24z_sub_scale(k, xZ, yZ), u), B.Q.of_z(sub_z_at(SubZEnv{k, xZ, yZ}, u)), B.Q.sub(a, B.Q.mul(qk, b)),
        q_eq_cong(~B.Z, ~Bool, ~(+_ => +z => B.Q.of_z(z)), True{},
          v24z_get(v24z_sub_scale(k, xZ, yZ), u), sub_z_at(SubZEnv{k, xZ, yZ}, u), v24z_get_sub_env_tab(SubZEnv{k, xZ, yZ}, u)),
        q_of_z_norm_c(B.Z.sub(v24z_get(xZ, u), B.Z.mul(k, v24z_get(yZ, u))), B.Q.sub(a, B.Q.mul(qk, b)),
          q_of_z_sub(v24z_get(xZ, u), B.Z.mul(k, v24z_get(yZ, u)))))
      +env = {Con{a, Con{b, Con{qk, Con{vu, Con{sx, Con{sy, Nil{}}}}}}} : R.QEnv()}
      B.Q.eq_trans(B.Q.add(B.Q.mul(v24z_q(v24z_sub_scale(k, xZ, yZ), u), vu), dot24_list(~Vec24Z, ~v24z_q, ~v, v24z_sub_scale(k, xZ, yZ), rest)),
        B.Q.add(B.Q.mul(B.Q.sub(a, B.Q.mul(qk, b)), vu), B.Q.sub(sx, B.Q.mul(qk, sy))),
        B.Q.sub(B.Q.add(B.Q.mul(a, vu), sx), B.Q.mul(qk, B.Q.add(B.Q.mul(b, vu), sy))),
        B.Q.add_congr(B.Q.mul(v24z_q(v24z_sub_scale(k, xZ, yZ), u), vu), B.Q.mul(B.Q.sub(a, B.Q.mul(qk, b)), vu),
          dot24_list(~Vec24Z, ~v24z_q, ~v, v24z_sub_scale(k, xZ, yZ), rest), B.Q.sub(sx, B.Q.mul(qk, sy)),
          B.Q.mul_congr(v24z_q(v24z_sub_scale(k, xZ, yZ), u), B.Q.sub(a, B.Q.mul(qk, b)), vu, vu, hU, B.Q.eq_refl(vu)),
          dot24_sub_scale_z(~v, k, xZ, yZ, rest)),
        R.Ring.q_eq(env,
          R.QAdd{R.QMul{R.QSub{R.QV{0}, R.QMul{R.QV{2}, R.QV{1}}}, R.QV{3}}, R.QSub{R.QV{4}, R.QMul{R.QV{2}, R.QV{5}}}},
          R.QSub{R.QAdd{R.QMul{R.QV{0}, R.QV{3}}, R.QV{4}}, R.QMul{R.QV{2}, R.QAdd{R.QMul{R.QV{1}, R.QV{3}}, R.QV{5}}}}, {==}))

# Basis projection `<e_i, v> == v(i)` via single-occurrence Kronecker sum
def count_v24_step(b: Bool, rec: Nat) -> Nat:
  match b:
    case True{}: 1n+rec
    case False{}: rec

def count_v24(+i: V24, vs: List<&2, V24>) -> Nat:
  match vs:
    case Nil{}: 0n
    case Con{u, rest}: count_v24_step(v24_eq_bool(u, i), count_v24(i, rest))

def kron_q(+i: V24, +w: V24) -> B.Q: B.Q.of_z(kron_z(v24_eq_bool(w, i)))

def sum_kron_zero.step(~v: @+u: V24 -> B.Q, +i: V24, +u: V24, +rest: List<&2, V24>, b: Bool,
  hc: {count_v24_step(b, count_v24(i, rest)) == 0n : Nat},
  ih: {count_v24(i, rest) == 0n : Nat} -> B.Q.eq(dot24_list(~V24, ~kron_q, ~v, i, rest), B.Q.zero())) ->
  B.Q.eq(B.Q.add(B.Q.mul(B.Q.of_z(kron_z(b)), v(u)), dot24_list(~V24, ~kron_q, ~v, i, rest)), B.Q.zero()):
  match b hc:
    case True{} h0:
      B.Empty.elim(B.Q.eq(B.Q.add(B.Q.mul(B.Q.one(), v(u)), dot24_list(~V24, ~kron_q, ~v, i, rest)), B.Q.zero()),
        N.nat_succ_ne_zero(count_v24(i, rest), h0))
    case False{} h0:
      B.Q.eq_trans(B.Q.add(B.Q.mul(B.Q.zero(), v(u)), dot24_list(~V24, ~kron_q, ~v, i, rest)),
        B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
        B.Q.add_congr(B.Q.mul(B.Q.zero(), v(u)), B.Q.zero(), dot24_list(~V24, ~kron_q, ~v, i, rest), B.Q.zero(),
          B.Q.mul_zero_l(v(u)), ih(h0)), B.Q.add_zero_r(B.Q.zero()))

def sum_kron_zero(~v: @+u: V24 -> B.Q, +i: V24, +vs: List<&2, V24>, hc: {count_v24(i, vs) == 0n : Nat}) ->
  B.Q.eq(dot24_list(~V24, ~kron_q, ~v, i, vs), B.Q.zero()):
  match vs hc:
    case Nil{} _: B.Q.eq_refl(B.Q.zero())
    case Con{+u, +rest} hc: sum_kron_zero.step(~v, i, u, rest, v24_eq_bool(u, i), hc, h0 => sum_kron_zero(~v, i, rest, h0))

def sum_kron_one.step(~v: @+u: V24 -> B.Q, +i: V24, +u: V24, +rest: List<&2, V24>, b: Bool,
  hb: {v24_eq_bool(u, i) == b : Bool}, hc: {count_v24_step(b, count_v24(i, rest)) == 1n : Nat},
  ih: {count_v24(i, rest) == 1n : Nat} -> B.Q.eq(dot24_list(~V24, ~kron_q, ~v, i, rest), v(i))) ->
  B.Q.eq(B.Q.add(B.Q.mul(B.Q.of_z(kron_z(b)), v(u)), dot24_list(~V24, ~kron_q, ~v, i, rest)), v(i)):
  match b hb hc:
    case True{} ht h1:
      B.Q.eq_trans(B.Q.add(B.Q.mul(B.Q.one(), v(u)), dot24_list(~V24, ~kron_q, ~v, i, rest)), B.Q.add(v(i), B.Q.zero()), v(i),
        B.Q.add_congr(B.Q.mul(B.Q.one(), v(u)), v(i), dot24_list(~V24, ~kron_q, ~v, i, rest), B.Q.zero(),
          B.Q.eq_trans(B.Q.mul(B.Q.one(), v(u)), v(u), v(i), B.Q.mul_one_l(v(u)),
            q_eq_cong(~V24, ~Bool, ~(+_ => +x => v(x)), True{}, u, i, v24_eq_sound(u, i, ht))),
          sum_kron_zero(~v, i, rest, N.nat_succ_inj(count_v24(i, rest), 0n, h1))), B.Q.add_zero_r(v(i)))
    case False{} _ h1:
      B.Q.eq_trans(B.Q.add(B.Q.mul(B.Q.zero(), v(u)), dot24_list(~V24, ~kron_q, ~v, i, rest)), B.Q.add(B.Q.zero(), v(i)), v(i),
        B.Q.add_congr(B.Q.mul(B.Q.zero(), v(u)), B.Q.zero(), dot24_list(~V24, ~kron_q, ~v, i, rest), v(i),
          B.Q.mul_zero_l(v(u)), ih(h1)), B.Q.add_zero_l(v(i)))

def sum_kron_one(~v: @+u: V24 -> B.Q, +i: V24, +vs: List<&2, V24>, hc: {count_v24(i, vs) == 1n : Nat}) ->
  B.Q.eq(dot24_list(~V24, ~kron_q, ~v, i, vs), v(i)):
  match vs hc:
    case Nil{} h0: B.Empty.elim(B.Q.eq(B.Q.zero(), v(i)), N.nat_zero_ne_succ(0n, h0))
    case Con{+u, +rest} hc: sum_kron_one.step(~v, i, u, rest, v24_eq_bool(u, i), {==}, hc, h1 => sum_kron_one(~v, i, rest, h1))

def count_all_V24(+i: V24) -> {count_v24(i, all_V24()) == 1n : Nat}:
  nat_eq_sound(count_v24(i, all_V24()), 1n,
    list_all_v24_at(~(+w => Cmp.is_eq(nat_cmp_b(count_v24(w, all_V24()), 1n))), {==}, i))

def dot24_basis(~v: @+u: V24 -> B.Q, +i: V24, +vs: List<&2, V24>, hc: {count_v24(i, vs) == 1n : Nat}) ->
  B.Q.eq(dot24_list(~Vec24Z, ~v24z_q, ~v, v24z_basis(i), vs), v(i)):
  B.Q.eq_trans(dot24_list(~Vec24Z, ~v24z_q, ~v, v24z_basis(i), vs), dot24_list(~V24, ~kron_q, ~v, i, vs), v(i),
    B.Q.eq_trans(dot24_list(~Vec24Z, ~v24z_q, ~v, v24z_basis(i), vs),
      dot24_list(~V24, ~(+i0 => +u => v24z_q(v24z_basis(i0), u)), ~v, i, vs), dot24_list(~V24, ~kron_q, ~v, i, vs),
      dot24_reidx(~V24, ~Vec24Z, ~v24z_basis, ~v24z_q, ~v, i, vs),
      sum_val_congr(~V24, ~V24, ~(+i0 => +u => B.Q.mul(v24z_q(v24z_basis(i0), u), v(u))), ~(+i0 => +u => B.Q.mul(kron_q(i0, u), v(u))),
        ~(+i0 => +u => q_eq_cong(~B.Z, ~V24, ~(+u0 => +z => B.Q.mul(B.Q.of_z(z), v(u0))), u,
          v24z_get(v24z_basis(i0), u), kron_z(v24_eq_bool(u, i0)), v24z_get_basis(i0, u))), i, vs)),
    sum_kron_one(~v, i, vs, hc))

def dot24_sq_sub_eig(~v: @+u: V24 -> B.Q, ~lam: B.Q,
  ~hEig: @+u: V24 -> B.Q.eq(apply_X53_Q(~v, u), B.Q.mul(lam, v(u))),
  ~vs: List<&2, V24>,
  ~hAdj: @+cZ: Vec24Z -> B.Q.eq(dot24_list(~Vec24Z, ~(+w => +u => apply_X53_Q_env(~Vec24Z, ~v24z_q, w, u)), ~v, cZ, vs),
                                dot24_list(~Vec24Z, ~v24z_q, ~(+u => apply_X53_Q(~v, u)), cZ, vs)),
  +k: B.Z, +cZ: Vec24Z) ->
  B.Q.eq(dot24_list(~Vec24Z, ~v24z_q, ~v, v24z_sub_scale(k, apply_X53_Z(apply_X53_Z(cZ)), cZ), vs),
    B.Q.mul(B.Q.sub(B.Q.sq(lam), B.Q.of_z(k)), dot24_list(~Vec24Z, ~v24z_q, ~v, cZ, vs))):
  +d0 = dot24_list(~Vec24Z, ~v24z_q, ~v, cZ, vs)
  +d1 = dot24_list(~Vec24Z, ~v24z_q, ~v, apply_X53_Z(cZ), vs)
  +d2 = dot24_list(~Vec24Z, ~v24z_q, ~v, apply_X53_Z(apply_X53_Z(cZ)), vs)
  +h2 = B.Q.eq_trans(d2, B.Q.mul(lam, d1), B.Q.mul(B.Q.sq(lam), d0),
    dot24_apply_eig(~v, ~lam, ~hEig, ~vs, ~hAdj, apply_X53_Z(cZ)),
    B.Q.eq_trans(B.Q.mul(lam, d1), B.Q.mul(lam, B.Q.mul(lam, d0)), B.Q.mul(B.Q.sq(lam), d0),
      B.Q.mul_congr_r(lam, d1, B.Q.mul(lam, d0), dot24_apply_eig(~v, ~lam, ~hEig, ~vs, ~hAdj, cZ)),
      B.Q.eq_sym(B.Q.mul(B.Q.sq(lam), d0), B.Q.mul(lam, B.Q.mul(lam, d0)), B.Q.mul_assoc(lam, lam, d0))))
  B.Q.eq_trans(dot24_list(~Vec24Z, ~v24z_q, ~v, v24z_sub_scale(k, apply_X53_Z(apply_X53_Z(cZ)), cZ), vs),
    B.Q.sub(d2, B.Q.mul(B.Q.of_z(k), d0)), B.Q.mul(B.Q.sub(B.Q.sq(lam), B.Q.of_z(k)), d0),
    dot24_sub_scale_z(~v, k, apply_X53_Z(apply_X53_Z(cZ)), cZ, vs),
    B.Q.eq_trans(B.Q.sub(d2, B.Q.mul(B.Q.of_z(k), d0)), B.Q.sub(B.Q.mul(B.Q.sq(lam), d0), B.Q.mul(B.Q.of_z(k), d0)),
      B.Q.mul(B.Q.sub(B.Q.sq(lam), B.Q.of_z(k)), d0),
      B.Q.sub_congr(d2, B.Q.mul(B.Q.sq(lam), d0), B.Q.mul(B.Q.of_z(k), d0), B.Q.mul(B.Q.of_z(k), d0), h2, B.Q.eq_refl(B.Q.mul(B.Q.of_z(k), d0))),
      B.Q.eq_sym(B.Q.mul(B.Q.sub(B.Q.sq(lam), B.Q.of_z(k)), d0), B.Q.sub(B.Q.mul(B.Q.sq(lam), d0), B.Q.mul(B.Q.of_z(k), d0)), B.Q.sub_mul_r(B.Q.sq(lam), B.Q.of_z(k), d0))))

def q_cancel_nz_right(+a: B.Q, +b: B.Q, hNz: B.Not(B.Q.eq(b, B.Q.zero())),
  sp: B.POr<&2, &2, B.Q.eq(a, B.Q.zero()), B.Q.eq(b, B.Q.zero())>) -> B.Q.eq(a, B.Q.zero()):
  match sp:
    case B.OrL{ha}: ha
    case B.OrR{hb}: B.Empty.elim(B.Q.eq(a, B.Q.zero()), hNz(hb))

def thm_X53_poly_chain(~v: @+u: V24 -> B.Q, ~lam: B.Q,
  ~hEig: @+u: V24 -> B.Q.eq(apply_X53_Q(~v, u), B.Q.mul(lam, v(u))),
  ~vs: List<&2, V24>,
  ~hAdj: @+cZ: Vec24Z -> B.Q.eq(dot24_list(~Vec24Z, ~(+w => +u => apply_X53_Q_env(~Vec24Z, ~v24z_q, w, u)), ~v, cZ, vs),
                                dot24_list(~Vec24Z, ~v24z_q, ~(+u => apply_X53_Q(~v, u)), cZ, vs)),
  +cZ: Vec24Z) ->
  B.Q.eq(dot24_list(~Vec24Z, ~v24z_q, ~v, poly_X53_Z(cZ), vs),
    B.Q.mul(B.Q.mul(lam, B.Q.mul(B.Q.sub(B.Q.sq(lam), B.Q.four()), B.Q.sub(B.Q.sq(lam), q36()))), dot24_list(~Vec24Z, ~v24z_q, ~v, cZ, vs))):
  +v1 = v24z_sub_scale(z36(), apply_X53_Z(apply_X53_Z(cZ)), cZ)
  +v2 = v24z_sub_scale(z4(), apply_X53_Z(apply_X53_Z(v1)), v1)
  +p1 = B.Q.sub(B.Q.sq(lam), q36())
  +p2 = B.Q.sub(B.Q.sq(lam), B.Q.four())
  +d0 = dot24_list(~Vec24Z, ~v24z_q, ~v, cZ, vs)
  +hStep1 = dot24_sq_sub_eig(~v, ~lam, ~hEig, ~vs, ~hAdj, z36(), cZ)
  +hStep2 = B.Q.eq_trans(dot24_list(~Vec24Z, ~v24z_q, ~v, v2, vs), B.Q.mul(p2, dot24_list(~Vec24Z, ~v24z_q, ~v, v1, vs)), B.Q.mul(B.Q.mul(p2, p1), d0),
    dot24_sq_sub_eig(~v, ~lam, ~hEig, ~vs, ~hAdj, z4(), v1),
    B.Q.eq_trans(B.Q.mul(p2, dot24_list(~Vec24Z, ~v24z_q, ~v, v1, vs)), B.Q.mul(p2, B.Q.mul(p1, d0)), B.Q.mul(B.Q.mul(p2, p1), d0),
      B.Q.mul_congr_r(p2, dot24_list(~Vec24Z, ~v24z_q, ~v, v1, vs), B.Q.mul(p1, d0), hStep1),
      B.Q.eq_sym(B.Q.mul(B.Q.mul(p2, p1), d0), B.Q.mul(p2, B.Q.mul(p1, d0)), B.Q.mul_assoc(p2, p1, d0))))
  B.Q.eq_trans(dot24_list(~Vec24Z, ~v24z_q, ~v, poly_X53_Z(cZ), vs), B.Q.mul(lam, dot24_list(~Vec24Z, ~v24z_q, ~v, v2, vs)), B.Q.mul(B.Q.mul(lam, B.Q.mul(p2, p1)), d0),
    dot24_apply_eig(~v, ~lam, ~hEig, ~vs, ~hAdj, v2),
    B.Q.eq_trans(B.Q.mul(lam, dot24_list(~Vec24Z, ~v24z_q, ~v, v2, vs)), B.Q.mul(lam, B.Q.mul(B.Q.mul(p2, p1), d0)), B.Q.mul(B.Q.mul(lam, B.Q.mul(p2, p1)), d0),
      B.Q.mul_congr_r(lam, dot24_list(~Vec24Z, ~v24z_q, ~v, v2, vs), B.Q.mul(B.Q.mul(p2, p1), d0), hStep2),
      B.Q.eq_sym(B.Q.mul(B.Q.mul(lam, B.Q.mul(p2, p1)), d0), B.Q.mul(lam, B.Q.mul(B.Q.mul(p2, p1), d0)), B.Q.mul_assoc(lam, B.Q.mul(p2, p1), d0))))

def thm_X53_eig_poly_vs(~v: @+u: V24 -> B.Q, ~lam: B.Q,
  ~hEig: @+u: V24 -> B.Q.eq(apply_X53_Q(~v, u), B.Q.mul(lam, v(u))),
  ~vs: List<&2, V24>,
  ~hAdj: @+cZ: Vec24Z -> B.Q.eq(dot24_list(~Vec24Z, ~(+w => +u => apply_X53_Q_env(~Vec24Z, ~v24z_q, w, u)), ~v, cZ, vs),
                                dot24_list(~Vec24Z, ~v24z_q, ~(+u => apply_X53_Q(~v, u)), cZ, vs)),
  +i: V24, hc: {count_v24(i, vs) == 1n : Nat}, hNz: B.Not(B.Q.eq(v(i), B.Q.zero()))) ->
  B.Q.eq(B.Q.mul(lam, B.Q.mul(B.Q.sub(B.Q.sq(lam), B.Q.four()), B.Q.sub(B.Q.sq(lam), q36()))), B.Q.zero()):
  +e0 = v24z_basis(i)
  +polyL = B.Q.mul(lam, B.Q.mul(B.Q.sub(B.Q.sq(lam), B.Q.four()), B.Q.sub(B.Q.sq(lam), q36())))
  +hZero = B.Q.eq_trans(dot24_list(~Vec24Z, ~v24z_q, ~v, poly_X53_Z(e0), vs), dot24_list(~Vec24Z, ~v24z_q, ~v, v24z_zero(), vs), B.Q.zero(),
    q_eq_cong(~Vec24Z, ~Bool, ~(+_ => +w => dot24_list(~Vec24Z, ~v24z_q, ~v, w, vs)), True{}, poly_X53_Z(e0), v24z_zero(), thm_X53_min_poly(i)),
    dot24_zero_z(~v, vs))
  +hStep = B.Q.eq_trans(dot24_list(~Vec24Z, ~v24z_q, ~v, poly_X53_Z(e0), vs), B.Q.mul(polyL, dot24_list(~Vec24Z, ~v24z_q, ~v, e0, vs)), B.Q.mul(polyL, v(i)),
    thm_X53_poly_chain(~v, ~lam, ~hEig, ~vs, ~hAdj, e0), B.Q.mul_congr_r(polyL, dot24_list(~Vec24Z, ~v24z_q, ~v, e0, vs), v(i), dot24_basis(~v, i, vs, hc)))
  +hProd0 = B.Q.eq_trans(B.Q.mul(polyL, v(i)), dot24_list(~Vec24Z, ~v24z_q, ~v, poly_X53_Z(e0), vs), B.Q.zero(),
    B.Q.eq_sym(dot24_list(~Vec24Z, ~v24z_q, ~v, poly_X53_Z(e0), vs), B.Q.mul(polyL, v(i)), hStep), hZero)
  q_cancel_nz_right(polyL, v(i), hNz, q_mul_eq_zero(polyL, v(i), hProd0))

def thm_X53_eig_poly(~v: @+u: V24 -> B.Q, ~lam: B.Q,
  ~hEig: @+u: V24 -> B.Q.eq(apply_X53_Q(~v, u), B.Q.mul(lam, v(u))), +i: V24, hNz: B.Not(B.Q.eq(v(i), B.Q.zero()))) ->
  B.Q.eq(B.Q.mul(lam, B.Q.mul(B.Q.sub(B.Q.sq(lam), B.Q.four()), B.Q.sub(B.Q.sq(lam), q36()))), B.Q.zero()):
  thm_X53_eig_poly_vs(~v, ~lam, ~hEig, ~all_V24(), ~(+cZ => dot24_adjoint(~Vec24Z, ~v24z_q, ~v, cZ)), i, count_all_V24(i), hNz)

def norm_gap(+deg: B.PosQ, +lam: B.Q) -> B.Q: B.Q.sub(B.Q.one(), B.Q.div_posq(lam, deg))

def sq_diff_factor_roots.go(+lam: B.Q, +c: B.Q,
  sp: B.POr<&2, &2, B.Q.eq(B.Q.sub(lam, c), B.Q.zero()), B.Q.eq(B.Q.add(lam, c), B.Q.zero())>) ->
  B.POr<&2, &2, B.Q.eq(lam, c), B.Q.eq(lam, B.Q.neg(c))>:
  match sp:
    case B.OrL{h1}: B.OrL{B.Q.eq_of_sub_zero(lam, c, h1)}
    case B.OrR{h2}:
      B.OrR{B.Q.eq_of_sub_zero(lam, B.Q.neg(c), B.Q.eq_trans(B.Q.sub(lam, B.Q.neg(c)), B.Q.add(lam, c), B.Q.zero(),
        B.Q.add_congr(lam, lam, B.Q.neg(B.Q.neg(c)), c, B.Q.eq_refl(lam), B.Q.neg_neg(c)), h2))}

def sq_diff_factor_roots(+lam: B.Q, +c: B.Q, h: B.Q.eq(B.Q.sub(B.Q.sq(lam), B.Q.sq(c)), B.Q.zero())) ->
  B.POr<&2, &2, B.Q.eq(lam, c), B.Q.eq(lam, B.Q.neg(c))>:
  +env = {Con{lam, Con{c, Nil{}}} : R.QEnv()}
  +hZ = B.Q.eq_trans(B.Q.mul(B.Q.sub(lam, c), B.Q.add(lam, c)), B.Q.sub(B.Q.sq(lam), B.Q.sq(c)), B.Q.zero(),
    R.Ring.q_eq(env, R.QMul{R.QSub{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{0}, R.QV{1}}}, R.QSub{R.QExpr.sq(R.QV{0}), R.QExpr.sq(R.QV{1})}, {==}), h)
  sq_diff_factor_roots.go(lam, c, q_mul_eq_zero(B.Q.sub(lam, c), B.Q.add(lam, c), hZ))

def x53_refute_pm6(+lam: B.Q, hNe6: B.Not(B.Q.eq(lam, q6())), hNeM6: B.Not(B.Q.eq(lam, B.Q.neg(q6()))),
  sp: B.POr<&2, &2, B.Q.eq(lam, q6()), B.Q.eq(lam, B.Q.neg(q6()))>) -> Empty:
  match sp:
    case B.OrL{he6}: hNe6(he6)
    case B.OrR{hem6}: hNeM6(hem6)

def thm_X53_nontrivial_spectrum.go2(+lam: B.Q, hNe6: B.Not(B.Q.eq(lam, q6())), hNeM6: B.Not(B.Q.eq(lam, B.Q.neg(q6()))),
  sp: B.POr<&2, &2, B.Q.eq(B.Q.sub(B.Q.sq(lam), B.Q.four()), B.Q.zero()), B.Q.eq(B.Q.sub(B.Q.sq(lam), q36()), B.Q.zero())>) ->
  B.POr<&2, &2, B.Q.eq(lam, B.Q.zero()), B.POr<&2, &2, B.Q.eq(lam, B.Q.two()), B.Q.eq(lam, B.Q.neg_two())>>:
  match sp:
    case B.OrL{h4}: B.OrR{sq_diff_factor_roots(lam, B.Q.two(), h4)}
    case B.OrR{h36}:
      B.Empty.elim(B.POr<&2, &2, B.Q.eq(lam, B.Q.zero()), B.POr<&2, &2, B.Q.eq(lam, B.Q.two()), B.Q.eq(lam, B.Q.neg_two())>>,
        x53_refute_pm6(lam, hNe6, hNeM6, sq_diff_factor_roots(lam, q6(), h36)))

def thm_X53_nontrivial_spectrum.go1(+lam: B.Q, hNe6: B.Not(B.Q.eq(lam, q6())), hNeM6: B.Not(B.Q.eq(lam, B.Q.neg(q6()))),
  sp: B.POr<&2, &2, B.Q.eq(lam, B.Q.zero()), B.Q.eq(B.Q.mul(B.Q.sub(B.Q.sq(lam), B.Q.four()), B.Q.sub(B.Q.sq(lam), q36())), B.Q.zero())>) ->
  B.POr<&2, &2, B.Q.eq(lam, B.Q.zero()), B.POr<&2, &2, B.Q.eq(lam, B.Q.two()), B.Q.eq(lam, B.Q.neg_two())>>:
  match sp:
    case B.OrL{h0}: B.OrL{h0}
    case B.OrR{hRest}:
      thm_X53_nontrivial_spectrum.go2(lam, hNe6, hNeM6, q_mul_eq_zero(B.Q.sub(B.Q.sq(lam), B.Q.four()), B.Q.sub(B.Q.sq(lam), q36()), hRest))

def thm_X53_nontrivial_spectrum(+lam: B.Q,
  hPoly: B.Q.eq(B.Q.mul(lam, B.Q.mul(B.Q.sub(B.Q.sq(lam), B.Q.four()), B.Q.sub(B.Q.sq(lam), q36()))), B.Q.zero()),
  hNe6: B.Not(B.Q.eq(lam, q6())), hNeM6: B.Not(B.Q.eq(lam, B.Q.neg(q6())))) ->
  B.POr<&2, &2, B.Q.eq(lam, B.Q.zero()), B.POr<&2, &2, B.Q.eq(lam, B.Q.two()), B.Q.eq(lam, B.Q.neg_two())>>:
  thm_X53_nontrivial_spectrum.go1(lam, hNe6, hNeM6,
    q_mul_eq_zero(lam, B.Q.mul(B.Q.sub(B.Q.sq(lam), B.Q.four()), B.Q.sub(B.Q.sq(lam), q36())), hPoly))

def x53_bounds_of_eq(+lam: B.Q, +c: B.Q, +hEq: B.Q.eq(lam, c),
  hSq4: B.Q.le(B.Q.sq(c), B.Q.four()), hSq20: B.Q.lt(B.Q.sq(c), B.Q.mul(B.Q.four(), B.Q.five())), hGap: B.Q.le(qTwoThirds(), norm_gap(pq6(), c))) ->
  B.PAnd<&2, &2, B.Q.le(B.Q.sq(lam), B.Q.four()),
  B.PAnd<&2, &2, B.Q.lt(B.Q.sq(lam), B.Q.mul(B.Q.four(), B.Q.five())),
  B.PAnd<&2, &2, B.Q.le(qTwoThirds(), norm_gap(pq6(), lam)),
                 B.Q.eq(B.Q.div_posq(B.Q.three(), B.PosQ.two_thirds()), qNineHalves())>>>:
  +hSq = B.Q.eq_sym(B.Q.sq(lam), B.Q.sq(c), B.Q.mul_congr(lam, c, lam, c, hEq, hEq))
  +hG = B.Q.eq_sym(norm_gap(pq6(), lam), norm_gap(pq6(), c),
    B.Q.sub_congr(B.Q.one(), B.Q.one(), B.Q.div_posq(lam, pq6()), B.Q.div_posq(c, pq6()), B.Q.eq_refl(B.Q.one()),
      B.Q.mul_congr(lam, c, B.Q.inv_posq(pq6()), B.Q.inv_posq(pq6()), hEq, B.Q.eq_refl(B.Q.inv_posq(pq6())))))
  B.AndIntro{B.Q.le_rw(B.Q.sq(c), B.Q.sq(lam), B.Q.four(), B.Q.four(), hSq, B.Q.eq_refl(B.Q.four()), hSq4),
    B.AndIntro{B.Q.lt_rw(B.Q.sq(c), B.Q.sq(lam), B.Q.mul(B.Q.four(), B.Q.five()), B.Q.mul(B.Q.four(), B.Q.five()), hSq, B.Q.eq_refl(B.Q.mul(B.Q.four(), B.Q.five())), hSq20),
      B.AndIntro{B.Q.le_rw(qTwoThirds(), qTwoThirds(), norm_gap(pq6(), c), norm_gap(pq6(), lam), B.Q.eq_refl(qTwoThirds()), hG, hGap), {==}}}}

def x53_bounds_from_root(+lam: B.Q,
  hRoot: B.POr<&2, &2, B.Q.eq(lam, B.Q.zero()), B.POr<&2, &2, B.Q.eq(lam, B.Q.two()), B.Q.eq(lam, B.Q.neg_two())>>) ->
  B.PAnd<&2, &2, B.Q.le(B.Q.sq(lam), B.Q.four()),
  B.PAnd<&2, &2, B.Q.lt(B.Q.sq(lam), B.Q.mul(B.Q.four(), B.Q.five())),
  B.PAnd<&2, &2, B.Q.le(qTwoThirds(), norm_gap(pq6(), lam)),
                 B.Q.eq(B.Q.div_posq(B.Q.three(), B.PosQ.two_thirds()), qNineHalves())>>>:
  match hRoot:
    case B.OrL{h0}:
      x53_bounds_of_eq(lam, B.Q.zero(), h0, B.Q.le_of_dec(B.Q.sq(B.Q.zero()), B.Q.four(), {==}),
        B.Q.lt_of_dec(B.Q.sq(B.Q.zero()), B.Q.mul(B.Q.four(), B.Q.five()), {==}), B.Q.le_of_dec(qTwoThirds(), norm_gap(pq6(), B.Q.zero()), {==}))
    case B.OrR{B.OrL{h2}}:
      x53_bounds_of_eq(lam, B.Q.two(), h2, B.Q.le_of_dec(B.Q.sq(B.Q.two()), B.Q.four(), {==}),
        B.Q.lt_of_dec(B.Q.sq(B.Q.two()), B.Q.mul(B.Q.four(), B.Q.five()), {==}), B.Q.le_of_dec(qTwoThirds(), norm_gap(pq6(), B.Q.two()), {==}))
    case B.OrR{B.OrR{hm2}}:
      x53_bounds_of_eq(lam, B.Q.neg_two(), hm2, B.Q.le_of_dec(B.Q.sq(B.Q.neg_two()), B.Q.four(), {==}),
        B.Q.lt_of_dec(B.Q.sq(B.Q.neg_two()), B.Q.mul(B.Q.four(), B.Q.five()), {==}), B.Q.le_of_dec(qTwoThirds(), norm_gap(pq6(), B.Q.neg_two()), {==}))

# MAIN X^{5,3} SPECTRUM, RAMANUJAN, GAP & MITOSIS THRESHOLD THEOREM:
def thm_X53_nontrivial_bound(~v: @+u: V24 -> B.Q, ~lam: B.Q,
  ~hEig: @+u: V24 -> B.Q.eq(apply_X53_Q(~v, u), B.Q.mul(lam, v(u))), +i: V24,
  hNz: B.Not(B.Q.eq(v(i), B.Q.zero())), hNe6: B.Not(B.Q.eq(lam, q6())), hNeM6: B.Not(B.Q.eq(lam, B.Q.neg(q6())))) ->
  B.PAnd<&2, &2, B.POr<&2, &2, B.Q.eq(lam, B.Q.zero()), B.POr<&2, &2, B.Q.eq(lam, B.Q.two()), B.Q.eq(lam, B.Q.neg_two())>>,
  B.PAnd<&2, &2, B.Q.le(B.Q.sq(lam), B.Q.four()),
  B.PAnd<&2, &2, B.Q.lt(B.Q.sq(lam), B.Q.mul(B.Q.four(), B.Q.five())),
  B.PAnd<&2, &2, B.Q.le(qTwoThirds(), norm_gap(pq6(), lam)),
                 B.Q.eq(B.Q.div_posq(B.Q.three(), B.PosQ.two_thirds()), qNineHalves())>>>>:
  +hRoot = thm_X53_nontrivial_spectrum(lam, thm_X53_eig_poly(~v, ~lam, ~hEig, i, hNz), hNe6, hNeM6)
  B.AndIntro{hRoot, x53_bounds_from_root(lam, hRoot)}

# ----------------------------------------------------------------------------
# 4. Pure-Rational Ramanujan-to-Continuum-Gap & Ihara Critical-Circle Bridge
# ----------------------------------------------------------------------------

def ihara_disc(+p: B.Q, +lam: B.Q) -> B.Q: B.Q.sub(B.Q.sq(lam), B.Q.mul(B.Q.four(), p))
def IsRamanujan(+p: B.Q, +lam: B.Q) -> Data: B.Q.le(B.Q.sq(lam), B.Q.mul(B.Q.four(), p))

# Ihara Discriminant Equivalence: Delta = lam^2 - 4p <= 0 <-> lam^2 <= 4p
def ihara_discriminant_iff_ramanujan(+p: B.Q, +lam: B.Q) ->
  B.PAnd<&0, &0, B.Q.le(ihara_disc(p, lam), B.Q.zero()) -> IsRamanujan(p, lam),
                 IsRamanujan(p, lam) -> B.Q.le(ihara_disc(p, lam), B.Q.zero())>:
  +env = {Con{p, Con{lam, Nil{}}} : R.QEnv()}
  +ep = {R.QV{0} : R.QExpr}
  +el = {R.QV{1} : R.QExpr}
  +edisc = {R.QSub{R.QExpr.sq(el), R.QMul{R.QC{B.Q.four()}, ep}} : R.QExpr}
  B.AndIntro{
    hD => R.Ring.q_le_farkas(env, R.QExpr.sq(el), R.QMul{R.QC{B.Q.four()}, ep}, B.Q.zero(), B.Q.nonneg_zero(),
      Con{R.LeHyp.const(env, B.Q.one(), B.Q.nonneg_one(), edisc, R.QC{B.Q.zero()}, hD), Nil{}}, Nil{}, Nil{}, {==}),
    hR => R.Ring.q_le_farkas(env, edisc, R.QC{B.Q.zero()}, B.Q.zero(), B.Q.nonneg_zero(),
      Con{R.LeHyp.const(env, B.Q.one(), B.Q.nonneg_one(), R.QExpr.sq(el), R.QMul{R.QC{B.Q.four()}, ep}, hR), Nil{}}, Nil{}, Nil{}, {==})
  }

# Ihara Quadratic Positivity on Q: 4p * (1 - lam*u + p*u^2) = (2pu - lam)^2 + (4p - lam^2) >= 0
def ihara_quad_nonneg(+p: B.Q, +lam: B.Q, +u: B.Q, hRam: IsRamanujan(p, lam)) ->
  B.Q.nonneg(B.Q.mul(B.Q.mul(B.Q.four(), p), B.Q.add(B.Q.sub(B.Q.one(), B.Q.mul(lam, u)), B.Q.mul(p, B.Q.sq(u))))):
  +env = {Con{p, Con{lam, Con{u, Nil{}}}} : R.QEnv()}
  +ep = {R.QV{0} : R.QExpr}
  +el = {R.QV{1} : R.QExpr}
  +eu = {R.QV{2} : R.QExpr}
  R.Ring.q_le_farkas(env, R.QC{B.Q.zero()},
    R.QMul{R.QMul{R.QC{B.Q.four()}, ep}, R.QAdd{R.QSub{R.QC{B.Q.one()}, R.QMul{el, eu}}, R.QMul{ep, R.QExpr.sq(eu)}}},
    B.Q.zero(), B.Q.nonneg_zero(),
    Con{R.LeHyp.const(env, B.Q.one(), B.Q.nonneg_one(), R.QExpr.sq(el), R.QMul{R.QC{B.Q.four()}, ep}, hRam), Nil{}},
    Nil{}, Con{R.QSub{R.QMul{R.QC{B.Q.two()}, R.QMul{ep, eu}}, el}, Nil{}}, {==})

# Pure-Rational Spectral-Gap Lower Bound (ZERO square roots!):
def ramanujan_gap_floor(+p: B.Q, +p1: B.PosQ) -> B.Q:
  B.Q.div_posq(B.Q.sq(B.Q.sub(p, B.Q.one())), B.PosQ.mul(B.PosQ.two(), B.PosQ.mul(p1, p1)))

def ramanujan_sq_gap(+p: B.Q, +lam: B.Q, hRam: IsRamanujan(p, lam)) ->
  B.Q.le(B.Q.sq(B.Q.sub(p, B.Q.one())), B.Q.sub(B.Q.sq(B.Q.add(p, B.Q.one())), B.Q.sq(lam))):
  +env = {Con{p, Con{lam, Nil{}}} : R.QEnv()}
  +ep = {R.QV{0} : R.QExpr}
  +el = {R.QV{1} : R.QExpr}
  R.Ring.q_le_farkas(env, R.QExpr.sq(R.QSub{ep, R.QC{B.Q.one()}}), R.QSub{R.QExpr.sq(R.QAdd{ep, R.QC{B.Q.one()}}), R.QExpr.sq(el)},
    B.Q.zero(), B.Q.nonneg_zero(),
    Con{R.LeHyp.const(env, B.Q.one(), B.Q.nonneg_one(), R.QExpr.sq(el), R.QMul{R.QC{B.Q.four()}, ep}, hRam), Nil{}}, Nil{}, Nil{}, {==})

def ramanujan_floor_pos(+p: B.Q, +p1: B.PosQ, hp: B.Q.lt(B.Q.one(), p)) -> B.Q.pos(ramanujan_gap_floor(p, p1)):
  B.Q.pos_mul_pos(B.Q.sq(B.Q.sub(p, B.Q.one())), B.Q.inv_posq(B.PosQ.mul(B.PosQ.two(), B.PosQ.mul(p1, p1))),
    B.Q.pos_sq(B.Q.sub(p, B.Q.one()), B.Q.pos_sub_of_lt(B.Q.one(), p, hp)),
    B.PosQ.q_pos(B.PosQ.inv(B.PosQ.mul(B.PosQ.two(), B.PosQ.mul(p1, p1)))))

def ramanujan_implies_rational_gap(+p: B.Q, +p1: B.PosQ, +lam: B.Q,
  hp: B.Q.lt(B.Q.one(), p), hp1: B.Q.eq(B.Q.of_posq(p1), B.Q.add(p, B.Q.one())), hRam: IsRamanujan(p, lam)) ->
  B.PAnd<&2, &2, B.Q.pos(ramanujan_gap_floor(p, p1)), B.Q.le(ramanujan_gap_floor(p, p1), norm_gap(p1, lam))>:
  +d2 = B.PosQ.mul(B.PosQ.two(), B.PosQ.mul(p1, p1))
  +qd2 = B.Q.of_posq(d2)
  +env = {Con{p, Con{lam, Con{B.Q.of_posq(p1), Con{B.Q.inv_posq(p1), Con{B.Q.inv_posq(d2), Con{qd2, Nil{}}}}}}} : R.QEnv()}
  +ep = {R.QV{0} : R.QExpr}
  +el = {R.QV{1} : R.QExpr}
  +ep1 = {R.QV{2} : R.QExpr}
  +eip1 = {R.QV{3} : R.QExpr}
  +eid2 = {R.QV{4} : R.QExpr}
  +eqd2 = {R.QV{5} : R.QExpr}
  +hD2Eq = B.Q.eq_trans(qd2, B.Q.mul(B.Q.two(), B.Q.of_posq(B.PosQ.mul(p1, p1))),
    B.Q.mul(B.Q.two(), B.Q.mul(B.Q.of_posq(p1), B.Q.of_posq(p1))), B.PosQ.q_mul(B.PosQ.two(), B.PosQ.mul(p1, p1)),
    B.Q.mul_congr_r(B.Q.two(), B.Q.of_posq(B.PosQ.mul(p1, p1)), B.Q.mul(B.Q.of_posq(p1), B.Q.of_posq(p1)), B.PosQ.q_mul(p1, p1)))
  +hMulLe = R.Ring.q_le_farkas(env,
    R.QMul{eqd2, R.QMul{R.QExpr.sq(R.QSub{ep, R.QC{B.Q.one()}}), eid2}}, R.QMul{eqd2, R.QSub{R.QC{B.Q.one()}, R.QMul{el, eip1}}},
    B.Q.zero(), B.Q.nonneg_zero(),
    Con{R.LeHyp.const(env, B.Q.one(), B.Q.nonneg_one(), R.QExpr.sq(el), R.QMul{R.QC{B.Q.four()}, ep}, hRam), Nil{}},
    Con{R.EqHyp{R.QSub{R.QC{B.Q.one()}, R.QMul{el, eip1}}, eqd2, R.QMul{R.QC{B.Q.two()}, R.QMul{ep1, ep1}}, hD2Eq},
    Con{R.EqHyp{R.QNeg{R.QExpr.sq(R.QSub{ep, R.QC{B.Q.one()}})}, R.QMul{eqd2, eid2}, R.QC{B.Q.one()}, B.Q.mul_inv_posq(d2)},
    Con{R.EqHyp{R.QNeg{R.QMul{R.QC{B.Q.two()}, R.QMul{ep1, el}}}, R.QMul{ep1, eip1}, R.QC{B.Q.one()}, B.Q.mul_inv_posq(p1)},
    Con{R.EqHyp{R.QMul{R.QC{B.Q.two()}, R.QSub{R.QAdd{ep1, R.QAdd{ep, R.QC{B.Q.one()}}}, el}}, ep1, R.QAdd{ep, R.QC{B.Q.one()}}, hp1}, Nil{}}}}},
    Con{R.QSub{R.QAdd{ep, R.QC{B.Q.one()}}, el}, Nil{}}, {==})
  B.AndIntro{ramanujan_floor_pos(p, p1, hp), B.Q.le_mul_pos_cancel_left(qd2, ramanujan_gap_floor(p, p1), norm_gap(p1, lam), B.PosQ.q_pos(d2), hMulLe)}

# Sharper Rational Witness for p = 5: lam^2 <= 20 => lam < 9/2, mu = 1 - lam/6 > 1/4, 3/mu < 12!
def q_le_of_eq_or_gt(+a: B.Q, +b: B.Q, h: B.POr<&2, &2, B.Q.eq(a, b), B.Q.lt(b, a)>) -> B.Q.le(b, a):
  match h:
    case B.OrL{heq}: B.Q.le_of_eq(b, a, B.Q.eq_sym(a, b, heq))
    case B.OrR{hgt}: B.Q.le_of_lt(b, a, hgt)

def ramanujan_p5_lt_nine_halves.go(+lam: B.Q, hRam: IsRamanujan(B.Q.five(), lam),
  t: B.POr<&2, &2, B.Q.lt(lam, qNineHalves()), B.POr<&2, &2, B.Q.eq(lam, qNineHalves()), B.Q.lt(qNineHalves(), lam)>>) ->
  B.Q.lt(lam, qNineHalves()):
  match t:
    case B.OrL{hlt}: hlt
    case B.OrR{hge}:
      +env = {Con{lam, Nil{}} : R.QEnv()}
      +el = {R.QV{0} : R.QExpr}
      +e92 = {R.QC{qNineHalves()} : R.QExpr}
      +hLe = q_le_of_eq_or_gt(lam, qNineHalves(), hge)
      +hSumNonneg = B.Q.le_trans(B.Q.zero(), B.Q.add(qNineHalves(), qNineHalves()), B.Q.add(lam, qNineHalves()),
        B.Q.le_of_dec(B.Q.zero(), B.Q.add(qNineHalves(), qNineHalves()), {==}),
        B.Q.le_add_le(qNineHalves(), lam, qNineHalves(), qNineHalves(), hLe, B.Q.le_refl(qNineHalves())))
      B.Empty.elim(B.Q.lt(lam, qNineHalves()),
        R.Ring.q_refute(env, R.LtHyp.const(env, qQuarter(), B.Q.lt_of_dec(B.Q.zero(), qQuarter(), {==})), B.Q.zero(), B.Q.nonneg_zero(),
          Con{R.LeHyp.const(env, B.Q.one(), B.Q.nonneg_one(), R.QExpr.sq(el), R.QMul{R.QC{B.Q.four()}, R.QC{B.Q.five()}}, hRam),
          Con{R.LeHyp{R.QAdd{el, e92}, hSumNonneg, e92, el, hLe}, Nil{}}}, Nil{}, Nil{}, {==}))

def ramanujan_p5_mitosis.go(+mu: B.Q, hGap: B.Q.lt(qQuarter(), mu),
  wit: B.PEx<&2, &2, B.PosQ, muPos => B.Q.eq(B.Q.of_posq(muPos), mu)>) ->
  B.PEx<&2, &2, B.PosQ, muPos => B.PAnd<&2, &2, B.Q.eq(B.Q.of_posq(muPos), mu), B.Q.lt(B.Q.div_posq(B.Q.three(), muPos), q12())>>:
  match wit:
    case B.ExIntro{+muPos, +hMuEq}:
      +env2 = {Con{B.Q.of_posq(muPos), Con{B.Q.inv_posq(muPos), Con{mu, Nil{}}}} : R.QEnv()}
      +hMit = R.Ring.q_lt_farkas(env2, R.QMul{R.QC{B.Q.three()}, R.QV{1}}, R.QC{q12()},
        R.LtHyp{R.QMul{R.QC{q12()}, R.QV{1}},
          B.Q.pos_mul_pos(q12(), B.Q.inv_posq(muPos), B.Q.lt_of_dec(B.Q.zero(), q12(), {==}), B.PosQ.q_pos(B.PosQ.inv(muPos))),
          R.QC{qQuarter()}, R.QV{2}, hGap}, B.Q.zero(), B.Q.nonneg_zero(), Nil{},
        Con{R.EqHyp{R.QMul{R.QC{q12()}, R.QV{1}}, R.QV{0}, R.QV{2}, hMuEq},
        Con{R.EqHyp{R.QC{B.Q.neg(q12())}, R.QMul{R.QV{0}, R.QV{1}}, R.QC{B.Q.one()}, B.Q.mul_inv_posq(muPos)}, Nil{}}}, Nil{}, {==})
      B.ExIntro{muPos, B.AndIntro{hMuEq, hMit}}

def ramanujan_p5_gap_quarter(+lam: B.Q, hRam: IsRamanujan(B.Q.five(), lam)) ->
  B.PAnd<&2, &2, B.Q.lt(lam, qNineHalves()),
  B.PAnd<&2, &2, B.Q.lt(qQuarter(), norm_gap(pq6(), lam)),
                 B.PEx<&2, &2, B.PosQ, muPos =>
                   B.PAnd<&2, &2, B.Q.eq(B.Q.of_posq(muPos), norm_gap(pq6(), lam)), B.Q.lt(B.Q.div_posq(B.Q.three(), muPos), q12())>>>>:
  +hLt92 = ramanujan_p5_lt_nine_halves.go(lam, hRam, B.Q.tri(lam, qNineHalves()))
  +mu = norm_gap(pq6(), lam)
  +env = {Con{lam, Nil{}} : R.QEnv()}
  +hGap = R.Ring.q_lt_farkas(env, R.QC{qQuarter()}, R.QSub{R.QC{B.Q.one()}, R.QMul{R.QV{0}, R.QC{B.Q.inv_posq(pq6())}}},
    R.LtHyp{R.QC{B.Q.inv_posq(pq6())}, B.PosQ.q_pos(B.PosQ.inv(pq6())), R.QV{0}, R.QC{qNineHalves()}, hLt92},
    B.Q.zero(), B.Q.nonneg_zero(), Nil{}, Nil{}, Nil{}, {==})
  +hMuPos = B.Q.lt_le_trans(B.Q.zero(), qQuarter(), mu, B.Q.lt_of_dec(B.Q.zero(), qQuarter(), {==}), B.Q.le_of_lt(qQuarter(), mu, hGap))
  B.AndIntro{hLt92, B.AndIntro{hGap, ramanujan_p5_mitosis.go(mu, hGap, B.Q.pos_of_qpos(mu, hMuPos))}}

# TOWER LIFT THEOREM: ANY Ramanujan `Sc.ScaleTower` yields `Sc.HasUniformContinuumGap(T)`!
def ramanujan_tower_bound_at(~T: Sc.ScaleTower, +p: B.Q, +p1: B.PosQ, +mu0: B.PosQ,
  hp: B.Q.lt(B.Q.one(), p), hp1: B.Q.eq(B.Q.of_posq(p1), B.Q.add(p, B.Q.one())),
  hMu0: B.Q.eq(B.Q.of_posq(mu0), ramanujan_gap_floor(p, p1)), +lamk: B.Q, +k: Nat,
  hGapK: B.Q.eq(Sc.ScaleTower.gap(T, k), norm_gap(p1, lamk)), hRamK: IsRamanujan(p, lamk)) ->
  B.Q.le(B.Q.of_posq(mu0), Sc.ScaleTower.gap(T, k)):
  +hLe = B.PAnd.snd(&2, &2, B.Q.pos(ramanujan_gap_floor(p, p1)), B.Q.le(ramanujan_gap_floor(p, p1), norm_gap(p1, lamk)),
    ramanujan_implies_rational_gap(p, p1, lamk, hp, hp1, hRamK))
  B.Q.le_rw(ramanujan_gap_floor(p, p1), B.Q.of_posq(mu0), norm_gap(p1, lamk), Sc.ScaleTower.gap(T, k),
    B.Q.eq_sym(B.Q.of_posq(mu0), ramanujan_gap_floor(p, p1), hMu0),
    B.Q.eq_sym(Sc.ScaleTower.gap(T, k), norm_gap(p1, lamk), hGapK), hLe)

def ramanujan_tower_has_uniform_gap.go(~T: Sc.ScaleTower, ~lam: Nat -> B.Q, +p: B.Q, +p1: B.PosQ,
  hp: B.Q.lt(B.Q.one(), p), hp1: B.Q.eq(B.Q.of_posq(p1), B.Q.add(p, B.Q.one())),
  hGap: @+k: Nat -> B.Q.eq(Sc.ScaleTower.gap(T, k), norm_gap(p1, lam(k))), hRam: @+k: Nat -> IsRamanujan(p, lam(k)),
  wit: B.PEx<&2, &2, B.PosQ, mu0 => B.Q.eq(B.Q.of_posq(mu0), ramanujan_gap_floor(p, p1))>) ->
  B.PEx<&2, &0, B.PosQ, mu0 => B.PAnd<&2, &0, B.Q.eq(B.Q.of_posq(mu0), ramanujan_gap_floor(p, p1)),
    @k: Nat -> B.Q.le(B.Q.of_posq(mu0), Sc.ScaleTower.gap(T, k))>>:
  match wit:
    case B.ExIntro{+mu0, +hMu0}:
      B.ExIntro{mu0, B.AndIntro{hMu0, +k => ramanujan_tower_bound_at(~T, p, p1, mu0, hp, hp1, hMu0, lam(k), k, hGap(k), hRam(k))}}

def ramanujan_tower_has_uniform_gap(~T: Sc.ScaleTower, ~lam: Nat -> B.Q, +p: B.Q, +p1: B.PosQ,
  +hp: B.Q.lt(B.Q.one(), p), hp1: B.Q.eq(B.Q.of_posq(p1), B.Q.add(p, B.Q.one())),
  hGap: @+k: Nat -> B.Q.eq(Sc.ScaleTower.gap(T, k), norm_gap(p1, lam(k))), hRam: @+k: Nat -> IsRamanujan(p, lam(k))) ->
  B.PEx<&2, &0, B.PosQ, mu0 => B.PAnd<&2, &0, B.Q.eq(B.Q.of_posq(mu0), ramanujan_gap_floor(p, p1)),
    @k: Nat -> B.Q.le(B.Q.of_posq(mu0), Sc.ScaleTower.gap(T, k))>>:
  ramanujan_tower_has_uniform_gap.go(~T, ~lam, p, p1, hp, hp1, hGap, hRam,
    B.Q.pos_of_qpos(ramanujan_gap_floor(p, p1), ramanujan_floor_pos(p, p1, hp)))

def ramanujan_tower_continuum_gap.unpack(~T: Sc.ScaleTower, +p: B.Q, +p1: B.PosQ,
  w: B.PEx<&2, &0, B.PosQ, mu0 => B.PAnd<&2, &0, B.Q.eq(B.Q.of_posq(mu0), ramanujan_gap_floor(p, p1)),
    @k: Nat -> B.Q.le(B.Q.of_posq(mu0), Sc.ScaleTower.gap(T, k))>>) -> Sc.HasUniformContinuumGap(T):
  match w:
    case B.ExIntro{mu0, B.AndIntro{_, hBound}}: B.ExIntro{mu0, hBound}

def ramanujan_tower_continuum_gap(~T: Sc.ScaleTower, ~lam: Nat -> B.Q, +p: B.Q, +p1: B.PosQ,
  hp: B.Q.lt(B.Q.one(), p), hp1: B.Q.eq(B.Q.of_posq(p1), B.Q.add(p, B.Q.one())),
  hGap: @+k: Nat -> B.Q.eq(Sc.ScaleTower.gap(T, k), norm_gap(p1, lam(k))), hRam: @+k: Nat -> IsRamanujan(p, lam(k))) ->
  Sc.HasUniformContinuumGap(T):
  ramanujan_tower_continuum_gap.unpack(~T, p, p1, ramanujan_tower_has_uniform_gap(~T, ~lam, p, p1, hp, hp1, hGap, hRam))
