import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./naturals.bend as N
import ./vectors.bend as Vec
import ./matrices.bend as Mat

# ============================================================================
# Pure-Rational Rotation Maps & Spectral Walk Operators (`categories/rotation_maps.bend`)
# Built directly on `Vec.QVec()` and `Mat` (`Vec.QMat()`): ZERO axioms, ZERO `?TODO`,
# ZERO `@unsafe`, ZERO Classical, mandatory termination.
# ============================================================================

# --- 0. Algebraic Order Helpers ---

def q_mul_pos_cancel_eq(+d: B.Q, +a: B.Q, +b: B.Q, +hd: B.Q.pos(d), +h: B.Q.eq(B.Q.mul(d, a), B.Q.mul(d, b))) -> B.Q.eq(a, b):
  +da = B.Q.mul(d, a); +db = B.Q.mul(d, b)
  B.Q.le_antisymm(a, b, B.Q.le_mul_pos_cancel_left(d, a, b, hd, B.Q.le_of_eq(da, db, h)), B.Q.le_mul_pos_cancel_left(d, b, a, hd, B.Q.le_of_eq(db, da, B.Q.eq_sym(da, db, h))))
def q_le_of_sq_le.go(+a: B.Q, +b: B.Q, +hb: B.Q.nonneg(b), hsq: B.Q.le(B.Q.sq(a), B.Q.sq(b)), t: B.POr<&2, &2, B.Q.lt(a, b), B.POr<&2, &2, B.Q.eq(a, b), B.Q.lt(b, a)>>) -> B.Q.le(a, b):
  match t:
    case B.OrL{hlt}: B.Q.le_of_lt(a, b, hlt)
    case B.OrR{B.OrL{heq}}: B.Q.le_of_eq(a, b, heq)
    case B.OrR{B.OrR{+hgt}}:
      +hp = B.Q.pos_mul_pos(B.Q.sub(a, b), B.Q.add(a, b), B.Q.pos_sub_of_lt(b, a, hgt), B.Q.pos_add_nonneg(a, b, B.Q.le_lt_trans(B.Q.zero(), b, a, hb, hgt), hb))
      +hd = R.Ring.q_eq({Con{a, Con{b, Nil{}}} : R.QEnv()}, R.QMul{R.QSub{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{0}, R.QV{1}}}, R.QSub{R.QExpr.sq(R.QV{0}), R.QExpr.sq(R.QV{1})}, {==})
      +hl = B.Q.lt_of_pos_sub(B.Q.sq(b), B.Q.sq(a), B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.sub(a, b), B.Q.add(a, b)), B.Q.sub(B.Q.sq(a), B.Q.sq(b)), B.Q.eq_refl(B.Q.zero()), hd, hp))
      B.Empty.elim(B.Q.le(a, b), B.Q.lt_not_le(B.Q.sq(b), B.Q.sq(a), hl, hsq))
def q_le_of_sq_le(+a: B.Q, +b: B.Q, hb: B.Q.nonneg(b), hsq: B.Q.le(B.Q.sq(a), B.Q.sq(b))) -> B.Q.le(a, b): q_le_of_sq_le.go(a, b, hb, hsq, B.Q.tri(a, b))
def q_zero_mul_add_r(+x: B.Q, +d: B.Q) -> B.Q.eq(B.Q.add(B.Q.mul(B.Q.zero(), x), d), d):
  B.Q.eq_trans(B.Q.add(B.Q.mul(B.Q.zero(), x), d), B.Q.add(B.Q.zero(), d), d, B.Q.add_congr(B.Q.mul(B.Q.zero(), x), B.Q.zero(), d, d, B.Q.mul_zero_l(x), B.Q.eq_refl(d)), B.Q.add_zero_l(d))

# --- 1. Vector Norms, Sums, Orthogonality & Pure-Rational Bounds ---

def vec_len(v: Vec.QVec()) -> Nat: Vec.list_len(B.Q, v)
def vec_sum(v: Vec.QVec()) -> B.Q: B.Q.sum(v)
def vec_const(+n: Nat, +c: B.Q) -> Vec.QVec():
  match n:
    case 0n: Nil{}
    case 1n+m: Con{c, vec_const(m, c)}
def vec_ones(+n: Nat) -> Vec.QVec(): vec_const(n, B.Q.one())
def norm_sq(+v: Vec.QVec()) -> B.Q: Vec.qdot(v, v)
def orth_const(+v: Vec.QVec()) -> Data: B.Q.eq(vec_sum(v), B.Q.zero())
def vec_const_len(+n: Nat, +c: B.Q) -> {vec_len(vec_const(n, c)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+m: Equal.cong(Nat, Nat, t => 1n+t, vec_len(vec_const(m, c)), m, vec_const_len(m, c))
def vec_ones_len(+n: Nat) -> {vec_len(vec_ones(n)) == n : Nat}: vec_const_len(n, B.Q.one())
def vec_const_append(+a: Nat, +b: Nat, +c: B.Q) -> {Vec.list_append(B.Q, vec_const(a, c), vec_const(b, c)) == vec_const(Nat.add(a, b), c) : Vec.QVec()}:
  match a:
    case 0n: {==}
    case 1n+a1: Equal.cong(Vec.QVec(), Vec.QVec(), t => Con{c, t}, Vec.list_append(B.Q, vec_const(a1, c), vec_const(b, c)), vec_const(Nat.add(a1, b), c), vec_const_append(a1, b, c))
def qvec_add_sub_cancel(+u: Vec.QVec(), +v: Vec.QVec(), hlen: {vec_len(u) == vec_len(v) : Nat}) -> Vec.qvec_eq(Vec.qvec_add(v, Vec.qvec_sub(u, v)), u):
  match u v hlen:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{_, ys} h0: B.Empty.elim(Unit, N.nat_zero_ne_succ(vec_len(ys), h0))
    case Con{_, xs} Nil{} h0: B.Empty.elim(Vec.qvec_eq(Nil{}, u), N.nat_succ_ne_zero(vec_len(xs), h0))
    case Con{+x, +xs} Con{+y, +ys} h1:
      B.AndIntro{B.Q.eq_trans(B.Q.add(y, B.Q.sub(x, y)), B.Q.add(B.Q.sub(x, y), y), x, B.Q.add_comm(y, B.Q.sub(x, y)), B.Q.sub_add_cancel(x, y)),
        qvec_add_sub_cancel(xs, ys, N.nat_succ_inj(vec_len(xs), vec_len(ys), h1))}
def qvec_eq_of_sub_all_zero(+u: Vec.QVec(), +v: Vec.QVec(), hlen: {vec_len(u) == vec_len(v) : Nat}, hz: Vec.AllZero(Vec.qvec_sub(u, v))) -> Vec.qvec_eq(u, v):
  match u v hlen hz:
    case Nil{} Nil{} _ _: Unit{}
    case Nil{} Con{_, ys} h0 _: B.Empty.elim(Vec.qvec_eq(Nil{}, v), N.nat_zero_ne_succ(vec_len(ys), h0))
    case Con{_, xs} Nil{} h0 _: B.Empty.elim(Vec.qvec_eq(u, Nil{}), N.nat_succ_ne_zero(vec_len(xs), h0))
    case Con{+x, +xs} Con{+y, +ys} h1 B.AndIntro{hxy, hr}: B.AndIntro{B.Q.eq_of_sub_zero(x, y, hxy), qvec_eq_of_sub_all_zero(xs, ys, N.nat_succ_inj(vec_len(xs), vec_len(ys), h1), hr)}
def vec_sum_congr(+u: Vec.QVec(), +v: Vec.QVec(), h: Vec.qvec_eq(u, v)) -> B.Q.eq(vec_sum(u), vec_sum(v)):
  match u v h:
    case Nil{} Nil{} _: B.Q.eq_refl(B.Q.zero())
    case Nil{} Con{_, _} e: B.Empty.elim(B.Q.eq(B.Q.zero(), vec_sum(v)), e)
    case Con{_, _} Nil{} e: B.Empty.elim(B.Q.eq(vec_sum(u), B.Q.zero()), e)
    case Con{+x, +xs} Con{+y, +ys} B.AndIntro{hxy, hr}: B.Q.add_congr(x, y, vec_sum(xs), vec_sum(ys), hxy, vec_sum_congr(xs, ys, hr))
def vec_sum_const(+d: Nat, +c: B.Q) -> B.Q.eq(vec_sum(vec_const(d, c)), B.Q.mul(N.q_of_nat(d), c)):
  match d:
    case 0n: B.Q.eq_sym(B.Q.mul(B.Q.zero(), c), B.Q.zero(), B.Q.mul_zero_l(c))
    case 1n+d1:
      R.Ring.q_eq_ideal({Con{c, Con{vec_sum(vec_const(d1, c)), Con{N.q_of_nat(d1), Con{N.q_of_nat(1n+d1), Nil{}}}}} : R.QEnv()}, R.QAdd{R.QV{0}, R.QV{1}}, R.QMul{R.QV{3}, R.QV{0}},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QMul{R.QV{2}, R.QV{0}}, vec_sum_const(d1, c)}, Con{R.EqHyp{R.QNeg{R.QV{0}}, R.QV{3}, R.QAdd{R.QC{B.Q.one()}, R.QV{2}}, N.q_of_nat_succ(d1)}, Nil{}}}, {==})
def qdot_const_r(+n: Nat, +c: B.Q, +v: Vec.QVec(), hv: {vec_len(v) == n : Nat}) -> B.Q.eq(Vec.qdot(v, vec_const(n, c)), B.Q.mul(c, vec_sum(v))):
  match n v hv:
    case 0n Nil{} _: B.Q.eq_sym(B.Q.mul(c, B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(c))
    case 0n Con{_, xs} h0: B.Empty.elim(B.Q.eq(B.Q.zero(), B.Q.mul(c, vec_sum(v))), N.nat_succ_ne_zero(vec_len(xs), h0))
    case 1n+n1 Nil{} h0: B.Empty.elim(B.Q.eq(B.Q.zero(), B.Q.mul(c, B.Q.zero())), N.nat_zero_ne_succ(n1, h0))
    case 1n+n1 Con{+x, +xs} h1:
      R.Ring.q_eq_ideal({Con{x, Con{c, Con{Vec.qdot(xs, vec_const(n1, c)), Con{vec_sum(xs), Nil{}}}}} : R.QEnv()}, R.QAdd{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}, R.QMul{R.QV{1}, R.QAdd{R.QV{0}, R.QV{3}}}, Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{2}, R.QMul{R.QV{1}, R.QV{3}}, qdot_const_r(n1, c, xs, N.nat_succ_inj(vec_len(xs), n1, h1))}, Nil{}}, {==})
def qdot_const_l(+n: Nat, +c: B.Q, +v: Vec.QVec(), hv: {vec_len(v) == n : Nat}) -> B.Q.eq(Vec.qdot(vec_const(n, c), v), B.Q.mul(c, vec_sum(v))):
  B.Q.eq_trans(Vec.qdot(vec_const(n, c), v), Vec.qdot(v, vec_const(n, c)), B.Q.mul(c, vec_sum(v)), Vec.qdot_comm(vec_const(n, c), v), qdot_const_r(n, c, v, hv))
def vec_sum_eq_qdot_ones(+n: Nat, +v: Vec.QVec(), hv: {vec_len(v) == n : Nat}) -> B.Q.eq(vec_sum(v), Vec.qdot(v, vec_ones(n))):
  B.Q.eq_trans(vec_sum(v), B.Q.mul(B.Q.one(), vec_sum(v)), Vec.qdot(v, vec_ones(n)), B.Q.eq_sym(B.Q.mul(B.Q.one(), vec_sum(v)), vec_sum(v), B.Q.mul_one_l(vec_sum(v))), B.Q.eq_sym(Vec.qdot(v, vec_ones(n)), B.Q.mul(B.Q.one(), vec_sum(v)), qdot_const_r(n, B.Q.one(), v, hv)))
def qdot_add_l(+u: Vec.QVec(), +v: Vec.QVec(), +w: Vec.QVec(), hlen: {vec_len(u) == vec_len(v) : Nat}) -> B.Q.eq(Vec.qdot(Vec.qvec_add(u, v), w), B.Q.add(Vec.qdot(u, w), Vec.qdot(v, w))):
  B.Q.eq_t3(Vec.qdot(Vec.qvec_add(u, v), w), Vec.qdot(w, Vec.qvec_add(u, v)), B.Q.add(Vec.qdot(w, u), Vec.qdot(w, v)), B.Q.add(Vec.qdot(u, w), Vec.qdot(v, w)), Vec.qdot_comm(Vec.qvec_add(u, v), w), Vec.qdot_add_r(w, u, v, hlen), B.Q.add_congr(Vec.qdot(w, u), Vec.qdot(u, w), Vec.qdot(w, v), Vec.qdot(v, w), Vec.qdot_comm(w, u), Vec.qdot_comm(w, v)))
def qdot_sub_r(+u: Vec.QVec(), +v: Vec.QVec(), +w: Vec.QVec(), hlen: {vec_len(v) == vec_len(w) : Nat}) -> B.Q.eq(Vec.qdot(u, Vec.qvec_sub(v, w)), B.Q.sub(Vec.qdot(u, v), Vec.qdot(u, w))):
  match u v w hlen:
    case Nil{} _ _ _: B.Q.eq_sym(B.Q.sub(B.Q.zero(), B.Q.zero()), B.Q.zero(), B.Q.add_zero_r(B.Q.zero()))
    case Con{_, _} Nil{} Nil{} _: B.Q.eq_sym(B.Q.sub(B.Q.zero(), B.Q.zero()), B.Q.zero(), B.Q.add_zero_r(B.Q.zero()))
    case Con{_, _} Nil{} Con{_, ws} h0: B.Empty.elim(B.Q.eq(B.Q.zero(), B.Q.sub(B.Q.zero(), Vec.qdot(u, w))), N.nat_zero_ne_succ(vec_len(ws), h0))
    case Con{_, _} Con{_, vs} Nil{} h0: B.Empty.elim(B.Q.eq(B.Q.zero(), B.Q.sub(Vec.qdot(u, v), B.Q.zero())), N.nat_succ_ne_zero(vec_len(vs), h0))
    case Con{+x, +xs} Con{+y, +ys} Con{+z, +zs} h1:
      R.Ring.q_eq_ideal({Con{x, Con{y, Con{z, Con{Vec.qdot(xs, Vec.qvec_sub(ys, zs)), Con{Vec.qdot(xs, ys), Con{Vec.qdot(xs, zs), Nil{}}}}}}} : R.QEnv()},
        R.QAdd{R.QMul{R.QV{0}, R.QSub{R.QV{1}, R.QV{2}}}, R.QV{3}}, R.QSub{R.QAdd{R.QMul{R.QV{0}, R.QV{1}}, R.QV{4}}, R.QAdd{R.QMul{R.QV{0}, R.QV{2}}, R.QV{5}}}, Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{3}, R.QSub{R.QV{4}, R.QV{5}}, qdot_sub_r(xs, ys, zs, N.nat_succ_inj(vec_len(ys), vec_len(zs), h1))}, Nil{}}, {==})
def qdot_sub_l(+u: Vec.QVec(), +v: Vec.QVec(), +w: Vec.QVec(), hlen: {vec_len(u) == vec_len(v) : Nat}) -> B.Q.eq(Vec.qdot(Vec.qvec_sub(u, v), w), B.Q.sub(Vec.qdot(u, w), Vec.qdot(v, w))):
  B.Q.eq_t3(Vec.qdot(Vec.qvec_sub(u, v), w), Vec.qdot(w, Vec.qvec_sub(u, v)), B.Q.sub(Vec.qdot(w, u), Vec.qdot(w, v)), B.Q.sub(Vec.qdot(u, w), Vec.qdot(v, w)), Vec.qdot_comm(Vec.qvec_sub(u, v), w), qdot_sub_r(w, u, v, hlen), B.Q.sub_congr(Vec.qdot(w, u), Vec.qdot(u, w), Vec.qdot(w, v), Vec.qdot(v, w), Vec.qdot_comm(w, u), Vec.qdot_comm(w, v)))
def vec_sum_add(+u: Vec.QVec(), +v: Vec.QVec(), +hlen: {vec_len(u) == vec_len(v) : Nat}) -> B.Q.eq(vec_sum(Vec.qvec_add(u, v)), B.Q.add(vec_sum(u), vec_sum(v))):
  +n = vec_len(u); +o = vec_ones(n)
  B.Q.eq_t3(vec_sum(Vec.qvec_add(u, v)), Vec.qdot(Vec.qvec_add(u, v), o), B.Q.add(Vec.qdot(u, o), Vec.qdot(v, o)), B.Q.add(vec_sum(u), vec_sum(v)), vec_sum_eq_qdot_ones(n, Vec.qvec_add(u, v), Vec.qvec_add_len(u, v, hlen)), qdot_add_l(u, v, o, hlen),
    B.Q.add_congr(Vec.qdot(u, o), vec_sum(u), Vec.qdot(v, o), vec_sum(v), B.Q.eq_sym(vec_sum(u), Vec.qdot(u, o), vec_sum_eq_qdot_ones(n, u, {==})), B.Q.eq_sym(vec_sum(v), Vec.qdot(v, o), vec_sum_eq_qdot_ones(n, v, Equal.sym(Nat, vec_len(u), vec_len(v), hlen)))))
def vec_sum_scale(+c: B.Q, +v: Vec.QVec()) -> B.Q.eq(vec_sum(Vec.qvec_scale(c, v)), B.Q.mul(c, vec_sum(v))):
  +n = vec_len(v); +o = vec_ones(n)
  B.Q.eq_t3(vec_sum(Vec.qvec_scale(c, v)), Vec.qdot(Vec.qvec_scale(c, v), o), B.Q.mul(c, Vec.qdot(v, o)), B.Q.mul(c, vec_sum(v)), vec_sum_eq_qdot_ones(n, Vec.qvec_scale(c, v), Vec.qvec_scale_len(c, v)), Vec.qdot_scale_l(c, v, o), B.Q.mul_congr_r(c, Vec.qdot(v, o), vec_sum(v), B.Q.eq_sym(vec_sum(v), Vec.qdot(v, o), vec_sum_eq_qdot_ones(n, v, {==}))))
def vec_sum_sub(+u: Vec.QVec(), +v: Vec.QVec(), +hlen: {vec_len(u) == vec_len(v) : Nat}) -> B.Q.eq(vec_sum(Vec.qvec_sub(u, v)), B.Q.sub(vec_sum(u), vec_sum(v))):
  +n = vec_len(u); +o = vec_ones(n)
  B.Q.eq_t3(vec_sum(Vec.qvec_sub(u, v)), Vec.qdot(Vec.qvec_sub(u, v), o), B.Q.sub(Vec.qdot(u, o), Vec.qdot(v, o)), B.Q.sub(vec_sum(u), vec_sum(v)), vec_sum_eq_qdot_ones(n, Vec.qvec_sub(u, v), Vec.qvec_sub_len(u, v, hlen)), qdot_sub_l(u, v, o, hlen),
    B.Q.sub_congr(Vec.qdot(u, o), vec_sum(u), Vec.qdot(v, o), vec_sum(v), B.Q.eq_sym(vec_sum(u), Vec.qdot(u, o), vec_sum_eq_qdot_ones(n, u, {==})), B.Q.eq_sym(vec_sum(v), Vec.qdot(v, o), vec_sum_eq_qdot_ones(n, v, Equal.sym(Nat, vec_len(u), vec_len(v), hlen)))))

def norm_sq_nonneg(+v: Vec.QVec()) -> B.Q.nonneg(norm_sq(v)): Vec.qdot_self_nonneg(v)
def norm_sq_congr(+u: Vec.QVec(), +v: Vec.QVec(), +h: Vec.qvec_eq(u, v)) -> B.Q.eq(norm_sq(u), norm_sq(v)): Vec.qdot_congr(u, v, u, v, h, h)
def norm_sq_scale(+c: B.Q, +v: Vec.QVec()) -> B.Q.eq(norm_sq(Vec.qvec_scale(c, v)), B.Q.mul(B.Q.sq(c), norm_sq(v))):
  +sv = Vec.qvec_scale(c, v)
  B.Q.eq_t3(Vec.qdot(sv, sv), B.Q.mul(c, Vec.qdot(v, sv)), B.Q.mul(c, B.Q.mul(c, norm_sq(v))), B.Q.mul(B.Q.sq(c), norm_sq(v)),
    Vec.qdot_scale_l(c, v, sv), B.Q.mul_congr_r(c, Vec.qdot(v, sv), B.Q.mul(c, norm_sq(v)), Vec.qdot_scale_r(c, v, v)),
    B.Q.eq_sym(B.Q.mul(B.Q.sq(c), norm_sq(v)), B.Q.mul(c, B.Q.mul(c, norm_sq(v))), B.Q.mul_assoc(c, c, norm_sq(v))))
def norm_sq_add(+n: Nat, +u: Vec.QVec(), +v: Vec.QVec(), hu: {vec_len(u) == n : Nat}, hv: {vec_len(v) == n : Nat}) ->
  B.Q.eq(norm_sq(Vec.qvec_add(u, v)), B.Q.add(B.Q.add(norm_sq(u), B.Q.mul(B.Q.two(), Vec.qdot(u, v))), norm_sq(v))):
  +hl = Equal.trans(Nat, vec_len(u), n, vec_len(v), hu, Equal.sym(Nat, vec_len(v), n, hv))
  +uv = Vec.qvec_add(u, v); +nu = norm_sq(u); +nv = norm_sq(v); +d = Vec.qdot(u, v)
  B.Q.eq_t3(Vec.qdot(uv, uv), B.Q.add(Vec.qdot(u, uv), Vec.qdot(v, uv)), B.Q.add(B.Q.add(nu, d), B.Q.add(d, nv)), B.Q.add(B.Q.add(nu, B.Q.mul(B.Q.two(), d)), nv),
    qdot_add_l(u, v, uv, hl), B.Q.add_congr(Vec.qdot(u, uv), B.Q.add(nu, d), Vec.qdot(v, uv), B.Q.add(d, nv), Vec.qdot_add_r(u, u, v, hl),
      B.Q.eq_trans(Vec.qdot(v, uv), B.Q.add(Vec.qdot(v, u), nv), B.Q.add(d, nv), Vec.qdot_add_r(v, u, v, hl), B.Q.add_congr(Vec.qdot(v, u), d, nv, nv, Vec.qdot_comm(v, u), B.Q.eq_refl(nv)))),
    R.Ring.q_eq({Con{nu, Con{d, Con{nv, Nil{}}}} : R.QEnv()}, R.QAdd{R.QAdd{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{1}, R.QV{2}}}, R.QAdd{R.QAdd{R.QV{0}, R.QMul{R.QC{B.Q.two()}, R.QV{1}}}, R.QV{2}}, {==}))
def norm_sq_sub(+n: Nat, +u: Vec.QVec(), +v: Vec.QVec(), hu: {vec_len(u) == n : Nat}, hv: {vec_len(v) == n : Nat}) ->
  B.Q.eq(norm_sq(Vec.qvec_sub(u, v)), B.Q.add(B.Q.sub(norm_sq(u), B.Q.mul(B.Q.two(), Vec.qdot(u, v))), norm_sq(v))):
  +hl = Equal.trans(Nat, vec_len(u), n, vec_len(v), hu, Equal.sym(Nat, vec_len(v), n, hv))
  +uv = Vec.qvec_sub(u, v); +nu = norm_sq(u); +nv = norm_sq(v); +d = Vec.qdot(u, v)
  B.Q.eq_t3(Vec.qdot(uv, uv), B.Q.sub(Vec.qdot(u, uv), Vec.qdot(v, uv)), B.Q.sub(B.Q.sub(nu, d), B.Q.sub(d, nv)), B.Q.add(B.Q.sub(nu, B.Q.mul(B.Q.two(), d)), nv),
    qdot_sub_l(u, v, uv, hl), B.Q.sub_congr(Vec.qdot(u, uv), B.Q.sub(nu, d), Vec.qdot(v, uv), B.Q.sub(d, nv), qdot_sub_r(u, u, v, hl),
      B.Q.eq_trans(Vec.qdot(v, uv), B.Q.sub(Vec.qdot(v, u), nv), B.Q.sub(d, nv), qdot_sub_r(v, u, v, hl), B.Q.sub_congr(Vec.qdot(v, u), d, nv, nv, Vec.qdot_comm(v, u), B.Q.eq_refl(nv)))),
    R.Ring.q_eq({Con{nu, Con{d, Con{nv, Nil{}}}} : R.QEnv()}, R.QSub{R.QSub{R.QV{0}, R.QV{1}}, R.QSub{R.QV{1}, R.QV{2}}}, R.QAdd{R.QSub{R.QV{0}, R.QMul{R.QC{B.Q.two()}, R.QV{1}}}, R.QV{2}}, {==}))
def norm_sq_add_orth(+n: Nat, +u: Vec.QVec(), +v: Vec.QVec(), hu: {vec_len(u) == n : Nat}, hv: {vec_len(v) == n : Nat}, horth: B.Q.eq(Vec.qdot(u, v), B.Q.zero())) ->
  B.Q.eq(norm_sq(Vec.qvec_add(u, v)), B.Q.add(norm_sq(u), norm_sq(v))):
  R.Ring.q_eq_ideal({Con{norm_sq(Vec.qvec_add(u, v)), Con{norm_sq(u), Con{Vec.qdot(u, v), Con{norm_sq(v), Nil{}}}}} : R.QEnv()}, R.QV{0}, R.QAdd{R.QV{1}, R.QV{3}},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QAdd{R.QAdd{R.QV{1}, R.QMul{R.QC{B.Q.two()}, R.QV{2}}}, R.QV{3}}, norm_sq_add(n, u, v, hu, hv)},
    Con{R.EqHyp{R.QC{B.Q.two()}, R.QV{2}, R.QC{B.Q.zero()}, horth}, Nil{}}}, {==})
def parallelogram_upper(+n: Nat, +u: Vec.QVec(), +v: Vec.QVec(), +hu: {vec_len(u) == n : Nat}, +hv: {vec_len(v) == n : Nat}) ->
  B.Q.le(norm_sq(Vec.qvec_add(u, v)), B.Q.add(B.Q.mul(B.Q.two(), norm_sq(u)), B.Q.mul(B.Q.two(), norm_sq(v)))):
  +env = {Con{norm_sq(Vec.qvec_add(u, v)), Con{norm_sq(Vec.qvec_sub(u, v)), Con{norm_sq(u), Con{Vec.qdot(u, v), Con{norm_sq(v), Nil{}}}}}} : R.QEnv()}
  R.Ring.q_le_farkas(env, R.QV{0}, R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QMul{R.QC{B.Q.two()}, R.QV{4}}}, B.Q.zero(), B.Q.nonneg_zero(),
    Con{R.LeHyp.const(env, B.Q.one(), B.Q.nonneg_one(), R.QC{B.Q.zero()}, R.QV{1}, norm_sq_nonneg(Vec.qvec_sub(u, v))), Nil{}},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{0}, R.QAdd{R.QAdd{R.QV{2}, R.QMul{R.QC{B.Q.two()}, R.QV{3}}}, R.QV{4}}, norm_sq_add(n, u, v, hu, hv)},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{1}, R.QAdd{R.QSub{R.QV{2}, R.QMul{R.QC{B.Q.two()}, R.QV{3}}}, R.QV{4}}, norm_sq_sub(n, u, v, hu, hv)}, Nil{}}}, Nil{}, {==})
# Division-free Cauchy-Schwarz: `<u, v>^2 <= ||u||^2 ||v||^2` via `||x*ys - y*xs||^2 >= 0`.
def cauchy_schwarz_sq(+n: Nat, +u: Vec.QVec(), +v: Vec.QVec(), hu: {vec_len(u) == n : Nat}, hv: {vec_len(v) == n : Nat}) ->
  B.Q.le(B.Q.sq(Vec.qdot(u, v)), B.Q.mul(norm_sq(u), norm_sq(v))):
  match n u v hu hv:
    case 0n Nil{} Nil{} _ _: B.Q.le_refl(B.Q.zero())
    case 0n Con{_, xs} _ h0 _: B.Empty.elim(B.Q.le(B.Q.sq(Vec.qdot(u, v)), B.Q.mul(norm_sq(u), norm_sq(v))), N.nat_succ_ne_zero(vec_len(xs), h0))
    case 0n _ Con{_, ys} _ h0: B.Empty.elim(B.Q.le(B.Q.sq(Vec.qdot(u, v)), B.Q.mul(norm_sq(u), norm_sq(v))), N.nat_succ_ne_zero(vec_len(ys), h0))
    case 1n+n1 Nil{} _ h0 _: B.Empty.elim(B.Q.le(B.Q.sq(Vec.qdot(Nil{}, v)), B.Q.mul(norm_sq(Nil{}), norm_sq(v))), N.nat_zero_ne_succ(n1, h0))
    case 1n+n1 _ Nil{} _ h0: B.Empty.elim(B.Q.le(B.Q.sq(Vec.qdot(u, Nil{})), B.Q.mul(norm_sq(u), norm_sq(Nil{}))), N.nat_zero_ne_succ(n1, h0))
    case 1n+n1 Con{+x, +xs} Con{+y, +ys} h1 h2:
      +hxs = N.nat_succ_inj(vec_len(xs), n1, h1); +hys = N.nat_succ_inj(vec_len(ys), n1, h2)
      +wx = Vec.qvec_scale(x, ys); +wy = Vec.qvec_scale(y, xs); +dxy = Vec.qdot(xs, ys)
      +hdw = B.Q.eq_t3(Vec.qdot(wx, wy), B.Q.mul(x, Vec.qdot(ys, wy)), B.Q.mul(x, B.Q.mul(y, dxy)), B.Q.mul(B.Q.mul(x, y), dxy), Vec.qdot_scale_l(x, ys, wy),
        B.Q.mul_congr_r(x, Vec.qdot(ys, wy), B.Q.mul(y, dxy), B.Q.eq_trans(Vec.qdot(ys, wy), B.Q.mul(y, Vec.qdot(ys, xs)), B.Q.mul(y, dxy), Vec.qdot_scale_r(y, ys, xs), B.Q.mul_congr_r(y, Vec.qdot(ys, xs), dxy, Vec.qdot_comm(ys, xs)))),
        B.Q.eq_sym(B.Q.mul(B.Q.mul(x, y), dxy), B.Q.mul(x, B.Q.mul(y, dxy)), B.Q.mul_assoc(x, y, dxy)))
      +env = {Con{x, Con{y, Con{norm_sq(xs), Con{norm_sq(ys), Con{dxy, Con{norm_sq(Vec.qvec_sub(wx, wy)), Con{norm_sq(wx), Con{norm_sq(wy), Con{Vec.qdot(wx, wy), Nil{}}}}}}}}}} : R.QEnv()}
      R.Ring.q_le_farkas(env, R.QExpr.sq(R.QAdd{R.QMul{R.QV{0}, R.QV{1}}, R.QV{4}}), R.QMul{R.QAdd{R.QExpr.sq(R.QV{0}), R.QV{2}}, R.QAdd{R.QExpr.sq(R.QV{1}), R.QV{3}}}, B.Q.zero(), B.Q.nonneg_zero(),
        Con{R.LeHyp.const(env, B.Q.one(), B.Q.nonneg_one(), R.QC{B.Q.zero()}, R.QV{5}, norm_sq_nonneg(Vec.qvec_sub(wx, wy))),
        Con{R.LeHyp.const(env, B.Q.one(), B.Q.nonneg_one(), R.QExpr.sq(R.QV{4}), R.QMul{R.QV{2}, R.QV{3}}, cauchy_schwarz_sq(n1, xs, ys, hxs, hys)), Nil{}}},
        Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{5}, R.QAdd{R.QSub{R.QV{6}, R.QMul{R.QC{B.Q.two()}, R.QV{8}}}, R.QV{7}}, norm_sq_sub(n1, wx, wy, Equal.trans(Nat, vec_len(wx), vec_len(ys), n1, Vec.qvec_scale_len(x, ys), hys), Equal.trans(Nat, vec_len(wy), vec_len(xs), n1, Vec.qvec_scale_len(y, xs), hxs))},
        Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{6}, R.QMul{R.QExpr.sq(R.QV{0}), R.QV{3}}, norm_sq_scale(x, ys)},
        Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{7}, R.QMul{R.QExpr.sq(R.QV{1}), R.QV{2}}, norm_sq_scale(y, xs)},
        Con{R.EqHyp{R.QC{B.Q.two()}, R.QV{8}, R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{4}}, hdw}, Nil{}}}}}, Nil{}, {==})

# --- 2. Matrix-Vector Multiplication & Operator Algebra (`mat_vec`) ---

def mat_vec(M: Vec.QMat(), +v: Vec.QVec()) -> Vec.QVec():
  match M:
    case Nil{}: Nil{}
    case Con{row, rest}: Con{Vec.qdot(row, v), mat_vec(rest, v)}
def mat_vec_len_raw(+M: Vec.QMat(), +v: Vec.QVec()) -> {vec_len(mat_vec(M, v)) == Vec.list_len(Vec.QVec(), M) : Nat}:
  match M:
    case Nil{}: {==}
    case Con{_, rest}: Equal.cong(Nat, Nat, t => 1n+t, vec_len(mat_vec(rest, v)), Vec.list_len(Vec.QVec(), rest), mat_vec_len_raw(rest, v))
def mat_vec_len(+m: Nat, +n: Nat, +M: Vec.QMat(), +v: Vec.QVec(), hM: Mat.mat_shape(m, n, M)) -> {vec_len(mat_vec(M, v)) == m : Nat}:
  match hM:
    case B.AndIntro{hr, _}: Equal.trans(Nat, vec_len(mat_vec(M, v)), Vec.list_len(Vec.QVec(), M), m, mat_vec_len_raw(M, v), hr)
def mat_vec_congr(+M1: Vec.QMat(), +M2: Vec.QMat(), +v1: Vec.QVec(), +v2: Vec.QVec(), hM: Mat.mat_eq(M1, M2), +hv: Vec.qvec_eq(v1, v2)) -> Vec.qvec_eq(mat_vec(M1, v1), mat_vec(M2, v2)):
  match M1 M2 hM:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{_, _} e: B.Empty.elim(Vec.qvec_eq(Nil{}, mat_vec(M2, v2)), e)
    case Con{_, _} Nil{} e: B.Empty.elim(Vec.qvec_eq(mat_vec(M1, v1), Nil{}), e)
    case Con{+r1, +t1} Con{+r2, +t2} B.AndIntro{hr, ht}: B.AndIntro{Vec.qdot_congr(r1, r2, v1, v2, hr, hv), mat_vec_congr(t1, t2, v1, v2, ht, hv)}
def mat_vec_add(+M: Vec.QMat(), +u: Vec.QVec(), +v: Vec.QVec(), +hlen: {vec_len(u) == vec_len(v) : Nat}) -> Vec.qvec_eq(mat_vec(M, Vec.qvec_add(u, v)), Vec.qvec_add(mat_vec(M, u), mat_vec(M, v))):
  match M:
    case Nil{}: Unit{}
    case Con{+row, +rest}: B.AndIntro{Vec.qdot_add_r(row, u, v, hlen), mat_vec_add(rest, u, v, hlen)}
def mat_vec_scale(+c: B.Q, +M: Vec.QMat(), +v: Vec.QVec()) -> Vec.qvec_eq(mat_vec(M, Vec.qvec_scale(c, v)), Vec.qvec_scale(c, mat_vec(M, v))):
  match M:
    case Nil{}: Unit{}
    case Con{+row, +rest}: B.AndIntro{Vec.qdot_scale_r(c, row, v), mat_vec_scale(c, rest, v)}
def qdot_basis0(+m: Nat, +x: B.Q, +xs: Vec.QVec()) -> B.Q.eq(Vec.qdot(Mat.qvec_basis(1n+m, 0n), Con{x, xs}), x):
  B.Q.eq_trans(B.Q.add(B.Q.mul(B.Q.one(), x), Vec.qdot(Vec.qvec_zero(m), xs)), B.Q.add(x, B.Q.zero()), x,
    B.Q.add_congr(B.Q.mul(B.Q.one(), x), x, Vec.qdot(Vec.qvec_zero(m), xs), B.Q.zero(), B.Q.mul_one_l(x), Vec.qdot_all_zero_l(Vec.qvec_zero(m), xs, Vec.qvec_zero_all_zero(m))), B.Q.add_zero_r(x))
def mat_vec_id_shift(+m: Nat, +rem: Nat, +idx: Nat, +x: B.Q, +xs: Vec.QVec()) -> Vec.qvec_eq(mat_vec(Mat.mat_id.go(1n+m, rem, 1n+idx), Con{x, xs}), mat_vec(Mat.mat_id.go(m, rem, idx), xs)):
  match rem:
    case 0n: Unit{}
    case 1n+r1: B.AndIntro{q_zero_mul_add_r(x, Vec.qdot(Mat.qvec_basis(m, idx), xs)), mat_vec_id_shift(m, r1, 1n+idx, x, xs)}
def mat_vec_id(+n: Nat, +v: Vec.QVec(), hv: {vec_len(v) == n : Nat}) -> Vec.qvec_eq(mat_vec(Mat.mat_id(n), v), v):
  match n v hv:
    case 0n Nil{} _: Unit{}
    case 0n Con{_, xs} h0: B.Empty.elim(Vec.qvec_eq(Nil{}, v), N.nat_succ_ne_zero(vec_len(xs), h0))
    case 1n+m Nil{} h0: B.Empty.elim(Vec.qvec_eq(mat_vec(Mat.mat_id(1n+m), Nil{}), Nil{}), N.nat_zero_ne_succ(m, h0))
    case 1n+m Con{+x, +xs} h1:
      B.AndIntro{qdot_basis0(m, x, xs), Vec.qvec_eq_trans(mat_vec(Mat.mat_id.go(1n+m, m, 1n), Con{x, xs}), mat_vec(Mat.mat_id(m), xs), xs,
        mat_vec_id_shift(m, m, 0n, x, xs), mat_vec_id(m, xs, N.nat_succ_inj(vec_len(xs), m, h1)))}

def qdot_mat_vec_nil(+M: Vec.QMat(), +u: Vec.QVec()) -> B.Q.eq(Vec.qdot(u, mat_vec(M, Nil{})), B.Q.zero()):
  match M u:
    case Nil{} Nil{}: B.Q.eq_refl(B.Q.zero())
    case Nil{} Con{_, _}: B.Q.eq_refl(B.Q.zero())
    case Con{_, _} Nil{}: B.Q.eq_refl(B.Q.zero())
    case Con{Nil{}, +rest} Con{+a, +as}: B.Q.eq_trans(B.Q.add(B.Q.mul(a, B.Q.zero()), Vec.qdot(as, mat_vec(rest, Nil{}))), B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(), B.Q.add_congr(B.Q.mul(a, B.Q.zero()), B.Q.zero(), Vec.qdot(as, mat_vec(rest, Nil{})), B.Q.zero(), B.Q.mul_zero_r(a), qdot_mat_vec_nil(rest, as)), B.Q.add_zero_r(B.Q.zero()))
    case Con{Con{_, _}, +rest} Con{+a, +as}: B.Q.eq_trans(B.Q.add(B.Q.mul(a, B.Q.zero()), Vec.qdot(as, mat_vec(rest, Nil{}))), B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(), B.Q.add_congr(B.Q.mul(a, B.Q.zero()), B.Q.zero(), Vec.qdot(as, mat_vec(rest, Nil{})), B.Q.zero(), B.Q.mul_zero_r(a), qdot_mat_vec_nil(rest, as)), B.Q.add_zero_r(B.Q.zero()))
def qdot_mat_vec_cons(+n1: Nat, +M: Vec.QMat(), +u: Vec.QVec(), +y: B.Q, +ys: Vec.QVec(), hall: Vec.AllLen(1n+n1, M)) ->
  B.Q.eq(Vec.qdot(u, mat_vec(M, Con{y, ys})), B.Q.add(B.Q.mul(Vec.qdot(Vec.mat_col0(M), u), y), Vec.qdot(u, mat_vec(Vec.mat_drop_col0(M), ys)))):
  match M u hall:
    case Nil{} Nil{} _: B.Q.eq_sym(B.Q.add(B.Q.mul(B.Q.zero(), y), B.Q.zero()), B.Q.zero(), q_zero_mul_add_r(y, B.Q.zero()))
    case Nil{} Con{_, _} _: B.Q.eq_sym(B.Q.add(B.Q.mul(B.Q.zero(), y), B.Q.zero()), B.Q.zero(), q_zero_mul_add_r(y, B.Q.zero()))
    case Con{_, _} Nil{} _: B.Q.eq_sym(B.Q.add(B.Q.mul(B.Q.zero(), y), B.Q.zero()), B.Q.zero(), q_zero_mul_add_r(y, B.Q.zero()))
    case Con{Nil{}, _} Con{_, _} B.AndIntro{h0, _}:
      B.Empty.elim(B.Q.eq(Vec.qdot(u, mat_vec(M, Con{y, ys})), B.Q.add(B.Q.mul(Vec.qdot(Vec.mat_col0(M), u), y), Vec.qdot(u, mat_vec(Vec.mat_drop_col0(M), ys)))), N.nat_zero_ne_succ(n1, h0))
    case Con{Con{+x, +xs}, +rest} Con{+a, +as} B.AndIntro{_, hrest}:
      +env = {Con{a, Con{x, Con{y, Con{Vec.qdot(xs, ys), Con{Vec.qdot(as, mat_vec(rest, Con{y, ys})), Con{Vec.qdot(Vec.mat_col0(rest), as), Con{Vec.qdot(as, mat_vec(Vec.mat_drop_col0(rest), ys)), Nil{}}}}}}}} : R.QEnv()}
      R.Ring.q_eq_ideal(env, R.QAdd{R.QMul{R.QV{0}, R.QAdd{R.QMul{R.QV{1}, R.QV{2}}, R.QV{3}}}, R.QV{4}},
        R.QAdd{R.QMul{R.QAdd{R.QMul{R.QV{1}, R.QV{0}}, R.QV{5}}, R.QV{2}}, R.QAdd{R.QMul{R.QV{0}, R.QV{3}}, R.QV{6}}},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{4}, R.QAdd{R.QMul{R.QV{5}, R.QV{2}}, R.QV{6}}, qdot_mat_vec_cons(n1, rest, as, y, ys, hrest)}, Nil{}}, {==})
def mat_vec_adjoint(+m: Nat, +n: Nat, +M: Vec.QMat(), +u: Vec.QVec(), +v: Vec.QVec(), hM: Mat.mat_shape(m, n, M), hu: {vec_len(u) == m : Nat}, hv: {vec_len(v) == n : Nat}) ->
  B.Q.eq(Vec.qdot(u, mat_vec(M, v)), Vec.qdot(mat_vec(Mat.mat_transpose(n, M), u), v)):
  match n v hM hv:
    case 0n Nil{} _ _: qdot_mat_vec_nil(M, u)
    case 0n Con{_, ys} _ h0: B.Empty.elim(B.Q.eq(Vec.qdot(u, mat_vec(M, v)), Vec.qdot(Nil{}, v)), N.nat_succ_ne_zero(vec_len(ys), h0))
    case 1n+n1 Nil{} _ h0: B.Empty.elim(B.Q.eq(Vec.qdot(u, mat_vec(M, Nil{})), Vec.qdot(mat_vec(Mat.mat_transpose(1n+n1, M), u), Nil{})), N.nat_zero_ne_succ(n1, h0))
    case 1n+n1 Con{+y, +ys} B.AndIntro{hrows, +hall} h1:
      +Md = Vec.mat_drop_col0(M); +c0 = B.Q.mul(Vec.qdot(Vec.mat_col0(M), u), y)
      +hsh = {B.AndIntro{Equal.trans(Nat, Vec.list_len(Vec.QVec(), Md), Vec.list_len(Vec.QVec(), M), m, Vec.mat_drop_col0_len(M), hrows), Vec.mat_drop_col0_all_len(n1, M, hall)} : Mat.mat_shape(m, n1, Md)}
      B.Q.eq_trans(Vec.qdot(u, mat_vec(M, Con{y, ys})), B.Q.add(c0, Vec.qdot(u, mat_vec(Md, ys))), B.Q.add(c0, Vec.qdot(mat_vec(Mat.mat_transpose(n1, Md), u), ys)),
        qdot_mat_vec_cons(n1, M, u, y, ys, hall),
        B.Q.add_congr(c0, c0, Vec.qdot(u, mat_vec(Md, ys)), Vec.qdot(mat_vec(Mat.mat_transpose(n1, Md), u), ys), B.Q.eq_refl(c0), mat_vec_adjoint(m, n1, Md, u, ys, hsh, hu, N.nat_succ_inj(vec_len(ys), n1, h1))))
def mat_mul_row_eq_mat_vec(+row: Vec.QVec(), +Bt: Vec.QMat()) -> Vec.qvec_eq(Mat.mat_mul_row(row, Bt), mat_vec(Bt, row)):
  match Bt:
    case Nil{}: Unit{}
    case Con{+col, +rest}: B.AndIntro{Vec.qdot_comm(row, col), mat_mul_row_eq_mat_vec(row, rest)}
def mat_vec_mul_assoc.go(+k: Nat, +n: Nat, +A: Vec.QMat(), +Bm: Vec.QMat(), +v: Vec.QVec(), hA_all: Vec.AllLen(k, A), +hB: Mat.mat_shape(k, n, Bm), +hv: {vec_len(v) == n : Nat}) ->
  Vec.qvec_eq(mat_vec(Mat.mat_mul(n, A, Bm), v), mat_vec(A, mat_vec(Bm, v))):
  match A hA_all:
    case Nil{} _: Unit{}
    case Con{+row, +rest} B.AndIntro{hrow, hrest}:
      +Bt = Mat.mat_transpose(n, Bm)
      B.AndIntro{B.Q.eq_trans(Vec.qdot(Mat.mat_mul_row(row, Bt), v), Vec.qdot(mat_vec(Bt, row), v), Vec.qdot(row, mat_vec(Bm, v)),
        Vec.qdot_congr(Mat.mat_mul_row(row, Bt), mat_vec(Bt, row), v, v, mat_mul_row_eq_mat_vec(row, Bt), Vec.qvec_eq_refl(v)),
        B.Q.eq_sym(Vec.qdot(row, mat_vec(Bm, v)), Vec.qdot(mat_vec(Bt, row), v), mat_vec_adjoint(k, n, Bm, row, v, hB, hrow, hv))),
        mat_vec_mul_assoc.go(k, n, rest, Bm, v, hrest, hB, hv)}
def mat_vec_mul_assoc(+m: Nat, +k: Nat, +n: Nat, +A: Vec.QMat(), +Bm: Vec.QMat(), +v: Vec.QVec(), hA: Mat.mat_shape(m, k, A), +hB: Mat.mat_shape(k, n, Bm), +hv: {vec_len(v) == n : Nat}) ->
  Vec.qvec_eq(mat_vec(Mat.mat_mul(n, A, Bm), v), mat_vec(A, mat_vec(Bm, v))):
  match hA:
    case B.AndIntro{_, hA_all}: mat_vec_mul_assoc.go(k, n, A, Bm, v, hA_all, hB, hv)
def mat_mul_row_basis0(+m: Nat, +Bt: Vec.QMat(), hall: Vec.AllLen(1n+m, Bt)) -> Vec.qvec_eq(Mat.mat_mul_row(Mat.qvec_basis(1n+m, 0n), Bt), Vec.mat_col0(Bt)):
  match Bt hall:
    case Nil{} _: Unit{}
    case Con{Nil{}, _} B.AndIntro{h0, _}: B.Empty.elim(Vec.qvec_eq(Mat.mat_mul_row(Mat.qvec_basis(1n+m, 0n), Bt), Vec.mat_col0(Bt)), N.nat_zero_ne_succ(m, h0))
    case Con{Con{+x, +xs}, +rest} B.AndIntro{_, hrest}: B.AndIntro{qdot_basis0(m, x, xs), mat_mul_row_basis0(m, rest, hrest)}
def mat_mul_row_basis_s(+m: Nat, +i: Nat, +Bt: Vec.QMat(), hall: Vec.AllLen(1n+m, Bt)) -> Vec.qvec_eq(Mat.mat_mul_row(Mat.qvec_basis(1n+m, 1n+i), Bt), Mat.mat_mul_row(Mat.qvec_basis(m, i), Vec.mat_drop_col0(Bt))):
  match Bt hall:
    case Nil{} _: Unit{}
    case Con{Nil{}, _} B.AndIntro{h0, _}: B.Empty.elim(Vec.qvec_eq(Mat.mat_mul_row(Mat.qvec_basis(1n+m, 1n+i), Bt), Mat.mat_mul_row(Mat.qvec_basis(m, i), Vec.mat_drop_col0(Bt))), N.nat_zero_ne_succ(m, h0))
    case Con{Con{+x, +xs}, +rest} B.AndIntro{_, hrest}: B.AndIntro{q_zero_mul_add_r(x, Vec.qdot(Mat.qvec_basis(m, i), xs)), mat_mul_row_basis_s(m, i, rest, hrest)}
def mat_mul_t_id_shift(+m: Nat, +rem: Nat, +idx: Nat, +Bt: Vec.QMat(), +hall: Vec.AllLen(1n+m, Bt)) ->
  Mat.mat_eq(Mat.mat_mul_t(Mat.mat_id.go(1n+m, rem, 1n+idx), Bt), Mat.mat_mul_t(Mat.mat_id.go(m, rem, idx), Vec.mat_drop_col0(Bt))):
  match rem:
    case 0n: Unit{}
    case 1n+r1: B.AndIntro{mat_mul_row_basis_s(m, idx, Bt, hall), mat_mul_t_id_shift(m, r1, 1n+idx, Bt, hall)}
def mat_mul_id_l(+r: Nat, +c: Nat, +M: Vec.QMat(), hM: Mat.mat_shape(r, c, M)) -> Mat.mat_eq(Mat.mat_mul(c, Mat.mat_id(r), M), M):
  match r M hM:
    case 0n Nil{} _: Unit{}
    case 0n Con{_, t} B.AndIntro{h0, _}: B.Empty.elim(Mat.mat_eq(Nil{}, M), N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), t), h0))
    case 1n+r1 Nil{} B.AndIntro{h0, _}: B.Empty.elim(Mat.mat_eq(Mat.mat_mul(c, Mat.mat_id(1n+r1), Nil{}), Nil{}), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+row, +rest} B.AndIntro{+hl, B.AndIntro{hrow, hrest}}:
      +Bt = Mat.mat_transpose(c, Con{row, rest}); +hBt = Mat.mat_transpose_all_len(c, 1n+r1, Con{row, rest}, hl); +Ir = Mat.mat_id(r1)
      B.AndIntro{Vec.qvec_eq_trans(Mat.mat_mul_row(Mat.qvec_basis(1n+r1, 0n), Bt), Vec.mat_col0(Bt), row, mat_mul_row_basis0(r1, Bt, hBt), Vec.qvec_eq_of_eq(Vec.mat_col0(Bt), row, Mat.mat_col0_transpose_cons(c, row, rest, hrow))),
        Mat.mat_eq_trans(Mat.mat_mul_t(Mat.mat_id.go(1n+r1, r1, 1n), Bt), Mat.mat_mul_t(Ir, Vec.mat_drop_col0(Bt)), rest, mat_mul_t_id_shift(r1, r1, 0n, Bt, hBt),
          Mat.mat_eq_trans(Mat.mat_mul_t(Ir, Vec.mat_drop_col0(Bt)), Mat.mat_mul(c, Ir, rest), rest,
            Mat.mat_eq_of_eq(Mat.mat_mul_t(Ir, Vec.mat_drop_col0(Bt)), Mat.mat_mul(c, Ir, rest), Equal.cong(Vec.QMat(), Vec.QMat(), t => Mat.mat_mul_t(Ir, t), Vec.mat_drop_col0(Bt), Mat.mat_transpose(c, rest), Mat.mat_drop_col0_transpose_cons(c, row, rest))),
            mat_mul_id_l(r1, c, rest, B.AndIntro{N.nat_succ_inj(Vec.list_len(Vec.QVec(), rest), r1, hl), hrest})))}

# --- 3. Cloud Block Decomposition (`vec_lift`, `vec_avg`, `cloud_par`, `cloud_perp`) ---

def vec_take(+d: Nat, x: Vec.QVec()) -> Vec.QVec():
  match d x:
    case 0n _: Nil{}
    case 1n+_ Nil{}: Nil{}
    case 1n+d1 Con{h, t}: Con{h, vec_take(d1, t)}
def vec_drop(+d: Nat, x: Vec.QVec()) -> Vec.QVec():
  match d x:
    case 0n _: x
    case 1n+_ Nil{}: Nil{}
    case 1n+d1 Con{_, t}: vec_drop(d1, t)
def vec_take_drop_append(+d: Nat, +x: Vec.QVec()) -> {Vec.list_append(B.Q, vec_take(d, x), vec_drop(d, x)) == x : Vec.QVec()}:
  match d x:
    case 0n _: {==}
    case 1n+_ Nil{}: {==}
    case 1n+d1 Con{+h, +t}: Equal.cong(Vec.QVec(), Vec.QVec(), s => Con{h, s}, Vec.list_append(B.Q, vec_take(d1, t), vec_drop(d1, t)), t, vec_take_drop_append(d1, t))
def vec_take_len(+d: Nat, +r: Nat, +x: Vec.QVec(), hx: {vec_len(x) == Nat.add(d, r) : Nat}) -> {vec_len(vec_take(d, x)) == d : Nat}:
  match d x hx:
    case 0n _ _: {==}
    case 1n+d1 Nil{} h0: B.Empty.elim({0n == 1n+d1 : Nat}, N.nat_zero_ne_succ(Nat.add(d1, r), h0))
    case 1n+d1 Con{_, +t} h1: Equal.cong(Nat, Nat, s => 1n+s, vec_len(vec_take(d1, t)), d1, vec_take_len(d1, r, t, N.nat_succ_inj(vec_len(t), Nat.add(d1, r), h1)))
def vec_drop_len(+d: Nat, +r: Nat, +x: Vec.QVec(), hx: {vec_len(x) == Nat.add(d, r) : Nat}) -> {vec_len(vec_drop(d, x)) == r : Nat}:
  match d x hx:
    case 0n _ h0: h0
    case 1n+d1 Nil{} h0: B.Empty.elim({0n == r : Nat}, N.nat_zero_ne_succ(Nat.add(d1, r), h0))
    case 1n+d1 Con{_, +t} h1: vec_drop_len(d1, r, t, N.nat_succ_inj(vec_len(t), Nat.add(d1, r), h1))
def vec_take_congr(+d: Nat, +x: Vec.QVec(), +y: Vec.QVec(), h: Vec.qvec_eq(x, y)) -> Vec.qvec_eq(vec_take(d, x), vec_take(d, y)):
  match d x y h:
    case 0n _ _ _: Unit{}
    case 1n+_ Nil{} Nil{} _: Unit{}
    case 1n+_ Nil{} Con{_, _} e: B.Empty.elim(Vec.qvec_eq(Nil{}, vec_take(d, y)), e)
    case 1n+_ Con{_, _} Nil{} e: B.Empty.elim(Vec.qvec_eq(vec_take(d, x), Nil{}), e)
    case 1n+d1 Con{_, +xs} Con{_, +ys} B.AndIntro{h0, hr}: B.AndIntro{h0, vec_take_congr(d1, xs, ys, hr)}
def vec_drop_congr(+d: Nat, +x: Vec.QVec(), +y: Vec.QVec(), h: Vec.qvec_eq(x, y)) -> Vec.qvec_eq(vec_drop(d, x), vec_drop(d, y)):
  match d x y h:
    case 0n _ _ h0: h0
    case 1n+_ Nil{} Nil{} _: Unit{}
    case 1n+_ Nil{} Con{_, _} e: B.Empty.elim(Vec.qvec_eq(Nil{}, vec_drop(d, y)), e)
    case 1n+_ Con{_, _} Nil{} e: B.Empty.elim(Vec.qvec_eq(vec_drop(d, x), Nil{}), e)
    case 1n+d1 Con{_, +xs} Con{_, +ys} B.AndIntro{_, hr}: vec_drop_congr(d1, xs, ys, hr)
def vec_take_append(+d: Nat, +u: Vec.QVec(), +v: Vec.QVec(), hu: {vec_len(u) == d : Nat}) -> {vec_take(d, Vec.list_append(B.Q, u, v)) == u : Vec.QVec()}:
  match d u hu:
    case 0n Nil{} _: {==}
    case 0n Con{_, xs} h0: B.Empty.elim({Nil{} == u : Vec.QVec()}, N.nat_succ_ne_zero(vec_len(xs), h0))
    case 1n+d1 Nil{} h0: B.Empty.elim({vec_take(1n+d1, v) == Nil{} : Vec.QVec()}, N.nat_zero_ne_succ(d1, h0))
    case 1n+d1 Con{+x, +xs} h1: Equal.cong(Vec.QVec(), Vec.QVec(), t => Con{x, t}, vec_take(d1, Vec.list_append(B.Q, xs, v)), xs, vec_take_append(d1, xs, v, N.nat_succ_inj(vec_len(xs), d1, h1)))
def vec_drop_append(+d: Nat, +u: Vec.QVec(), +v: Vec.QVec(), hu: {vec_len(u) == d : Nat}) -> {vec_drop(d, Vec.list_append(B.Q, u, v)) == v : Vec.QVec()}:
  match d u hu:
    case 0n Nil{} _: {==}
    case 0n Con{_, xs} h0: B.Empty.elim({Vec.list_append(B.Q, u, v) == v : Vec.QVec()}, N.nat_succ_ne_zero(vec_len(xs), h0))
    case 1n+d1 Nil{} h0: B.Empty.elim({vec_drop(1n+d1, v) == v : Vec.QVec()}, N.nat_zero_ne_succ(d1, h0))
    case 1n+d1 Con{_, +xs} h1: vec_drop_append(d1, xs, v, N.nat_succ_inj(vec_len(xs), d1, h1))

def vec_lift(+d: Nat, f: Vec.QVec()) -> Vec.QVec():
  match f:
    case Nil{}: Nil{}
    case Con{x, rest}: Vec.list_append(B.Q, vec_const(d, x), vec_lift(d, rest))
def vec_avg(+n: Nat, +d: Nat, +x: Vec.QVec()) -> Vec.QVec():
  match n:
    case 0n: Nil{}
    case 1n+n1: Con{B.Q.mul(N.q_inv_nat(d), vec_sum(vec_take(d, x))), vec_avg(n1, d, vec_drop(d, x))}
def cloud_par(+n: Nat, +d: Nat, +x: Vec.QVec()) -> Vec.QVec(): vec_lift(d, vec_avg(n, d, x))
def cloud_perp(+n: Nat, +d: Nat, +x: Vec.QVec()) -> Vec.QVec(): Vec.qvec_sub(x, cloud_par(n, d, x))
def vec_lift_len(+d: Nat, +f: Vec.QVec()) -> {vec_len(vec_lift(d, f)) == N.nat_mul(vec_len(f), d) : Nat}:
  match f:
    case Nil{}: {==}
    case Con{+x, +rest}:
      +c = vec_const(d, x); +lr = vec_lift(d, rest)
      Equal.trans(Nat, vec_len(Vec.list_append(B.Q, c, lr)), Nat.add(vec_len(c), vec_len(lr)), Nat.add(d, N.nat_mul(vec_len(rest), d)), Vec.list_len_append(B.Q, c, lr),
        Equal.trans(Nat, Nat.add(vec_len(c), vec_len(lr)), Nat.add(d, vec_len(lr)), Nat.add(d, N.nat_mul(vec_len(rest), d)),
          Equal.cong(Nat, Nat, t => Nat.add(t, vec_len(lr)), vec_len(c), d, vec_const_len(d, x)), Equal.cong(Nat, Nat, t => Nat.add(d, t), vec_len(lr), N.nat_mul(vec_len(rest), d), vec_lift_len(d, rest))))
def vec_lift_len_of(+n: Nat, +d: Nat, +f: Vec.QVec(), hf: {vec_len(f) == n : Nat}) -> {vec_len(vec_lift(d, f)) == N.nat_mul(n, d) : Nat}:
  Equal.trans(Nat, vec_len(vec_lift(d, f)), N.nat_mul(vec_len(f), d), N.nat_mul(n, d), vec_lift_len(d, f), Equal.cong(Nat, Nat, t => N.nat_mul(t, d), vec_len(f), n, hf))
def vec_avg_len(+n: Nat, +d: Nat, +x: Vec.QVec()) -> {vec_len(vec_avg(n, d, x)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+n1: Equal.cong(Nat, Nat, t => 1n+t, vec_len(vec_avg(n1, d, vec_drop(d, x))), n1, vec_avg_len(n1, d, vec_drop(d, x)))
def cloud_par_len(+n: Nat, +d: Nat, +x: Vec.QVec()) -> {vec_len(cloud_par(n, d, x)) == N.nat_mul(n, d) : Nat}: vec_lift_len_of(n, d, vec_avg(n, d, x), vec_avg_len(n, d, x))
def vec_avg_congr(+n: Nat, +d: Nat, +x: Vec.QVec(), +y: Vec.QVec(), +h: Vec.qvec_eq(x, y)) -> Vec.qvec_eq(vec_avg(n, d, x), vec_avg(n, d, y)):
  match n:
    case 0n: Unit{}
    case 1n+n1: B.AndIntro{B.Q.mul_congr_r(N.q_inv_nat(d), vec_sum(vec_take(d, x)), vec_sum(vec_take(d, y)), vec_sum_congr(vec_take(d, x), vec_take(d, y), vec_take_congr(d, x, y, h))), vec_avg_congr(n1, d, vec_drop(d, x), vec_drop(d, y), vec_drop_congr(d, x, y, h))}
def vec_lift_ones(+n: Nat, +d: Nat) -> {vec_lift(d, vec_ones(n)) == vec_ones(N.nat_mul(n, d)) : Vec.QVec()}:
  match n:
    case 0n: {==}
    case 1n+n1:
      Equal.trans(Vec.QVec(), Vec.list_append(B.Q, vec_const(d, B.Q.one()), vec_lift(d, vec_ones(n1))), Vec.list_append(B.Q, vec_const(d, B.Q.one()), vec_ones(N.nat_mul(n1, d))), vec_ones(Nat.add(d, N.nat_mul(n1, d))),
        Equal.cong(Vec.QVec(), Vec.QVec(), t => Vec.list_append(B.Q, vec_const(d, B.Q.one()), t), vec_lift(d, vec_ones(n1)), vec_ones(N.nat_mul(n1, d)), vec_lift_ones(n1, d)), vec_const_append(d, N.nat_mul(n1, d), B.Q.one()))
def vec_avg_lift(+n: Nat, +d: Nat, +f: Vec.QVec(), +hd: N.NatLe(1n, d), hf: {vec_len(f) == n : Nat}) -> Vec.qvec_eq(vec_avg(n, d, vec_lift(d, f)), f):
  match n f hf:
    case 0n Nil{} _: Unit{}
    case 0n Con{_, xs} h0: B.Empty.elim(Vec.qvec_eq(Nil{}, f), N.nat_succ_ne_zero(vec_len(xs), h0))
    case 1n+n1 Nil{} h0: B.Empty.elim(Vec.qvec_eq(vec_avg(1n+n1, d, Nil{}), Nil{}), N.nat_zero_ne_succ(n1, h0))
    case 1n+n1 Con{+a, +rest} h1:
      +ca = vec_const(d, a); +lf = vec_lift(d, Con{a, rest})
      +hh0 = R.Ring.q_eq_ideal({Con{N.q_inv_nat(d), Con{N.q_of_nat(d), Con{a, Con{vec_sum(ca), Nil{}}}}} : R.QEnv()}, R.QMul{R.QV{0}, R.QV{3}}, R.QV{2},
        Con{R.EqHyp{R.QV{0}, R.QV{3}, R.QMul{R.QV{1}, R.QV{2}}, vec_sum_const(d, a)}, Con{R.EqHyp{R.QV{2}, R.QMul{R.QV{1}, R.QV{0}}, R.QC{B.Q.one()}, N.q_of_nat_mul_inv(d, hd)}, Nil{}}}, {==})
      B.AndIntro{B.Eq.subst(Vec.QVec(), t => B.Q.eq(B.Q.mul(N.q_inv_nat(d), vec_sum(t)), a), ca, vec_take(d, lf), Equal.sym(Vec.QVec(), vec_take(d, lf), ca, vec_take_append(d, ca, vec_lift(d, rest), vec_const_len(d, a))), hh0),
        B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(vec_avg(n1, d, t), rest), vec_lift(d, rest), vec_drop(d, lf), Equal.sym(Vec.QVec(), vec_drop(d, lf), vec_lift(d, rest), vec_drop_append(d, ca, vec_lift(d, rest), vec_const_len(d, a))), vec_avg_lift(n1, d, rest, hd, N.nat_succ_inj(vec_len(rest), n1, h1)))}
# Key Adjointness Identity: `<lift(f), x> == d * <f, avg(x)>`.
def qdot_lift_eq_d_qdot_avg(+n: Nat, +d: Nat, +f: Vec.QVec(), +x: Vec.QVec(), +hd: N.NatLe(1n, d), hf: {vec_len(f) == n : Nat}, hx: {vec_len(x) == N.nat_mul(n, d) : Nat}) ->
  B.Q.eq(Vec.qdot(vec_lift(d, f), x), B.Q.mul(N.q_of_nat(d), Vec.qdot(f, vec_avg(n, d, x)))):
  match n f hf hx:
    case 0n Nil{} _ _: B.Q.eq_sym(B.Q.mul(N.q_of_nat(d), B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(N.q_of_nat(d)))
    case 0n Con{_, xs} h0 _: B.Empty.elim(B.Q.eq(Vec.qdot(vec_lift(d, f), x), B.Q.mul(N.q_of_nat(d), Vec.qdot(f, Nil{}))), N.nat_succ_ne_zero(vec_len(xs), h0))
    case 1n+n1 Nil{} h0 _: B.Empty.elim(B.Q.eq(B.Q.zero(), B.Q.mul(N.q_of_nat(d), B.Q.zero())), N.nat_zero_ne_succ(n1, h0))
    case 1n+n1 Con{+a, +rest} h1 +hx1:
      +x0 = vec_take(d, x); +xr = vec_drop(d, x); +lf = vec_lift(d, Con{a, rest}); +ca = vec_const(d, a); +lr = vec_lift(d, rest)
      +hx0 = vec_take_len(d, N.nat_mul(n1, d), x, hx1); +hxr = vec_drop_len(d, N.nat_mul(n1, d), x, hx1)
      +hdx = B.Eq.subst(B.Q, t => B.Q.eq(t, B.Q.add(Vec.qdot(ca, x0), Vec.qdot(lr, xr))), Vec.qdot(lf, Vec.list_append(B.Q, x0, xr)), Vec.qdot(lf, x),
        Equal.cong(Vec.QVec(), B.Q, t => Vec.qdot(lf, t), Vec.list_append(B.Q, x0, xr), x, vec_take_drop_append(d, x)),
        Vec.qdot_append(ca, lr, x0, xr, Equal.trans(Nat, vec_len(ca), d, vec_len(x0), vec_const_len(d, a), Equal.sym(Nat, vec_len(x0), d, hx0))))
      +env = {Con{Vec.qdot(lf, x), Con{Vec.qdot(ca, x0), Con{Vec.qdot(lr, xr), Con{a, Con{vec_sum(x0), Con{N.q_of_nat(d), Con{N.q_inv_nat(d), Con{Vec.qdot(rest, vec_avg(n1, d, xr)), Nil{}}}}}}}}} : R.QEnv()}
      R.Ring.q_eq_ideal(env, R.QV{0}, R.QMul{R.QV{5}, R.QAdd{R.QMul{R.QV{3}, R.QMul{R.QV{6}, R.QV{4}}}, R.QV{7}}},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}, hdx},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QMul{R.QV{3}, R.QV{4}}, qdot_const_l(d, a, x0, hx0)},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{2}, R.QMul{R.QV{5}, R.QV{7}}, qdot_lift_eq_d_qdot_avg(n1, d, rest, xr, hd, N.nat_succ_inj(vec_len(rest), n1, h1), hxr)},
        Con{R.EqHyp{R.QMul{R.QV{3}, R.QV{4}}, R.QC{B.Q.one()}, R.QMul{R.QV{5}, R.QV{6}}, B.Q.eq_sym(B.Q.mul(N.q_of_nat(d), N.q_inv_nat(d)), B.Q.one(), N.q_of_nat_mul_inv(d, hd))}, Nil{}}}}}, {==})
def norm_sq_lift(+n: Nat, +d: Nat, +f: Vec.QVec(), +hd: N.NatLe(1n, d), +hf: {vec_len(f) == n : Nat}) -> B.Q.eq(norm_sq(vec_lift(d, f)), B.Q.mul(N.q_of_nat(d), norm_sq(f))):
  +lf = vec_lift(d, f); +af = vec_avg(n, d, lf)
  B.Q.eq_trans(Vec.qdot(lf, lf), B.Q.mul(N.q_of_nat(d), Vec.qdot(f, af)), B.Q.mul(N.q_of_nat(d), norm_sq(f)), qdot_lift_eq_d_qdot_avg(n, d, f, lf, hd, hf, vec_lift_len_of(n, d, f, hf)),
    B.Q.mul_congr_r(N.q_of_nat(d), Vec.qdot(f, af), norm_sq(f), Vec.qdot_congr(f, f, af, f, Vec.qvec_eq_refl(f), vec_avg_lift(n, d, f, hd, hf))))
def cloud_par_norm_sq(+n: Nat, +d: Nat, +x: Vec.QVec(), +hd: N.NatLe(1n, d)) -> B.Q.eq(norm_sq(cloud_par(n, d, x)), B.Q.mul(N.q_of_nat(d), norm_sq(vec_avg(n, d, x)))):
  norm_sq_lift(n, d, vec_avg(n, d, x), hd, vec_avg_len(n, d, x))
def cloud_decomp(+n: Nat, +d: Nat, +x: Vec.QVec(), hx: {vec_len(x) == N.nat_mul(n, d) : Nat}) -> Vec.qvec_eq(x, Vec.qvec_add(cloud_par(n, d, x), cloud_perp(n, d, x))):
  +p = cloud_par(n, d, x)
  Vec.qvec_eq_sym(Vec.qvec_add(p, cloud_perp(n, d, x)), x, qvec_add_sub_cancel(x, p, Equal.trans(Nat, vec_len(x), N.nat_mul(n, d), vec_len(p), hx, Equal.sym(Nat, vec_len(p), N.nat_mul(n, d), cloud_par_len(n, d, x)))))
def cloud_par_orth_perp(+n: Nat, +d: Nat, +x: Vec.QVec(), +hd: N.NatLe(1n, d), +hx: {vec_len(x) == N.nat_mul(n, d) : Nat}) -> B.Q.eq(Vec.qdot(cloud_par(n, d, x), cloud_perp(n, d, x)), B.Q.zero()):
  +p = cloud_par(n, d, x); +dn = B.Q.mul(N.q_of_nat(d), norm_sq(vec_avg(n, d, x)))
  +hl = Equal.trans(Nat, vec_len(x), N.nat_mul(n, d), vec_len(p), hx, Equal.sym(Nat, vec_len(p), N.nat_mul(n, d), cloud_par_len(n, d, x)))
  B.Q.eq_trans(Vec.qdot(p, cloud_perp(n, d, x)), B.Q.sub(Vec.qdot(p, x), norm_sq(p)), B.Q.zero(), qdot_sub_r(p, x, p, hl),
    B.Q.sub_eq_zero_of_eq(Vec.qdot(p, x), norm_sq(p), B.Q.eq_trans(Vec.qdot(p, x), dn, norm_sq(p),
      qdot_lift_eq_d_qdot_avg(n, d, vec_avg(n, d, x), x, hd, vec_avg_len(n, d, x), hx), B.Q.eq_sym(norm_sq(p), dn, cloud_par_norm_sq(n, d, x, hd)))))
def cloud_pythagoras(+n: Nat, +d: Nat, +x: Vec.QVec(), +hd: N.NatLe(1n, d), +hx: {vec_len(x) == N.nat_mul(n, d) : Nat}) -> B.Q.eq(norm_sq(x), B.Q.add(norm_sq(cloud_par(n, d, x)), norm_sq(cloud_perp(n, d, x)))):
  +p = cloud_par(n, d, x); +q = cloud_perp(n, d, x); +hp = cloud_par_len(n, d, x)
  +hq = Equal.trans(Nat, vec_len(q), vec_len(x), N.nat_mul(n, d), Vec.qvec_sub_len(x, p, Equal.trans(Nat, vec_len(x), N.nat_mul(n, d), vec_len(p), hx, Equal.sym(Nat, vec_len(p), N.nat_mul(n, d), hp))), hx)
  B.Q.eq_trans(norm_sq(x), norm_sq(Vec.qvec_add(p, q)), B.Q.add(norm_sq(p), norm_sq(q)), norm_sq_congr(x, Vec.qvec_add(p, q), cloud_decomp(n, d, x, hx)), norm_sq_add_orth(N.nat_mul(n, d), p, q, hp, hq, cloud_par_orth_perp(n, d, x, hd, hx)))
def cloud_avg_orth_const(+n: Nat, +d: Nat, +x: Vec.QVec(), +hd: N.NatLe(1n, d), +hx: {vec_len(x) == N.nat_mul(n, d) : Nat}, horth: orth_const(x)) -> orth_const(vec_avg(n, d, x)):
  +nd = N.nat_mul(n, d); +ax = vec_avg(n, d, x); +lo = vec_lift(d, vec_ones(n)); +on = vec_ones(n); +ond = vec_ones(nd)
  +hl = B.Eq.subst(B.Q, t => B.Q.eq(t, vec_sum(x)), Vec.qdot(ond, x), Vec.qdot(lo, x), Equal.sym(B.Q, Vec.qdot(lo, x), Vec.qdot(ond, x), Equal.cong(Vec.QVec(), B.Q, t => Vec.qdot(t, x), lo, ond, vec_lift_ones(n, d))),
    B.Q.eq_trans(Vec.qdot(ond, x), Vec.qdot(x, ond), vec_sum(x), Vec.qdot_comm(ond, x), B.Q.eq_sym(vec_sum(x), Vec.qdot(x, ond), vec_sum_eq_qdot_ones(nd, x, hx))))
  +hr = B.Q.mul_congr_r(N.q_of_nat(d), vec_sum(ax), Vec.qdot(on, ax), B.Q.eq_trans(vec_sum(ax), Vec.qdot(ax, on), Vec.qdot(on, ax), vec_sum_eq_qdot_ones(n, ax, vec_avg_len(n, d, x)), Vec.qdot_comm(ax, on)))
  B.Q.mul_pos_eq_zero(N.q_of_nat(d), vec_sum(ax), N.q_of_nat_pos(d, hd),
    B.Q.eq_t3(B.Q.mul(N.q_of_nat(d), vec_sum(ax)), B.Q.mul(N.q_of_nat(d), Vec.qdot(on, ax)), Vec.qdot(lo, x), B.Q.zero(), hr,
      B.Q.eq_sym(Vec.qdot(lo, x), B.Q.mul(N.q_of_nat(d), Vec.qdot(on, ax)), qdot_lift_eq_d_qdot_avg(n, d, on, x, hd, vec_ones_len(n), hx)), B.Q.eq_trans(Vec.qdot(lo, x), vec_sum(x), B.Q.zero(), hl, horth)))

# --- 4. `HasSpectralBound`, `RotGraph` & Core Operator Theorems ---

def HasSpectralBound(+n: Nat, +W: Vec.QMat(), +s: B.Q) -> Type:
  @+v: Vec.QVec() -> {vec_len(v) == n : Nat} -> orth_const(v) -> B.Q.le(norm_sq(mat_vec(W, v)), B.Q.mul(s, norm_sq(v)))

type RotGraph is Type:
  MkRotGraph{
    n: Nat, d: Nat, hn: N.NatLe(1n, n), hd: N.NatLe(1n, d), A_hat: Vec.QMat(),
    hA_shape: Mat.mat_shape(N.nat_mul(n, d), N.nat_mul(n, d), A_hat),
    hA_sym: Mat.mat_eq(Mat.mat_transpose(N.nat_mul(n, d), A_hat), A_hat),
    hA_inv: Mat.mat_eq(Mat.mat_mul(N.nat_mul(n, d), A_hat, A_hat), Mat.mat_id(N.nat_mul(n, d))),
    hA_ones: Vec.qvec_eq(mat_vec(A_hat, vec_ones(N.nat_mul(n, d))), vec_ones(N.nat_mul(n, d))),
    W: Vec.QMat(), hW_shape: Mat.mat_shape(n, n, W),
    hW_def: @+f: Vec.QVec() -> {vec_len(f) == n : Nat} -> Vec.qvec_eq(mat_vec(W, f), vec_avg(n, d, mat_vec(A_hat, vec_lift(d, f))))
  }
def RotGraph.n(G: RotGraph) -> Nat: MkRotGraph{n, _, _, _, _, _, _, _, _, _, _, _} = G; n
def RotGraph.d(G: RotGraph) -> Nat: MkRotGraph{_, d, _, _, _, _, _, _, _, _, _, _} = G; d
def RotGraph.hn(G: RotGraph) -> N.NatLe(1n, RotGraph.n(G)): MkRotGraph{_, _, hn, _, _, _, _, _, _, _, _, _} = G; hn
def RotGraph.hd(G: RotGraph) -> N.NatLe(1n, RotGraph.d(G)): MkRotGraph{_, _, _, hd, _, _, _, _, _, _, _, _} = G; hd
def RotGraph.A_hat(G: RotGraph) -> Vec.QMat(): MkRotGraph{_, _, _, _, A_hat, _, _, _, _, _, _, _} = G; A_hat
def RotGraph.hA_shape(G: RotGraph) -> Mat.mat_shape(N.nat_mul(RotGraph.n(G), RotGraph.d(G)), N.nat_mul(RotGraph.n(G), RotGraph.d(G)), RotGraph.A_hat(G)): MkRotGraph{_, _, _, _, _, h, _, _, _, _, _, _} = G; h
def RotGraph.hA_sym(G: RotGraph) -> Mat.mat_eq(Mat.mat_transpose(N.nat_mul(RotGraph.n(G), RotGraph.d(G)), RotGraph.A_hat(G)), RotGraph.A_hat(G)): MkRotGraph{_, _, _, _, _, _, h, _, _, _, _, _} = G; h
def RotGraph.hA_inv(G: RotGraph) -> Mat.mat_eq(Mat.mat_mul(N.nat_mul(RotGraph.n(G), RotGraph.d(G)), RotGraph.A_hat(G), RotGraph.A_hat(G)), Mat.mat_id(N.nat_mul(RotGraph.n(G), RotGraph.d(G)))): MkRotGraph{_, _, _, _, _, _, _, h, _, _, _, _} = G; h
def RotGraph.hA_ones(G: RotGraph) -> Vec.qvec_eq(mat_vec(RotGraph.A_hat(G), vec_ones(N.nat_mul(RotGraph.n(G), RotGraph.d(G)))), vec_ones(N.nat_mul(RotGraph.n(G), RotGraph.d(G)))): MkRotGraph{_, _, _, _, _, _, _, _, h, _, _, _} = G; h
def RotGraph.W(G: RotGraph) -> Vec.QMat(): MkRotGraph{_, _, _, _, _, _, _, _, _, W, _, _} = G; W
def RotGraph.hW_shape(G: RotGraph) -> Mat.mat_shape(RotGraph.n(G), RotGraph.n(G), RotGraph.W(G)): MkRotGraph{_, _, _, _, _, _, _, _, _, _, h, _} = G; h
def RotGraph.hW_def(G: RotGraph, +f: Vec.QVec(), hf: {vec_len(f) == RotGraph.n(G) : Nat}) ->
  Vec.qvec_eq(mat_vec(RotGraph.W(G), f), vec_avg(RotGraph.n(G), RotGraph.d(G), mat_vec(RotGraph.A_hat(G), vec_lift(RotGraph.d(G), f)))): MkRotGraph{_, _, _, _, _, _, _, _, _, _, _, h} = G; h(f, hf)

# Theorem 1: `A_hat` preserves squared norm (`||A_hat x||^2 == ||x||^2`).
def rot_A_hat_preserves_norm_sq(~G: RotGraph, +x: Vec.QVec(), +hx: {vec_len(x) == N.nat_mul(RotGraph.n(G), RotGraph.d(G)) : Nat}) -> B.Q.eq(norm_sq(mat_vec(RotGraph.A_hat(G), x)), norm_sq(x)):
  +nd = N.nat_mul(RotGraph.n(G), RotGraph.d(G)); +A = RotGraph.A_hat(G); +hA = RotGraph.hA_shape(G); +Ax = mat_vec(A, x); +At = Mat.mat_transpose(nd, A)
  +h2 = Vec.qvec_eq_trans(mat_vec(At, Ax), mat_vec(A, Ax), x, mat_vec_congr(At, A, Ax, Ax, RotGraph.hA_sym(G), Vec.qvec_eq_refl(Ax)),
    Vec.qvec_eq_trans(mat_vec(A, Ax), mat_vec(Mat.mat_mul(nd, A, A), x), x, Vec.qvec_eq_sym(mat_vec(Mat.mat_mul(nd, A, A), x), mat_vec(A, Ax), mat_vec_mul_assoc(nd, nd, nd, A, A, x, hA, hA, hx)),
      Vec.qvec_eq_trans(mat_vec(Mat.mat_mul(nd, A, A), x), mat_vec(Mat.mat_id(nd), x), x, mat_vec_congr(Mat.mat_mul(nd, A, A), Mat.mat_id(nd), x, x, RotGraph.hA_inv(G), Vec.qvec_eq_refl(x)), mat_vec_id(nd, x, hx))))
  B.Q.eq_trans(norm_sq(Ax), Vec.qdot(mat_vec(At, Ax), x), norm_sq(x), mat_vec_adjoint(nd, nd, A, Ax, x, hA, mat_vec_len(nd, nd, A, x, hA), hx), Vec.qdot_congr(mat_vec(At, Ax), x, x, x, h2, Vec.qvec_eq_refl(x)))

# Theorem 2: `W` is self-adjoint, symmetric (`W^T == W`), preserves `1`, and preserves `orth_const`.
def rot_W_self_adjoint(~G: RotGraph, +f: Vec.QVec(), +g: Vec.QVec(), +hf: {vec_len(f) == RotGraph.n(G) : Nat}, +hg: {vec_len(g) == RotGraph.n(G) : Nat}) -> B.Q.eq(Vec.qdot(f, mat_vec(RotGraph.W(G), g)), Vec.qdot(mat_vec(RotGraph.W(G), f), g)):
  +n = RotGraph.n(G); +d = RotGraph.d(G); +nd = N.nat_mul(n, d); +A = RotGraph.A_hat(G); +W = RotGraph.W(G); +hd = RotGraph.hd(G); +hA = RotGraph.hA_shape(G)
  +lf = vec_lift(d, f); +lg = vec_lift(d, g); +Alg = mat_vec(A, lg); +Alf = mat_vec(A, lf); +qd = N.q_of_nat(d)
  +hL = B.Q.eq_trans(B.Q.mul(qd, Vec.qdot(f, mat_vec(W, g))), B.Q.mul(qd, Vec.qdot(f, vec_avg(n, d, Alg))), Vec.qdot(lf, Alg),
    B.Q.mul_congr_r(qd, Vec.qdot(f, mat_vec(W, g)), Vec.qdot(f, vec_avg(n, d, Alg)), Vec.qdot_congr(f, f, mat_vec(W, g), vec_avg(n, d, Alg), Vec.qvec_eq_refl(f), RotGraph.hW_def(G, g, hg))),
    B.Q.eq_sym(Vec.qdot(lf, Alg), B.Q.mul(qd, Vec.qdot(f, vec_avg(n, d, Alg))), qdot_lift_eq_d_qdot_avg(n, d, f, Alg, hd, hf, mat_vec_len(nd, nd, A, lg, hA))))
  +hM = B.Q.eq_t3(Vec.qdot(lf, Alg), Vec.qdot(mat_vec(Mat.mat_transpose(nd, A), lf), lg), Vec.qdot(Alf, lg), Vec.qdot(lg, Alf), mat_vec_adjoint(nd, nd, A, lf, lg, hA, vec_lift_len_of(n, d, f, hf), vec_lift_len_of(n, d, g, hg)),
    Vec.qdot_congr(mat_vec(Mat.mat_transpose(nd, A), lf), Alf, lg, lg, mat_vec_congr(Mat.mat_transpose(nd, A), A, lf, lf, RotGraph.hA_sym(G), Vec.qvec_eq_refl(lf)), Vec.qvec_eq_refl(lg)), Vec.qdot_comm(Alf, lg))
  +hR = B.Q.eq_trans(Vec.qdot(lg, Alf), B.Q.mul(qd, Vec.qdot(g, vec_avg(n, d, Alf))), B.Q.mul(qd, Vec.qdot(mat_vec(W, f), g)), qdot_lift_eq_d_qdot_avg(n, d, g, Alf, hd, hg, mat_vec_len(nd, nd, A, lf, hA)),
    B.Q.mul_congr_r(qd, Vec.qdot(g, vec_avg(n, d, Alf)), Vec.qdot(mat_vec(W, f), g), B.Q.eq_trans(Vec.qdot(g, vec_avg(n, d, Alf)), Vec.qdot(g, mat_vec(W, f)), Vec.qdot(mat_vec(W, f), g),
      Vec.qdot_congr(g, g, vec_avg(n, d, Alf), mat_vec(W, f), Vec.qvec_eq_refl(g), Vec.qvec_eq_sym(mat_vec(W, f), vec_avg(n, d, Alf), RotGraph.hW_def(G, f, hf))), Vec.qdot_comm(g, mat_vec(W, f)))))
  q_mul_pos_cancel_eq(qd, Vec.qdot(f, mat_vec(W, g)), Vec.qdot(mat_vec(W, f), g), N.q_of_nat_pos(d, hd), B.Q.eq_t3(B.Q.mul(qd, Vec.qdot(f, mat_vec(W, g))), Vec.qdot(lf, Alg), Vec.qdot(lg, Alf), B.Q.mul(qd, Vec.qdot(mat_vec(W, f), g)), hL, hM, hR))
def rot_W_vec_sym(~G: RotGraph, +g: Vec.QVec(), +hg: {vec_len(g) == RotGraph.n(G) : Nat}) -> Vec.qvec_eq(mat_vec(Mat.mat_transpose(RotGraph.n(G), RotGraph.W(G)), g), mat_vec(RotGraph.W(G), g)):
  +n = RotGraph.n(G); +W = RotGraph.W(G); +hW = RotGraph.hW_shape(G); +Wt = Mat.mat_transpose(n, W); +hWt = Mat.mat_shape_transpose(n, n, W, hW)
  +u = mat_vec(Wt, g); +v = mat_vec(W, g); +hu = mat_vec_len(n, n, Wt, g, hWt); +hl = Equal.trans(Nat, vec_len(u), n, vec_len(v), hu, Equal.sym(Nat, vec_len(v), n, mat_vec_len(n, n, W, g, hW)))
  +df = Vec.qvec_sub(u, v); +hdf = Equal.trans(Nat, vec_len(df), vec_len(u), n, Vec.qvec_sub_len(u, v, hl), hu)
  +heq = B.Q.eq_t3(Vec.qdot(df, u), Vec.qdot(mat_vec(Mat.mat_transpose(n, Wt), df), g), Vec.qdot(mat_vec(W, df), g), Vec.qdot(df, v), mat_vec_adjoint(n, n, Wt, df, g, hWt, hdf, hg),
    Vec.qdot_congr(mat_vec(Mat.mat_transpose(n, Wt), df), mat_vec(W, df), g, g, mat_vec_congr(Mat.mat_transpose(n, Wt), W, df, df, Mat.mat_transpose_involutive(n, n, W, hW), Vec.qvec_eq_refl(df)), Vec.qvec_eq_refl(g)),
    B.Q.eq_sym(Vec.qdot(df, v), Vec.qdot(mat_vec(W, df), g), rot_W_self_adjoint(~G, df, g, hdf, hg)))
  qvec_eq_of_sub_all_zero(u, v, hl, Vec.qdot_self_zero_imp_all_zero(df, B.Q.eq_trans(norm_sq(df), B.Q.sub(Vec.qdot(df, u), Vec.qdot(df, v)), B.Q.zero(), qdot_sub_r(df, u, v, hl), B.Q.sub_eq_zero_of_eq(Vec.qdot(df, u), Vec.qdot(df, v), heq))))
def rot_W_mul_t_sym(~G: RotGraph, +rows: Vec.QMat(), hall: Vec.AllLen(RotGraph.n(G), rows)) -> Mat.mat_eq(Mat.mat_mul_t(rows, RotGraph.W(G)), Mat.mat_mul_t(rows, Mat.mat_transpose(RotGraph.n(G), RotGraph.W(G)))):
  match rows hall:
    case Nil{} _: Unit{}
    case Con{+r, +rest} B.AndIntro{hr, hrest}:
      +W = RotGraph.W(G); +Wt = Mat.mat_transpose(RotGraph.n(G), W)
      B.AndIntro{Vec.qvec_eq_trans(Mat.mat_mul_row(r, W), mat_vec(W, r), Mat.mat_mul_row(r, Wt), mat_mul_row_eq_mat_vec(r, W), Vec.qvec_eq_trans(mat_vec(W, r), mat_vec(Wt, r), Mat.mat_mul_row(r, Wt), Vec.qvec_eq_sym(mat_vec(Wt, r), mat_vec(W, r), rot_W_vec_sym(~G, r, hr)), Vec.qvec_eq_sym(Mat.mat_mul_row(r, Wt), mat_vec(Wt, r), mat_mul_row_eq_mat_vec(r, Wt)))), rot_W_mul_t_sym(~G, rest, hrest)}
def rot_W_sym(~G: RotGraph) -> Mat.mat_eq(Mat.mat_transpose(RotGraph.n(G), RotGraph.W(G)), RotGraph.W(G)):
  +n = RotGraph.n(G); +W = RotGraph.W(G); +hW = RotGraph.hW_shape(G); +Wt = Mat.mat_transpose(n, W); +I = Mat.mat_id(n)
  +hI = B.PAnd.snd(&2, &2, {Vec.list_len(Vec.QVec(), I) == n : Nat}, Vec.AllLen(n, I), Mat.mat_shape_id(n))
  Mat.mat_eq_trans(Wt, Mat.mat_mul_t(I, W), W,
    Mat.mat_eq_trans(Wt, Mat.mat_mul(n, I, Wt), Mat.mat_mul_t(I, W), Mat.mat_eq_sym(Mat.mat_mul(n, I, Wt), Wt, mat_mul_id_l(n, n, Wt, Mat.mat_shape_transpose(n, n, W, hW))), Mat.mat_eq_of_eq(Mat.mat_mul(n, I, Wt), Mat.mat_mul_t(I, W), Equal.cong(Vec.QMat(), Vec.QMat(), t => Mat.mat_mul_t(I, t), Mat.mat_transpose(n, Wt), W, Mat.mat_transpose_involutive_eq(n, n, W, hW)))),
    Mat.mat_eq_trans(Mat.mat_mul_t(I, W), Mat.mat_mul(n, I, W), W, rot_W_mul_t_sym(~G, I, hI), mat_mul_id_l(n, n, W, hW)))
def rot_W_preserves_ones(~G: RotGraph) -> Vec.qvec_eq(mat_vec(RotGraph.W(G), vec_ones(RotGraph.n(G))), vec_ones(RotGraph.n(G))):
  +n = RotGraph.n(G); +d = RotGraph.d(G); +A = RotGraph.A_hat(G); +on = vec_ones(n); +ond = vec_ones(N.nat_mul(n, d)); +lo = vec_lift(d, on)
  +hA1 = B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(t, lo), mat_vec(A, ond), mat_vec(A, lo), Equal.sym(Vec.QVec(), mat_vec(A, lo), mat_vec(A, ond), Equal.cong(Vec.QVec(), Vec.QVec(), t => mat_vec(A, t), lo, ond, vec_lift_ones(n, d))),
    B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(mat_vec(A, ond), t), ond, lo, Equal.sym(Vec.QVec(), lo, ond, vec_lift_ones(n, d)), RotGraph.hA_ones(G)))
  Vec.qvec_eq_trans(mat_vec(RotGraph.W(G), on), vec_avg(n, d, mat_vec(A, lo)), on, RotGraph.hW_def(G, on, vec_ones_len(n)), Vec.qvec_eq_trans(vec_avg(n, d, mat_vec(A, lo)), vec_avg(n, d, lo), on, vec_avg_congr(n, d, mat_vec(A, lo), lo, hA1), vec_avg_lift(n, d, on, RotGraph.hd(G), vec_ones_len(n))))
def rot_W_preserves_orth_const(~G: RotGraph, +f: Vec.QVec(), +hf: {vec_len(f) == RotGraph.n(G) : Nat}, horth: orth_const(f)) -> orth_const(mat_vec(RotGraph.W(G), f)):
  +n = RotGraph.n(G); +W = RotGraph.W(G); +Wf = mat_vec(W, f); +on = vec_ones(n)
  B.Q.eq_t3(vec_sum(Wf), Vec.qdot(Wf, on), Vec.qdot(f, mat_vec(W, on)), B.Q.zero(), vec_sum_eq_qdot_ones(n, Wf, mat_vec_len(n, n, W, f, RotGraph.hW_shape(G))), B.Q.eq_sym(Vec.qdot(f, mat_vec(W, on)), Vec.qdot(Wf, on), rot_W_self_adjoint(~G, f, on, hf, vec_ones_len(n))),
    B.Q.eq_t3(Vec.qdot(f, mat_vec(W, on)), Vec.qdot(f, on), vec_sum(f), B.Q.zero(), Vec.qdot_congr(f, f, mat_vec(W, on), on, Vec.qvec_eq_refl(f), rot_W_preserves_ones(~G)), B.Q.eq_sym(vec_sum(f), Vec.qdot(f, on), vec_sum_eq_qdot_ones(n, f, hf)), horth))

# Theorem 3: Contraction `||W f||^2 <= ||f||^2` (cloud Pythagoras proof).
def rot_W_contraction(~G: RotGraph, +f: Vec.QVec(), +hf: {vec_len(f) == RotGraph.n(G) : Nat}) -> B.Q.le(norm_sq(mat_vec(RotGraph.W(G), f)), norm_sq(f)):
  +n = RotGraph.n(G); +d = RotGraph.d(G); +nd = N.nat_mul(n, d); +hd = RotGraph.hd(G); +qd = N.q_of_nat(d)
  +lf = vec_lift(d, f); +x = mat_vec(RotGraph.A_hat(G), lf); +Wf = mat_vec(RotGraph.W(G), f); +np = norm_sq(cloud_par(n, d, x)); +nq = norm_sq(cloud_perp(n, d, x))
  +hlhs = B.Q.eq_trans(B.Q.mul(qd, norm_sq(Wf)), B.Q.mul(qd, norm_sq(vec_avg(n, d, x))), np, B.Q.mul_congr_r(qd, norm_sq(Wf), norm_sq(vec_avg(n, d, x)), norm_sq_congr(Wf, vec_avg(n, d, x), RotGraph.hW_def(G, f, hf))), B.Q.eq_sym(np, B.Q.mul(qd, norm_sq(vec_avg(n, d, x))), cloud_par_norm_sq(n, d, x, hd)))
  +hrhs = B.Q.eq_t3(B.Q.add(np, nq), norm_sq(x), norm_sq(lf), B.Q.mul(qd, norm_sq(f)), B.Q.eq_sym(norm_sq(x), B.Q.add(np, nq), cloud_pythagoras(n, d, x, hd, mat_vec_len(nd, nd, RotGraph.A_hat(G), lf, RotGraph.hA_shape(G)))), rot_A_hat_preserves_norm_sq(~G, lf, vec_lift_len_of(n, d, f, hf)), norm_sq_lift(n, d, f, hd, hf))
  +hle = B.Q.le_rw(np, B.Q.mul(qd, norm_sq(Wf)), B.Q.add(np, nq), B.Q.mul(qd, norm_sq(f)), B.Q.eq_sym(B.Q.mul(qd, norm_sq(Wf)), np, hlhs), hrhs,
    B.Q.le_rw(B.Q.add(np, B.Q.zero()), np, B.Q.add(np, nq), B.Q.add(np, nq), B.Q.add_zero_r(np), B.Q.eq_refl(B.Q.add(np, nq)), B.Q.le_add_le(np, np, B.Q.zero(), nq, B.Q.le_refl(np), norm_sq_nonneg(cloud_perp(n, d, x)))))
  B.Q.le_mul_pos_cancel_left(qd, norm_sq(Wf), norm_sq(f), N.q_of_nat_pos(d, hd), hle)

# Theorem 4: Spectral bound `s <= r^2` implies Laplacian gap `(1 - r) ||f||^2 <= <f, f - W f>`.
def spectral_bound_implies_laplacian_gap(+n: Nat, +W: Vec.QMat(), +s: B.Q, +r: B.Q, +hW: Mat.mat_shape(n, n, W), +hr_nn: B.Q.nonneg(r), hsr: B.Q.le(s, B.Q.sq(r)), hbnd: HasSpectralBound(n, W, s), +f: Vec.QVec(), +hf: {vec_len(f) == n : Nat}, horth: orth_const(f)) -> B.Q.le(B.Q.mul(B.Q.sub(B.Q.one(), r), norm_sq(f)), Vec.qdot(f, Vec.qvec_sub(f, mat_vec(W, f)))):
  +Wf = mat_vec(W, f); +hWf = mat_vec_len(n, n, W, f, hW); +nf = norm_sq(f); +nWf = norm_sq(Wf); +hnf = norm_sq_nonneg(f); +sr2 = B.Q.mul(B.Q.sq(r), nf)
  +hsq = B.Q.le_trans(B.Q.sq(Vec.qdot(f, Wf)), B.Q.mul(nf, sr2), B.Q.sq(B.Q.mul(r, nf)),
    B.Q.le_trans(B.Q.sq(Vec.qdot(f, Wf)), B.Q.mul(nf, nWf), B.Q.mul(nf, sr2), cauchy_schwarz_sq(n, f, Wf, hf, hWf),
      B.Q.le_rw(B.Q.mul(nWf, nf), B.Q.mul(nf, nWf), B.Q.mul(sr2, nf), B.Q.mul(nf, sr2), B.Q.mul_comm(nWf, nf), B.Q.mul_comm(sr2, nf),
        B.Q.le_mul_nonneg(nWf, sr2, nf, B.Q.le_trans(nWf, B.Q.mul(s, nf), sr2, hbnd(f, hf, horth), B.Q.le_mul_nonneg(s, B.Q.sq(r), nf, hsr, hnf)), hnf))),
    B.Q.le_of_eq(B.Q.mul(nf, sr2), B.Q.sq(B.Q.mul(r, nf)), R.Ring.q_eq({Con{r, Con{nf, Nil{}}} : R.QEnv()}, R.QMul{R.QV{1}, R.QMul{R.QExpr.sq(R.QV{0}), R.QV{1}}}, R.QExpr.sq(R.QMul{R.QV{0}, R.QV{1}}), {==})))
  +hdot = q_le_of_sq_le(Vec.qdot(f, Wf), B.Q.mul(r, nf), B.Q.mul_nonneg(r, nf, hr_nn, hnf), hsq)
  +env = {Con{r, Con{nf, Con{Vec.qdot(f, Wf), Con{Vec.qdot(f, Vec.qvec_sub(f, Wf)), Nil{}}}}} : R.QEnv()}
  R.Ring.q_le_farkas(env, R.QMul{R.QSub{R.QC{B.Q.one()}, R.QV{0}}, R.QV{1}}, R.QV{3}, B.Q.zero(), B.Q.nonneg_zero(),
    Con{R.LeHyp.const(env, B.Q.one(), B.Q.nonneg_one(), R.QV{2}, R.QMul{R.QV{0}, R.QV{1}}, hdot), Nil{}},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{3}, R.QSub{R.QV{1}, R.QV{2}}, qdot_sub_r(f, f, Wf, Equal.trans(Nat, vec_len(f), n, vec_len(Wf), hf, Equal.sym(Nat, vec_len(Wf), n, hWf)))}, Nil{}}, Nil{}, {==})
