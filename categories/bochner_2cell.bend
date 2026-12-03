import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./naturals.bend as N
import ./vectors.bend as Vec
import ./matrices.bend as Mat
import ./mitosis.bend as M

# ============================================================================
# Theory of N (`ToN`) — Forman's 2003 Discrete Bochner-Weitzenbock
# Decomposition & 2-Cell Curvature-to-Spectral-Gap Theorem
# (`categories/bochner_2cell.bend`)
#
# 100% pure constructive Bend 2 over Q (zero sqrt, ZERO axioms, ZERO `?TODO`,
# ZERO `@unsafe`, ZERO Classical, mandatory termination):
#   1. Rational `q_abs`, Sign & Elementary Quadratic Bochner Inequality (`bochner_pair_nonneg`).
#   2. Constructive Matrix-Vector Algebra (`mat_vec_mul`, adjointness `<u, M v> == <M^T u, v>`,
#      associativity `(AB)v == A(Bv)`, `(A A^T)^T == A A^T`, `(A+B)^T == A^T + B^T`).
#   3. Symmetric Gershgorin-Bochner Lower Bound (`symmetric_bochner_lower_bound`) &
#      Uniform Curvature Floor (`bochner_uniform_floor`) for ANY m x m symmetric Q-matrix.
#   4. `ChainComplex2D`, Hodge 1-Laplacian `Delta1 = d0 d0^T + partial2 partial2^T`,
#      Cohomology Vanishing (`H_1 = 0`), Master Operator Theorem (`||L0 f||^2 >= kappa <f, L0 f>`),
#      Exact Eigenvalue Spectral Gap (`kappa <= mu`), & Mitosis Primality Bridge.
#   5. Certified Concrete 2-Complexes (`K_4`, Cube `Q_3`, Full `K_4`-Prism) with exact
#      `d0^T * partial2 == 0`, exact Forman curvatures, `H_1 = 0`, and tight spectral gaps.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Rational `q_abs`, Sign & Bochner Pair Quadratic Inequality
# ----------------------------------------------------------------------------

def q_if(b: Bool, +t: B.Q, +f: B.Q) -> B.Q:
  match b:
    case True{}: t
    case False{}: f

def q_abs.go(+x: B.Q, b: Bool) -> B.Q:
  match b:
    case True{}: x
    case False{}: B.Q.neg(x)

def q_abs(+x: B.Q) -> B.Q: q_abs.go(x, B.Q.dec_le(B.Q.zero(), x))

def q_abs_split.go(+x: B.Q, +b: Bool, h: {B.Q.dec_le(B.Q.zero(), x) == b : Bool}) ->
  B.POr<&2, &2, B.PAnd<&2, &2, B.Q.nonneg(x), B.Q.eq(q_abs.go(x, b), x)>,
                B.PAnd<&2, &2, B.Q.lt(x, B.Q.zero()), B.Q.eq(q_abs.go(x, b), B.Q.neg(x))>>:
  match b h:
    case True{} ht: B.OrL{B.AndIntro{B.Q.le_of_dec(B.Q.zero(), x, ht), B.Q.eq_refl(x)}}
    case False{} hf: B.OrR{B.AndIntro{B.Q.lt_of_dec(x, B.Q.zero(), hf), B.Q.eq_refl(B.Q.neg(x))}}

def q_abs_split(+x: B.Q) ->
  B.POr<&2, &2, B.PAnd<&2, &2, B.Q.nonneg(x), B.Q.eq(q_abs(x), x)>,
                B.PAnd<&2, &2, B.Q.lt(x, B.Q.zero()), B.Q.eq(q_abs(x), B.Q.neg(x))>>:
  q_abs_split.go(x, B.Q.dec_le(B.Q.zero(), x), {==})

def q_abs_nonneg.go(+x: B.Q,
  s: B.POr<&2, &2, B.PAnd<&2, &2, B.Q.nonneg(x), B.Q.eq(q_abs(x), x)>,
                   B.PAnd<&2, &2, B.Q.lt(x, B.Q.zero()), B.Q.eq(q_abs(x), B.Q.neg(x))>>) -> B.Q.nonneg(q_abs(x)):
  match s:
    case B.OrL{B.AndIntro{hnn, heq}}:
      B.Q.le_rw(B.Q.zero(), B.Q.zero(), x, q_abs(x), B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(q_abs(x), x, heq), hnn)
    case B.OrR{B.AndIntro{hlt, heq}}:
      B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.neg(x), q_abs(x), B.Q.eq_refl(B.Q.zero()),
        B.Q.eq_sym(q_abs(x), B.Q.neg(x), heq), B.Q.le_of_lt(B.Q.zero(), B.Q.neg(x), B.Q.pos_of_neg_lt(x, hlt)))

def q_abs_nonneg(+x: B.Q) -> B.Q.nonneg(q_abs(x)): q_abs_nonneg.go(x, q_abs_split(x))

def q_abs_eq_self_or_neg.go(+x: B.Q,
  s: B.POr<&2, &2, B.PAnd<&2, &2, B.Q.nonneg(x), B.Q.eq(q_abs(x), x)>,
                   B.PAnd<&2, &2, B.Q.lt(x, B.Q.zero()), B.Q.eq(q_abs(x), B.Q.neg(x))>>) ->
  B.POr<&2, &2, B.Q.eq(q_abs(x), x), B.Q.eq(q_abs(x), B.Q.neg(x))>:
  match s:
    case B.OrL{B.AndIntro{_, heq}}: B.OrL{heq}
    case B.OrR{B.AndIntro{_, heq}}: B.OrR{heq}

def q_abs_eq_self_or_neg(+x: B.Q) -> B.POr<&2, &2, B.Q.eq(q_abs(x), x), B.Q.eq(q_abs(x), B.Q.neg(x))>:
  q_abs_eq_self_or_neg.go(x, q_abs_split(x))

def q_abs_congr.go(+x: B.Q, +y: B.Q, +h: B.Q.eq(x, y),
  sx: B.POr<&2, &2, B.PAnd<&2, &2, B.Q.nonneg(x), B.Q.eq(q_abs(x), x)>,
                    B.PAnd<&2, &2, B.Q.lt(x, B.Q.zero()), B.Q.eq(q_abs(x), B.Q.neg(x))>>,
  sy: B.POr<&2, &2, B.PAnd<&2, &2, B.Q.nonneg(y), B.Q.eq(q_abs(y), y)>,
                    B.PAnd<&2, &2, B.Q.lt(y, B.Q.zero()), B.Q.eq(q_abs(y), B.Q.neg(y))>>) -> B.Q.eq(q_abs(x), q_abs(y)):
  match sx sy:
    case B.OrL{B.AndIntro{_, hx}} B.OrL{B.AndIntro{_, hy}}:
      B.Q.eq_trans(q_abs(x), x, q_abs(y), hx, B.Q.eq_trans(x, y, q_abs(y), h, B.Q.eq_sym(q_abs(y), y, hy)))
    case B.OrR{B.AndIntro{_, hx}} B.OrR{B.AndIntro{_, hy}}:
      B.Q.eq_trans(q_abs(x), B.Q.neg(x), q_abs(y), hx,
        B.Q.eq_trans(B.Q.neg(x), B.Q.neg(y), q_abs(y), B.Q.neg_congr(x, y, h), B.Q.eq_sym(q_abs(y), B.Q.neg(y), hy)))
    case B.OrL{B.AndIntro{hx, _}} B.OrR{B.AndIntro{hy, _}}:
      B.Empty.elim(B.Q.eq(q_abs(x), q_abs(y)),
        B.Q.lt_not_le(y, B.Q.zero(), hy, B.Q.le_rw(B.Q.zero(), B.Q.zero(), x, y, B.Q.eq_refl(B.Q.zero()), h, hx)))
    case B.OrR{B.AndIntro{hx, _}} B.OrL{B.AndIntro{hy, _}}:
      B.Empty.elim(B.Q.eq(q_abs(x), q_abs(y)),
        B.Q.lt_not_le(x, B.Q.zero(), hx, B.Q.le_rw(B.Q.zero(), B.Q.zero(), y, x, B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(x, y, h), hy)))

def q_abs_congr(+x: B.Q, +y: B.Q, +h: B.Q.eq(x, y)) -> B.Q.eq(q_abs(x), q_abs(y)):
  q_abs_congr.go(x, y, h, q_abs_split(x), q_abs_split(y))

# Elementary 2-variable quadratic Bochner inequality over Q: `|c| * (a^2 + b^2) + 2*c*a*b >= 0`.
def bochner_pair_nonneg.go(+c: B.Q, +a: B.Q, +b: B.Q,
  sc: B.POr<&2, &2, B.PAnd<&2, &2, B.Q.nonneg(c), B.Q.eq(q_abs(c), c)>,
                    B.PAnd<&2, &2, B.Q.lt(c, B.Q.zero()), B.Q.eq(q_abs(c), B.Q.neg(c))>>) ->
  B.Q.le(B.Q.zero(), B.Q.add(B.Q.mul(q_abs(c), B.Q.add(B.Q.sq(a), B.Q.sq(b))), B.Q.mul(B.Q.two(), B.Q.mul(c, B.Q.mul(a, b))))):
  match sc:
    case B.OrL{B.AndIntro{hnn, habs}}:
      +ab2 = B.Q.add(B.Q.sq(a), B.Q.sq(b))
      +cr = B.Q.mul(B.Q.two(), B.Q.mul(c, B.Q.mul(a, b)))
      +hsq = B.Q.mul_nonneg(c, B.Q.sq(B.Q.add(a, b)), hnn, B.Q.sq_nonneg(B.Q.add(a, b)))
      +hr = R.Ring.q_eq({Con{c, Con{a, Con{b, Nil{}}}} : R.QEnv()},
        R.QMul{R.QV{0}, R.QExpr.sq(R.QAdd{R.QV{1}, R.QV{2}})},
        R.QAdd{R.QMul{R.QV{0}, R.QAdd{R.QExpr.sq(R.QV{1}), R.QExpr.sq(R.QV{2})}}, R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}}}}, {==})
      +heq = B.Q.eq_trans(B.Q.mul(c, B.Q.sq(B.Q.add(a, b))), B.Q.add(B.Q.mul(c, ab2), cr), B.Q.add(B.Q.mul(q_abs(c), ab2), cr), hr,
        B.Q.add_congr(B.Q.mul(c, ab2), B.Q.mul(q_abs(c), ab2), cr, cr,
          B.Q.mul_congr(c, q_abs(c), ab2, ab2, B.Q.eq_sym(q_abs(c), c, habs), B.Q.eq_refl(ab2)), B.Q.eq_refl(cr)))
      B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(c, B.Q.sq(B.Q.add(a, b))), B.Q.add(B.Q.mul(q_abs(c), ab2), cr), B.Q.eq_refl(B.Q.zero()), heq, hsq)
    case B.OrR{B.AndIntro{hlt, habs}}:
      +ab2 = B.Q.add(B.Q.sq(a), B.Q.sq(b))
      +cr = B.Q.mul(B.Q.two(), B.Q.mul(c, B.Q.mul(a, b)))
      +hnn = B.Q.le_of_lt(B.Q.zero(), B.Q.neg(c), B.Q.pos_of_neg_lt(c, hlt))
      +hsq = B.Q.mul_nonneg(B.Q.neg(c), B.Q.sq(B.Q.sub(a, b)), hnn, B.Q.sq_nonneg(B.Q.sub(a, b)))
      +hr = R.Ring.q_eq({Con{c, Con{a, Con{b, Nil{}}}} : R.QEnv()},
        R.QMul{R.QNeg{R.QV{0}}, R.QExpr.sq(R.QSub{R.QV{1}, R.QV{2}})},
        R.QAdd{R.QMul{R.QNeg{R.QV{0}}, R.QAdd{R.QExpr.sq(R.QV{1}), R.QExpr.sq(R.QV{2})}}, R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}}}}, {==})
      +heq = B.Q.eq_trans(B.Q.mul(B.Q.neg(c), B.Q.sq(B.Q.sub(a, b))), B.Q.add(B.Q.mul(B.Q.neg(c), ab2), cr), B.Q.add(B.Q.mul(q_abs(c), ab2), cr), hr,
        B.Q.add_congr(B.Q.mul(B.Q.neg(c), ab2), B.Q.mul(q_abs(c), ab2), cr, cr,
          B.Q.mul_congr(B.Q.neg(c), q_abs(c), ab2, ab2, B.Q.eq_sym(q_abs(c), B.Q.neg(c), habs), B.Q.eq_refl(ab2)), B.Q.eq_refl(cr)))
      B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.neg(c), B.Q.sq(B.Q.sub(a, b))), B.Q.add(B.Q.mul(q_abs(c), ab2), cr), B.Q.eq_refl(B.Q.zero()), heq, hsq)

def bochner_pair_nonneg(+c: B.Q, +a: B.Q, +b: B.Q) ->
  B.Q.le(B.Q.zero(), B.Q.add(B.Q.mul(q_abs(c), B.Q.add(B.Q.sq(a), B.Q.sq(b))), B.Q.mul(B.Q.two(), B.Q.mul(c, B.Q.mul(a, b))))):
  bochner_pair_nonneg.go(c, a, b, q_abs_split(c))

def q_mul_le_abs(+x: B.Q, +a: B.Q, +b: B.Q) ->
  B.Q.le(B.Q.zero(), B.Q.add(B.Q.mul(q_abs(x), B.Q.add(B.Q.sq(a), B.Q.sq(b))), B.Q.mul(B.Q.two(), B.Q.mul(x, B.Q.mul(a, b))))):
  bochner_pair_nonneg(x, a, b)

# ----------------------------------------------------------------------------
# 2. Structural Matrix-Vector Product, Adjointness, Associativity & Transpose
# ----------------------------------------------------------------------------

def mat_vec_mul(M: Vec.QMat(), +v: Vec.QVec()) -> Vec.QVec():
  match M:
    case Nil{}: Nil{}
    case Con{row, rest}: Con{Vec.qdot(row, v), mat_vec_mul(rest, v)}

def mat_vec_mul_len(+M: Vec.QMat(), +v: Vec.QVec()) -> {Vec.qvec_len(mat_vec_mul(M, v)) == Vec.list_len(Vec.QVec(), M) : Nat}:
  match M:
    case Nil{}: {==}
    case Con{_, rest}: Equal.cong(Nat, Nat, t => 1n+t, Vec.qvec_len(mat_vec_mul(rest, v)), Vec.list_len(Vec.QVec(), rest), mat_vec_mul_len(rest, v))

def mat_vec_mul_add(+r: Nat, +c: Nat, +A: Vec.QMat(), +B: Vec.QMat(), +v: Vec.QVec(),
  hA: Mat.mat_shape(r, c, A), hB: Mat.mat_shape(r, c, B)) ->
  Vec.qvec_eq(mat_vec_mul(Mat.mat_add(A, B), v), Vec.qvec_add(mat_vec_mul(A, v), mat_vec_mul(B, v))):
  match r A B hA hB:
    case 0n Nil{} Nil{} _ _: Unit{}
    case 0n Con{_, t1} _ B.AndIntro{h0, _} _: B.Empty.elim(Vec.qvec_eq(mat_vec_mul(Mat.mat_add(A, B), v), Vec.qvec_add(mat_vec_mul(A, v), mat_vec_mul(B, v))), N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), t1), h0))
    case 0n _ Con{_, t2} _ B.AndIntro{h0, _}: B.Empty.elim(Vec.qvec_eq(mat_vec_mul(Mat.mat_add(A, B), v), Vec.qvec_add(mat_vec_mul(A, v), mat_vec_mul(B, v))), N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), t2), h0))
    case 1n+r1 Nil{} _ B.AndIntro{h0, _} _: B.Empty.elim(Vec.qvec_eq(Nil{}, Vec.qvec_add(Nil{}, mat_vec_mul(B, v))), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 _ Nil{} _ B.AndIntro{h0, _}: B.Empty.elim(Vec.qvec_eq(mat_vec_mul(Mat.mat_add(A, Nil{}), v), Vec.qvec_add(mat_vec_mul(A, v), Nil{})), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+rA, tA} Con{+rB, tB} B.AndIntro{hlA, B.AndIntro{hcA, htA}} B.AndIntro{hlB, B.AndIntro{hcB, htB}}:
      +hlen = Equal.trans(Nat, Vec.qvec_len(rA), c, Vec.qvec_len(rB), hcA, Equal.sym(Nat, Vec.qvec_len(rB), c, hcB))
      +hdot = B.Q.eq_trans(Vec.qdot(Vec.qvec_add(rA, rB), v), Vec.qdot(v, Vec.qvec_add(rA, rB)), B.Q.add(Vec.qdot(rA, v), Vec.qdot(rB, v)),
        Vec.qdot_comm(Vec.qvec_add(rA, rB), v),
        B.Q.eq_trans(Vec.qdot(v, Vec.qvec_add(rA, rB)), B.Q.add(Vec.qdot(v, rA), Vec.qdot(v, rB)), B.Q.add(Vec.qdot(rA, v), Vec.qdot(rB, v)),
          Vec.qdot_add_r(v, rA, rB, hlen), B.Q.add_congr(Vec.qdot(v, rA), Vec.qdot(rA, v), Vec.qdot(v, rB), Vec.qdot(rB, v), Vec.qdot_comm(v, rA), Vec.qdot_comm(v, rB))))
      B.AndIntro{hdot, mat_vec_mul_add(r1, c, tA, tB, v,
        B.AndIntro{N.nat_succ_inj(Vec.list_len(Vec.QVec(), tA), r1, hlA), htA},
        B.AndIntro{N.nat_succ_inj(Vec.list_len(Vec.QVec(), tB), r1, hlB), htB})}

def mat_vec_mul_all_zero_M(+M: Vec.QMat(), +v: Vec.QVec(), hM: Mat.mat_all_zero(M)) -> Vec.AllZero(mat_vec_mul(M, v)):
  match M hM:
    case Nil{} _: Unit{}
    case Con{+row, rest} B.AndIntro{hr, ht}: B.AndIntro{Vec.qdot_all_zero_l(row, v, hr), mat_vec_mul_all_zero_M(rest, v, ht)}

def mat_vec_mul_all_zero_v(+M: Vec.QMat(), +v: Vec.QVec(), +hv: Vec.AllZero(v)) -> Vec.AllZero(mat_vec_mul(M, v)):
  match M:
    case Nil{}: Unit{}
    case Con{+row, rest}: B.AndIntro{Vec.qdot_all_zero_r(row, v, hv), mat_vec_mul_all_zero_v(rest, v, hv)}

def mat_all_zero_of_eq_zero(+r: Nat, +c: Nat, +M: Vec.QMat(), h: Mat.mat_eq(M, Mat.mat_zero(r, c))) -> Mat.mat_all_zero(M):
  match r M h:
    case 0n Nil{} _: Unit{}
    case 0n Con{_, _} e: B.Empty.elim(Mat.mat_all_zero(M), e)
    case 1n+r1 Nil{} e: B.Empty.elim(Unit, e)
    case 1n+r1 Con{+row, rest} B.AndIntro{hr, ht}:
      B.AndIntro{Vec.qvec_all_zero_congr(Vec.qvec_zero(c), row, Vec.qvec_eq_sym(row, Vec.qvec_zero(c), hr), Vec.qvec_zero_all_zero(c)),
        mat_all_zero_of_eq_zero(r1, c, rest, ht)}

def mat_vec_mul_nil(+M: Vec.QMat()) -> Vec.AllZero(mat_vec_mul(M, Nil{})):
  match M:
    case Nil{}: Unit{}
    case Con{Nil{}, rest}: B.AndIntro{B.Q.eq_refl(B.Q.zero()), mat_vec_mul_nil(rest)}
    case Con{Con{_, _}, rest}: B.AndIntro{B.Q.eq_refl(B.Q.zero()), mat_vec_mul_nil(rest)}

def mat_vec_mul_cons(+c1: Nat, +M: Vec.QMat(), +x: B.Q, +xs: Vec.QVec(), hM: Vec.AllLen(1n+c1, M)) ->
  Vec.qvec_eq(mat_vec_mul(M, Con{x, xs}), Vec.qvec_add(Vec.qvec_scale(x, Vec.mat_col0(M)), mat_vec_mul(Vec.mat_drop_col0(M), xs))):
  match M hM:
    case Nil{} _: Unit{}
    case Con{Nil{}, rest} B.AndIntro{h0, _}:
      B.Empty.elim(Vec.qvec_eq(mat_vec_mul(Con{Nil{}, rest}, Con{x, xs}),
        Vec.qvec_add(Vec.qvec_scale(x, Vec.mat_col0(Con{Nil{}, rest})), mat_vec_mul(Vec.mat_drop_col0(Con{Nil{}, rest}), xs))), N.nat_zero_ne_succ(c1, h0))
    case Con{Con{+a, +as}, rest} B.AndIntro{_, hrest}:
      B.AndIntro{B.Q.add_congr(B.Q.mul(a, x), B.Q.mul(x, a), Vec.qdot(as, xs), Vec.qdot(as, xs), B.Q.mul_comm(a, x), B.Q.eq_refl(Vec.qdot(as, xs))),
        mat_vec_mul_cons(c1, rest, x, xs, hrest)}

# Adjointness `<u, M v> == <M^T u, v>` and associativity `(A * B) * v == A * (B * v)`.
def qdot_mat_vec_mul_transpose(+c: Nat, +M: Vec.QMat(), +u: Vec.QVec(), +v: Vec.QVec(),
  hM: Vec.AllLen(c, M), hv: {Vec.qvec_len(v) == c : Nat}) ->
  B.Q.eq(Vec.qdot(u, mat_vec_mul(M, v)), Vec.qdot(mat_vec_mul(Mat.mat_transpose(c, M), u), v)):
  match c v hv hM:
    case 0n Nil{} _ _: Vec.qdot_all_zero_r(u, mat_vec_mul(M, Nil{}), mat_vec_mul_nil(M))
    case 0n Con{_, xs} h0 _: B.Empty.elim(B.Q.eq(Vec.qdot(u, mat_vec_mul(M, v)), B.Q.zero()), N.nat_succ_ne_zero(Vec.qvec_len(xs), h0))
    case 1n+c1 Nil{} h0 _: B.Empty.elim(B.Q.eq(Vec.qdot(u, mat_vec_mul(M, Nil{})), B.Q.zero()), N.nat_zero_ne_succ(c1, h0))
    case 1n+c1 Con{+x, +xs} hv1 +hM1:
      +c0 = Vec.mat_col0(M)
      +M1 = Vec.mat_drop_col0(M)
      +sc = Vec.qvec_scale(x, c0)
      +mv1 = mat_vec_mul(M1, xs)
      +h1 = Vec.qdot_congr(u, u, mat_vec_mul(M, Con{x, xs}), Vec.qvec_add(sc, mv1), Vec.qvec_eq_refl(u), mat_vec_mul_cons(c1, M, x, xs, hM1))
      +hl = Equal.trans(Nat, Vec.qvec_len(sc), Vec.list_len(Vec.QVec(), M), Vec.qvec_len(mv1),
        Equal.trans(Nat, Vec.qvec_len(sc), Vec.qvec_len(c0), Vec.list_len(Vec.QVec(), M), Vec.qvec_scale_len(x, c0), Vec.mat_col0_len(M)),
        Equal.sym(Nat, Vec.qvec_len(mv1), Vec.list_len(Vec.QVec(), M),
          Equal.trans(Nat, Vec.qvec_len(mv1), Vec.list_len(Vec.QVec(), M1), Vec.list_len(Vec.QVec(), M), mat_vec_mul_len(M1, xs), Vec.mat_drop_col0_len(M))))
      +hh = B.Q.eq_trans(Vec.qdot(u, sc), B.Q.mul(x, Vec.qdot(u, c0)), B.Q.mul(Vec.qdot(c0, u), x), Vec.qdot_scale_r(x, u, c0),
        B.Q.eq_trans(B.Q.mul(x, Vec.qdot(u, c0)), B.Q.mul(Vec.qdot(u, c0), x), B.Q.mul(Vec.qdot(c0, u), x), B.Q.mul_comm(x, Vec.qdot(u, c0)),
          B.Q.mul_congr(Vec.qdot(u, c0), Vec.qdot(c0, u), x, x, Vec.qdot_comm(u, c0), B.Q.eq_refl(x))))
      +ht = qdot_mat_vec_mul_transpose(c1, M1, u, xs, Vec.mat_drop_col0_all_len(c1, M, hM1), N.nat_succ_inj(Vec.qvec_len(xs), c1, hv1))
      B.Q.eq_trans(Vec.qdot(u, mat_vec_mul(M, Con{x, xs})), Vec.qdot(u, Vec.qvec_add(sc, mv1)),
        B.Q.add(B.Q.mul(Vec.qdot(c0, u), x), Vec.qdot(mat_vec_mul(Mat.mat_transpose(c1, M1), u), xs)), h1,
        B.Q.eq_trans(Vec.qdot(u, Vec.qvec_add(sc, mv1)), B.Q.add(Vec.qdot(u, sc), Vec.qdot(u, mv1)),
          B.Q.add(B.Q.mul(Vec.qdot(c0, u), x), Vec.qdot(mat_vec_mul(Mat.mat_transpose(c1, M1), u), xs)),
          Vec.qdot_add_r(u, sc, mv1, hl), B.Q.add_congr(Vec.qdot(u, sc), B.Q.mul(Vec.qdot(c0, u), x),
            Vec.qdot(u, mv1), Vec.qdot(mat_vec_mul(Mat.mat_transpose(c1, M1), u), xs), hh, ht)))

def mat_mul_row_eq_mat_vec_mul(+row: Vec.QVec(), +Bt: Vec.QMat()) -> Vec.qvec_eq(Mat.mat_mul_row(row, Bt), mat_vec_mul(Bt, row)):
  match Bt:
    case Nil{}: Unit{}
    case Con{+col, rest}: B.AndIntro{Vec.qdot_comm(row, col), mat_mul_row_eq_mat_vec_mul(row, rest)}

def mat_vec_mul_assoc(+c: Nat, +A: Vec.QMat(), +B: Vec.QMat(), +v: Vec.QVec(),
  +hB: Vec.AllLen(c, B), +hv: {Vec.qvec_len(v) == c : Nat}) ->
  Vec.qvec_eq(mat_vec_mul(Mat.mat_mul(c, A, B), v), mat_vec_mul(A, mat_vec_mul(B, v))):
  match A:
    case Nil{}: Unit{}
    case Con{+row, rest}:
      +Bt = Mat.mat_transpose(c, B)
      +hrow = B.Q.eq_trans(Vec.qdot(Mat.mat_mul_row(row, Bt), v), Vec.qdot(mat_vec_mul(Bt, row), v), Vec.qdot(row, mat_vec_mul(B, v)),
        Vec.qdot_congr(Mat.mat_mul_row(row, Bt), mat_vec_mul(Bt, row), v, v, mat_mul_row_eq_mat_vec_mul(row, Bt), Vec.qvec_eq_refl(v)),
        B.Q.eq_sym(Vec.qdot(row, mat_vec_mul(B, v)), Vec.qdot(mat_vec_mul(Bt, row), v), qdot_mat_vec_mul_transpose(c, B, row, v, hB, hv)))
      B.AndIntro{hrow, mat_vec_mul_assoc(c, rest, B, v, hB, hv)}

# Structural transpose congruence, addition, zero, and product laws.
def mat_col0_congr(+A: Vec.QMat(), +B: Vec.QMat(), h: Mat.mat_eq(A, B)) -> Vec.qvec_eq(Vec.mat_col0(A), Vec.mat_col0(B)):
  match A B h:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{_, _} e: B.Empty.elim(Empty, e)
    case Con{_, _} Nil{} e: B.Empty.elim(Empty, e)
    case Con{Nil{}, t1} Con{Nil{}, t2} B.AndIntro{_, ht}: B.AndIntro{B.Q.eq_refl(B.Q.zero()), mat_col0_congr(t1, t2, ht)}
    case Con{Nil{}, _} Con{Con{_, _}, _} B.AndIntro{e, _}: B.Empty.elim(Vec.qvec_eq(Vec.mat_col0(A), Vec.mat_col0(B)), e)
    case Con{Con{_, _}, _} Con{Nil{}, _} B.AndIntro{e, _}: B.Empty.elim(Vec.qvec_eq(Vec.mat_col0(A), Vec.mat_col0(B)), e)
    case Con{Con{_, _}, t1} Con{Con{_, _}, t2} B.AndIntro{B.AndIntro{hx, _}, ht}: B.AndIntro{hx, mat_col0_congr(t1, t2, ht)}

def mat_drop_col0_congr(+A: Vec.QMat(), +B: Vec.QMat(), h: Mat.mat_eq(A, B)) -> Mat.mat_eq(Vec.mat_drop_col0(A), Vec.mat_drop_col0(B)):
  match A B h:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{_, _} e: B.Empty.elim(Empty, e)
    case Con{_, _} Nil{} e: B.Empty.elim(Empty, e)
    case Con{Nil{}, t1} Con{Nil{}, t2} B.AndIntro{_, ht}: B.AndIntro{Unit{}, mat_drop_col0_congr(t1, t2, ht)}
    case Con{Nil{}, _} Con{Con{_, _}, _} B.AndIntro{e, _}: B.Empty.elim(Mat.mat_eq(Vec.mat_drop_col0(A), Vec.mat_drop_col0(B)), e)
    case Con{Con{_, _}, _} Con{Nil{}, _} B.AndIntro{e, _}: B.Empty.elim(Mat.mat_eq(Vec.mat_drop_col0(A), Vec.mat_drop_col0(B)), e)
    case Con{Con{_, _}, t1} Con{Con{_, _}, t2} B.AndIntro{B.AndIntro{_, hxs}, ht}: B.AndIntro{hxs, mat_drop_col0_congr(t1, t2, ht)}

def mat_transpose_congr(+c: Nat, +A: Vec.QMat(), +B: Vec.QMat(), +h: Mat.mat_eq(A, B)) -> Mat.mat_eq(Mat.mat_transpose(c, A), Mat.mat_transpose(c, B)):
  match c:
    case 0n: Unit{}
    case 1n+c1: B.AndIntro{mat_col0_congr(A, B, h), mat_transpose_congr(c1, Vec.mat_drop_col0(A), Vec.mat_drop_col0(B), mat_drop_col0_congr(A, B, h))}

def mat_add_congr(+A1: Vec.QMat(), +A2: Vec.QMat(), +B1: Vec.QMat(), +B2: Vec.QMat(),
  hA: Mat.mat_eq(A1, A2), hB: Mat.mat_eq(B1, B2)) -> Mat.mat_eq(Mat.mat_add(A1, B1), Mat.mat_add(A2, B2)):
  match A1 A2 B1 B2 hA hB:
    case Nil{} Nil{} Nil{} Nil{} _ _: Unit{}
    case Nil{} Nil{} Con{_, _} Con{_, _} _ _: Unit{}
    case Con{_, _} Con{_, _} Nil{} Nil{} _ _: Unit{}
    case Nil{} Con{_, _} _ _ e _: B.Empty.elim(Mat.mat_eq(Nil{}, Mat.mat_add(A2, B2)), e)
    case Con{_, _} Nil{} _ _ e _: B.Empty.elim(Mat.mat_eq(Mat.mat_add(A1, B1), Nil{}), e)
    case _ _ Nil{} Con{_, _} _ e: B.Empty.elim(Mat.mat_eq(Mat.mat_add(A1, Nil{}), Mat.mat_add(A2, B2)), e)
    case _ _ Con{_, _} Nil{} _ e: B.Empty.elim(Mat.mat_eq(Mat.mat_add(A1, B1), Mat.mat_add(A2, Nil{})), e)
    case Con{+rA1, tA1} Con{+rA2, tA2} Con{+rB1, tB1} Con{+rB2, tB2} B.AndIntro{hrA, htA} B.AndIntro{hrB, htB}:
      B.AndIntro{Vec.qvec_add_congr(rA1, rA2, rB1, rB2, hrA, hrB), mat_add_congr(tA1, tA2, tB1, tB2, htA, htB)}

def mat_col0_add(+c1: Nat, +A: Vec.QMat(), +B: Vec.QMat(),
  hlen: {Vec.list_len(Vec.QVec(), A) == Vec.list_len(Vec.QVec(), B) : Nat}, hA: Vec.AllLen(1n+c1, A), hB: Vec.AllLen(1n+c1, B)) ->
  {Vec.mat_col0(Mat.mat_add(A, B)) == Vec.qvec_add(Vec.mat_col0(A), Vec.mat_col0(B)) : Vec.QVec()}:
  match A B hlen hA hB:
    case Nil{} Nil{} _ _ _: {==}
    case Nil{} Con{_, t2} h0 _ _: B.Empty.elim({Nil{} == Nil{} : Vec.QVec()}, N.nat_zero_ne_succ(Vec.list_len(Vec.QVec(), t2), h0))
    case Con{_, t1} Nil{} h0 _ _: B.Empty.elim({Nil{} == Nil{} : Vec.QVec()}, N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), t1), h0))
    case Con{Nil{}, _} Con{_, _} _ B.AndIntro{h0, _} _: B.Empty.elim({Vec.mat_col0(Mat.mat_add(A, B)) == Vec.qvec_add(Vec.mat_col0(A), Vec.mat_col0(B)) : Vec.QVec()}, N.nat_zero_ne_succ(c1, h0))
    case Con{Con{_, _}, _} Con{Nil{}, _} _ _ B.AndIntro{h0, _}: B.Empty.elim({Vec.mat_col0(Mat.mat_add(A, B)) == Vec.qvec_add(Vec.mat_col0(A), Vec.mat_col0(B)) : Vec.QVec()}, N.nat_zero_ne_succ(c1, h0))
    case Con{Con{+x, _}, +t1} Con{Con{+y, _}, +t2} h1 B.AndIntro{_, ht1} B.AndIntro{_, ht2}:
      Equal.cong(Vec.QVec(), Vec.QVec(), t => Con{B.Q.add(x, y), t}, Vec.mat_col0(Mat.mat_add(t1, t2)), Vec.qvec_add(Vec.mat_col0(t1), Vec.mat_col0(t2)),
        mat_col0_add(c1, t1, t2, N.nat_succ_inj(Vec.list_len(Vec.QVec(), t1), Vec.list_len(Vec.QVec(), t2), h1), ht1, ht2))

def mat_drop_col0_add(+c1: Nat, +A: Vec.QMat(), +B: Vec.QMat(),
  hlen: {Vec.list_len(Vec.QVec(), A) == Vec.list_len(Vec.QVec(), B) : Nat}, hA: Vec.AllLen(1n+c1, A), hB: Vec.AllLen(1n+c1, B)) ->
  {Vec.mat_drop_col0(Mat.mat_add(A, B)) == Mat.mat_add(Vec.mat_drop_col0(A), Vec.mat_drop_col0(B)) : Vec.QMat()}:
  match A B hlen hA hB:
    case Nil{} Nil{} _ _ _: {==}
    case Nil{} Con{_, t2} h0 _ _: B.Empty.elim({Nil{} == Nil{} : Vec.QMat()}, N.nat_zero_ne_succ(Vec.list_len(Vec.QVec(), t2), h0))
    case Con{_, t1} Nil{} h0 _ _: B.Empty.elim({Nil{} == Nil{} : Vec.QMat()}, N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), t1), h0))
    case Con{Nil{}, _} Con{_, _} _ B.AndIntro{h0, _} _: B.Empty.elim({Vec.mat_drop_col0(Mat.mat_add(A, B)) == Mat.mat_add(Vec.mat_drop_col0(A), Vec.mat_drop_col0(B)) : Vec.QMat()}, N.nat_zero_ne_succ(c1, h0))
    case Con{Con{_, _}, _} Con{Nil{}, _} _ _ B.AndIntro{h0, _}: B.Empty.elim({Vec.mat_drop_col0(Mat.mat_add(A, B)) == Mat.mat_add(Vec.mat_drop_col0(A), Vec.mat_drop_col0(B)) : Vec.QMat()}, N.nat_zero_ne_succ(c1, h0))
    case Con{Con{_, +xs}, +t1} Con{Con{_, +ys}, +t2} h1 B.AndIntro{_, ht1} B.AndIntro{_, ht2}:
      Equal.cong(Vec.QMat(), Vec.QMat(), t => Con{Vec.qvec_add(xs, ys), t}, Vec.mat_drop_col0(Mat.mat_add(t1, t2)), Mat.mat_add(Vec.mat_drop_col0(t1), Vec.mat_drop_col0(t2)),
        mat_drop_col0_add(c1, t1, t2, N.nat_succ_inj(Vec.list_len(Vec.QVec(), t1), Vec.list_len(Vec.QVec(), t2), h1), ht1, ht2))

def mat_add_transpose(+c: Nat, +A: Vec.QMat(), +B: Vec.QMat(),
  +hlen: {Vec.list_len(Vec.QVec(), A) == Vec.list_len(Vec.QVec(), B) : Nat}, hA: Vec.AllLen(c, A), hB: Vec.AllLen(c, B)) ->
  {Mat.mat_transpose(c, Mat.mat_add(A, B)) == Mat.mat_add(Mat.mat_transpose(c, A), Mat.mat_transpose(c, B)) : Vec.QMat()}:
  match c hA hB:
    case 0n _ _: {==}
    case 1n+c1 +hA1 +hB1:
      +hdlen = Equal.trans(Nat, Vec.list_len(Vec.QVec(), Vec.mat_drop_col0(A)), Vec.list_len(Vec.QVec(), A), Vec.list_len(Vec.QVec(), Vec.mat_drop_col0(B)),
        Vec.mat_drop_col0_len(A), Equal.trans(Nat, Vec.list_len(Vec.QVec(), A), Vec.list_len(Vec.QVec(), B), Vec.list_len(Vec.QVec(), Vec.mat_drop_col0(B)),
          hlen, Equal.sym(Nat, Vec.list_len(Vec.QVec(), Vec.mat_drop_col0(B)), Vec.list_len(Vec.QVec(), B), Vec.mat_drop_col0_len(B))))
      +hcol = mat_col0_add(c1, A, B, hlen, hA1, hB1)
      +hdrop = mat_drop_col0_add(c1, A, B, hlen, hA1, hB1)
      +ih = mat_add_transpose(c1, Vec.mat_drop_col0(A), Vec.mat_drop_col0(B), hdlen, Vec.mat_drop_col0_all_len(c1, A, hA1), Vec.mat_drop_col0_all_len(c1, B, hB1))
      +AB = Mat.mat_add(A, B)
      Equal.trans(Vec.QMat(), Con{Vec.mat_col0(AB), Mat.mat_transpose(c1, Vec.mat_drop_col0(AB))},
        Con{Vec.qvec_add(Vec.mat_col0(A), Vec.mat_col0(B)), Mat.mat_transpose(c1, Vec.mat_drop_col0(AB))},
        Con{Vec.qvec_add(Vec.mat_col0(A), Vec.mat_col0(B)), Mat.mat_add(Mat.mat_transpose(c1, Vec.mat_drop_col0(A)), Mat.mat_transpose(c1, Vec.mat_drop_col0(B)))},
        Equal.cong(Vec.QVec(), Vec.QMat(), t => Con{t, Mat.mat_transpose(c1, Vec.mat_drop_col0(AB))}, Vec.mat_col0(AB), Vec.qvec_add(Vec.mat_col0(A), Vec.mat_col0(B)), hcol),
        Equal.cong(Vec.QMat(), Vec.QMat(), t => Con{Vec.qvec_add(Vec.mat_col0(A), Vec.mat_col0(B)), t},
          Mat.mat_transpose(c1, Vec.mat_drop_col0(AB)), Mat.mat_add(Mat.mat_transpose(c1, Vec.mat_drop_col0(A)), Mat.mat_transpose(c1, Vec.mat_drop_col0(B))),
          Equal.trans(Vec.QMat(), Mat.mat_transpose(c1, Vec.mat_drop_col0(AB)), Mat.mat_transpose(c1, Mat.mat_add(Vec.mat_drop_col0(A), Vec.mat_drop_col0(B))),
            Mat.mat_add(Mat.mat_transpose(c1, Vec.mat_drop_col0(A)), Mat.mat_transpose(c1, Vec.mat_drop_col0(B))),
            Equal.cong(Vec.QMat(), Vec.QMat(), t => Mat.mat_transpose(c1, t), Vec.mat_drop_col0(AB), Mat.mat_add(Vec.mat_drop_col0(A), Vec.mat_drop_col0(B)), hdrop), ih)))

def mat_col0_mul_t(+A: Vec.QMat(), +col0: Vec.QVec(), +Bts: Vec.QMat()) -> Vec.qvec_eq(Vec.mat_col0(Mat.mat_mul_t(A, Con{col0, Bts})), Mat.mat_mul_row(col0, A)):
  match A:
    case Nil{}: Unit{}
    case Con{+row, rest}: B.AndIntro{Vec.qdot_comm(row, col0), mat_col0_mul_t(rest, col0, Bts)}

def mat_drop_col0_mul_t(+A: Vec.QMat(), +col0: Vec.QVec(), +Bts: Vec.QMat()) -> {Vec.mat_drop_col0(Mat.mat_mul_t(A, Con{col0, Bts})) == Mat.mat_mul_t(A, Bts) : Vec.QMat()}:
  match A:
    case Nil{}: {==}
    case Con{+row, rest}: Equal.cong(Vec.QMat(), Vec.QMat(), t => Con{Mat.mat_mul_row(row, Bts), t},
      Vec.mat_drop_col0(Mat.mat_mul_t(rest, Con{col0, Bts})), Mat.mat_mul_t(rest, Bts), mat_drop_col0_mul_t(rest, col0, Bts))

def mat_transpose_mul_t(+c: Nat, +A: Vec.QMat(), +Bt: Vec.QMat(), hBt: {Vec.list_len(Vec.QVec(), Bt) == c : Nat}) ->
  Mat.mat_eq(Mat.mat_transpose(c, Mat.mat_mul_t(A, Bt)), Mat.mat_mul_t(Bt, A)):
  match c Bt hBt:
    case 0n Nil{} _: Unit{}
    case 0n Con{_, rest} h0: B.Empty.elim(Mat.mat_eq(Nil{}, Mat.mat_mul_t(Bt, A)), N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), rest), h0))
    case 1n+c1 Nil{} h0: B.Empty.elim(Mat.mat_eq(Mat.mat_transpose(1n+c1, Mat.mat_mul_t(A, Nil{})), Nil{}), N.nat_zero_ne_succ(c1, h0))
    case 1n+c1 Con{+col0, +Bts} h1:
      +hdrop = mat_drop_col0_mul_t(A, col0, Bts)
      +htail = B.Eq.subst(Vec.QMat(), t => Mat.mat_eq(Mat.mat_transpose(c1, t), Mat.mat_mul_t(Bts, A)),
        Mat.mat_mul_t(A, Bts), Vec.mat_drop_col0(Mat.mat_mul_t(A, Con{col0, Bts})),
        Equal.sym(Vec.QMat(), Vec.mat_drop_col0(Mat.mat_mul_t(A, Con{col0, Bts})), Mat.mat_mul_t(A, Bts), hdrop),
        mat_transpose_mul_t(c1, A, Bts, N.nat_succ_inj(Vec.list_len(Vec.QVec(), Bts), c1, h1)))
      B.AndIntro{mat_col0_mul_t(A, col0, Bts), htail}

def mat_mul_self_transpose_sym(+r: Nat, +c: Nat, +A: Vec.QMat(), +hA: Mat.mat_shape(r, c, A)) ->
  Mat.mat_eq(Mat.mat_transpose(r, Mat.mat_mul(r, A, Mat.mat_transpose(c, A))), Mat.mat_mul(r, A, Mat.mat_transpose(c, A))):
  match hA:
    case B.AndIntro{hrA, _}:
      B.Eq.subst(Vec.QMat(), t => Mat.mat_eq(Mat.mat_transpose(r, Mat.mat_mul_t(A, t)), Mat.mat_mul_t(A, t)),
        A, Mat.mat_transpose(r, Mat.mat_transpose(c, A)),
        Equal.sym(Vec.QMat(), Mat.mat_transpose(r, Mat.mat_transpose(c, A)), A, Mat.mat_transpose_involutive_eq(r, c, A, hA)),
        mat_transpose_mul_t(r, A, A, hrA))

def mat_col0_zero(+r: Nat, +c1: Nat) -> {Vec.mat_col0(Mat.mat_zero(r, 1n+c1)) == Vec.qvec_zero(r) : Vec.QVec()}:
  match r:
    case 0n: {==}
    case 1n+r1: Equal.cong(Vec.QVec(), Vec.QVec(), t => Con{B.Q.zero(), t}, Vec.mat_col0(Mat.mat_zero(r1, 1n+c1)), Vec.qvec_zero(r1), mat_col0_zero(r1, c1))

def mat_drop_col0_zero(+r: Nat, +c1: Nat) -> {Vec.mat_drop_col0(Mat.mat_zero(r, 1n+c1)) == Mat.mat_zero(r, c1) : Vec.QMat()}:
  match r:
    case 0n: {==}
    case 1n+r1: Equal.cong(Vec.QMat(), Vec.QMat(), t => Con{Vec.qvec_zero(c1), t}, Vec.mat_drop_col0(Mat.mat_zero(r1, 1n+c1)), Mat.mat_zero(r1, c1), mat_drop_col0_zero(r1, c1))

def mat_transpose_zero(+r: Nat, +c: Nat) -> {Mat.mat_transpose(c, Mat.mat_zero(r, c)) == Mat.mat_zero(c, r) : Vec.QMat()}:
  match c:
    case 0n: {==}
    case 1n+c1:
      Equal.trans(Vec.QMat(),
        Con{Vec.mat_col0(Mat.mat_zero(r, 1n+c1)), Mat.mat_transpose(c1, Vec.mat_drop_col0(Mat.mat_zero(r, 1n+c1)))},
        Con{Vec.qvec_zero(r), Mat.mat_transpose(c1, Vec.mat_drop_col0(Mat.mat_zero(r, 1n+c1)))}, Con{Vec.qvec_zero(r), Mat.mat_zero(c1, r)},
        Equal.cong(Vec.QVec(), Vec.QMat(), t => Con{t, Mat.mat_transpose(c1, Vec.mat_drop_col0(Mat.mat_zero(r, 1n+c1)))},
          Vec.mat_col0(Mat.mat_zero(r, 1n+c1)), Vec.qvec_zero(r), mat_col0_zero(r, c1)),
        Equal.cong(Vec.QMat(), Vec.QMat(), t => Con{Vec.qvec_zero(r), t},
          Mat.mat_transpose(c1, Vec.mat_drop_col0(Mat.mat_zero(r, 1n+c1))), Mat.mat_zero(c1, r),
          Equal.trans(Vec.QMat(), Mat.mat_transpose(c1, Vec.mat_drop_col0(Mat.mat_zero(r, 1n+c1))), Mat.mat_transpose(c1, Mat.mat_zero(r, c1)), Mat.mat_zero(c1, r),
            Equal.cong(Vec.QMat(), Vec.QMat(), t => Mat.mat_transpose(c1, t), Vec.mat_drop_col0(Mat.mat_zero(r, 1n+c1)), Mat.mat_zero(r, c1), mat_drop_col0_zero(r, c1)),
            mat_transpose_zero(r, c1))))

def mat_mul_transpose_zero(+nV: Nat, +nF: Nat, +d0: Vec.QMat(), +p2: Vec.QMat(),
  hchain: Mat.mat_eq(Mat.mat_mul(nF, Mat.mat_transpose(nV, d0), p2), Mat.mat_zero(nV, nF))) ->
  Mat.mat_eq(Mat.mat_mul(nV, Mat.mat_transpose(nF, p2), d0), Mat.mat_zero(nF, nV)):
  +P = Mat.mat_mul(nF, Mat.mat_transpose(nV, d0), p2)
  +Q = Mat.mat_mul(nV, Mat.mat_transpose(nF, p2), d0)
  Mat.mat_eq_trans(Q, Mat.mat_transpose(nF, P), Mat.mat_zero(nF, nV),
    Mat.mat_eq_sym(Mat.mat_transpose(nF, P), Q, mat_transpose_mul_t(nF, Mat.mat_transpose(nV, d0), Mat.mat_transpose(nF, p2), Mat.mat_transpose_rows(nF, p2))),
    Mat.mat_eq_trans(Mat.mat_transpose(nF, P), Mat.mat_transpose(nF, Mat.mat_zero(nV, nF)), Mat.mat_zero(nF, nV),
      mat_transpose_congr(nF, P, Mat.mat_zero(nV, nF), hchain),
      Mat.mat_eq_of_eq(Mat.mat_transpose(nF, Mat.mat_zero(nV, nF)), Mat.mat_zero(nF, nV), mat_transpose_zero(nV, nF))))

# ----------------------------------------------------------------------------
# 3. Forman Curvature, Symmetric Bochner Lower Bound & Uniform Floor
# ----------------------------------------------------------------------------

def qvec_abs_sum(v: Vec.QVec()) -> B.Q:
  match v:
    case Nil{}: B.Q.zero()
    case Con{x, xs}: B.Q.add(q_abs(x), qvec_abs_sum(xs))

def qvec_offdiag_abs_sum(row: Vec.QVec(), i: Nat) -> B.Q:
  match row i:
    case Nil{} _: B.Q.zero()
    case Con{_, xs} 0n: qvec_abs_sum(xs)
    case Con{x, xs} 1n+i1: B.Q.add(q_abs(x), qvec_offdiag_abs_sum(xs, i1))

def mat_row(M: Vec.QMat(), i: Nat) -> Vec.QVec():
  match M i:
    case Nil{} _: Nil{}
    case Con{row, _} 0n: row
    case Con{_, rest} 1n+i1: mat_row(rest, i1)

def row_offdiag_abs_sum(M: Vec.QMat(), +i: Nat) -> B.Q: qvec_offdiag_abs_sum(mat_row(M, i), i)
def forman_curv(+M: Vec.QMat(), +i: Nat) -> B.Q: B.Q.sub(Mat.mat_at(M, i, i), row_offdiag_abs_sum(M, i))
def quad_form(M: Vec.QMat(), +alpha: Vec.QVec()) -> B.Q: Vec.qdot(alpha, mat_vec_mul(M, alpha))

def weighted_curv_sum.go(M: Vec.QMat(), alpha: Vec.QVec(), +col: Nat) -> B.Q:
  match M alpha:
    case Nil{} _: B.Q.zero()
    case Con{_, _} Nil{}: B.Q.zero()
    case Con{+row, rest} Con{a, as}:
      B.Q.add(B.Q.mul(B.Q.sub(Vec.qvec_at(row, col), qvec_offdiag_abs_sum(row, col)), B.Q.sq(a)), weighted_curv_sum.go(rest, as, 1n+col))

def weighted_curv_sum(M: Vec.QMat(), alpha: Vec.QVec()) -> B.Q: weighted_curv_sum.go(M, alpha, 0n)

def qvec_abs_sq_sum(r: Vec.QVec(), v: Vec.QVec()) -> B.Q:
  match r v:
    case Nil{} _: B.Q.zero()
    case Con{_, _} Nil{}: B.Q.zero()
    case Con{c, rs} Con{b, bs}: B.Q.add(B.Q.mul(q_abs(c), B.Q.sq(b)), qvec_abs_sq_sum(rs, bs))

def qvec_abs_sq_sum_congr(+r1: Vec.QVec(), +r2: Vec.QVec(), +v: Vec.QVec(), hr: Vec.qvec_eq(r1, r2)) ->
  B.Q.eq(qvec_abs_sq_sum(r1, v), qvec_abs_sq_sum(r2, v)):
  match r1 r2 v hr:
    case Nil{} Nil{} _ _: B.Q.eq_refl(B.Q.zero())
    case Nil{} Con{_, _} _ e: B.Empty.elim(B.Q.eq(B.Q.zero(), qvec_abs_sq_sum(r2, v)), e)
    case Con{_, _} Nil{} _ e: B.Empty.elim(B.Q.eq(qvec_abs_sq_sum(r1, v), B.Q.zero()), e)
    case Con{_, _} Con{_, _} Nil{} _: B.Q.eq_refl(B.Q.zero())
    case Con{+c1, rs1} Con{+c2, rs2} Con{+b, bs} B.AndIntro{hc, hrt}:
      B.Q.add_congr(B.Q.mul(q_abs(c1), B.Q.sq(b)), B.Q.mul(q_abs(c2), B.Q.sq(b)), qvec_abs_sq_sum(rs1, bs), qvec_abs_sq_sum(rs2, bs),
        B.Q.mul_congr(q_abs(c1), q_abs(c2), B.Q.sq(b), B.Q.sq(b), q_abs_congr(c1, c2, hc), B.Q.eq_refl(B.Q.sq(b))), qvec_abs_sq_sum_congr(rs1, rs2, bs, hrt))

def bochner_border_nonneg(+r: Vec.QVec(), +a0: B.Q, +v: Vec.QVec(), hlen: {Vec.qvec_len(r) == Vec.qvec_len(v) : Nat}) ->
  B.Q.le(B.Q.zero(), B.Q.add(B.Q.add(B.Q.mul(qvec_abs_sum(r), B.Q.sq(a0)), qvec_abs_sq_sum(r, v)), B.Q.mul(B.Q.two(), B.Q.mul(a0, Vec.qdot(r, v))))):
  match r v hlen:
    case Nil{} Nil{} _:
      B.Q.le_of_eq(B.Q.zero(), B.Q.add(B.Q.add(B.Q.mul(B.Q.zero(), B.Q.sq(a0)), B.Q.zero()), B.Q.mul(B.Q.two(), B.Q.mul(a0, B.Q.zero()))),
        R.Ring.q_eq({Con{a0, Nil{}} : R.QEnv()}, R.QC{B.Q.zero()},
          R.QAdd{R.QAdd{R.QMul{R.QC{B.Q.zero()}, R.QExpr.sq(R.QV{0})}, R.QC{B.Q.zero()}}, R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{0}, R.QC{B.Q.zero()}}}}, {==}))
    case Nil{} Con{_, bs} h0: B.Empty.elim(B.Q.le(B.Q.zero(), B.Q.add(B.Q.add(B.Q.mul(B.Q.zero(), B.Q.sq(a0)), B.Q.zero()), B.Q.mul(B.Q.two(), B.Q.mul(a0, B.Q.zero())))), N.nat_zero_ne_succ(Vec.qvec_len(bs), h0))
    case Con{_, rs} Nil{} h0: B.Empty.elim(B.Q.le(B.Q.zero(), B.Q.add(B.Q.add(B.Q.mul(qvec_abs_sum(r), B.Q.sq(a0)), B.Q.zero()), B.Q.mul(B.Q.two(), B.Q.mul(a0, B.Q.zero())))), N.nat_succ_ne_zero(Vec.qvec_len(rs), h0))
    case Con{+c, +rs} Con{+b, +bs} h1:
      +t0 = B.Q.add(B.Q.mul(q_abs(c), B.Q.add(B.Q.sq(a0), B.Q.sq(b))), B.Q.mul(B.Q.two(), B.Q.mul(c, B.Q.mul(a0, b))))
      +t1 = B.Q.add(B.Q.add(B.Q.mul(qvec_abs_sum(rs), B.Q.sq(a0)), qvec_abs_sq_sum(rs, bs)), B.Q.mul(B.Q.two(), B.Q.mul(a0, Vec.qdot(rs, bs))))
      +hsum = B.Q.add_nonneg(t0, t1, bochner_pair_nonneg(c, a0, b), bochner_border_nonneg(rs, a0, bs, N.nat_succ_inj(Vec.qvec_len(rs), Vec.qvec_len(bs), h1)))
      +heq = R.Ring.q_eq({Con{q_abs(c), Con{c, Con{a0, Con{b, Con{qvec_abs_sum(rs), Con{qvec_abs_sq_sum(rs, bs), Con{Vec.qdot(rs, bs), Nil{}}}}}}}} : R.QEnv()},
        R.QAdd{R.QAdd{R.QMul{R.QV{0}, R.QAdd{R.QExpr.sq(R.QV{2}), R.QExpr.sq(R.QV{3})}}, R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{1}, R.QMul{R.QV{2}, R.QV{3}}}}},
               R.QAdd{R.QAdd{R.QMul{R.QV{4}, R.QExpr.sq(R.QV{2})}, R.QV{5}}, R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{2}, R.QV{6}}}}},
        R.QAdd{R.QAdd{R.QMul{R.QAdd{R.QV{0}, R.QV{4}}, R.QExpr.sq(R.QV{2})}, R.QAdd{R.QMul{R.QV{0}, R.QExpr.sq(R.QV{3})}, R.QV{5}}},
               R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{2}, R.QAdd{R.QMul{R.QV{1}, R.QV{3}}, R.QV{6}}}}}, {==})
      B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.add(t0, t1),
        B.Q.add(B.Q.add(B.Q.mul(B.Q.add(q_abs(c), qvec_abs_sum(rs)), B.Q.sq(a0)), B.Q.add(B.Q.mul(q_abs(c), B.Q.sq(b)), qvec_abs_sq_sum(rs, bs))),
                B.Q.mul(B.Q.two(), B.Q.mul(a0, B.Q.add(B.Q.mul(c, b), Vec.qdot(rs, bs))))), B.Q.eq_refl(B.Q.zero()), heq, hsum)

def weighted_curv_sum_peel(+k: Nat, +rest: Vec.QMat(), +as: Vec.QVec(), +col: Nat,
  hrest: Vec.AllLen(1n+k, rest), hlen: {Vec.list_len(Vec.QVec(), rest) == Vec.qvec_len(as) : Nat}) ->
  B.Q.eq(weighted_curv_sum.go(rest, as, 1n+col), B.Q.sub(weighted_curv_sum.go(Vec.mat_drop_col0(rest), as, col), qvec_abs_sq_sum(Vec.mat_col0(rest), as))):
  match rest as hrest hlen:
    case Nil{} Nil{} _ _: B.Q.eq_refl(B.Q.zero())
    case Nil{} Con{_, bs} _ h0: B.Empty.elim(B.Q.eq(B.Q.zero(), B.Q.zero()), N.nat_zero_ne_succ(Vec.qvec_len(bs), h0))
    case Con{_, t} Nil{} _ h0: B.Empty.elim(B.Q.eq(B.Q.zero(), B.Q.zero()), N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), t), h0))
    case Con{Nil{}, _} Con{_, _} B.AndIntro{h0, _} _:
      B.Empty.elim(B.Q.eq(weighted_curv_sum.go(rest, as, 1n+col), B.Q.sub(weighted_curv_sum.go(Vec.mat_drop_col0(rest), as, col), qvec_abs_sq_sum(Vec.mat_col0(rest), as))), N.nat_zero_ne_succ(k, h0))
    case Con{Con{+c, +r1}, +t} Con{+b, +bs} B.AndIntro{_, ht} h1:
      +ih = weighted_curv_sum_peel(k, t, bs, 1n+col, ht, N.nat_succ_inj(Vec.list_len(Vec.QVec(), t), Vec.qvec_len(bs), h1))
      +d = Vec.qvec_at(r1, col)
      +o = qvec_offdiag_abs_sum(r1, col)
      +w1 = weighted_curv_sum.go(Vec.mat_drop_col0(t), bs, 1n+col)
      +q1 = qvec_abs_sq_sum(Vec.mat_col0(t), bs)
      +hd = B.Q.mul(B.Q.sub(d, B.Q.add(q_abs(c), o)), B.Q.sq(b))
      +hr = R.Ring.q_eq({Con{d, Con{q_abs(c), Con{o, Con{B.Q.sq(b), Con{w1, Con{q1, Nil{}}}}}}} : R.QEnv()},
        R.QAdd{R.QMul{R.QSub{R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}}, R.QV{3}}, R.QSub{R.QV{4}, R.QV{5}}},
        R.QSub{R.QAdd{R.QMul{R.QSub{R.QV{0}, R.QV{2}}, R.QV{3}}, R.QV{4}}, R.QAdd{R.QMul{R.QV{1}, R.QV{3}}, R.QV{5}}}, {==})
      B.Q.eq_trans(B.Q.add(hd, weighted_curv_sum.go(t, bs, 1n+(1n+col))), B.Q.add(hd, B.Q.sub(w1, q1)),
        B.Q.sub(B.Q.add(B.Q.mul(B.Q.sub(d, o), B.Q.sq(b)), w1), B.Q.add(B.Q.mul(q_abs(c), B.Q.sq(b)), q1)),
        B.Q.add_congr(hd, hd, weighted_curv_sum.go(t, bs, 1n+(1n+col)), B.Q.sub(w1, q1), B.Q.eq_refl(hd), ih), hr)

# THEOREM 1 (SYMMETRIC GERSHGORIN-BOCHNER LOWER BOUND):
# For ANY m x m symmetric rational matrix `M` and ANY length-m vector `alpha`:
#   `sum_i forman_curv(M, i) * alpha_i^2 <= <alpha, M * alpha>`!
def symmetric_bochner_lower_bound(+m: Nat, +M: Vec.QMat(), +alpha: Vec.QVec(),
  hshape: Mat.mat_shape(m, m, M), hsym: Mat.mat_eq(Mat.mat_transpose(m, M), M), hlen: {Vec.qvec_len(alpha) == m : Nat}) ->
  B.Q.le(weighted_curv_sum(M, alpha), quad_form(M, alpha)):
  match m M alpha hshape hsym hlen:
    case 0n Nil{} Nil{} _ _ _: B.Q.le_refl(B.Q.zero())
    case 0n Con{_, t} _ B.AndIntro{h0, _} _ _: B.Empty.elim(B.Q.le(weighted_curv_sum(M, alpha), quad_form(M, alpha)), N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), t), h0))
    case 0n _ Con{_, as} _ _ h0: B.Empty.elim(B.Q.le(weighted_curv_sum(M, alpha), quad_form(M, alpha)), N.nat_succ_ne_zero(Vec.qvec_len(as), h0))
    case 1n+k Nil{} _ B.AndIntro{h0, _} _ _: B.Empty.elim(B.Q.le(weighted_curv_sum(Nil{}, alpha), quad_form(Nil{}, alpha)), N.nat_zero_ne_succ(k, h0))
    case 1n+k _ Nil{} _ _ h0: B.Empty.elim(B.Q.le(weighted_curv_sum(M, Nil{}), quad_form(M, Nil{})), N.nat_zero_ne_succ(k, h0))
    case 1n+k Con{Nil{}, _} Con{_, _} B.AndIntro{_, B.AndIntro{h0, _}} _ _: B.Empty.elim(B.Q.le(weighted_curv_sum(M, alpha), quad_form(M, alpha)), N.nat_zero_ne_succ(k, h0))
    case 1n+k Con{Con{+d, +r}, +rest} Con{+a0, +as} B.AndIntro{+hrM, B.AndIntro{+hrow0, +hrest_all}} B.AndIntro{B.AndIntro{_, +hcol_eq_r}, +hrest_t} +hlen1:
      +M1 = Vec.mat_drop_col0(rest)
      +c0 = Vec.mat_col0(rest)
      +hr_rest = N.nat_succ_inj(Vec.list_len(Vec.QVec(), rest), k, hrM)
      +has_len = N.nat_succ_inj(Vec.qvec_len(as), k, hlen1)
      +hr_as = Equal.trans(Nat, Vec.qvec_len(r), k, Vec.qvec_len(as), N.nat_succ_inj(Vec.qvec_len(r), k, hrow0), Equal.sym(Nat, Vec.qvec_len(as), k, has_len))
      +hrest_as = Equal.trans(Nat, Vec.list_len(Vec.QVec(), rest), k, Vec.qvec_len(as), hr_rest, Equal.sym(Nat, Vec.qvec_len(as), k, has_len))
      +hshape1 = {B.AndIntro{Equal.trans(Nat, Vec.list_len(Vec.QVec(), M1), Vec.list_len(Vec.QVec(), rest), k, Vec.mat_drop_col0_len(rest), hr_rest),
        Vec.mat_drop_col0_all_len(k, rest, hrest_all)} : Mat.mat_shape(k, k, M1)}
      +hsym1 = B.Eq.subst(Vec.QMat(), t => Mat.mat_eq(t, M1), Vec.mat_drop_col0(Mat.mat_transpose(k, Con{r, M1})), Mat.mat_transpose(k, M1),
        Mat.mat_drop_col0_transpose_cons(k, r, M1), mat_drop_col0_congr(Mat.mat_transpose(k, Con{r, M1}), rest, hrest_t))
      +qM1 = quad_form(M1, as)
      +wM1 = weighted_curv_sum(M1, as)
      +dot = Vec.qdot(r, as)
      +brd = B.Q.add(B.Q.add(B.Q.mul(qvec_abs_sum(r), B.Q.sq(a0)), qvec_abs_sq_sum(r, as)), B.Q.mul(B.Q.two(), B.Q.mul(a0, dot)))
      +hsum_nn = B.Q.add_nonneg(brd, B.Q.sub(qM1, wM1), bochner_border_nonneg(r, a0, as, hr_as),
        B.Q.nonneg_sub_of_le(wM1, qM1, symmetric_bochner_lower_bound(k, M1, as, hshape1, hsym1, has_len)))
      +sc = Vec.qvec_scale(a0, c0)
      +mv1 = mat_vec_mul(M1, as)
      +hl_mv = Equal.trans(Nat, Vec.qvec_len(sc), Vec.list_len(Vec.QVec(), rest), Vec.qvec_len(mv1),
        Equal.trans(Nat, Vec.qvec_len(sc), Vec.qvec_len(c0), Vec.list_len(Vec.QVec(), rest), Vec.qvec_scale_len(a0, c0), Vec.mat_col0_len(rest)),
        Equal.sym(Nat, Vec.qvec_len(mv1), Vec.list_len(Vec.QVec(), rest),
          Equal.trans(Nat, Vec.qvec_len(mv1), Vec.list_len(Vec.QVec(), M1), Vec.list_len(Vec.QVec(), rest), mat_vec_mul_len(M1, as), Vec.mat_drop_col0_len(rest))))
      +hqtail = B.Q.eq_trans(Vec.qdot(as, mat_vec_mul(rest, Con{a0, as})), Vec.qdot(as, Vec.qvec_add(sc, mv1)), B.Q.add(B.Q.mul(a0, dot), qM1),
        Vec.qdot_congr(as, as, mat_vec_mul(rest, Con{a0, as}), Vec.qvec_add(sc, mv1), Vec.qvec_eq_refl(as), mat_vec_mul_cons(k, rest, a0, as, hrest_all)),
        B.Q.eq_trans(Vec.qdot(as, Vec.qvec_add(sc, mv1)), B.Q.add(Vec.qdot(as, sc), qM1), B.Q.add(B.Q.mul(a0, dot), qM1),
          Vec.qdot_add_r(as, sc, mv1, hl_mv),
          B.Q.add_congr(Vec.qdot(as, sc), B.Q.mul(a0, dot), qM1, qM1,
            B.Q.eq_trans(Vec.qdot(as, sc), B.Q.mul(a0, Vec.qdot(as, c0)), B.Q.mul(a0, dot), Vec.qdot_scale_r(a0, as, c0),
              B.Q.mul_congr_r(a0, Vec.qdot(as, c0), dot, B.Q.eq_trans(Vec.qdot(as, c0), Vec.qdot(c0, as), dot, Vec.qdot_comm(as, c0),
                Vec.qdot_congr(c0, r, as, as, hcol_eq_r, Vec.qvec_eq_refl(as))))), B.Q.eq_refl(qM1))))
      +hwtail = B.Q.eq_trans(weighted_curv_sum.go(rest, as, 1n), B.Q.sub(wM1, qvec_abs_sq_sum(c0, as)), B.Q.sub(wM1, qvec_abs_sq_sum(r, as)),
        weighted_curv_sum_peel(k, rest, as, 0n, hrest_all, hrest_as),
        B.Q.sub_congr(wM1, wM1, qvec_abs_sq_sum(c0, as), qvec_abs_sq_sum(r, as), B.Q.eq_refl(wM1), qvec_abs_sq_sum_congr(c0, r, as, hcol_eq_r)))
      +qH = B.Q.mul(a0, B.Q.add(B.Q.mul(d, a0), dot))
      +wH = B.Q.mul(B.Q.sub(d, qvec_abs_sum(r)), B.Q.sq(a0))
      +qExp = B.Q.add(qH, B.Q.add(B.Q.mul(a0, dot), qM1))
      +wExp = B.Q.add(wH, B.Q.sub(wM1, qvec_abs_sq_sum(r, as)))
      +qf = quad_form(Con{Con{d, r}, rest}, Con{a0, as})
      +ws = weighted_curv_sum(Con{Con{d, r}, rest}, Con{a0, as})
      +hr = R.Ring.q_eq({Con{d, Con{a0, Con{dot, Con{qvec_abs_sum(r), Con{qvec_abs_sq_sum(r, as), Con{qM1, Con{wM1, Nil{}}}}}}}} : R.QEnv()},
        R.QAdd{R.QAdd{R.QAdd{R.QMul{R.QV{3}, R.QExpr.sq(R.QV{1})}, R.QV{4}}, R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{1}, R.QV{2}}}}, R.QSub{R.QV{5}, R.QV{6}}},
        R.QSub{R.QAdd{R.QMul{R.QV{1}, R.QAdd{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}}, R.QAdd{R.QMul{R.QV{1}, R.QV{2}}, R.QV{5}}},
               R.QAdd{R.QMul{R.QSub{R.QV{0}, R.QV{3}}, R.QExpr.sq(R.QV{1})}, R.QSub{R.QV{6}, R.QV{4}}}}, {==})
      +hsub = B.Q.eq_trans(B.Q.add(brd, B.Q.sub(qM1, wM1)), B.Q.sub(qExp, wExp), B.Q.sub(qf, ws), hr,
        B.Q.sub_congr(qExp, qf, wExp, ws,
          B.Q.eq_sym(qf, qExp, B.Q.add_congr(qH, qH, Vec.qdot(as, mat_vec_mul(rest, Con{a0, as})), B.Q.add(B.Q.mul(a0, dot), qM1), B.Q.eq_refl(qH), hqtail)),
          B.Q.eq_sym(ws, wExp, B.Q.add_congr(wH, wH, weighted_curv_sum.go(rest, as, 1n), B.Q.sub(wM1, qvec_abs_sq_sum(r, as)), B.Q.eq_refl(wH), hwtail))))
      B.Q.le_of_nonneg_sub(ws, qf, B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.add(brd, B.Q.sub(qM1, wM1)), B.Q.sub(qf, ws), B.Q.eq_refl(B.Q.zero()), hsub, hsum_nn))

# Uniform Forman curvature predicates (copyable `Data`, equivalent to `forall i < m`).
def AllFormanGeFrom(M: Vec.QMat(), +kappa: B.Q, +col: Nat) -> Data:
  match M:
    case Nil{}: Unit
    case Con{+row, rest}: B.PAnd<&2, &2, B.Q.le(kappa, B.Q.sub(Vec.qvec_at(row, col), qvec_offdiag_abs_sum(row, col))), AllFormanGeFrom(rest, kappa, 1n+col)>

def AllFormanGe(M: Vec.QMat(), +kappa: B.Q) -> Data: AllFormanGeFrom(M, kappa, 0n)

def AllFormanEqFrom(M: Vec.QMat(), +kappa: B.Q, +col: Nat) -> Data:
  match M:
    case Nil{}: Unit
    case Con{+row, rest}: B.PAnd<&2, &2, B.Q.eq(B.Q.sub(Vec.qvec_at(row, col), qvec_offdiag_abs_sum(row, col)), kappa), AllFormanEqFrom(rest, kappa, 1n+col)>

def AllFormanEq(M: Vec.QMat(), +kappa: B.Q) -> Data: AllFormanEqFrom(M, kappa, 0n)

def all_forman_ge_of_eq.go(+M: Vec.QMat(), +kappa: B.Q, +col: Nat, h: AllFormanEqFrom(M, kappa, col)) -> AllFormanGeFrom(M, kappa, col):
  match M h:
    case Nil{} _: Unit{}
    case Con{+row, rest} B.AndIntro{h0, ht}:
      +c0 = B.Q.sub(Vec.qvec_at(row, col), qvec_offdiag_abs_sum(row, col))
      B.AndIntro{B.Q.le_of_eq(kappa, c0, B.Q.eq_sym(c0, kappa, h0)), all_forman_ge_of_eq.go(rest, kappa, 1n+col, ht)}

def all_forman_ge_of_eq(+M: Vec.QMat(), +kappa: B.Q, h: AllFormanEq(M, kappa)) -> AllFormanGe(M, kappa): all_forman_ge_of_eq.go(M, kappa, 0n, h)

def all_forman_ge_at.go(+M: Vec.QMat(), +kappa: B.Q, +col: Nat,
  h: AllFormanGeFrom(M, kappa, col), +i: Nat, hi: N.NatLt(i, Vec.list_len(Vec.QVec(), M))) ->
  B.Q.le(kappa, B.Q.sub(Mat.mat_at(M, i, Nat.add(col, i)), qvec_offdiag_abs_sum(mat_row(M, i), Nat.add(col, i)))):
  match M h i hi:
    case Nil{} _ _ B.ExIntro{+d, hd}: B.Empty.elim(B.Q.le(kappa, B.Q.sub(B.Q.zero(), B.Q.zero())), N.nat_succ_ne_zero(Nat.add(i, d), hd))
    case Con{+row, _} B.AndIntro{h0, _} 0n _:
      B.Eq.subst(Nat, t => B.Q.le(kappa, B.Q.sub(Vec.qvec_at(row, t), qvec_offdiag_abs_sum(row, t))),
        col, Nat.add(col, 0n), Equal.sym(Nat, Nat.add(col, 0n), col, N.nat_add_zero_r(col)), h0)
    case Con{_, +rest} B.AndIntro{_, ht} 1n+i1 B.ExIntro{+d, hd}:
      +hi1 = {B.ExIntro{d, N.nat_succ_inj(1n+Nat.add(i1, d), Vec.list_len(Vec.QVec(), rest), hd)} : N.NatLt(i1, Vec.list_len(Vec.QVec(), rest))}
      B.Eq.subst(Nat, t => B.Q.le(kappa, B.Q.sub(Mat.mat_at(rest, i1, t), qvec_offdiag_abs_sum(mat_row(rest, i1), t))),
        Nat.add(1n+col, i1), Nat.add(col, 1n+i1), Equal.sym(Nat, Nat.add(col, 1n+i1), 1n+Nat.add(col, i1), N.nat_add_succ_r(col, i1)),
        all_forman_ge_at.go(rest, kappa, 1n+col, ht, i1, hi1))

def all_forman_ge_at(+M: Vec.QMat(), +kappa: B.Q, h: AllFormanGe(M, kappa), +i: Nat, hi: N.NatLt(i, Vec.list_len(Vec.QVec(), M))) ->
  B.Q.le(kappa, forman_curv(M, i)): all_forman_ge_at.go(M, kappa, 0n, h, i, hi)

def all_forman_eq_at.go(+M: Vec.QMat(), +kappa: B.Q, +col: Nat,
  h: AllFormanEqFrom(M, kappa, col), +i: Nat, hi: N.NatLt(i, Vec.list_len(Vec.QVec(), M))) ->
  B.Q.eq(B.Q.sub(Mat.mat_at(M, i, Nat.add(col, i)), qvec_offdiag_abs_sum(mat_row(M, i), Nat.add(col, i))), kappa):
  match M h i hi:
    case Nil{} _ _ B.ExIntro{+d, hd}: B.Empty.elim(B.Q.eq(B.Q.sub(B.Q.zero(), B.Q.zero()), kappa), N.nat_succ_ne_zero(Nat.add(i, d), hd))
    case Con{+row, _} B.AndIntro{h0, _} 0n _:
      B.Eq.subst(Nat, t => B.Q.eq(B.Q.sub(Vec.qvec_at(row, t), qvec_offdiag_abs_sum(row, t)), kappa),
        col, Nat.add(col, 0n), Equal.sym(Nat, Nat.add(col, 0n), col, N.nat_add_zero_r(col)), h0)
    case Con{_, +rest} B.AndIntro{_, ht} 1n+i1 B.ExIntro{+d, hd}:
      +hi1 = {B.ExIntro{d, N.nat_succ_inj(1n+Nat.add(i1, d), Vec.list_len(Vec.QVec(), rest), hd)} : N.NatLt(i1, Vec.list_len(Vec.QVec(), rest))}
      B.Eq.subst(Nat, t => B.Q.eq(B.Q.sub(Mat.mat_at(rest, i1, t), qvec_offdiag_abs_sum(mat_row(rest, i1), t)), kappa),
        Nat.add(1n+col, i1), Nat.add(col, 1n+i1), Equal.sym(Nat, Nat.add(col, 1n+i1), 1n+Nat.add(col, i1), N.nat_add_succ_r(col, i1)),
        all_forman_eq_at.go(rest, kappa, 1n+col, ht, i1, hi1))

def all_forman_eq_at(+M: Vec.QMat(), +kappa: B.Q, h: AllFormanEq(M, kappa), +i: Nat, hi: N.NatLt(i, Vec.list_len(Vec.QVec(), M))) ->
  B.Q.eq(forman_curv(M, i), kappa): all_forman_eq_at.go(M, kappa, 0n, h, i, hi)

def weighted_curv_ge_uniform(+M: Vec.QMat(), +alpha: Vec.QVec(), +kappa: B.Q, +col: Nat,
  hlen: {Vec.list_len(Vec.QVec(), M) == Vec.qvec_len(alpha) : Nat}, hcurv: AllFormanGeFrom(M, kappa, col)) ->
  B.Q.le(B.Q.mul(kappa, Vec.qdot(alpha, alpha)), weighted_curv_sum.go(M, alpha, col)):
  match M alpha hlen hcurv:
    case Nil{} Nil{} _ _: B.Q.le_of_eq(B.Q.mul(kappa, B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(kappa))
    case Nil{} Con{_, as} h0 _: B.Empty.elim(B.Q.le(B.Q.mul(kappa, Vec.qdot(alpha, alpha)), B.Q.zero()), N.nat_zero_ne_succ(Vec.qvec_len(as), h0))
    case Con{_, t} Nil{} h0 _: B.Empty.elim(B.Q.le(B.Q.mul(kappa, B.Q.zero()), B.Q.zero()), N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), t), h0))
    case Con{+row, rest} Con{+a, as} h1 B.AndIntro{h0, ht}:
      +c0 = B.Q.sub(Vec.qvec_at(row, col), qvec_offdiag_abs_sum(row, col))
      +ws = weighted_curv_sum.go(Con{row, rest}, Con{a, as}, col)
      B.Q.le_rw(B.Q.add(B.Q.mul(kappa, B.Q.sq(a)), B.Q.mul(kappa, Vec.qdot(as, as))), B.Q.mul(kappa, B.Q.add(B.Q.sq(a), Vec.qdot(as, as))), ws, ws,
        B.Q.eq_sym(B.Q.mul(kappa, B.Q.add(B.Q.sq(a), Vec.qdot(as, as))), B.Q.add(B.Q.mul(kappa, B.Q.sq(a)), B.Q.mul(kappa, Vec.qdot(as, as))),
          B.Q.mul_add(kappa, B.Q.sq(a), Vec.qdot(as, as))), B.Q.eq_refl(ws),
        B.Q.le_add_le(B.Q.mul(kappa, B.Q.sq(a)), B.Q.mul(c0, B.Q.sq(a)), B.Q.mul(kappa, Vec.qdot(as, as)), weighted_curv_sum.go(rest, as, 1n+col),
          B.Q.le_mul_nonneg(kappa, c0, B.Q.sq(a), h0, B.Q.sq_nonneg(a)),
          weighted_curv_ge_uniform(rest, as, kappa, 1n+col, N.nat_succ_inj(Vec.list_len(Vec.QVec(), rest), Vec.qvec_len(as), h1), ht)))

# COROLLARY 1 (`bochner_uniform_floor`): `<alpha, M alpha> >= kappa * ||alpha||^2`.
def bochner_uniform_floor(+m: Nat, +M: Vec.QMat(), +kappa: B.Q, +alpha: Vec.QVec(),
  +hshape: Mat.mat_shape(m, m, M), hsym: Mat.mat_eq(Mat.mat_transpose(m, M), M),
  +hlen: {Vec.qvec_len(alpha) == m : Nat}, hcurv: AllFormanGe(M, kappa)) ->
  B.Q.le(B.Q.mul(kappa, Vec.qdot(alpha, alpha)), quad_form(M, alpha)):
  match hshape:
    case B.AndIntro{hrM, _}:
      +hl = Equal.trans(Nat, Vec.list_len(Vec.QVec(), M), m, Vec.qvec_len(alpha), hrM, Equal.sym(Nat, Vec.qvec_len(alpha), m, hlen))
      B.Q.le_trans(B.Q.mul(kappa, Vec.qdot(alpha, alpha)), weighted_curv_sum(M, alpha), quad_form(M, alpha),
        weighted_curv_ge_uniform(M, alpha, kappa, 0n, hl, hcurv), symmetric_bochner_lower_bound(m, M, alpha, hshape, hsym, hlen))

# ----------------------------------------------------------------------------
# 4. Chain-Complex 2-Cell Hodge Laplacian, H_1 Vanishing, Spectral Gap & Mitosis
# ----------------------------------------------------------------------------

type ChainComplex2D is Type:
  ChainComplex2D{
    nV: Nat, nE: Nat, nF: Nat, d0: Vec.QMat(), partial2: Vec.QMat(),
    d0_shape: Mat.mat_shape(nE, nV, d0), partial2_shape: Mat.mat_shape(nE, nF, partial2),
    chain_law: Mat.mat_eq(Mat.mat_mul(nF, Mat.mat_transpose(nV, d0), partial2), Mat.mat_zero(nV, nF))
  }

def ChainComplex2D.nV(K: ChainComplex2D) -> Nat:
  ChainComplex2D{nV, _, _, _, _, _, _, _} = K
  nV
def ChainComplex2D.nE(K: ChainComplex2D) -> Nat:
  ChainComplex2D{_, nE, _, _, _, _, _, _} = K
  nE
def ChainComplex2D.nF(K: ChainComplex2D) -> Nat:
  ChainComplex2D{_, _, nF, _, _, _, _, _} = K
  nF
def ChainComplex2D.d0(K: ChainComplex2D) -> Vec.QMat():
  ChainComplex2D{_, _, _, d0, _, _, _, _} = K
  d0
def ChainComplex2D.partial2(K: ChainComplex2D) -> Vec.QMat():
  ChainComplex2D{_, _, _, _, p2, _, _, _} = K
  p2
def ChainComplex2D.d0_shape(K: ChainComplex2D) -> Mat.mat_shape(ChainComplex2D.nE(K), ChainComplex2D.nV(K), ChainComplex2D.d0(K)):
  ChainComplex2D{_, _, _, _, _, hs, _, _} = K
  hs
def ChainComplex2D.partial2_shape(K: ChainComplex2D) -> Mat.mat_shape(ChainComplex2D.nE(K), ChainComplex2D.nF(K), ChainComplex2D.partial2(K)):
  ChainComplex2D{_, _, _, _, _, _, hs, _} = K
  hs
def ChainComplex2D.chain_law(K: ChainComplex2D) ->
  Mat.mat_eq(Mat.mat_mul(ChainComplex2D.nF(K), Mat.mat_transpose(ChainComplex2D.nV(K), ChainComplex2D.d0(K)), ChainComplex2D.partial2(K)),
             Mat.mat_zero(ChainComplex2D.nV(K), ChainComplex2D.nF(K))):
  ChainComplex2D{_, _, _, _, _, _, _, hc} = K
  hc

def vertex_L0(~K: ChainComplex2D) -> Vec.QMat():
  Mat.mat_mul(ChainComplex2D.nV(K), Mat.mat_transpose(ChainComplex2D.nV(K), ChainComplex2D.d0(K)), ChainComplex2D.d0(K))
def hodge_Delta1_down(~K: ChainComplex2D) -> Vec.QMat():
  Mat.mat_mul(ChainComplex2D.nE(K), ChainComplex2D.d0(K), Mat.mat_transpose(ChainComplex2D.nV(K), ChainComplex2D.d0(K)))
def hodge_Delta1_up(~K: ChainComplex2D) -> Vec.QMat():
  Mat.mat_mul(ChainComplex2D.nE(K), ChainComplex2D.partial2(K), Mat.mat_transpose(ChainComplex2D.nF(K), ChainComplex2D.partial2(K)))
def hodge_Delta1(~K: ChainComplex2D) -> Vec.QMat(): Mat.mat_add(hodge_Delta1_down(~K), hodge_Delta1_up(~K))

# Transpose-free Gram form of `Delta1` (provably identically equal to `hodge_Delta1`!):
def hodge_Delta1_gram(~K: ChainComplex2D) -> Vec.QMat():
  Mat.mat_add(Mat.mat_mul_t(ChainComplex2D.d0(K), ChainComplex2D.d0(K)),
              Mat.mat_mul_t(ChainComplex2D.partial2(K), ChainComplex2D.partial2(K)))

def hodge_Delta1_eq_gram(~K: ChainComplex2D) -> {hodge_Delta1(~K) == hodge_Delta1_gram(~K) : Vec.QMat()}:
  +nV = ChainComplex2D.nV(K)
  +nE = ChainComplex2D.nE(K)
  +nF = ChainComplex2D.nF(K)
  +d0 = ChainComplex2D.d0(K)
  +p2 = ChainComplex2D.partial2(K)
  +hd = Equal.cong(Vec.QMat(), Vec.QMat(), t => Mat.mat_mul_t(d0, t),
    Mat.mat_transpose(nE, Mat.mat_transpose(nV, d0)), d0, Mat.mat_transpose_involutive_eq(nE, nV, d0, ChainComplex2D.d0_shape(K)))
  +hp = Equal.cong(Vec.QMat(), Vec.QMat(), t => Mat.mat_mul_t(p2, t),
    Mat.mat_transpose(nE, Mat.mat_transpose(nF, p2)), p2, Mat.mat_transpose_involutive_eq(nE, nF, p2, ChainComplex2D.partial2_shape(K)))
  Equal.trans(Vec.QMat(), hodge_Delta1(~K), Mat.mat_add(Mat.mat_mul_t(d0, d0), hodge_Delta1_up(~K)), hodge_Delta1_gram(~K),
    Equal.cong(Vec.QMat(), Vec.QMat(), t => Mat.mat_add(t, hodge_Delta1_up(~K)), hodge_Delta1_down(~K), Mat.mat_mul_t(d0, d0), hd),
    Equal.cong(Vec.QMat(), Vec.QMat(), t => Mat.mat_add(Mat.mat_mul_t(d0, d0), t), hodge_Delta1_up(~K), Mat.mat_mul_t(p2, p2), hp))

def hodge_Delta1_down_shape(~K: ChainComplex2D) -> Mat.mat_shape(ChainComplex2D.nE(K), ChainComplex2D.nE(K), hodge_Delta1_down(~K)):
  Mat.mat_shape_mul(ChainComplex2D.nE(K), ChainComplex2D.nV(K), ChainComplex2D.nE(K),
    ChainComplex2D.d0(K), Mat.mat_transpose(ChainComplex2D.nV(K), ChainComplex2D.d0(K)),
    ChainComplex2D.d0_shape(K), Mat.mat_shape_transpose(ChainComplex2D.nE(K), ChainComplex2D.nV(K), ChainComplex2D.d0(K), ChainComplex2D.d0_shape(K)))

def hodge_Delta1_up_shape(~K: ChainComplex2D) -> Mat.mat_shape(ChainComplex2D.nE(K), ChainComplex2D.nE(K), hodge_Delta1_up(~K)):
  Mat.mat_shape_mul(ChainComplex2D.nE(K), ChainComplex2D.nF(K), ChainComplex2D.nE(K),
    ChainComplex2D.partial2(K), Mat.mat_transpose(ChainComplex2D.nF(K), ChainComplex2D.partial2(K)),
    ChainComplex2D.partial2_shape(K), Mat.mat_shape_transpose(ChainComplex2D.nE(K), ChainComplex2D.nF(K), ChainComplex2D.partial2(K), ChainComplex2D.partial2_shape(K)))

def hodge_Delta1_shape(~K: ChainComplex2D) -> Mat.mat_shape(ChainComplex2D.nE(K), ChainComplex2D.nE(K), hodge_Delta1(~K)):
  Mat.mat_shape_add(ChainComplex2D.nE(K), ChainComplex2D.nE(K), hodge_Delta1_down(~K), hodge_Delta1_up(~K), hodge_Delta1_down_shape(~K), hodge_Delta1_up_shape(~K))

# THEOREM 2 (`hodge_Delta1_symmetric`): `Delta1^T == Delta1`.
def hodge_Delta1_symmetric(~K: ChainComplex2D) -> Mat.mat_eq(Mat.mat_transpose(ChainComplex2D.nE(K), hodge_Delta1(~K)), hodge_Delta1(~K)):
  +nE = ChainComplex2D.nE(K)
  +Dd = hodge_Delta1_down(~K)
  +Du = hodge_Delta1_up(~K)
  +hDs = hodge_Delta1_down_shape(~K)
  +hUs = hodge_Delta1_up_shape(~K)
  +hrD = B.PAnd.fst(&2, &2, {Vec.list_len(Vec.QVec(), Dd) == nE : Nat}, Vec.AllLen(nE, Dd), hDs)
  +hcD = B.PAnd.snd(&2, &2, {Vec.list_len(Vec.QVec(), Dd) == nE : Nat}, Vec.AllLen(nE, Dd), hDs)
  +hrU = B.PAnd.fst(&2, &2, {Vec.list_len(Vec.QVec(), Du) == nE : Nat}, Vec.AllLen(nE, Du), hUs)
  +hcU = B.PAnd.snd(&2, &2, {Vec.list_len(Vec.QVec(), Du) == nE : Nat}, Vec.AllLen(nE, Du), hUs)
  +hl = Equal.trans(Nat, Vec.list_len(Vec.QVec(), Dd), nE, Vec.list_len(Vec.QVec(), Du), hrD, Equal.sym(Nat, Vec.list_len(Vec.QVec(), Du), nE, hrU))
  Mat.mat_eq_trans(Mat.mat_transpose(nE, Mat.mat_add(Dd, Du)), Mat.mat_add(Mat.mat_transpose(nE, Dd), Mat.mat_transpose(nE, Du)), Mat.mat_add(Dd, Du),
    Mat.mat_eq_of_eq(Mat.mat_transpose(nE, Mat.mat_add(Dd, Du)), Mat.mat_add(Mat.mat_transpose(nE, Dd), Mat.mat_transpose(nE, Du)), mat_add_transpose(nE, Dd, Du, hl, hcD, hcU)),
    mat_add_congr(Mat.mat_transpose(nE, Dd), Dd, Mat.mat_transpose(nE, Du), Du,
      mat_mul_self_transpose_sym(nE, ChainComplex2D.nV(K), ChainComplex2D.d0(K), ChainComplex2D.d0_shape(K)),
      mat_mul_self_transpose_sym(nE, ChainComplex2D.nF(K), ChainComplex2D.partial2(K), ChainComplex2D.partial2_shape(K))))

# THEOREM 3 (`hodge_cohomology_vanishing`, H_1(K) = 0):
def hodge_cohomology_vanishing(~K: ChainComplex2D, +kappa: B.Q, +alpha: Vec.QVec(),
  hkap: B.Q.pos(kappa), hcurv: AllFormanGe(hodge_Delta1(~K), kappa),
  hlen: {Vec.qvec_len(alpha) == ChainComplex2D.nE(K) : Nat},
  hharm: Vec.AllZero(mat_vec_mul(hodge_Delta1(~K), alpha))) -> Vec.AllZero(alpha):
  +qf = quad_form(hodge_Delta1(~K), alpha)
  +na = Vec.qdot(alpha, alpha)
  +hfloor = bochner_uniform_floor(ChainComplex2D.nE(K), hodge_Delta1(~K), kappa, alpha, hodge_Delta1_shape(~K), hodge_Delta1_symmetric(~K), hlen, hcurv)
  +hle0 = B.Q.le_rw(B.Q.mul(kappa, na), B.Q.mul(kappa, na), qf, B.Q.mul(kappa, B.Q.zero()), B.Q.eq_refl(B.Q.mul(kappa, na)),
    B.Q.eq_trans(qf, B.Q.zero(), B.Q.mul(kappa, B.Q.zero()), Vec.qdot_all_zero_r(alpha, mat_vec_mul(hodge_Delta1(~K), alpha), hharm),
      B.Q.eq_sym(B.Q.mul(kappa, B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(kappa))), hfloor)
  Vec.qdot_self_zero_imp_all_zero(alpha, B.Q.le_antisymm(na, B.Q.zero(), B.Q.le_mul_pos_cancel_left(kappa, na, B.Q.zero(), hkap, hle0), Vec.qdot_self_nonneg(alpha)))

# THEOREM 4 (`chain_law_kills_up_laplacian`): `p2^T (d0 f) == 0`, `<d0 f, Delta1 d0 f> == ||L0 f||^2`, `||d0 f||^2 == <f, L0 f>`.
def partial2_T_kills_d0(~K: ChainComplex2D, +f: Vec.QVec(), hflen: {Vec.qvec_len(f) == ChainComplex2D.nV(K) : Nat}) ->
  Vec.AllZero(mat_vec_mul(Mat.mat_transpose(ChainComplex2D.nF(K), ChainComplex2D.partial2(K)), mat_vec_mul(ChainComplex2D.d0(K), f))):
  +nV = ChainComplex2D.nV(K)
  +nE = ChainComplex2D.nE(K)
  +nF = ChainComplex2D.nF(K)
  +d0 = ChainComplex2D.d0(K)
  +p2 = ChainComplex2D.partial2(K)
  +hcd0 = B.PAnd.snd(&2, &2, {Vec.list_len(Vec.QVec(), d0) == nE : Nat}, Vec.AllLen(nV, d0), ChainComplex2D.d0_shape(K))
  +P = Mat.mat_mul(nV, Mat.mat_transpose(nF, p2), d0)
  Vec.qvec_all_zero_congr(mat_vec_mul(P, f), mat_vec_mul(Mat.mat_transpose(nF, p2), mat_vec_mul(d0, f)),
    mat_vec_mul_assoc(nV, Mat.mat_transpose(nF, p2), d0, f, hcd0, hflen),
    mat_vec_mul_all_zero_M(P, f, mat_all_zero_of_eq_zero(nF, nV, P, mat_mul_transpose_zero(nV, nF, d0, p2, ChainComplex2D.chain_law(K)))))

def d0_norm_sq_eq_L0_energy(~K: ChainComplex2D, +f: Vec.QVec(), +hflen: {Vec.qvec_len(f) == ChainComplex2D.nV(K) : Nat}) ->
  B.Q.eq(Vec.qdot(mat_vec_mul(ChainComplex2D.d0(K), f), mat_vec_mul(ChainComplex2D.d0(K), f)), Vec.qdot(f, mat_vec_mul(vertex_L0(~K), f))):
  +nV = ChainComplex2D.nV(K)
  +nE = ChainComplex2D.nE(K)
  +d0 = ChainComplex2D.d0(K)
  +hcd0 = B.PAnd.snd(&2, &2, {Vec.list_len(Vec.QVec(), d0) == nE : Nat}, Vec.AllLen(nV, d0), ChainComplex2D.d0_shape(K))
  +a = mat_vec_mul(d0, f)
  +d0ta = mat_vec_mul(Mat.mat_transpose(nV, d0), a)
  +L0f = mat_vec_mul(vertex_L0(~K), f)
  B.Q.eq_trans(Vec.qdot(a, a), Vec.qdot(d0ta, f), Vec.qdot(f, L0f), qdot_mat_vec_mul_transpose(nV, d0, a, f, hcd0, hflen),
    B.Q.eq_trans(Vec.qdot(d0ta, f), Vec.qdot(f, d0ta), Vec.qdot(f, L0f), Vec.qdot_comm(d0ta, f),
      Vec.qdot_congr(f, f, d0ta, L0f, Vec.qvec_eq_refl(f), Vec.qvec_eq_sym(L0f, d0ta, mat_vec_mul_assoc(nV, Mat.mat_transpose(nV, d0), d0, f, hcd0, hflen)))))

def hodge_energy_eq_L0_norm_sq(~K: ChainComplex2D, +f: Vec.QVec(), +hflen: {Vec.qvec_len(f) == ChainComplex2D.nV(K) : Nat}) ->
  B.Q.eq(quad_form(hodge_Delta1(~K), mat_vec_mul(ChainComplex2D.d0(K), f)), Vec.qdot(mat_vec_mul(vertex_L0(~K), f), mat_vec_mul(vertex_L0(~K), f))):
  +nV = ChainComplex2D.nV(K)
  +nE = ChainComplex2D.nE(K)
  +nF = ChainComplex2D.nF(K)
  +d0 = ChainComplex2D.d0(K)
  +p2 = ChainComplex2D.partial2(K)
  +hrd0 = B.PAnd.fst(&2, &2, {Vec.list_len(Vec.QVec(), d0) == nE : Nat}, Vec.AllLen(nV, d0), ChainComplex2D.d0_shape(K))
  +hcd0 = B.PAnd.snd(&2, &2, {Vec.list_len(Vec.QVec(), d0) == nE : Nat}, Vec.AllLen(nV, d0), ChainComplex2D.d0_shape(K))
  +hrp2 = B.PAnd.fst(&2, &2, {Vec.list_len(Vec.QVec(), p2) == nE : Nat}, Vec.AllLen(nF, p2), ChainComplex2D.partial2_shape(K))
  +a = mat_vec_mul(d0, f)
  +L0f = mat_vec_mul(vertex_L0(~K), f)
  +Dd = hodge_Delta1_down(~K)
  +Du = hodge_Delta1_up(~K)
  +hDs = hodge_Delta1_down_shape(~K)
  +hUs = hodge_Delta1_up_shape(~K)
  +halen = Equal.trans(Nat, Vec.qvec_len(a), Vec.list_len(Vec.QVec(), d0), nE, mat_vec_mul_len(d0, f), hrd0)
  +hadd_len = Equal.trans(Nat, Vec.qvec_len(mat_vec_mul(Dd, a)), nE, Vec.qvec_len(mat_vec_mul(Du, a)),
    Equal.trans(Nat, Vec.qvec_len(mat_vec_mul(Dd, a)), Vec.list_len(Vec.QVec(), Dd), nE, mat_vec_mul_len(Dd, a),
      B.PAnd.fst(&2, &2, {Vec.list_len(Vec.QVec(), Dd) == nE : Nat}, Vec.AllLen(nE, Dd), hDs)),
    Equal.sym(Nat, Vec.qvec_len(mat_vec_mul(Du, a)), nE,
      Equal.trans(Nat, Vec.qvec_len(mat_vec_mul(Du, a)), Vec.list_len(Vec.QVec(), Du), nE, mat_vec_mul_len(Du, a),
        B.PAnd.fst(&2, &2, {Vec.list_len(Vec.QVec(), Du) == nE : Nat}, Vec.AllLen(nE, Du), hUs))))
  +hsplit = B.Q.eq_trans(Vec.qdot(a, mat_vec_mul(Mat.mat_add(Dd, Du), a)),
    Vec.qdot(a, Vec.qvec_add(mat_vec_mul(Dd, a), mat_vec_mul(Du, a))), B.Q.add(Vec.qdot(a, mat_vec_mul(Dd, a)), Vec.qdot(a, mat_vec_mul(Du, a))),
    Vec.qdot_congr(a, a, mat_vec_mul(Mat.mat_add(Dd, Du), a), Vec.qvec_add(mat_vec_mul(Dd, a), mat_vec_mul(Du, a)),
      Vec.qvec_eq_refl(a), mat_vec_mul_add(nE, nE, Dd, Du, a, hDs, hUs)), Vec.qdot_add_r(a, mat_vec_mul(Dd, a), mat_vec_mul(Du, a), hadd_len))
  +d0ta = mat_vec_mul(Mat.mat_transpose(nV, d0), a)
  +hd0ta_len = Equal.trans(Nat, Vec.qvec_len(d0ta), Vec.list_len(Vec.QVec(), Mat.mat_transpose(nV, d0)), nV,
    mat_vec_mul_len(Mat.mat_transpose(nV, d0), a), Mat.mat_transpose_rows(nV, d0))
  +hd0t_L0 = Vec.qvec_eq_sym(L0f, d0ta, mat_vec_mul_assoc(nV, Mat.mat_transpose(nV, d0), d0, f, hcd0, hflen))
  +hdown = B.Q.eq_trans(Vec.qdot(a, mat_vec_mul(Dd, a)), Vec.qdot(a, mat_vec_mul(d0, d0ta)), Vec.qdot(L0f, L0f),
    Vec.qdot_congr(a, a, mat_vec_mul(Dd, a), mat_vec_mul(d0, d0ta), Vec.qvec_eq_refl(a),
      mat_vec_mul_assoc(nE, d0, Mat.mat_transpose(nV, d0), a, Mat.mat_transpose_all_len(nV, nE, d0, hrd0), halen)),
    B.Q.eq_trans(Vec.qdot(a, mat_vec_mul(d0, d0ta)), Vec.qdot(d0ta, d0ta), Vec.qdot(L0f, L0f),
      qdot_mat_vec_mul_transpose(nV, d0, a, d0ta, hcd0, hd0ta_len), Vec.qdot_congr(d0ta, L0f, d0ta, L0f, hd0t_L0, hd0t_L0)))
  +p2ta = mat_vec_mul(Mat.mat_transpose(nF, p2), a)
  +hup = B.Q.eq_trans(Vec.qdot(a, mat_vec_mul(Du, a)), Vec.qdot(a, mat_vec_mul(p2, p2ta)), B.Q.zero(),
    Vec.qdot_congr(a, a, mat_vec_mul(Du, a), mat_vec_mul(p2, p2ta), Vec.qvec_eq_refl(a),
      mat_vec_mul_assoc(nE, p2, Mat.mat_transpose(nF, p2), a, Mat.mat_transpose_all_len(nF, nE, p2, hrp2), halen)),
    Vec.qdot_all_zero_r(a, mat_vec_mul(p2, p2ta), mat_vec_mul_all_zero_v(p2, p2ta, partial2_T_kills_d0(~K, f, hflen))))
  B.Q.eq_trans(quad_form(hodge_Delta1(~K), a), B.Q.add(Vec.qdot(a, mat_vec_mul(Dd, a)), Vec.qdot(a, mat_vec_mul(Du, a))), Vec.qdot(L0f, L0f), hsplit,
    B.Q.eq_trans(B.Q.add(Vec.qdot(a, mat_vec_mul(Dd, a)), Vec.qdot(a, mat_vec_mul(Du, a))), B.Q.add(Vec.qdot(L0f, L0f), B.Q.zero()), Vec.qdot(L0f, L0f),
      B.Q.add_congr(Vec.qdot(a, mat_vec_mul(Dd, a)), Vec.qdot(L0f, L0f), Vec.qdot(a, mat_vec_mul(Du, a)), B.Q.zero(), hdown, hup), B.Q.add_zero_r(Vec.qdot(L0f, L0f))))

def chain_law_kills_up_laplacian(~K: ChainComplex2D, +f: Vec.QVec(), +hflen: {Vec.qvec_len(f) == ChainComplex2D.nV(K) : Nat}) ->
  B.PAnd<&2, &2, Vec.AllZero(mat_vec_mul(Mat.mat_transpose(ChainComplex2D.nF(K), ChainComplex2D.partial2(K)), mat_vec_mul(ChainComplex2D.d0(K), f))),
    B.PAnd<&2, &2, B.Q.eq(quad_form(hodge_Delta1(~K), mat_vec_mul(ChainComplex2D.d0(K), f)), Vec.qdot(mat_vec_mul(vertex_L0(~K), f), mat_vec_mul(vertex_L0(~K), f))),
                   B.Q.eq(Vec.qdot(mat_vec_mul(ChainComplex2D.d0(K), f), mat_vec_mul(ChainComplex2D.d0(K), f)), Vec.qdot(f, mat_vec_mul(vertex_L0(~K), f)))>>:
  B.AndIntro{partial2_T_kills_d0(~K, f, hflen), B.AndIntro{hodge_energy_eq_L0_norm_sq(~K, f, hflen), d0_norm_sq_eq_L0_energy(~K, f, hflen)}}

# THEOREM 5 (`two_cell_bochner_laplacian_bound`): `kappa * <f, L0 f> <= ||L0 f||^2`.
def two_cell_bochner_laplacian_bound(~K: ChainComplex2D, +kappa: B.Q, +f: Vec.QVec(),
  hcurv: AllFormanGe(hodge_Delta1(~K), kappa), +hflen: {Vec.qvec_len(f) == ChainComplex2D.nV(K) : Nat}) ->
  B.Q.le(B.Q.mul(kappa, Vec.qdot(f, mat_vec_mul(vertex_L0(~K), f))), Vec.qdot(mat_vec_mul(vertex_L0(~K), f), mat_vec_mul(vertex_L0(~K), f))):
  +nE = ChainComplex2D.nE(K)
  +d0 = ChainComplex2D.d0(K)
  +a = mat_vec_mul(d0, f)
  +hrd0 = B.PAnd.fst(&2, &2, {Vec.list_len(Vec.QVec(), d0) == nE : Nat}, Vec.AllLen(ChainComplex2D.nV(K), d0), ChainComplex2D.d0_shape(K))
  +halen = Equal.trans(Nat, Vec.qvec_len(a), Vec.list_len(Vec.QVec(), d0), nE, mat_vec_mul_len(d0, f), hrd0)
  B.Q.le_rw(B.Q.mul(kappa, Vec.qdot(a, a)), B.Q.mul(kappa, Vec.qdot(f, mat_vec_mul(vertex_L0(~K), f))),
    quad_form(hodge_Delta1(~K), a), Vec.qdot(mat_vec_mul(vertex_L0(~K), f), mat_vec_mul(vertex_L0(~K), f)),
    B.Q.mul_congr_r(kappa, Vec.qdot(a, a), Vec.qdot(f, mat_vec_mul(vertex_L0(~K), f)), d0_norm_sq_eq_L0_energy(~K, f, hflen)),
    hodge_energy_eq_L0_norm_sq(~K, f, hflen),
    bochner_uniform_floor(nE, hodge_Delta1(~K), kappa, a, hodge_Delta1_shape(~K), hodge_Delta1_symmetric(~K), halen, hcurv))

# THEOREM 6 (`two_cell_bochner_spectral_gap`): `L0 f == mu f`, `mu > 0`, `||f||^2 > 0` => `kappa <= mu`.
def two_cell_bochner_spectral_gap(~K: ChainComplex2D, +kappa: B.Q, +f: Vec.QVec(), +mu: B.Q,
  hcurv: AllFormanGe(hodge_Delta1(~K), kappa), +hflen: {Vec.qvec_len(f) == ChainComplex2D.nV(K) : Nat},
  +hmu_pos: B.Q.pos(mu), +hf_pos: B.Q.pos(Vec.qdot(f, f)),
  +heig: Vec.qvec_eq(mat_vec_mul(vertex_L0(~K), f), Vec.qvec_scale(mu, f))) -> B.Q.le(kappa, mu):
  +L0f = mat_vec_mul(vertex_L0(~K), f)
  +nf = Vec.qdot(f, f)
  +mn = B.Q.mul(mu, nf)
  +hE = B.Q.eq_trans(Vec.qdot(f, L0f), Vec.qdot(f, Vec.qvec_scale(mu, f)), mn,
    Vec.qdot_congr(f, f, L0f, Vec.qvec_scale(mu, f), Vec.qvec_eq_refl(f), heig), Vec.qdot_scale_r(mu, f, f))
  +hN = B.Q.eq_trans(Vec.qdot(L0f, L0f), Vec.qdot(Vec.qvec_scale(mu, f), Vec.qvec_scale(mu, f)), B.Q.mul(mn, mu),
    Vec.qdot_congr(L0f, Vec.qvec_scale(mu, f), L0f, Vec.qvec_scale(mu, f), heig, heig),
    B.Q.eq_trans(Vec.qdot(Vec.qvec_scale(mu, f), Vec.qvec_scale(mu, f)), B.Q.mul(mu, Vec.qdot(f, Vec.qvec_scale(mu, f))), B.Q.mul(mn, mu),
      Vec.qdot_scale_l(mu, f, Vec.qvec_scale(mu, f)),
      B.Q.eq_trans(B.Q.mul(mu, Vec.qdot(f, Vec.qvec_scale(mu, f))), B.Q.mul(mu, mn), B.Q.mul(mn, mu),
        B.Q.mul_congr_r(mu, Vec.qdot(f, Vec.qvec_scale(mu, f)), mn, Vec.qdot_scale_r(mu, f, f)), B.Q.mul_comm(mu, mn))))
  B.Q.le_mul_pos_cancel_left(mn, kappa, mu, B.Q.pos_mul_pos(mu, nf, hmu_pos, hf_pos),
    B.Q.le_rw(B.Q.mul(kappa, Vec.qdot(f, L0f)), B.Q.mul(mn, kappa), Vec.qdot(L0f, L0f), B.Q.mul(mn, mu),
      B.Q.eq_trans(B.Q.mul(kappa, Vec.qdot(f, L0f)), B.Q.mul(kappa, mn), B.Q.mul(mn, kappa),
        B.Q.mul_congr_r(kappa, Vec.qdot(f, L0f), mn, hE), B.Q.mul_comm(kappa, mn)), hN,
      two_cell_bochner_laplacian_bound(~K, kappa, f, hcurv, hflen)))

# THEOREM 7 (`two_cell_regular_threshold` & `two_cell_regular_mitosis_prime`):
def two_cell_regular_threshold(+d: B.PosQ, +kappa: B.Q, +mu: B.Q, +beta: B.Q,
  hbeta_nn: B.Q.nonneg(beta), hkm: B.Q.le(kappa, mu),
  hthresh: B.Q.le(B.Q.mul(B.Q.three(), B.Q.of_posq(d)), B.Q.mul(beta, kappa))) ->
  B.Q.le(B.Q.three(), B.Q.mul(beta, B.Q.div_posq(mu, d))):
  +qd = B.Q.of_posq(d)
  +md = B.Q.div_posq(mu, d)
  +hbm = B.Q.le_trans(B.Q.mul(B.Q.three(), qd), B.Q.mul(beta, kappa), B.Q.mul(beta, mu), hthresh,
    B.Q.le_rw(B.Q.mul(kappa, beta), B.Q.mul(beta, kappa), B.Q.mul(mu, beta), B.Q.mul(beta, mu),
      B.Q.mul_comm(kappa, beta), B.Q.mul_comm(mu, beta), B.Q.le_mul_nonneg(kappa, mu, beta, hkm, hbeta_nn)))
  +hcancel = B.Q.eq_trans(B.Q.mul(beta, mu), B.Q.mul(beta, B.Q.mul(qd, md)), B.Q.mul(qd, B.Q.mul(beta, md)),
    B.Q.mul_congr_r(beta, mu, B.Q.mul(qd, md), B.Q.eq_sym(B.Q.mul(qd, md), mu, B.Q.div_posq_cancel_left(d, mu))),
    R.Ring.q_eq({Con{beta, Con{qd, Con{md, Nil{}}}} : R.QEnv()}, R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}}, R.QMul{R.QV{1}, R.QMul{R.QV{0}, R.QV{2}}}, {==}))
  B.Q.le_mul_pos_cancel_left(qd, B.Q.three(), B.Q.mul(beta, md), B.PosQ.q_pos(d),
    B.Q.le_rw(B.Q.mul(B.Q.three(), qd), B.Q.mul(qd, B.Q.three()), B.Q.mul(beta, mu), B.Q.mul(qd, B.Q.mul(beta, md)),
      B.Q.mul_comm(B.Q.three(), qd), hcancel, hbm))

def two_cell_regular_mitosis_prime(~K: ChainComplex2D, +d: B.PosQ, +kappa: B.Q, +f: Vec.QVec(), +mu: B.Q,
  +vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q,
  hcurv: AllFormanGe(hodge_Delta1(~K), kappa), +hflen: {Vec.qvec_len(f) == ChainComplex2D.nV(K) : Nat},
  +hmu_pos: B.Q.pos(mu), +hf_pos: B.Q.pos(Vec.qdot(f, f)),
  +heig: Vec.qvec_eq(mat_vec_mul(vertex_L0(~K), f), Vec.qvec_scale(mu, f)),
  hns_nn: B.Q.nonneg(B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))), +hbeta_nn: B.Q.nonneg(beta),
  hgap: B.Q.le(B.Q.mul(B.Q.div_posq(mu, d), B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))), B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)),
  hthresh: B.Q.le(B.Q.mul(B.Q.three(), B.Q.of_posq(d)), B.Q.mul(beta, kappa))) ->
  B.Q.le(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta)):
  M.spectral_gap_forces_prime(vA, vB, wCut, beta, B.Q.div_posq(mu, d), hns_nn, hbeta_nn, hgap,
    two_cell_regular_threshold(d, kappa, mu, beta, hbeta_nn,
      two_cell_bochner_spectral_gap(~K, kappa, f, mu, hcurv, hflen, hmu_pos, hf_pos, heig), hthresh))

# ----------------------------------------------------------------------------
# 5. Reflection Certifiers & Certified 2-Complexes (`K_4`, `Q_3`, `K_4`-Prism)
# ----------------------------------------------------------------------------

def qvec_is_zero(v: Vec.QVec()) -> Bool:
  match v:
    case Nil{}: True{}
    case Con{x, xs}: Bool.and(B.Q.is_zero(x), qvec_is_zero(xs))

def mat_is_zero(M: Vec.QMat()) -> Bool:
  match M:
    case Nil{}: True{}
    case Con{row, rest}: Bool.and(qvec_is_zero(row), mat_is_zero(rest))

def qvec_all_zero_of_check(+v: Vec.QVec(), +h: {qvec_is_zero(v) == True{} : Bool}) -> Vec.AllZero(v):
  match v h:
    case Nil{} _: Unit{}
    case Con{+x, +xs} +hc: B.AndIntro{B.Q.eq_zero_of_is_zero(x, B.Bool.and_left(B.Q.is_zero(x), qvec_is_zero(xs), hc)),
      qvec_all_zero_of_check(xs, B.Bool.and_right(B.Q.is_zero(x), qvec_is_zero(xs), hc))}

def mat_all_zero_of_check(+M: Vec.QMat(), +h: {mat_is_zero(M) == True{} : Bool}) -> Mat.mat_all_zero(M):
  match M h:
    case Nil{} _: Unit{}
    case Con{+row, +rest} +hc: B.AndIntro{qvec_all_zero_of_check(row, B.Bool.and_left(qvec_is_zero(row), mat_is_zero(rest), hc)),
      mat_all_zero_of_check(rest, B.Bool.and_right(qvec_is_zero(row), mat_is_zero(rest), hc))}

def mat_eq_zero_of_check(+r: Nat, +c: Nat, +M: Vec.QMat(), hshape: Mat.mat_shape(r, c, M), hchk: {mat_is_zero(M) == True{} : Bool}) ->
  Mat.mat_eq(M, Mat.mat_zero(r, c)): Mat.mat_all_zero_imp_eq_zero(r, c, M, hshape, mat_all_zero_of_check(M, hchk))

def q_is_eq(+a: B.Q, +b: B.Q) -> Bool: B.Q.is_zero(B.Q.sub(a, b))
def q_eq_of_is_eq(+a: B.Q, +b: B.Q, h: {q_is_eq(a, b) == True{} : Bool}) -> B.Q.eq(a, b): B.Q.eq_of_sub_zero(a, b, B.Q.eq_zero_of_is_zero(B.Q.sub(a, b), h))

def check_forman_eq.go(M: Vec.QMat(), +kappa: B.Q, +col: Nat) -> Bool:
  match M:
    case Nil{}: True{}
    case Con{+row, rest}: Bool.and(q_is_eq(B.Q.sub(Vec.qvec_at(row, col), qvec_offdiag_abs_sum(row, col)), kappa), check_forman_eq.go(rest, kappa, 1n+col))

def all_forman_eq_of_check.go(+M: Vec.QMat(), +kappa: B.Q, +col: Nat, +h: {check_forman_eq.go(M, kappa, col) == True{} : Bool}) -> AllFormanEqFrom(M, kappa, col):
  match M h:
    case Nil{} _: Unit{}
    case Con{+row, +rest} +hc:
      +c0 = B.Q.sub(Vec.qvec_at(row, col), qvec_offdiag_abs_sum(row, col))
      B.AndIntro{q_eq_of_is_eq(c0, kappa, B.Bool.and_left(q_is_eq(c0, kappa), check_forman_eq.go(rest, kappa, 1n+col), hc)),
        all_forman_eq_of_check.go(rest, kappa, 1n+col, B.Bool.and_right(q_is_eq(c0, kappa), check_forman_eq.go(rest, kappa, 1n+col), hc))}

def complex_forman_eq_of_gram(~K: ChainComplex2D, +kappa: B.Q, h: {check_forman_eq.go(hodge_Delta1_gram(~K), kappa, 0n) == True{} : Bool}) ->
  AllFormanEq(hodge_Delta1(~K), kappa):
  B.Eq.subst(Vec.QMat(), M => AllFormanEq(M, kappa), hodge_Delta1_gram(~K), hodge_Delta1(~K),
    Equal.sym(Vec.QMat(), hodge_Delta1(~K), hodge_Delta1_gram(~K), hodge_Delta1_eq_gram(~K)),
    all_forman_eq_of_check.go(hodge_Delta1_gram(~K), kappa, 0n, h))

def AllFormanMatchFrom(M: Vec.QMat(), ts: Vec.QVec(), +col: Nat) -> Data:
  match M ts:
    case Nil{} Nil{}: Unit
    case Con{+row, rest} Con{+t, trest}:
      B.PAnd<&2, &2, B.Q.eq(B.Q.sub(Vec.qvec_at(row, col), qvec_offdiag_abs_sum(row, col)), t), AllFormanMatchFrom(rest, trest, 1n+col)>
    case _ _: Empty

def check_forman_match.go(M: Vec.QMat(), ts: Vec.QVec(), +col: Nat) -> Bool:
  match M ts:
    case Nil{} Nil{}: True{}
    case Con{+row, rest} Con{+t, trest}:
      Bool.and(q_is_eq(B.Q.sub(Vec.qvec_at(row, col), qvec_offdiag_abs_sum(row, col)), t), check_forman_match.go(rest, trest, 1n+col))
    case _ _: False{}

def all_forman_match_of_check(+M: Vec.QMat(), +ts: Vec.QVec(), +col: Nat,
  +h: {check_forman_match.go(M, ts, col) == True{} : Bool}) -> AllFormanMatchFrom(M, ts, col):
  match M ts h:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{_, _} h0: B.Empty.elim(Empty, B.Bool.false_ne_true(h0))
    case Con{_, _} Nil{} h0: B.Empty.elim(Empty, B.Bool.false_ne_true(h0))
    case Con{+row, +rest} Con{+t, +trest} +hc:
      +c0 = B.Q.sub(Vec.qvec_at(row, col), qvec_offdiag_abs_sum(row, col))
      B.AndIntro{q_eq_of_is_eq(c0, t, B.Bool.and_left(q_is_eq(c0, t), check_forman_match.go(rest, trest, 1n+col), hc)),
        all_forman_match_of_check(rest, trest, 1n+col, B.Bool.and_right(q_is_eq(c0, t), check_forman_match.go(rest, trest, 1n+col), hc))}

def QVecAllGe(ts: Vec.QVec(), +kappa: B.Q) -> Data:
  match ts:
    case Nil{}: Unit
    case Con{t, rest}: B.PAnd<&2, &2, B.Q.le(kappa, t), QVecAllGe(rest, kappa)>

def qvec_all_ge_bool(ts: Vec.QVec(), +kappa: B.Q) -> Bool:
  match ts:
    case Nil{}: True{}
    case Con{t, rest}: Bool.and(B.Q.dec_le(kappa, t), qvec_all_ge_bool(rest, kappa))

def qvec_all_ge_of_check(+ts: Vec.QVec(), +kappa: B.Q, +h: {qvec_all_ge_bool(ts, kappa) == True{} : Bool}) -> QVecAllGe(ts, kappa):
  match ts h:
    case Nil{} _: Unit{}
    case Con{+t, +rest} +hc:
      B.AndIntro{B.Q.le_of_dec(kappa, t, B.Bool.and_left(B.Q.dec_le(kappa, t), qvec_all_ge_bool(rest, kappa), hc)),
        qvec_all_ge_of_check(rest, kappa, B.Bool.and_right(B.Q.dec_le(kappa, t), qvec_all_ge_bool(rest, kappa), hc))}

def all_forman_ge_of_match(+M: Vec.QMat(), +ts: Vec.QVec(), +kappa: B.Q, +col: Nat,
  hm: AllFormanMatchFrom(M, ts, col), hg: QVecAllGe(ts, kappa)) -> AllFormanGeFrom(M, kappa, col):
  match M ts hm hg:
    case Nil{} Nil{} _ _: Unit{}
    case Nil{} Con{_, _} e _: B.Empty.elim(Unit, e)
    case Con{_, _} Nil{} e _: B.Empty.elim(AllFormanGeFrom(M, kappa, col), e)
    case Con{+row, rest} Con{+t, trest} B.AndIntro{hm0, hmt} B.AndIntro{hg0, hgt}:
      +c0 = B.Q.sub(Vec.qvec_at(row, col), qvec_offdiag_abs_sum(row, col))
      B.AndIntro{B.Q.le_rw(kappa, kappa, t, c0, B.Q.eq_refl(kappa), B.Q.eq_sym(c0, t, hm0), hg0),
        all_forman_ge_of_match(rest, trest, kappa, 1n+col, hmt, hgt)}

def all_len_bool(+c: Nat, M: Vec.QMat()) -> Bool:
  match M:
    case Nil{}: True{}
    case Con{row, rest}: Bool.and(Nat.is_eq(Vec.qvec_len(row), c), all_len_bool(c, rest))

def nat_is_eq_sound(+a: Nat, +b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+q h0: B.Empty.elim({0n == 1n+q : Nat}, B.Bool.false_ne_true(h0))
    case 1n+p 0n h0: B.Empty.elim({1n+p == 0n : Nat}, B.Bool.false_ne_true(h0))
    case 1n+p 1n+q h1: Equal.cong(Nat, Nat, t => 1n+t, p, q, nat_is_eq_sound(p, q, h1))

def all_len_of_bool(+c: Nat, +M: Vec.QMat(), +h: {all_len_bool(c, M) == True{} : Bool}) -> Vec.AllLen(c, M):
  match M h:
    case Nil{} _: Unit{}
    case Con{+row, +rest} +hc:
      B.AndIntro{nat_is_eq_sound(Vec.qvec_len(row), c, B.Bool.and_left(Nat.is_eq(Vec.qvec_len(row), c), all_len_bool(c, rest), hc)),
        all_len_of_bool(c, rest, B.Bool.and_right(Nat.is_eq(Vec.qvec_len(row), c), all_len_bool(c, rest), hc))}

def mat_shape_of_check(+r: Nat, +c: Nat, +M: Vec.QMat(), hr: {Vec.list_len(Vec.QVec(), M) == r : Nat}, hc: {all_len_bool(c, M) == True{} : Bool}) ->
  Mat.mat_shape(r, c, M): B.AndIntro{hr, all_len_of_bool(c, M, hc)}

# Direct sparse row builders (2 or 3 nonzero entries, zero transpose overhead!).
def row2.go(+i1: Nat, +v1: B.Q, +i2: Nat, +v2: B.Q, +rem: Nat, +col: Nat) -> Vec.QVec():
  match rem:
    case 0n: Nil{}
    case 1n+r1: Con{q_if(Nat.is_eq(col, i1), v1, q_if(Nat.is_eq(col, i2), v2, B.Q.zero())), row2.go(i1, v1, i2, v2, r1, 1n+col)}

def row2(+n: Nat, +i1: Nat, +v1: B.Q, +i2: Nat, +v2: B.Q) -> Vec.QVec(): row2.go(i1, v1, i2, v2, n, 0n)

def row3.go(+i1: Nat, +v1: B.Q, +i2: Nat, +v2: B.Q, +i3: Nat, +v3: B.Q, +rem: Nat, +col: Nat) -> Vec.QVec():
  match rem:
    case 0n: Nil{}
    case 1n+r1: Con{q_if(Nat.is_eq(col, i1), v1, q_if(Nat.is_eq(col, i2), v2, q_if(Nat.is_eq(col, i3), v3, B.Q.zero()))),
      row3.go(i1, v1, i2, v2, i3, v3, r1, 1n+col)}

def row3(+n: Nat, +i1: Nat, +v1: B.Q, +i2: Nat, +v2: B.Q, +i3: Nat, +v3: B.Q) -> Vec.QVec(): row3.go(i1, v1, i2, v2, i3, v3, n, 0n)
def e_row(+nV: Nat, +u: Nat, +v: Nat) -> Vec.QVec(): row2(nV, u, B.Q.neg_one(), v, B.Q.one())

# --- Certified Complex 1: Tetrahedron `K_4` (4V, 6E, 4F), Forman curvature == 4 everywhere ---

def K4_d0() -> Vec.QMat():
  Con{e_row(4n, 0n, 1n), Con{e_row(4n, 0n, 2n), Con{e_row(4n, 0n, 3n),
  Con{e_row(4n, 1n, 2n), Con{e_row(4n, 1n, 3n), Con{e_row(4n, 2n, 3n), Nil{}}}}}}}

def K4_p2() -> Vec.QMat():
  +p = B.Q.one()
  +m = B.Q.neg_one()
  Con{row2(4n, 0n, p, 1n, p), Con{row2(4n, 2n, p, 0n, m), Con{row2(4n, 1n, m, 2n, m),
  Con{row2(4n, 0n, p, 3n, p), Con{row2(4n, 1n, p, 3n, m), Con{row2(4n, 2n, p, 3n, p), Nil{}}}}}}}

def complex_K4_chain() -> ChainComplex2D:
  +hd0 = mat_shape_of_check(6n, 4n, K4_d0(), {==}, {==})
  +hp2 = mat_shape_of_check(6n, 4n, K4_p2(), {==}, {==})
  +hs = Mat.mat_shape_mul(4n, 6n, 4n, Mat.mat_transpose(4n, K4_d0()), K4_p2(), Mat.mat_shape_transpose(6n, 4n, K4_d0(), hd0), hp2)
  ChainComplex2D{4n, 6n, 4n, K4_d0(), K4_p2(), hd0, hp2,
    mat_eq_zero_of_check(4n, 4n, Mat.mat_mul(4n, Mat.mat_transpose(4n, K4_d0()), K4_p2()), hs, {==})}

def K4_all_curv_eq_four() -> AllFormanEq(hodge_Delta1(~complex_K4_chain()), B.Q.four()):
  complex_forman_eq_of_gram(~complex_K4_chain(), B.Q.four(), {==})

def K4_curv_eq_four(+e: Nat, he: N.NatLt(e, 6n)) -> B.Q.eq(forman_curv(hodge_Delta1(~complex_K4_chain()), e), B.Q.four()):
  all_forman_eq_at(hodge_Delta1(~complex_K4_chain()), B.Q.four(), K4_all_curv_eq_four(), e, he)

def K4_H1_vanishes(+alpha: Vec.QVec(), hlen: {Vec.qvec_len(alpha) == 6n : Nat},
  hharm: Vec.AllZero(mat_vec_mul(hodge_Delta1(~complex_K4_chain()), alpha))) -> Vec.AllZero(alpha):
  hodge_cohomology_vanishing(~complex_K4_chain(), B.Q.four(), alpha, B.Q.lt_of_dec(B.Q.zero(), B.Q.four(), {==}),
    all_forman_ge_of_eq(hodge_Delta1(~complex_K4_chain()), B.Q.four(), K4_all_curv_eq_four()), hlen, hharm)

def K4_spectral_gap_ge_four(+f: Vec.QVec(), +mu: B.Q, hflen: {Vec.qvec_len(f) == 4n : Nat},
  hmu_pos: B.Q.pos(mu), hf_pos: B.Q.pos(Vec.qdot(f, f)),
  heig: Vec.qvec_eq(mat_vec_mul(vertex_L0(~complex_K4_chain()), f), Vec.qvec_scale(mu, f))) -> B.Q.le(B.Q.four(), mu):
  two_cell_bochner_spectral_gap(~complex_K4_chain(), B.Q.four(), f, mu,
    all_forman_ge_of_eq(hodge_Delta1(~complex_K4_chain()), B.Q.four(), K4_all_curv_eq_four()), hflen, hmu_pos, hf_pos, heig)

def K4_birth_threshold(+mu: B.Q, hmu: B.Q.le(B.Q.four(), mu)) ->
  B.Q.le(B.Q.three(), B.Q.mul(B.Q{B.Z.of_pos(B.Pos.nine()), B.Pos.four()}, B.Q.div_posq(mu, B.PosQ.three()))):
  two_cell_regular_threshold(B.PosQ.three(), B.Q.four(), mu, B.Q{B.Z.of_pos(B.Pos.nine()), B.Pos.four()},
    B.Q.le_of_dec(B.Q.zero(), B.Q{B.Z.of_pos(B.Pos.nine()), B.Pos.four()}, {==}), hmu,
    B.Q.le_of_dec(B.Q.mul(B.Q.three(), B.Q.of_posq(B.PosQ.three())), B.Q.mul(B.Q{B.Z.of_pos(B.Pos.nine()), B.Pos.four()}, B.Q.four()), {==}))

# --- Certified Complex 2: Cube `Q_3` (8V, 12E, 6F), Forman curvature == 2 everywhere ---

def Q3_d0() -> Vec.QMat():
  Con{e_row(8n, 0n, 1n), Con{e_row(8n, 0n, 2n), Con{e_row(8n, 0n, 4n), Con{e_row(8n, 1n, 3n),
  Con{e_row(8n, 1n, 5n), Con{e_row(8n, 2n, 3n), Con{e_row(8n, 2n, 6n), Con{e_row(8n, 3n, 7n),
  Con{e_row(8n, 4n, 5n), Con{e_row(8n, 4n, 6n), Con{e_row(8n, 5n, 7n), Con{e_row(8n, 6n, 7n), Nil{}}}}}}}}}}}}}

def Q3_p2() -> Vec.QMat():
  +p = B.Q.one()
  +m = B.Q.neg_one()
  Con{row2(6n, 0n, p, 2n, p), Con{row2(6n, 4n, p, 0n, m), Con{row2(6n, 2n, m, 4n, m), Con{row2(6n, 0n, p, 5n, p),
  Con{row2(6n, 2n, p, 5n, m), Con{row2(6n, 3n, p, 0n, m), Con{row2(6n, 4n, p, 3n, m), Con{row2(6n, 3n, p, 5n, p),
  Con{row2(6n, 1n, p, 2n, m), Con{row2(6n, 1n, m, 4n, m), Con{row2(6n, 1n, p, 5n, m), Con{row2(6n, 1n, m, 3n, m), Nil{}}}}}}}}}}}}}

def complex_cube_Q3_chain() -> ChainComplex2D:
  +hd0 = mat_shape_of_check(12n, 8n, Q3_d0(), {==}, {==})
  +hp2 = mat_shape_of_check(12n, 6n, Q3_p2(), {==}, {==})
  +hs = Mat.mat_shape_mul(8n, 12n, 6n, Mat.mat_transpose(8n, Q3_d0()), Q3_p2(), Mat.mat_shape_transpose(12n, 8n, Q3_d0(), hd0), hp2)
  ChainComplex2D{8n, 12n, 6n, Q3_d0(), Q3_p2(), hd0, hp2,
    mat_eq_zero_of_check(8n, 6n, Mat.mat_mul(6n, Mat.mat_transpose(8n, Q3_d0()), Q3_p2()), hs, {==})}

def Q3_all_curv_eq_two() -> AllFormanEq(hodge_Delta1(~complex_cube_Q3_chain()), B.Q.two()):
  complex_forman_eq_of_gram(~complex_cube_Q3_chain(), B.Q.two(), {==})

def Q3_curv_eq_two(+e: Nat, he: N.NatLt(e, 12n)) -> B.Q.eq(forman_curv(hodge_Delta1(~complex_cube_Q3_chain()), e), B.Q.two()):
  all_forman_eq_at(hodge_Delta1(~complex_cube_Q3_chain()), B.Q.two(), Q3_all_curv_eq_two(), e, he)

def Q3_H1_vanishes(+alpha: Vec.QVec(), hlen: {Vec.qvec_len(alpha) == 12n : Nat},
  hharm: Vec.AllZero(mat_vec_mul(hodge_Delta1(~complex_cube_Q3_chain()), alpha))) -> Vec.AllZero(alpha):
  hodge_cohomology_vanishing(~complex_cube_Q3_chain(), B.Q.two(), alpha, B.Q.pos_two(),
    all_forman_ge_of_eq(hodge_Delta1(~complex_cube_Q3_chain()), B.Q.two(), Q3_all_curv_eq_two()), hlen, hharm)

def Q3_spectral_gap_ge_two(+f: Vec.QVec(), +mu: B.Q, hflen: {Vec.qvec_len(f) == 8n : Nat},
  hmu_pos: B.Q.pos(mu), hf_pos: B.Q.pos(Vec.qdot(f, f)),
  heig: Vec.qvec_eq(mat_vec_mul(vertex_L0(~complex_cube_Q3_chain()), f), Vec.qvec_scale(mu, f))) -> B.Q.le(B.Q.two(), mu):
  two_cell_bochner_spectral_gap(~complex_cube_Q3_chain(), B.Q.two(), f, mu,
    all_forman_ge_of_eq(hodge_Delta1(~complex_cube_Q3_chain()), B.Q.two(), Q3_all_curv_eq_two()), hflen, hmu_pos, hf_pos, heig)

def Q3_birth_threshold(+mu: B.Q, hmu: B.Q.le(B.Q.two(), mu)) ->
  B.Q.le(B.Q.three(), B.Q.mul(B.Q{B.Z.of_pos(B.Pos.nine()), B.Pos.two()}, B.Q.div_posq(mu, B.PosQ.three()))):
  two_cell_regular_threshold(B.PosQ.three(), B.Q.two(), mu, B.Q{B.Z.of_pos(B.Pos.nine()), B.Pos.two()},
    B.Q.le_of_dec(B.Q.zero(), B.Q{B.Z.of_pos(B.Pos.nine()), B.Pos.two()}, {==}), hmu,
    B.Q.le_of_dec(B.Q.mul(B.Q.three(), B.Q.of_posq(B.PosQ.three())), B.Q.mul(B.Q{B.Z.of_pos(B.Pos.nine()), B.Pos.two()}, B.Q.two()), {==}))

# --- Certified Complex 3: Full `K_4`-Prism (8V, 16E, 14F = 8 triangles + 6 naturality squares) ---
# Exact Forman curvature: `+4` on 12 internal edges, `+2` on 4 bridge edges -> tight `mu >= 2`, `H_1 = 0`!

def K4_prism_d0() -> Vec.QMat():
  Con{e_row(8n, 0n, 1n), Con{e_row(8n, 0n, 2n), Con{e_row(8n, 0n, 3n), Con{e_row(8n, 1n, 2n),
  Con{e_row(8n, 1n, 3n), Con{e_row(8n, 2n, 3n), Con{e_row(8n, 4n, 5n), Con{e_row(8n, 4n, 6n),
  Con{e_row(8n, 4n, 7n), Con{e_row(8n, 5n, 6n), Con{e_row(8n, 5n, 7n), Con{e_row(8n, 6n, 7n),
  Con{e_row(8n, 0n, 4n), Con{e_row(8n, 1n, 5n), Con{e_row(8n, 2n, 6n), Con{e_row(8n, 3n, 7n), Nil{}}}}}}}}}}}}}}}}}

def K4_prism_p2() -> Vec.QMat():
  +p = B.Q.one()
  +m = B.Q.neg_one()
  Con{row3(14n, 0n, p, 1n, p, 8n, p),  Con{row3(14n, 2n, p, 9n, p, 0n, m),
  Con{row3(14n, 10n, p, 1n, m, 2n, m), Con{row3(14n, 0n, p, 3n, p, 11n, p),
  Con{row3(14n, 1n, p, 12n, p, 3n, m), Con{row3(14n, 2n, p, 3n, p, 13n, p),
  Con{row3(14n, 4n, p, 5n, p, 8n, m),  Con{row3(14n, 6n, p, 4n, m, 9n, m),
  Con{row3(14n, 5n, m, 6n, m, 10n, m), Con{row3(14n, 4n, p, 7n, p, 11n, m),
  Con{row3(14n, 5n, p, 7n, m, 12n, m), Con{row3(14n, 6n, p, 7n, p, 13n, m),
  Con{row3(14n, 8n, m, 9n, m, 10n, m), Con{row3(14n, 8n, p, 11n, m, 12n, m),
  Con{row3(14n, 9n, p, 11n, p, 13n, m), Con{row3(14n, 10n, p, 12n, p, 13n, p), Nil{}}}}}}}}}}}}}}}}}

def complex_K4_prism_full_chain() -> ChainComplex2D:
  +hd0 = mat_shape_of_check(16n, 8n, K4_prism_d0(), {==}, {==})
  +hp2 = mat_shape_of_check(16n, 14n, K4_prism_p2(), {==}, {==})
  +hs = Mat.mat_shape_mul(8n, 16n, 14n, Mat.mat_transpose(8n, K4_prism_d0()), K4_prism_p2(), Mat.mat_shape_transpose(16n, 8n, K4_prism_d0(), hd0), hp2)
  ChainComplex2D{8n, 16n, 14n, K4_prism_d0(), K4_prism_p2(), hd0, hp2,
    mat_eq_zero_of_check(8n, 14n, Mat.mat_mul(14n, Mat.mat_transpose(8n, K4_prism_d0()), K4_prism_p2()), hs, {==})}

def K4_prism_curv_targets() -> Vec.QVec():
  Con{B.Q.four(), Con{B.Q.four(), Con{B.Q.four(), Con{B.Q.four(),
  Con{B.Q.four(), Con{B.Q.four(), Con{B.Q.four(), Con{B.Q.four(),
  Con{B.Q.four(), Con{B.Q.four(), Con{B.Q.four(), Con{B.Q.four(),
  Con{B.Q.two(), Con{B.Q.two(), Con{B.Q.two(), Con{B.Q.two(), Nil{}}}}}}}}}}}}}}}}}

def K4_prism_exact_curvatures() -> AllFormanMatchFrom(hodge_Delta1(~complex_K4_prism_full_chain()), K4_prism_curv_targets(), 0n):
  B.Eq.subst(Vec.QMat(), M => AllFormanMatchFrom(M, K4_prism_curv_targets(), 0n),
    hodge_Delta1_gram(~complex_K4_prism_full_chain()), hodge_Delta1(~complex_K4_prism_full_chain()),
    Equal.sym(Vec.QMat(), hodge_Delta1(~complex_K4_prism_full_chain()), hodge_Delta1_gram(~complex_K4_prism_full_chain()),
      hodge_Delta1_eq_gram(~complex_K4_prism_full_chain())),
    all_forman_match_of_check(hodge_Delta1_gram(~complex_K4_prism_full_chain()), K4_prism_curv_targets(), 0n, {==}))

def K4_prism_all_curv_ge_two() -> AllFormanGe(hodge_Delta1(~complex_K4_prism_full_chain()), B.Q.two()):
  all_forman_ge_of_match(hodge_Delta1(~complex_K4_prism_full_chain()), K4_prism_curv_targets(), B.Q.two(), 0n,
    K4_prism_exact_curvatures(), qvec_all_ge_of_check(K4_prism_curv_targets(), B.Q.two(), {==}))

def K4_prism_curv_ge_two(+e: Nat, he: N.NatLt(e, 16n)) -> B.Q.le(B.Q.two(), forman_curv(hodge_Delta1(~complex_K4_prism_full_chain()), e)):
  all_forman_ge_at(hodge_Delta1(~complex_K4_prism_full_chain()), B.Q.two(), K4_prism_all_curv_ge_two(), e, he)

def K4_prism_H1_vanishes(+alpha: Vec.QVec(), hlen: {Vec.qvec_len(alpha) == 16n : Nat},
  hharm: Vec.AllZero(mat_vec_mul(hodge_Delta1(~complex_K4_prism_full_chain()), alpha))) -> Vec.AllZero(alpha):
  hodge_cohomology_vanishing(~complex_K4_prism_full_chain(), B.Q.two(), alpha, B.Q.pos_two(), K4_prism_all_curv_ge_two(), hlen, hharm)

def K4_prism_spectral_gap_ge_two(+f: Vec.QVec(), +mu: B.Q, hflen: {Vec.qvec_len(f) == 8n : Nat},
  hmu_pos: B.Q.pos(mu), hf_pos: B.Q.pos(Vec.qdot(f, f)),
  heig: Vec.qvec_eq(mat_vec_mul(vertex_L0(~complex_K4_prism_full_chain()), f), Vec.qvec_scale(mu, f))) -> B.Q.le(B.Q.two(), mu):
  two_cell_bochner_spectral_gap(~complex_K4_prism_full_chain(), B.Q.two(), f, mu, K4_prism_all_curv_ge_two(), hflen, hmu_pos, hf_pos, heig)
